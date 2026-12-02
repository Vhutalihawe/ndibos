import { createHash, randomBytes, timingSafeEqual } from 'node:crypto';
import { createReadStream, mkdirSync, realpathSync } from 'node:fs';
import { realpath, stat } from 'node:fs/promises';
import { createServer } from 'node:http';
import { dirname, extname, resolve } from 'node:path';
import { DatabaseSync } from 'node:sqlite';
import { fileURLToPath } from 'node:url';

const siteDirectory = realpathSync(fileURLToPath(new URL('.', import.meta.url)));
const databasePath = resolve(process.env.NDIBO_DB_PATH || resolve(siteDirectory, '.ndibo-data/bookings.sqlite'));
const adminPassword = process.env.NDIBO_ADMIN_PASSWORD || '';
const secureCookie = process.env.NDIBO_SECURE_COOKIE === 'true';
const configuredOrigin = process.env.NDIBO_ORIGIN;
const host = process.env.HOST || '127.0.0.1';
const port = Number(process.env.PORT || 4173);
const sessionLifetime = 12 * 60 * 60;
const sessionCookie = 'ndibo_session';
const sessions = new Map();
const requestBuckets = new Map();

const services = new Map([
    ['Hair Cut', 'Hair Cut - R50'],
    ['Hair Cut + Dye', 'Hair Cut + Dye - R100'],
    ['Hair Cut + Bleach', 'Hair Cut + Bleach - R150'],
    ['Chiskop', 'Chiskop - R50'],
    ['Beard Sculpting', 'Beard Sculpting - R20'],
    ['Trimming', 'Trimming - R20'],
    ['Hair Dye Only', 'Hair Dye Only - R15'],
]);
const branches = new Map([
    ['Mpandoni', { days: [2, 4, 6], firstSlot: 7 * 60 + 30 }],
    ['Habegwa', { days: [1, 3, 5], firstSlot: 9 * 60 }],
]);
const statuses = new Set(['pending', 'confirmed', 'completed', 'cancelled']);
const publicPages = new Set(['index', 'services', 'about', 'gallery', 'contact', 'faq', 'booking', 'check-booking', 'admin']);
const contentTypes = new Map([
    ['.html', 'text/html; charset=utf-8'],
    ['.css', 'text/css; charset=utf-8'],
    ['.js', 'text/javascript; charset=utf-8'],
    ['.png', 'image/png'],
    ['.jpg', 'image/jpeg'],
    ['.jpeg', 'image/jpeg'],
    ['.webp', 'image/webp'],
    ['.avif', 'image/avif'],
    ['.svg', 'image/svg+xml'],
    ['.ico', 'image/x-icon'],
    ['.woff', 'font/woff'],
    ['.woff2', 'font/woff2'],
]);

mkdirSync(dirname(databasePath), { recursive: true, mode: 0o700 });
const database = new DatabaseSync(databasePath);
database.exec(`
    PRAGMA busy_timeout = 5000;
    PRAGMA journal_mode = WAL;
    CREATE TABLE IF NOT EXISTS bookings (
        id TEXT PRIMARY KEY,
        service TEXT NOT NULL,
        branch TEXT NOT NULL,
        date TEXT NOT NULL,
        time TEXT NOT NULL,
        name TEXT NOT NULL,
        phone TEXT NOT NULL,
        notes TEXT NOT NULL,
        status TEXT NOT NULL CHECK (status IN ('pending', 'confirmed', 'completed', 'cancelled')),
        createdAt TEXT NOT NULL
    );
    CREATE UNIQUE INDEX IF NOT EXISTS active_booking_slot ON bookings (branch, date, time) WHERE status <> 'cancelled';
    CREATE INDEX IF NOT EXISTS booking_phone ON bookings (phone, date, time);
`);

const selectSlots = database.prepare("SELECT time FROM bookings WHERE branch = ? AND date = ? AND status <> 'cancelled' ORDER BY time");
const insertBooking = database.prepare(`
    INSERT INTO bookings (id, service, branch, date, time, name, phone, notes, status, createdAt)
    VALUES (?, ?, ?, ?, ?, ?, ?, ?, 'confirmed', ?) RETURNING *
`);
const selectCustomerBookings = database.prepare(`
    SELECT id, service, branch, date, time, status, createdAt
    FROM bookings WHERE phone = ? ORDER BY date DESC, time DESC LIMIT 100
`);
const selectBookings = database.prepare('SELECT * FROM bookings ORDER BY createdAt DESC');
const updateBooking = database.prepare('UPDATE bookings SET status = ? WHERE id = ? RETURNING *');
const deleteBooking = database.prepare('DELETE FROM bookings WHERE id = ?');
const deleteBookings = database.prepare('DELETE FROM bookings');

class RequestError extends Error {
    constructor(status, message) {
        super(message);
        this.status = status;
    }
}

function sendJson(response, status, body) {
    response.writeHead(status, {
        'Content-Type': 'application/json; charset=utf-8',
        'Cache-Control': 'no-store',
        'Cross-Origin-Resource-Policy': 'same-origin',
    });
    response.end(JSON.stringify(body));
}

async function readJson(request) {
    const type = request.headers['content-type']?.split(';', 1)[0].trim().toLowerCase();
    if (type !== 'application/json') throw new RequestError(415, 'Send the request as JSON.');

    const maxBytes = 8192;
    if (Number(request.headers['content-length']) > maxBytes) {
        request.resume();
        throw new RequestError(413, 'The request is too large.');
    }

    const chunks = [];
    let size = 0;
    for await (const chunk of request.iterator({ destroyOnReturn: false })) {
        size += chunk.length;
        if (size > maxBytes) {
            request.resume();
            throw new RequestError(413, 'The request is too large.');
        }
        chunks.push(chunk);
    }

    try {
        const data = JSON.parse(Buffer.concat(chunks).toString('utf8'));
        if (data && typeof data === 'object' && !Array.isArray(data)) return data;
    } catch {
        // Respond with the same message for malformed JSON and unsupported shapes.
    }
    throw new RequestError(400, 'Send a valid JSON object.');
}

function validateOrigin(request) {
    const { origin, host: requestHost, 'sec-fetch-site': fetchSite } = request.headers;
    const scheme = secureCookie ? 'https' : 'http';
    const expected = configuredOrigin || `${scheme}://${requestHost}`;
    if ((origin && origin !== expected) || (fetchSite && !['same-origin', 'none'].includes(fetchSite))) {
        throw new RequestError(403, 'Open the salon site to use this action.');
    }
}

function johannesburgNow() {
    // South Africa uses UTC+02:00 year-round.
    return new Date(Date.now() + 2 * 60 * 60 * 1000).toISOString();
}

function validateBranchDate(branchValue, date) {
    const branch = branchValue === 'Begwa' ? 'Habegwa' : branchValue;
    const schedule = branches.get(branch);
    if (!schedule) throw new RequestError(400, 'Choose a salon branch.');

    const isoDate = typeof date === 'string' && /^\d{4}-\d{2}-\d{2}$/.test(date);
    const day = isoDate ? new Date(`${date}T00:00:00Z`) : new Date(NaN);
    if (!Number.isFinite(day.getTime()) || day.toISOString().slice(0, 10) !== date) {
        throw new RequestError(400, 'Choose a valid appointment date.');
    }
    if (date < johannesburgNow().slice(0, 10)) throw new RequestError(400, 'Choose today or a future date.');
    if (!schedule.days.includes(day.getUTCDay())) throw new RequestError(400, 'This branch is closed on the selected day.');
    return { branch, schedule };
}

function validateSlot(date, time, firstSlot) {
    if (typeof time !== 'string' || !/^\d{2}:(00|30)$/.test(time)) {
        throw new RequestError(400, 'Choose a valid appointment time.');
    }
    const [hours, minutes] = time.split(':').map(Number);
    const slot = hours * 60 + minutes;
    if (slot < firstSlot || slot > 18 * 60 || `${date}T${time}` <= johannesburgNow().slice(0, 16)) {
        throw new RequestError(400, 'Choose a future time during branch opening hours.');
    }
}

function validatePhone(value) {
    const input = typeof value === 'string' ? value.trim() : '';
    if (!/^[+\d\s().-]{9,30}$/.test(input)) throw new RequestError(400, 'Enter a valid South African phone number.');
    const digits = input.replace(/\D/g, '').replace(/^27(?=\d{9}$)/, '0');
    if (!/^0\d{9}$/.test(digits)) throw new RequestError(400, 'Enter a valid South African phone number.');
    return digits;
}

function bookingFrom(data) {
    const requestedService = typeof data.service === 'string' ? data.service.trim() : '';
    const service = services.get(requestedService) || [...services.values()].find(value => value === requestedService);
    if (!service) throw new RequestError(400, 'Choose a salon service.');

    const { date, time } = data;
    const { branch, schedule } = validateBranchDate(data.branch, date);
    validateSlot(date, time, schedule.firstSlot);
    const name = typeof data.name === 'string' ? data.name.trim() : '';
    if (name.length < 2 || name.length > 80 || /[\u0000-\u001F\u007F]/u.test(name)) {
        throw new RequestError(400, 'Enter a full name between 2 and 80 characters.');
    }
    const phone = validatePhone(data.phone);
    const notes = typeof data.notes === 'string' ? data.notes.trim() : '';
    if (notes.length > 500) throw new RequestError(400, 'Keep booking notes to 500 characters or fewer.');

    return writeBookingSlot(() => insertBooking.get(
        `ND${randomBytes(5).toString('hex').toUpperCase()}`, service, branch, date, time,
        name, phone, notes, new Date().toISOString(),
    ));
}

function writeBookingSlot(write) {
    try {
        // The partial unique index makes each write atomic even across server processes.
        return write();
    } catch (error) {
        if (error.errcode === 2067 && error.message.includes('bookings.branch, bookings.date, bookings.time')) {
            throw new RequestError(409, 'This time slot is already booked. Choose another time.');
        }
        throw error;
    }
}

function readSessionToken(request) {
    const cookies = request.headers.cookie?.split(';') || [];
    const cookie = cookies.map(value => value.trim()).find(value => value.startsWith(`${sessionCookie}=`));
    return cookie?.slice(sessionCookie.length + 1);
}

function isAdmin(request) {
    if (!adminPassword) return false;
    const token = readSessionToken(request);
    const expiry = sessions.get(token);
    if (expiry > Date.now()) return true;
    if (expiry) sessions.delete(token);
    return false;
}

function setSessionCookie(response, token, maxAge) {
    const secure = secureCookie ? '; Secure' : '';
    response.setHeader('Set-Cookie', `${sessionCookie}=${token}; Path=/; Max-Age=${maxAge}; HttpOnly; SameSite=Strict${secure}`);
}

function comparePasswords(password) {
    const digest = value => createHash('sha256').update(value).digest();
    return timingSafeEqual(digest(password), digest(adminPassword));
}

function takeRequest(request, response, action, limit, windowMs) {
    const now = Date.now();
    for (const [key, bucket] of requestBuckets) {
        if (bucket.expires <= now) requestBuckets.delete(key);
    }
    const key = `${action}:${request.socket.remoteAddress}`;
    const bucket = requestBuckets.get(key) || { count: 0, expires: now + windowMs };
    if (bucket.count >= limit) {
        response.setHeader('Retry-After', Math.ceil((bucket.expires - now) / 1000));
        throw new RequestError(429, 'Too many attempts. Please try again later.');
    }
    bucket.count += 1;
    requestBuckets.set(key, bucket);
    return key;
}

async function login(request, response) {
    if (!adminPassword) throw new RequestError(503, 'Admin sign-in is not configured.');
    const bucket = takeRequest(request, response, 'login', 8, 15 * 60 * 1000);
    const { password } = await readJson(request);
    if (typeof password !== 'string' || !comparePasswords(password)) {
        throw new RequestError(401, 'The admin password is incorrect.');
    }
    requestBuckets.delete(bucket);
    const now = Date.now();
    for (const [token, expires] of sessions) {
        if (expires <= now) sessions.delete(token);
    }
    sessions.delete(readSessionToken(request));
    const token = randomBytes(32).toString('base64url');
    sessions.set(token, now + sessionLifetime * 1000);
    setSessionCookie(response, token, sessionLifetime);
    sendJson(response, 200, { admin: true });
}

async function handleApi(request, response, url) {
    const { method } = request;
    const route = url.pathname;
    if (!['GET', 'HEAD'].includes(method)) validateOrigin(request);

    switch (`${method} ${route}`) {
        case 'GET /api/status':
            return sendJson(response, 200, { server: true, admin: isAdmin(request) });
        case 'GET /api/slots': {
            const date = url.searchParams.get('date');
            const { branch } = validateBranchDate(url.searchParams.get('branch'), date);
            return sendJson(response, 200, { times: selectSlots.all(branch, date).map(row => row.time) });
        }
        case 'POST /api/bookings': {
            takeRequest(request, response, 'booking', 30, 15 * 60 * 1000);
            const booking = bookingFrom(await readJson(request));
            return sendJson(response, 201, { booking });
        }
        case 'POST /api/lookup': {
            takeRequest(request, response, 'lookup', 15, 15 * 60 * 1000);
            const { phone } = await readJson(request);
            return sendJson(response, 200, { bookings: selectCustomerBookings.all(validatePhone(phone)) });
        }
        case 'POST /api/admin/login':
            return login(request, response);
        case 'POST /api/admin/logout':
            sessions.delete(readSessionToken(request));
            setSessionCookie(response, '', 0);
            return sendJson(response, 200, { admin: false });
    }

    const record = route.match(/^\/api\/admin\/bookings\/([A-Za-z0-9-]{1,64})$/);
    if (route !== '/api/admin/bookings' && !record) throw new RequestError(404, 'This page was not found.');
    if (!isAdmin(request)) throw new RequestError(401, 'Sign in to view or manage bookings.');

    if (!record && method === 'GET') return sendJson(response, 200, { bookings: selectBookings.all() });
    if (!record && method === 'DELETE') {
        deleteBookings.run();
        return sendJson(response, 200, {});
    }
    if (record && method === 'PATCH') {
        const { status } = await readJson(request);
        if (!statuses.has(status)) throw new RequestError(400, 'Select a valid booking status.');
        const booking = writeBookingSlot(() => updateBooking.get(status, record[1]));
        if (!booking) throw new RequestError(404, 'That booking was not found.');
        return sendJson(response, 200, { booking });
    }
    if (record && method === 'DELETE') {
        if (!deleteBooking.run(record[1]).changes) throw new RequestError(404, 'That booking was not found.');
        return sendJson(response, 200, {});
    }
    throw new RequestError(405, 'This action is unavailable for the requested page.');
}

function publicFile(pathname) {
    const route = decodeURIComponent(pathname);
    if (route === '/') return 'index.html';
    const page = route.match(/^\/([a-z-]+)(?:\.html)?$/);
    if (page && publicPages.has(page[1])) return `${page[1]}.html`;
    if (route === '/favicon.ico' || route === '/favicon.png') return 'assets/favicon.png';
    const asset = route.match(/^\/assets\/((?:[\w-]+\/)*[\w-]+(?:\.[\w-]+)+)$/);
    if (asset && contentTypes.has(extname(asset[1]).toLowerCase())) return `assets/${asset[1]}`;
    return null;
}

async function servePublicFile(request, response, url) {
    if (!['GET', 'HEAD'].includes(request.method)) throw new RequestError(405, 'Use GET to open this page.');
    const trailingPage = url.pathname.match(/^\/([a-z-]+)\/$/);
    if (trailingPage && publicPages.has(trailingPage[1])) {
        response.writeHead(308, { Location: `/${trailingPage[1]}${url.search}` });
        return response.end();
    }
    const file = publicFile(url.pathname);
    if (!file) throw new RequestError(404, 'This page was not found.');

    const path = resolve(siteDirectory, file);
    let info;
    try {
        // Require the expected on-disk path so public symlinks cannot expose other files.
        if (await realpath(path) !== path) throw new RequestError(404, 'This page was not found.');
        info = await stat(path);
    } catch (error) {
        if (['ENOENT', 'ENOTDIR'].includes(error.code)) throw new RequestError(404, 'This page was not found.');
        throw error;
    }
    if (!info.isFile()) throw new RequestError(404, 'This page was not found.');

    response.writeHead(200, {
        'Content-Type': contentTypes.get(extname(file).toLowerCase()),
        'Content-Length': info.size,
        'Cache-Control': 'no-cache',
    });
    if (request.method === 'HEAD') return response.end();
    const stream = createReadStream(path);
    stream.on('error', error => response.destroy(error));
    response.on('close', () => stream.destroy());
    stream.pipe(response);
}

const server = createServer({ requestTimeout: 30_000, headersTimeout: 15_000 }, async (request, response) => {
    response.setHeader('X-Content-Type-Options', 'nosniff');
    response.setHeader('Referrer-Policy', 'strict-origin-when-cross-origin');
    try {
        if (!request.url?.startsWith('/') || request.url.startsWith('//')) throw new RequestError(400, 'Invalid request URL.');
        const url = new URL(request.url, 'http://localhost');
        if (url.pathname.startsWith('/api/')) return await handleApi(request, response, url);
        return await servePublicFile(request, response, url);
    } catch (error) {
        if (response.headersSent) return response.destroy();
        if (error instanceof RequestError) return sendJson(response, error.status, { error: error.message });
        if (error instanceof URIError) return sendJson(response, 400, { error: 'Invalid request URL.' });
        console.error('Request failed', error.code || error.name);
        return sendJson(response, 500, { error: 'Something went wrong. Please try again.' });
    }
});

server.listen(port, host, () => {
    const address = host.includes(':') ? `[${host}]` : host;
    console.log(`Ndibo's Hair Salon is running at http://${address}:${server.address().port}`);
});
