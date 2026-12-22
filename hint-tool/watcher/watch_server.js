#!/usr/bin/env node
/*
 * Live board watcher for 14 Minesweeper Variants.
 * Polls the game window with macOS `screencapture -l <windowid>`, detects real
 * image changes by MD5, and serves the newest frame over HTTP so the hint tool
 * page can pull it (and skip frames whose parsed board is unchanged).
 *
 *   GET /health                 -> text status
 *   GET /latest?since=<seq>     -> 204 if no newer frame, else image/png with X-Frame-Seq
 *   GET /snap                   -> capture the game window right now, return image/png with X-Frame-Seq
 *
 * Usage: node watch_server.js [port]   (default 8766)
 */
'use strict';
const { execFileSync, spawnSync } = require('child_process');
const http = require('http');
const fs = require('fs');
const os = require('os');
const path = require('path');
const crypto = require('crypto');

const PORT = parseInt(process.argv[2] || '8766', 10);
const INTERVAL = parseInt(process.env.WATCH_INTERVAL_MS || '500', 10);
const DIR = __dirname;
const FINDWIN = path.join(DIR, 'findwin');
const TMP = path.join(os.tmpdir(), `msv_watch_${process.pid}.png`);

let winId = 0;
let seq = 0;
let lastHash = '';
let latest = null;
let lastErr = '';
let lastSeqAt = 0;

function findWindow() {
  try {
    const out = execFileSync(FINDWIN, { encoding: 'utf8', timeout: 2500 }).trim();
    const id = parseInt(out.split(/\s+/)[0], 10);
    if (id > 0) { winId = id; return true; }
  } catch (e) { /* ignore */ }
  winId = 0;
  return false;
}

function capture() {
  if (!winId) findWindow();
  if (!winId) { lastErr = 'game window not found'; return false; }
  const r = spawnSync('screencapture', ['-l', String(winId), '-x', TMP], { timeout: 4000 });
  if (r.status !== 0) { lastErr = 'screencapture failed'; winId = 0; return false; }
  let buf = null;
  try { buf = fs.readFileSync(TMP); } catch (e) { lastErr = 'read failed'; return false; }
  if (!buf || buf.length < 1000) { lastErr = 'empty capture'; return false; }
  lastErr = '';
  const h = crypto.createHash('md5').update(buf).digest('hex');
  if (h !== lastHash) {
    lastHash = h;
    latest = buf;
    seq++;
    lastSeqAt = Date.now();
    console.log(`[watch] frame seq=${seq} ${buf.length}B win=${winId} ${new Date().toLocaleTimeString()}`);
  }
  return true;
}

findWindow();
capture();
setInterval(() => {
  try { capture(); } catch (e) { lastErr = String((e && e.message) || e); }
}, INTERVAL);

const cors = {
  'Access-Control-Allow-Origin': '*',
  'Access-Control-Allow-Methods': 'GET, OPTIONS',
  'Access-Control-Allow-Headers': 'Content-Type',
  'Access-Control-Expose-Headers': 'X-Frame-Seq',
};

http.createServer((req, res) => {
  let u;
  try { u = new URL(req.url, 'http://127.0.0.1'); } catch (e) { res.writeHead(400, cors); res.end(); return; }
  if (req.method === 'OPTIONS') { res.writeHead(204, cors); res.end(); return; }
  if (u.pathname === '/health') {
    res.writeHead(200, { ...cors, 'Content-Type': 'text/plain; charset=utf-8' });
    res.end(`OK watcher win=${winId} seq=${seq} err=${lastErr}\n`);
    return;
  }
  if (u.pathname === '/snap') {
    // manual capture: take a fresh screenshot right now, regardless of polling state
    const ok = capture();
    if (!ok || !latest) {
      res.writeHead(503, { ...cors, 'Content-Type': 'text/plain; charset=utf-8', 'X-Frame-Seq': String(seq) });
      res.end('capture failed: ' + (lastErr || 'unknown') + '\n');
      return;
    }
    res.writeHead(200, {
      ...cors,
      'Content-Type': 'image/png',
      'Cache-Control': 'no-store',
      'Content-Length': latest.length,
      'X-Frame-Seq': String(seq),
    });
    res.end(latest);
    return;
  }
  if (u.pathname === '/latest') {
    const since = parseInt(u.searchParams.get('since') == null ? '-1' : u.searchParams.get('since'), 10);
    if (!latest || seq <= since) {
      res.writeHead(204, { ...cors, 'X-Frame-Seq': String(seq) });
      res.end();
      return;
    }
    res.writeHead(200, {
      ...cors,
      'Content-Type': 'image/png',
      'Cache-Control': 'no-store',
      'Content-Length': latest.length,
      'X-Frame-Seq': String(seq),
    });
    res.end(latest);
    return;
  }
  res.writeHead(404, cors);
  res.end('not found\n');
}).listen(PORT, '127.0.0.1', () => {
  console.log(`[watch] listening on http://127.0.0.1:${PORT}/ (win=${winId || '?'}, interval ${INTERVAL}ms)`);
});
