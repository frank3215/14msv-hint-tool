/*
 * 14msv 扫雷提示工具 · 离线壳
 *
 * 识图（canvas 字形匹配）、求解（hint_worker.js / minisat_js.js）与复习难题
 * （review_store.js → localStorage）全部在浏览器本地完成，没有任何后端或云端接口。
 *
 * 安装时预缓存应用外壳：index.html 引用的全部同源脚本/样式，以及求解 worker
 * 与其 importScripts 依赖 —— 一次在线打开后，即使之后从未在线刷新过，断网也能
 * 打开页面、识图、求解、查看证明并记录复习难题。
 *
 * 运行时对同源 GET 采用网络优先：在线时永远拿到最新发布的文件并顺手写入缓存；
 * 断网时回退到缓存。只处理同源 GET，不拦截 POST 与跨域请求。
 */
const CACHE = 'msv-hint-shell-v2';

function absoluteUrl(value, base) {
  try {
    const u = new URL(value, base);
    if (u.origin !== self.location.origin) return null;
    u.hash = '';
    return u.href;
  } catch (_) { return null; }
}

// 从文本中提取所有 "..." / '...' 形式、以 .js/.css/.html 结尾（可带 query）的同源引用。
function extractQuotedAssets(text, base) {
  const out = new Set();
  const re = /["']([^"']+\.(?:js|mjs|css|html)(?:\?[^"']*)?)["']/g;
  let m;
  while ((m = re.exec(text))) {
    const abs = absoluteUrl(m[1], base);
    if (abs) out.add(abs);
  }
  return out;
}

async function collectShellUrls() {
  const scopeUrl = self.registration.scope;
  const indexUrl = new URL('index.html', self.location.href).href;
  const urls = new Set([scopeUrl, indexUrl]);

  // 1) index.html 中所有 <script src> / <link href>，以及内联脚本里出现的 worker 路径。
  const indexResp = await fetch(indexUrl, { cache: 'no-store' });
  if (!indexResp.ok) throw new Error('离线壳预缓存失败：index.html HTTP ' + indexResp.status);
  const indexHtml = await indexResp.text();
  for (const asset of extractQuotedAssets(indexHtml, indexUrl)) urls.add(asset);

  // 2) 求解 worker 的 importScripts 依赖（部分文件名不带版本 query，需按原文单独缓存）。
  const workerMatch = indexHtml.match(/hint_worker\.js[^'"<>\s]*/);
  if (workerMatch) {
    const workerUrl = absoluteUrl(workerMatch[0], indexUrl);
    if (workerUrl) {
      urls.add(workerUrl);
      const workerResp = await fetch(workerUrl, { cache: 'no-store' });
      if (workerResp.ok) {
        const workerSrc = await workerResp.text();
        for (const dep of extractQuotedAssets(workerSrc, workerUrl)) urls.add(dep);
      }
    }
  }
  return [...urls];
}

self.addEventListener('install', event => {
  event.waitUntil((async () => {
    const cache = await caches.open(CACHE);
    const urls = await collectShellUrls();
    // 逐个写入：单个非核心资源失败不应阻止离线壳激活；index.html 失败则整体重试安装。
    const results = await Promise.allSettled(urls.map(u => cache.add(u)));
    results.forEach((r, i) => {
      if (r.status === 'rejected') console.warn('[sw] precache failed:', urls[i], r.reason);
    });
    await self.skipWaiting();
  })());
});

self.addEventListener('activate', event => {
  event.waitUntil((async () => {
    const keys = await caches.keys();
    await Promise.all(keys.filter(key => key !== CACHE).map(key => caches.delete(key)));
    await self.clients.claim();
  })());
});

self.addEventListener('fetch', event => {
  const req = event.request;
  if (req.method !== 'GET') return;
  const url = new URL(req.url);
  if (url.origin !== self.location.origin) return;

  event.respondWith((async () => {
    try {
      const fresh = await fetch(req);
      if (fresh && fresh.ok) {
        const cache = await caches.open(CACHE);
        // 不 await：缓存写入不应阻塞页面响应；失败也不影响在线使用。
        cache.put(req, fresh.clone()).catch(() => {});
      }
      return fresh;
    } catch (err) {
      const cache = await caches.open(CACHE);
      const hit = await cache.match(req);
      if (hit) return hit;
      // 断网后直接打开目录 URL（/14msv-hint-tool/）时，用缓存的 index.html 兜底导航。
      if (req.mode === 'navigate') {
        const index = await cache.match(new URL('index.html', self.location.href).toString())
          || await cache.match(self.registration.scope);
        if (index) return index;
      }
      throw err;
    }
  })());
});
