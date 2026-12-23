/*
 * 复习难题的浏览器本地归档。
 *
 * 记录结构、variant 编码（C O Q M L W T，无规则为 V）与去重键均与旧本地后端
 * （hint-tool/backend/Replay.cs 的 /replay/review-problems）保持一致，因此旧
 * jsonl 归档可一次性迁入，review.js 的读取/复习逻辑无需感知数据来源。
 *
 * 数据只写 localStorage，不发起任何网络请求；localStorage 不可写时由调用方提示。
 */
(function () {
  'use strict';

  const KEY = '14msv-review-problems-v1';
  const CORRUPT_BACKUP_PREFIX = KEY + '.corrupt-';

  function getStorage() {
    try {
      if (typeof localStorage !== 'undefined') return localStorage;
    } catch (_) { /* 隐私模式或被禁用 */ }
    return null;
  }

  // 与后端 Variant(conn, quad, multi, liar, wall, triple, outside) 相同的字母顺序。
  function variantOf(p) {
    p = p || {};
    const v = (p.conn ? 'C' : '') + (p.outside ? 'O' : '') + (p.quad ? 'Q' : '') +
      (p.multi ? 'M' : '') + (p.liar ? 'L' : '') + (p.wall ? 'W' : '') +
      (p.triple ? 'T' : '');
    return v || 'V';
  }

  function normalizeClues(clues) {
    if (!Array.isArray(clues)) return [];
    return [...new Set(clues.filter(c => Number.isInteger(c)))].sort((a, b) => a - b);
  }

  // 补齐本地归档需要的字段；后端迁入的记录保留原 timestamp/variant 与全部附加字段。
  function normalize(input) {
    const p = input && typeof input === 'object' ? input : {};
    const clues = normalizeClues(p.clues);
    const variant = typeof p.variant === 'string' && p.variant.trim() ? p.variant : variantOf(p);
    const timestamp = typeof p.timestamp === 'string' && p.timestamp ? p.timestamp : new Date().toISOString();
    return { ...p, clues, variant, timestamp };
  }

  // 与 Replay.cs SameProblem 相同的比较字段（clues 已排序去重）。
  function dedupKey(p) {
    return JSON.stringify([
      Number.isInteger(p.target) ? p.target : null,
      p.variant,
      Number.isInteger(p.total) ? p.total : null,
      Array.isArray(p.clues) ? p.clues : [],
      p.useConn === true,
      p.useTotal === true,
      p.useQuad === true,
      p.useTriple === true,
      p.useOutside === true,
      Array.isArray(p.grid) ? p.grid : [],
    ]);
  }

  function readAll(storage) {
    const store = storage || getStorage();
    if (!store) return [];
    let raw = null;
    try { raw = store.getItem(KEY); } catch (_) { return []; }
    if (raw == null || raw === '') return [];
    try {
      const parsed = JSON.parse(raw);
      return Array.isArray(parsed) ? parsed : [];
    } catch (_) {
      // 损坏的归档不直接丢弃：保留原文备份，下一次成功写入时另存。
      try { store.setItem(CORRUPT_BACKUP_PREFIX + Date.now(), raw); } catch (_) {}
      return [];
    }
  }

  function writeAll(records, storage) {
    const store = storage || getStorage();
    if (!store) throw new Error('浏览器本地存储不可用');
    store.setItem(KEY, JSON.stringify(records));
  }

  function add(input, storage) {
    const record = normalize(input);
    const records = readAll(storage);
    const key = dedupKey(record);
    if (records.some(p => dedupKey(normalize(p)) === key)) return { added: false, record };
    records.push(record);
    writeAll(records, storage);
    return { added: true, record };
  }

  // 批量迁入旧后端记录；返回新增/重复计数，只写一次。
  function importMany(inputs, storage) {
    const records = readAll(storage);
    const seen = new Set(records.map(p => dedupKey(normalize(p))));
    let added = 0, duplicates = 0;
    for (const input of Array.isArray(inputs) ? inputs : []) {
      const record = normalize(input);
      const key = dedupKey(record);
      if (seen.has(key)) { duplicates++; continue; }
      seen.add(key);
      records.push(record);
      added++;
    }
    if (added > 0) writeAll(records, storage);
    return { added, duplicates, total: records.length };
  }

  // 与后端 GET /replay/review-problems 一致：最新在前。
  function list(storage) {
    return readAll(storage).slice().reverse();
  }

  function createMemoryStorage(initial) {
    const map = new Map(Object.entries(initial || {}));
    return {
      getItem: k => (map.has(k) ? map.get(k) : null),
      setItem: (k, v) => map.set(k, String(v)),
      removeItem: k => map.delete(k),
      clear: () => map.clear(),
    };
  }

  const api = { KEY, variantOf, normalizeClues, normalize, dedupKey, readAll, writeAll, add, importMany, list, createMemoryStorage };
  if (typeof window !== 'undefined') window.HintReviewStore = api;
  if (typeof module !== 'undefined' && module.exports) module.exports = api;
})();
