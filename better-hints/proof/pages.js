(function (root) {
  'use strict';

  const entities = { amp: '&', lt: '<', gt: '>', quot: '"', '#39': "'" };
  const decode = s => s.replace(/&(amp|lt|gt|quot|#39);/g, (_, name) => entities[name]);

  // The prover emits a small, fixed subset of HTML. Read that output without a DOM.
  function parseProof(html) {
    const root = { children: [] }, stack = [root];
    for (const m of html.matchAll(/<(\/?)([a-z]+)((?:[^"<>]|"[^"]*")*)>|([^<]+)|</g)) {
      if (!m[2]) {
        stack[stack.length - 1].children.push(decode(m[4] || '<'));
      } else if (m[1]) {
        if (stack.pop().tag !== m[2]) throw new Error('证明页面结构不匹配。');
      } else {
        const attrs = {};
        for (const [, key, value] of m[3].matchAll(/([a-z-]+)="([^"]*)"/g)) attrs[key] = decode(value);
        const node = { tag: m[2], attrs, classes: (attrs.class || '').split(' '), children: [] };
        stack[stack.length - 1].children.push(node);
        if (node.tag !== 'br') stack.push(node);
      }
    }
    if (stack.length !== 1) throw new Error('证明页面不完整。');
    return root.children[0];
  }

  const has = (node, cls) => node.classes?.includes(cls);
  const find = (node, cls) => node.children.find(child => has(child, cls));
  const plain = node => node.children.filter(child => typeof child === 'string').join('');

  function textRuns(nodes, strong = false, out = []) {
    for (const node of nodes) {
      if (typeof node === 'string') out.push({ text: node, strong });
      else if (node.tag === 'br') out.push({ text: '\n' });
      else textRuns(node.children, strong || node.tag === 'b', out);
    }
    return out;
  }

  function figureOf(card, N) {
    const container = find(card, 'pstep-fig');
    if (!container) return null;
    const fig = find(container, 'pfig'), cells = [], regions = [], lines = [];
    for (const node of fig.children) {
      if (has(node, 'pc')) {
        const route = find(node, 'proute');
        const badges = node.children.filter(child => has(child, 'pbadge'));
        const marks = node.classes.slice(1);
        if (badges.some(b => has(b,'pinset'))) marks.push('clue-inset');
        const caseMark = find(node, 'pcase-mark');
        cells.push({ text: plain(node), marks, ...(caseMark ? {caseMark: plain(caseMark)} : {}),
          badge: plain(badges.find(child => !has(child, 'c')) || { children: [] }),
          clue: plain(badges.find(child => has(child, 'c')) || { children: [] }),
          routes: route ? route.attrs.style.match(/#[a-f0-9]{6}\b/ig) || [] : [] });
      } else if (has(node, 'ptriple-line')) {
        lines.push({ from: Number(node.attrs['data-from']), to: Number(node.attrs['data-to']), color: node.attrs['data-color'] });
      } else if (has(node, 'ptriple-line-label')) {
        continue; // Labels travel with their line metadata.
      } else {
        const coordinates = node.attrs.style.match(/grid-row:(\d+)\/(\d+);grid-column:(\d+)\/(\d+)/);
        const [, r0, r1, c0, c1] = coordinates.map(Number);
        const quad = has(node, 'pquadbox'), badge = find(node, 'pcutletter');
        regions.push({ row: r0 - 1, col: c0 - 1, height: r1 - r0, width: c1 - c0,
          quad, text: quad ? plain(node.children[0]) : '≥1', badge: badge ? plain(badge) : '' });
      }
    }
    if (cells.length !== N * N) throw new Error('证明图尺寸与棋盘不符。');
    return { size: N, cells, regions, lines };
  }

  function splitPages(proof) {
    const document = parseProof(HintProver.renderProofHtml(proof));
    const pages = [];
    function walk(parent, branches) {
      let lemma = 0;
      for (const node of parent.children) {
        if (has(node, 'poverview')) continue;
        if (has(node, 'pl-sub')) {
          walk(node, [...branches, lemma]);
        } else if (has(node, 'pcases')) {
          for (const item of node.children) if (item.tag === 'li') walk(item, branches);
        } else if (has(node, 'pstep') || has(node, 'pl-subend') || has(node, 'pconclude')) {
          const startsLemma = has(node, 'plemma');
          const path = startsLemma ? [...branches, ++lemma] : branches;
          const label = path.length ? '引理 ' + path.join('.') : '';
          const prose = find(node, 'pstep-text') || node;
          const parts = prose.children.filter(child => child.attrs?.['data-proof-part']);
          const figure = figureOf(node, proof.N);
          const condition = find(prose, 'pcase-title');
          if (node.attrs['data-proof-title']) {
            pages.push({ title: node.attrs['data-proof-title'], tone: node.attrs['data-proof-tone'] || '',
              text: textRuns(prose.children), figure, scope: node.attrs['data-proof-scope'] });
          } else if (condition) {
            const rest = prose.children.slice(prose.children.indexOf(condition) + 1);
            if (rest[0]?.tag === 'br') rest.shift();
            pages.push({ title: plain(condition), text: textRuns(rest), figure });
          } else if (parts.length) {
            for (const part of parts) {
              const name = part.attrs['data-proof-part'];
              const title = [label, '分类讨论', name === '分类讨论' ? '' : name].filter(Boolean).join(' · ');
              const text = textRuns(part.children.filter(child => !has(child, 'ppart-label')));
              pages.push({ title, text, figure });
            }
          } else {
            const summary = has(node, 'pl-subend'), final = has(node, 'pconclude');
            const title = final ? '结论' : summary ? label + ' · 得证' : label ||
              (has(node, 'passumption') ? '反证假设' : has(node, 'pconflict') ? '矛盾' : '推导');
            const tone = has(node, 'pconflict') ? 'conflict' : final || summary ? 'result' : '';
            pages.push({ title, tone, text: textRuns(prose.children), figure });
          }
        }
      }
    }
    walk(document, []);
    if (!pages.length) throw new Error('没有可显示的证明步骤。');
    return pages;
  }

  root.makeSidebarProof = function (json) {
    try {
      const input = JSON.parse(json);
      if (input.unavailable) return JSON.stringify({ error: input.unavailable });
      let error = '当前提示证据不能证明该目标格。';
      for (const value of [1, 0]) {
        const result = HintProver.proveHint({ ...input, target: { cell: input.cell, value } }, { alternatives: true });
        if (result.ok) {
          const methods = [result, ...result.alternatives].map(({ method, proof }) =>
            ({ name: method, pages: splitPages(proof) }));
          return JSON.stringify({ methods });
        } else if (result.error && !result.error.includes('存在反例盘面')) {
          error = result.error;
        }
      }
      return JSON.stringify({ error });
    } catch (e) {
      return JSON.stringify({ error: e.message });
    }
  };
})(this);
