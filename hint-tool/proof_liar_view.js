/* Presentation of clue domains and regional count chains. */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) {
    module.exports = factory(require('./count_bounds.js'), require('./liar_counts.js'), require('./proof_core.js'),
      require('./proof_view.js'));
  } else {
    root.HintProofLiarView = factory(root.HintCountBounds, root.HintLiarCounts, root.HintProofCore, root.HintProofView);
  }
})(typeof self !== 'undefined' ? self : this, function (Count, Liar, Core, View) {
  'use strict';
  const { MINE, SAFE, UNK, cellName, valText, buildAdj, sameCells } = Core;
  const {
    caseBadge, caseCard, caseRegion, escHtml, labeler, renderFigure, conclusionCard, sumOf, linearNotation,
    PROOF_REGION_NAMES, regionToken, formulaRegions, formulaDetails,
  } = View;

  function weightedReason(clue, { known, need, singles, doubles }) {
    const prefix = `线索 ${clue.value} 的邻格已有权重 ${known}，还需 ${need}`;
    if (need < 0) return prefix + '，但已有权重超过了线索';
    if (need > singles + 2 * doubles) return prefix + `，但其余格最多只能贡献 ${singles + 2 * doubles}`;
    return prefix + '，但剩余未知邻格均为染色格，只能凑出偶数';
  }

  function describeLiarClue(ctx, clue, info, name) {
    const unit = ctx.multi ? '点' : '颗雷';
    const { allowed, sums, known, need } = info;
    const possible = sums.length > 2 && sums.at(-1) === sums.length - 1
      ? `${known} 到 ${known + sums.at(-1)}` : sums.map(v => v + known).join(' 或 ');
    const desc = `[L] ${name} ${clue.value} 要求实际值为 ${allowed.join(' 或 ')} ${unit}` +
      `；按当前盘面，实际值可为 ${possible} ${unit}`;
    if (!need.length) return desc + '，两者没有交集';
    if (!ctx.multi || need[0] === 0 || need[0] === sums.at(-1)) {
      return desc + `，所以剩余 ${info.cells.length} 格合计只能是 ${need.join(' 或 ')} ${unit}`;
    }
    return desc + `；逐格试填时，只有下列取值能凑出 ${need.join(' 或 ')} ${unit}`;
  }
  function describeCellConclusions(conclusions, name) {
    return [SAFE, MINE].flatMap(val => {
      const cells = conclusions.filter(x => x.val === val);
      return cells.length ? [`${cells.map(x => name(x.cell)).join('、')} 必${cells.length > 1 ? '全' : ''}为${valText(val)}。`] : [];
    }).join('');
  }

  function liarOverlapCountText(ctx) {
    const unit = ctx.multi ? '点' : '颗雷';
    const domain = counts => counts.join(' 或 ');
    const interval = values => values.length > 2 && values.at(-1) === values.length - 1
      ? `0 到 ${values.at(-1)}` : domain(values);
    const endpoint = (values, sign) => sign === 1 ? values[0] : values.at(-1);
    const limitText = (value, sign) => `${sign === 1 ? '至少' : '至多'}有 ${value} ${unit}`;
    const deduction = known => ctx.multi ? `扣去已知雷的 ${known} 点` : `扣去 ${known} 颗已知雷`;
    const boundText = (label, count, group, sign, derived = false) => {
      const { allowed, known, need, sums } = count;
      if (need.length === 1) {
        const exact=`${group}恰有 ${need[0]} ${unit}`;
        if(derived||allowed.length===1)return derived?`${label}：${exact}`:needText(label,count,group,true);
        const other=allowed.find(n=>n!==known+need[0]);
        const reason=other<known?`已有 ${known} ${unit}`:other>known+sums.at(-1)?'容量不足':'其余格凑不出所需计数';
        return `${label.trim()}周围${reason}，排除 ${other} ${unit}，实际恰有 ${known+need[0]} ${unit}；${known?deduction(known)+'，':''}${exact}`;
      }
      const bound = endpoint(need, sign);
      const conclusion = `${group}${limitText(bound, sign)}`;
      if (derived) return `${label}：${conclusion}`;
      const edge = endpoint(allowed, sign);
      if (edge - known === bound) return known
        ? `${label.trim()}周围${limitText(edge, sign)}，${deduction(known)}，${conclusion}`
        : `${label.trim()}：${conclusion}`;
      if (bound === endpoint(sums, sign)) {
        const capacity = sign === 1 ? '计数不能为负' : '这些格的容量上限';
        return `${label.trim()}的${conclusion}（${capacity}）`;
      }
      // The clue alone gives a weaker bound. Show only the excluded extreme
      // that would otherwise be needed for this argument.
      const reason = edge < known ? `周围已有 ${known} ${unit}，排除 ${edge} ${unit}`
        : edge > known + sums.at(-1) ? `周围容量不足 ${edge} ${unit}` : `周围格子无法凑出 ${edge} ${unit}`;
      return `${label.trim()}与实际值恰差 1；${reason}，实际只能是 ${bound + known} ${unit}；` +
        `${known ? deduction(known) + '，' : ''}${conclusion}`;
    };
    const needText = (name, count, group = '未知邻格', compact = false) => {
      const { allowed, known, need, sums } = count;
      const rest = allowed.map(v => v - known);
      if (compact && sameCells(rest, need)) {
        const actual = need.length === 1 ? '恰有' : '只可能有';
        return known ? `${name.trim()}${deduction(known)}，${group}${actual} ${domain(need)} ${unit}`
          : `${name.trim()}：${group}${actual} ${domain(need)} ${unit}`;
      }
      const base = `${name}实际为 ${domain(allowed)} ${unit}` + (known
        ? `，${deduction(known)}，${group}的候选值为 ${domain(rest)} ${unit}` : '');
      if (sameCells(rest, need)) return base;
      const limit = sums.length === sums.at(-1) + 1 && rest.every(v => v >= 0)
        ? `${group}最多有 ${sums.at(-1)} ${unit}` : `${group}只能凑出 ${interval(sums)} ${unit}`;
      return `${base}；${limit}，所以${group}${need.length===1?'恰有':'只可能有'} ${domain(need)} ${unit}`;
    };
    return { unit, domain, interval, needText, boundText, limitText };
  }

  function describeChainCount(ctx, record, name, areas) {
    const { pair, outside, narrowed } = record.domain;
    const [source, focus] = record.from;
    const { unit, domain, interval, needText, boundText } = liarOverlapCountText(ctx);
    const { shared, left, right } = areas;
    const sourceRegion = [left, shared].filter(Boolean).join(' + ');
    const focusRegion = [shared, right].filter(Boolean).join(' + ');
    const leftOutside = Count.groupSums(ctx, pair.a);
    const min = pair.left.need[0], max = pair.left.need.at(-1), cap = leftOutside.at(-1);
    const lo = min - cap, hi = max + outside.at(-1);
    const count = (item, group) => item.id
      ? `${name(item)}：${group}只能取 ${domain(item.count.need)} ${unit}` : needText(name(item), item.count, group, true);
    let sourceText, reason;
    if (sameCells(pair.right.need.filter(v => v >= lo), narrowed)) {
      sourceText = boundText(name(source), source.count, sourceRegion, 1, source.id);
      reason = left ? `${left}至多有 ${cap} ${unit}，因此 ${shared}至少有 ${min} − ${cap} = ${lo} ${unit}` : '';
    } else if (sameCells(pair.right.need.filter(v => v <= hi), narrowed)) {
      sourceText = boundText(name(source), source.count, sourceRegion, -1, source.id);
      const capRight = `${right}至多有 ${outside.at(-1)} ${unit}，所以两区合计至多有 ${hi} ${unit}`;
      reason = left ? `${shared}在其中，至多有 ${max} ${unit}` + (right ? `；${capRight}` : '') : right ? capRight : '';
    } else {
      sourceText = count(source, sourceRegion);
      reason = `${shared}在 ${interval(Count.groupSums(ctx, pair.shared))} 中，只能取 ${domain(pair.ap)}：` + (left
        ? `加上 ${left}可取的 ${interval(leftOutside)}，才能凑出前式的 ${domain(pair.left.need)} ${unit}` : '它就是前式所数的整片');
      if (right) reason += `。再加上 ${right}可取的 ${interval(outside)}，两区合计可取 ${domain(Liar.sumCountDomains([pair.ap, outside]))} ${unit}`;
    }
    const ruledOut = pair.right.need.filter(v => !narrowed.includes(v));
    const actual = narrowed.length === 1
      ? `（${name({ clue: focus.clue }).trim()}为 ${focus.count.known + narrowed[0]} ${unit}）` : '';
    const equality = `${focusRegion} = ${domain(narrowed)} ${unit}${actual}`;
    const outcome = actual ? equality : `${focusRegion} 只能有 ${domain(narrowed)} ${unit}`;
    return { outcome, lines: [
      `${sourceText}。`, ...(reason ? [`${reason}。`] : []), `${count(focus, focusRegion)}。`,
      `排除 ${domain(ruledOut)}，得 ${equality}。`,
    ] };
  }

  function describeClueCount(ctx, record, name, area) {
    const { unit, domain, needText } = liarOverlapCountText(ctx);
    const group = area(record.count.cells);
    return { outcome: `${group} 合计 ${domain(record.count.need)} ${unit}`,
      lines: [needText(name(record.from[0]), record.count, group) + '。'] };
  }

  // If an endpoint and the region's own capacity recover the entire
  // certified count domain, there is no need to enumerate the differences.
  function subtractionEndpoint(total, removed, sums, result) {
    if (result.length === sums.length) return null;
    const lo = total[0] - removed.at(-1), hi = total.at(-1) - removed[0];
    const exact = result.length === 1;
    if ((exact || lo === result[0]) && sameCells(sums.filter(v => v >= lo), result)) {
      return { sign: 1, bound: lo, a: total[0], b: removed.at(-1) };
    }
    if ((exact || hi === result.at(-1)) && sameCells(sums.filter(v => v <= hi), result)) {
      return { sign: -1, bound: hi, a: total.at(-1), b: removed[0] };
    }
    return null;
  }

  function explainTightCount(ctx, region, sums, { bound, sign }, outcome) {
    const { unit, interval } = liarOverlapCountText(ctx);
    if (sign === 1 && bound === sums.at(-1)) return `${region}最多也只能有 ${bound} ${unit}，所以${outcome}。`;
    if (sign === -1 && bound === 0) return `计数不能为负，所以${outcome}。`;
    if (ctx.multi && sameCells(sums, [0, 2])) return `${region}的一颗雷计 2 点，所以${outcome}。`;
    return `结合${region}能凑出的 ${interval(sums)} ${unit}，得 ${outcome}。`;
  }

  function describeSubtraction(ctx, record, name, area) {
    const { unit, domain, interval, needText, boundText, limitText } = liarOverlapCountText(ctx);
    const [whole, ...parts] = record.from;
    const { removed, candidates, sums, count } = record.subtraction;
    const leftover = area(count.cells);
    const subregions = parts.map(p => area(p.count.cells)).join(' + ');
    const scope = `${subregions} + ${leftover}`;
    const oneSide = subtractionEndpoint(whole.count.need, removed, sums, count.need);
    if (oneSide) {
      const { sign, bound, a, b } = oneSide;
      const limit = limitText(bound, sign);
      const outcome = count.need.length === 1 ? `${leftover}恰有 ${count.need[0]} ${unit}` : `${leftover}${limit}`;
      const lines = [
        ...parts.map(p => boundText(name(p), p.count, area(p.count.cells), -sign, true) + '。'),
        boundText(name(whole), whole.count, scope, sign, whole.id) + '。',
        `扣去 ${subregions} 的计数，${leftover}${limitText(`${a} − ${b} = ${bound}`, sign)}。`,
      ];
      if (count.need.length === 1) lines.push(explainTightCount(ctx, leftover, sums, oneSide, outcome));
      return { outcome, lines };
    }
    const total = whole.id || (!whole.count.known && sameCells(whole.count.allowed, whole.count.need))
      ? `${name(whole)}：${scope} 合计 ${domain(whole.count.need)} ${unit}`
      : needText(name(whole), whole.count, scope);
    const sum = parts.length > 1 && parts.every(p => p.count.need.length === 1)
      ? ` = ${parts.map(p => p.count.need[0]).join(' + ')} = ${removed[0]}`
      : ` 合计 ${domain(removed)}`;
    const outcome = `${leftover} 只能有 ${domain(count.need)} ${unit}`;
    const lines = [
      `由 ${parts.map(name).join('、')}，${subregions}${sum} ${unit}。`,
      total + '。',
      `扣去 ${subregions} 的计数，${leftover} 的候选值为 ${domain(candidates)} ${unit}。`,
    ];
    if (!sameCells(candidates, count.need)) {
      lines.push(`${leftover} 只能凑出 ${interval(sums)} ${unit}，所以${outcome}。`);
    }
    return { outcome, lines };
  }

  function describeProjectedCount(ctx, record, name, area) {
    const { regions, cases, insideCounts, caseSums, count } = record.region;
    const { unit, domain, interval, needText, boundText, limitText } = liarOverlapCountText(ctx);
    const labels = regions.map(g => {
      const inside = area(g.inside), outside = area(g.outsideCells);
      return { inside, outside, whole: [inside, outside].filter(Boolean).join(' + ') };
    });
    const shared = regions.length === 3 && labels[0].whole;
    const sources = regions.length === 1 ? [labels[0].whole]
      : [labels[1], labels[2]].map(g => [shared, g.whole].filter(Boolean).join(' + '));
    if (regions.length === 1) {
      const [source] = record.from, [{ inside, outside, whole }] = labels;
      const [{ insideSums, outsideSums }] = regions;
      const oneSide = subtractionEndpoint(source.count.need, outsideSums, insideSums, count.need);
      if (oneSide) {
        const { sign, bound, a, b } = oneSide;
        const outcome = count.need.length === 1 ? `${inside}恰有 ${count.need[0]} ${unit}` : `${inside}${limitText(bound, sign)}`;
        const lines = [
          boundText(name(source), source.count, whole, sign, source.id) + '。',
          `${outside}${b === 0 && sign === -1 ? '的计数非负' : limitText(b, -sign)}，` +
            `扣掉这部分，${inside}${limitText(b ? `${a} − ${b} = ${bound}` : bound, sign)}。`,
        ];
        if (count.need.length === 1) lines.push(explainTightCount(ctx, inside, insideSums, oneSide, outcome));
        return { outcome, lines };
      }
    }
    const lines = record.from.map((item, i) => {
      const { need, known, allowed } = item.count;
      const group = sources[i];
      if (item.id || (!known && sameCells(allowed, need))) return `${name(item)}：${group} 合计 ${domain(need)} ${unit}。`;
      return needText(name(item), item.count, group) + '。';
    });
    const diff = record.region.difference;
    if (diff) {
      const selected = labels[diff.whole + 1].inside;
      const values = i => {
        const need = record.from[i].count.need;
        return need.length === 1 ? domain(need) : `(${domain(need)})`;
      };
      const outcome = `${selected} 合计只能是 ${domain(count.need)} ${unit}`;
      lines.push(`${name(record.from[diff.whole]).trim()}减${name(record.from[diff.inner]).trim()}，${shared}抵消：` +
        `${values(diff.whole)} − ${values(diff.inner)} 得 ${domain(diff.candidates)} ${unit}。`);
      if (!sameCells(diff.candidates, count.need)) {
        lines.push(`${selected} 能凑出的数为 ${interval(diff.sums)}，所以${outcome}。`);
      }
      return { outcome, lines };
    }
    const branches=[];
    const explainSplit = (i, total, inside) => {
      const g = regions[i], label = labels[i];
      return `从 ${label.whole} 的 ${domain(total)} 扣掉 ${label.outside} 可取的 ${interval(g.outsideSums)}，` +
        `在 ${label.inside} 能取的 ${interval(g.insideSums)} 中留下 ${domain(inside)}`;
    };
    if (regions.length === 1) {
      lines.push(explainSplit(0, cases[0].totals[0], count.need) + ` ${unit}。`);
    } else {
      if (shared) {
        for (const [i, item] of record.from.entries()) {
          const extra = labels[i + 1].whole, sums = regions[i + 1].sums;
          if (!extra) continue; // The premise already gives the shared count.
          const need = item.count.need;
          const possible = regions[0].sums.filter(s => sums.some(v => need.includes(s + v)));
          lines.push(`从${name(item).trim()}的 ${domain(need)} ${unit}中扣去 ${extra} 可贡献的 ${interval(sums)} ${unit}，` +
            `在 ${shared} 能凑出的 ${interval(regions[0].sums)} ${unit}中留下 ${domain(possible)} ${unit}。`);
        }
        const freshClue = record.from.some(item => item.id) && record.from.find(item => !item.id);
        const bridge = freshClue ? `再根据${name(freshClue).trim()}` : '结合上面的限制';
        const common = cases.map(c => c.shared);
        const result = common.length === 1 ? '恰有' : '只可能有';
        lines.push(`${bridge}，${shared}${result} ${interval(common)} ${unit}。`);
      }
      // If the output is exactly the shared part, the intersection above
      // already explains it. Otherwise keep every sum within its own case.
      const alternatives=Liar.projectedCountCases(record.region);
      for (const { index: k, shared: counts } of alternatives) {
        const { totals } = cases[k];
        const parts = labels.flatMap((g, i) => {
          if (!g.whole || (i === 0 && !g.outside)) return [];
          if (g.inside && g.outside) return [explainSplit(i, totals[i], insideCounts[k][i])];
          return g.inside ? [`${g.inside} 可取 ${domain(totals[i])}`] : [];
        });
        const selected = regions.filter(g => g.inside.length).length;
        const summary = selected > 1 || !parts.length ? `所求区域合计可取 ${domain(caseSums[k])}` : '';
        const line = [...parts, summary].filter(Boolean).join('；');
        const premise = shared ? `当 ${shared} 有 ${domain(counts)} ${unit}，` : '';
        const body=`${premise}${line} ${unit}。`;
        if (alternatives.length>1) branches.push({counts,body}); else lines.push(body);
      }
    }
    const selected = labels.map(g => g.inside).filter(Boolean).join(' + ');
    const outcome = `${selected} 合计只能是 ${domain(count.need)} ${unit}`;
    if (branches.length) return {outcome,lines,branches,close:'合并上述计数情形，'+outcome+'。'};
    if (selected !== shared) lines.push(outcome + '。');
    return { outcome, lines };
  }

  // Opposite signs on two counts are one subtraction. Its lower bound
  // only uses the minuend's minimum and the subtrahend's maximum.
  function describeChainDifference(ctx, record, name, math, canceled) {
    const { from, forms, raw, projection: { bound, dropped, max } } = record;
    if (from.length !== 2 || from.some(p => !p.count)) return null;
    const plus = forms.findIndex(f => f.terms[0]?.[1] > 0);
    const minus = forms.findIndex(f => f.terms[0]?.[1] < 0);
    if (plus < 0 || minus < 0) return null;
    const [left, right] = [from[plus], from[minus]];
    const { unit, boundText } = liarOverlapCountText(ctx);
    const [a, b] = [left.count.need, right.count.need];
    const exact = a.length === 1 && b.length === 1;
    const operand = (item, sign) => {
      const label = item.id && item.clue ? `${name({ clue: item.clue }).trim()}（${name(item)}）` : name(item).trim();
      const { need } = item.count, known = !item.id && item.count.known;
      const adjust = known ? ctx.multi ? `扣去已知雷的 ${known} 点后` : `扣去 ${known} 颗已知雷后` : '';
      if (exact) return `${label}${adjust} 为 ${need[0]}`;
      if (item.id && need.length === 1) return `${label}：未知邻格恰有 ${need[0]} ${unit}`;
      return boundText(label, item.count, '未知邻格', sign, item.id);
    };
    const cancellation = canceled ? `${canceled}抵消，` : '';
    const computing = exact ? ` = ${a[0]} − ${b[0]}，差值只可能是 ${raw.min} ${unit}`
      : ` 的下界为 ${a[0]} − ${b.at(-1)} = ${raw.min} ${unit}`;
    const premise = exact ? `差值是 ${raw.min}`
      : raw.min === 0 ? '差值不小于 0' : `差值至少是 ${raw.min}`;
    let result = `${premise}，所以 ${math.formula(bound)}。`;
    if (dropped.length) {
      const positive = raw.terms.filter(([, k]) => k > 0);
      const opposite = terms => terms.filter(([, k]) => k < 0).map(([c, k]) => [c, -k]);
      if (max === 0 && raw.min === 0 && positive.length && opposite(bound.terms).length) {
        result = `${premise}，所以 ${math.expression(positive)} ≥ ${math.expression(opposite(raw.terms))} ≥ ${math.expression(opposite(bound.terms))}。`;
      } else {
        const capacity = max === 0
          ? `不再扣 ${math.expression(opposite(dropped))}，左边不会减小`
          : `${math.expression(dropped)} 至多计 ${max}`;
        result = `${premise}；${capacity}，所以 ${math.formula(bound)}。`;
      }
    }
    return { outcome: math.formula(bound), lines: [
      `${operand(left, 1)}${exact ? '，' : '；'}${operand(right, -1)}${exact ? '（只数未知格）' : ''}。`,
      `${cancellation}${math.expression(raw.terms)}${computing}。`,
      result,
    ] };
  }

  function describeCellBound(ctx, record, name, math) {
    const { cell, sign, w, rest, base, full, slope, total } = record.cellBound;
    const [source] = record.from;
    const { unit, interval, domain, needText } = liarOverlapCountText(ctx);
    const whole = math.expression(total);
    const selected = math.expression([[cell, 1]]);
    const times = slope ? math.expression([[cell, Math.abs(slope)]]) : '';
    const rhs = !times ? String(base) : slope < 0 ? `${base} − ${times}` : base ? `${base} + ${times}` : times;
    const outcome = `${whole} ${sign === 1 ? '≥' : '≤'} ${rhs}`;
    const premise = source.id || (!source.count.known && sameCells(source.count.allowed, source.count.need))
      ? `${name(source)}：${whole} 合计只能是 ${domain(source.count.need)} ${unit}`
      : needText(name(source), source.count, whole);
    const extreme = sign === 1 ? '最小' : '最大';
    return { outcome, lines: [
      premise + '。',
      `每格空记 0、雷记 1。${selected} 的贡献为 0 或 ${w} ${unit}，其余格能贡献 ${interval(rest)} ${unit}；` +
        `分别加上这两种贡献，再与整片允许值取交集，相应的${extreme}总数是 ${base} 和 ${full}，所以 ${outcome}。`,
    ] };
  }

  function describeChainBounds(ctx, record, name, math, canceled, explainClue) {
    const difference = describeChainDifference(ctx, record, name, math, canceled);
    if (difference) return difference;
    const { from, forms, raw, projection } = record;
    const { needText, boundText } = liarOverlapCountText(ctx);
    const lines = from.map((item, i) => {
      const form = forms[i];
      if (!item.id && item.count?.need.length > 1 && explainClue(item)) {
        const sign = Math.sign(form.terms[0][1]);
        return `${boundText(name(item), item.count, '未知邻格', sign)}，即 ${math.formula(form)}。`;
      }
      const prefix = item.cellBound ? `${name(item)}移项`
        : item.id || !item.count || !explainClue(item) ? name(item) : needText(name(item), item.count);
      return `${prefix}：${math.formula(form, item.count?.need.length === 1)}。`;
    });
    const { dropped, max, bound } = projection;
    const combined = canceled ? `${from.some(item => item.cellBound) ? '各式相加，' : ''}${canceled}的项相互抵消`
      : '合并这些计数界';
    lines.push(`${combined}，得 ${math.formula(raw)}。`);
    if (dropped.length) lines.push(max === 0
      ? `去掉 ${math.expression(dropped.map(([c, k]) => [c, -k]))} 的非负贡献，仍有 ${math.formula(bound)}。`
      : `${math.expression(dropped)} 至多为 ${max}，因此 ${math.formula(bound)}。`);
    return { outcome: math.formula(bound), lines };
  }

  function describeChainFill(ctx, record, { cell, val }, target) {
    const { unit, interval, domain, limitText } = liarOverlapCountText(ctx);
    let reason;
    if (record.form) reason = `${target}只可能是 0 或 1`;
    else {
      const { cells, need } = record.count;
      const rest = Count.groupSums(ctx, cells.filter(c => c !== cell)), w = Count.clueWeight(ctx, cell);
      if (cells.length === 1) {
        reason = `${target}只能贡献 ${val * w} ${unit}`;
      } else if (val === MINE && need.length === 1 && need[0] === rest.at(-1) + w) {
        reason = `这 ${cells.length} 格合计 ${need[0]} ${unit}，恰好填满，全部为雷`;
      } else if (val === MINE && need[0] > rest.at(-1)) {
        reason = `${target}以外至多贡献 ${rest.at(-1)} ${unit}，而这片区域${limitText(need[0], 1)}`;
      } else if (val === SAFE && need.at(-1) < w) {
        reason = need.at(-1) === 0 ? `${target}所在的这片区域合计为 0 ${unit}`
          : `${target}的一颗雷就占 ${w} ${unit}，而这片区域${limitText(need.at(-1), -1)}`;
      } else {
        reason = `其余格可贡献 ${interval(rest)} ${unit}；要凑出总数 ${domain(need)}，${target}只能贡献 ${val * w} ${unit}`;
      }
    }
    return `${reason}，所以 ${target}必为${valText(val)}。`;
  }

  function renderLiarCountChain(proof, ctx, rule, st, after, opts, number) {
    const info = Liar.inspectChain(ctx, st, rule);
    const { N } = ctx, target = rule.cell;
    const targetLabel = target === proof.target.cell ? '目标格' : '本步所求格';
    const refs = [...new Set(info.log.flatMap(s => s.from.filter(x => !x.id).map(x => x.clue.cell)))];
    const clueBadges = new Map(refs.map((c, i) => [c, i < 20 ? caseBadge(i) : String(i + 1)]));
    const slots=Liar.projectedCardSlots(info.log,number), cardNumber=id=>slots[id-1].end;
    const name = x => x.id ? `结论 ${cardNumber(x.id)}` : `线索${clueBadges.get(x.clue.cell)}`;
    const visible = [target, ...refs, ...refs.flatMap(c => ctx.adj[c].filter(i => st[i] !== SAFE))];
    const detailLab = labeler(visible.filter(c => st[c] === UNK));
    const label = c => `<b>${escHtml(detailLab.of(c))}</b>`;
    const carriers = new Map(), carriedRegions = [], disclosed = new Set();
    const key = cells => cells.slice().sort((a, b) => a - b).join(',');
    const withCell = (form, c) => form.terms.some(([i]) => i === c);
    return info.log.map((record, i) => {
      const last = i === info.log.length - 1;
      const explainClue = item => !disclosed.has(item.clue.cell);
      let groups, content;
      if (record.domain) {
        const { pair } = record.domain;
        groups = [['shared', pair.shared], ['blue', pair.a], ['violet', pair.b]].filter(([, cells]) => cells.length)
          .map(([color, cells]) => ({ color, cells, name: PROOF_REGION_NAMES[color], mark: PROOF_REGION_NAMES[color][0] }));
        content = describeChainCount(ctx, record, name, { shared: regionToken('shared'),
          left: pair.a.length ? regionToken('blue') : '', right: pair.b.length ? regionToken('violet') : '' });
      } else if (record.count) {
        const parts = record.region ? record.region.regions.flatMap((g, j) => [
          { cells: g.inside, preferred: ['shared', 'blue', 'violet'][j], selected: true },
          { cells: g.outsideCells, preferred: g.inside.length ? ['gold', 'indigo', 'rose'][j] : ['shared', 'blue', 'violet'][j] },
        ]).filter(g => g.cells.length) : [
          { cells: record.count.cells, preferred: 'blue', selected: true },
          ...(record.subtraction ? record.from.slice(1).map(p => ({ cells: p.count.cells, preferred: 'violet' })) : []),
        ];
        const used = new Set();
        const spare = ['blue', 'violet', 'shared', 'gold', 'indigo', 'rose', 'orange', 'lime'];
        for (const part of parts) {
          if (part.cells.length === 1 && part.cells[0] === target) part.color = 'mint';
          else {
            const carried = carriers.get(key(part.cells));
            if (carried && !used.has(carried)) part.color = carried;
          }
          if (part.color) used.add(part.color);
        }
        for (const part of parts) if (!part.color) {
          // When a later step splits the result, keep its color on one piece.
          const parent = carriedRegions.find(g => !used.has(g.color) && part.cells.every(c => g.cells.includes(c)));
          if (parent) {
            part.color = parent.color;
            used.add(part.color);
          }
        }
        const reserved = new Set(carriedRegions.map(g => g.color));
        const available = c => !used.has(c);
        for (const [i, part] of [...parts.filter(p => p.selected), ...parts.filter(p => !p.selected)].entries()) if (!part.color) {
          const fresh = c => available(c) && !reserved.has(c);
          part.color = (part.selected ? [part.preferred, ...spare].find(fresh) : null) ||
            (available(part.preferred) ? part.preferred : spare.find(available)) || spare[i % spare.length];
          used.add(part.color);
        }
        const tokens = new Map();
        groups = parts.map(({ cells, color, selected }, i) => {
          const singleTarget = color === 'mint', numbered = parts.length > spare.length;
          const title = singleTarget ? targetLabel : numbered ? `区 ${i + 1}` : PROOF_REGION_NAMES[color];
          tokens.set(key(cells), regionToken(color, title, singleTarget));
          if (selected && !singleTarget) {
            carriers.set(key(cells), color);
            carriedRegions.push({ cells, color });
          }
          return { color, cells, name: title, mark: numbered ? String(i + 1) : title[0], singleTarget };
        });
        const area = cells => cells.length ? tokens.get(key(cells)) : '';
        content = describeLiarCountRecord(ctx, record, name, label, explainClue, area);
      } else {
        const { cellBound, form } = record;
        const raw = record.raw || form, forms = record.forms || [];
        const rank = cells => cells[0] === target ? 0 : carriers.has(key(cells)) ? 1
          : !withCell(raw, cells[0]) ? 2 : withCell(form, cells[0]) ? 3 : 4;
        const colors = ['blue', 'violet', 'orange', 'gold', 'shared', 'rose', 'indigo', 'lime', 'mint'];
        const anchors = new Set((cellBound ? [record] : record.from).flatMap(r => r.cellBound ? [r.cellBound.cell] : []));
        const drawnTerms = cellBound ? [cellBound.total] : forms.map(x => x.terms);
        const singles = [...anchors].map(c => [[c, 1]]);
        const region = formulaRegions([...drawnTerms, ...singles, raw.terms, form.terms], target, colors, {
          isolateTarget: true, targetName: targetLabel, rank,
          normalize: (c, k) => (c === target || anchors.has(c)) ? k : k / Count.clueWeight(ctx, c),
          color: cells => ({ 0: 'mint', 1: carriers.get(key(cells)), 2: 'shared', 3: 'orange', 4: 'blue' })[rank(cells)],
        });
        groups = region.regions;
        const math = linearNotation(c => cellName(N, c), region);
        const canceled = groups.filter(g => !withCell(raw, g.cells[0])).map(g => g.token).join('、');
        content = cellBound ? describeCellBound(ctx, record, name, math)
          : describeChainBounds(ctx, record, name, math, canceled, explainClue);
        for (const g of groups) if (!g.singleTarget && withCell(form, g.cells[0])) carriers.set(key(g.cells), g.color);
      }
      const active = new Set(record.from.filter(r => r.clue).map(r => r.clue.cell));
      const detail = describeLiarCountRecord(ctx, record, name, label, explainClue);
      active.forEach(c => disclosed.add(c));
      const state = last ? after : st;
      const stepOpts = { ...opts, newCells: last ? opts.newCells : null, useCells: active,
        clueBadges: new Map([...clueBadges].filter(([c]) => active.has(c))) };
      const figure = renderCountChainFigure(proof, state, ctx, stepOpts, target, targetLabel, groups);
      const letters = new Map(groups.flatMap(g => g.cells.map(c => [c, detailLab.of(c)])));
      const detailFigure = renderFigure(proof, state, { ...stepOpts, letters, outlineUnmarkedLetters: true });
      const cardLines = (view, targetName) => {
        return last ? [...view.lines, describeChainFill(ctx, record, info.conclusions[0], targetName)] : view.lines;
      };
      const targetName = regionToken('mint', targetLabel, true);
      const outcome = last ? `${targetName}必为${valText(info.conclusions[0].val)}` : content.outcome;
      if (content.branches) {
        const before={...stepOpts,newCells:null}, start=slots[i].start, grey=record.region.regions[0].cells;
        const setup=caseCard(renderCountChainFigure(proof,st,ctx,before,target,targetLabel,groups),
          start,'按公共区计数分类',content.lines,'pformula pcase');
        const branches=content.branches.map(({counts,body},j)=>{
          const tag=caseRegion(grey,'Σ='+counts.join('或'),proof.target.cell);
          return caseCard(renderCountChainFigure(proof,st,ctx,{...before,...tag},target,targetLabel,groups),
            start+j+1,'情况'+caseBadge(j),'蓝框整区合计 '+counts.join(' 或 ')+(ctx.multi?' 点。':' 颗雷。')+body,'pformula pcase');
        });
        const close=view=>cardLines({lines:[view.close]},view===content?targetName:label(target));
        const merge=renderCountChainFigure(proof,state,ctx,{...stepOpts,useCells:new Set(),clueBadges:new Map(),
          boundCells:new Set(record.count.cells)},target,targetLabel,groups.filter(g=>g.cells.every(c=>record.count.cells.includes(c))));
        return setup+branches.join('')+conclusionCard(merge,cardNumber(record.id),outcome,close(content),
          'pformula pcount-chain',formulaDetails(detailFigure,close(detail).join('<br>')));
      }
      return conclusionCard(figure, cardNumber(record.id), outcome, cardLines(content, targetName),
        'pformula pcount-chain', formulaDetails(detailFigure, cardLines(detail, label(target)).join('<br>')));
    }).join('');
  }

  function renderCountChainFigure(proof, st, ctx, opts, target, targetLabel, groups) {
    const regionColors = new Map(), regionMarks = new Map(), regionLabels = new Map([[target, targetLabel]]);
    for (const { color, cells, name, mark, singleTarget } of groups) {
      const remaining = new Set(cells);
      for (const c of cells) {
        regionColors.set(c, color);
        regionLabels.set(c, name + (c === target && !singleTarget ? ` · ${targetLabel}` : ''));
        if (singleTarget || !remaining.delete(c)) continue;
        // Label each connected piece once, while counting all pieces together.
        const component = [c];
        for (const i of component) for (const j of ctx.adj[i]) {
          if ((Math.floor(i / ctx.N) === Math.floor(j / ctx.N) || i % ctx.N === j % ctx.N) && remaining.delete(j)) component.push(j);
        }
        regionMarks.set(component.find(i => i !== target) ?? c, mark);
      }
    }
    return renderFigure(proof, st, { ...opts, regionColors, regionMarks, regionLabels });
  }

  function describeLiarCountRecord(ctx, record, name, cn, explainClue, regionName) {
    const { domain, raw, forms, region, cellBound } = record;
    const area = regionName || (cells => cells.length > 1 ? `(${sumOf(cells, cn)})` : cells.map(cn).join(''));
    if (domain) return describeChainCount(ctx, record, name, { shared: area(domain.pair.shared),
      left: area(domain.pair.a), right: area(domain.pair.b) });
    if (region) return describeProjectedCount(ctx, record, name, area);
    if (record.clueCount) return describeClueCount(ctx, record, name, area);
    if (record.subtraction) return describeSubtraction(ctx, record, name, area);
    if (cellBound) return describeCellBound(ctx, record, name, linearNotation(cn));
    const kept = new Set(raw.terms.map(([c]) => c));
    const canceled = [...new Set(forms.flatMap(f => f.terms.map(([c]) => c)))].filter(c => !kept.has(c));
    return describeChainBounds(ctx, record, name, linearNotation(cn), canceled.map(cn).join('、'), explainClue);
  }

  function describeLiarCountChain(ctx, st, rule, cn, first) {
    const info = Liar.inspectChain(ctx, st, rule);
    const slots=Liar.projectedCardSlots(info.log,first);
    const name = x => x.id ? `结论 ${slots[x.id-1].end}` : `线索 ${cn(x.clue.cell)} `;
    const disclosed = new Set();
    return info.log.flatMap((record, i) => {
      const { outcome, lines, branches, close } = describeLiarCountRecord(ctx, record, name, cn, item => !disclosed.has(item.clue.cell));
      for (const item of record.from) if (item.clue) disclosed.add(item.clue.cell);
      const intro=branches?[{stage:'按公共区计数分类',lines},...branches.map(({body},j)=>({stage:'情况'+caseBadge(j),lines:[body]}))]:[];
      const merged=branches?[close]:lines;
      if (i < info.log.length - 1) return [...intro,{outcome,lines:merged}];
      const target = cn(rule.cell), [conclusion] = info.conclusions;
      return [...intro,{ outcome: `${target} 必为${valText(conclusion.val)}`,
        lines: [...merged, describeChainFill(ctx, record, conclusion, target)] }];
    });
  }

  function describeLiarPairQuota(ctx, info, clues, regions, nameCells, br, sharedName = regions[0], caseRegion = '灰') {
    const { pair, budget, cases, covered, conclusions, quota } = info;
    const { multi } = ctx;
    const { boundText } = liarOverlapCountText(ctx);
    const unit = multi ? '点' : '颗雷', quantity = multi ? '点数' : '雷数';
    const domain = counts => counts.join(' 或 ');
    const possible = sums => sums.length > 3 && sums.at(-1) - sums[0] === sums.length - 1
      ? `${sums[0]} 到 ${sums.at(-1)}` : domain(sums);
    const subtract = (minuends, subtrahends) => Liar.distinctCounts(minuends.flatMap(n => subtrahends.map(v => n - v)));
    const capacity = (cells, sums = Count.groupSums(ctx, cells)) => {
      const ones = multi ? cells.filter(c => Count.clueWeight(ctx, c) === 1).length : cells.length;
      const sizes = multi
        ? [ones && `${ones} 个 1 点格`, cells.length > ones && `${cells.length - ones} 个 2 点格`].filter(Boolean).join('和 ')
        : `${ones} 格`;
      return `${sizes}可取 ${possible(sums)} ${unit}`;
    };
    const afterKnown = clue => clue.allowed.map(v => v - clue.known);
    const clueActual = (i, clue) => clue.allowed.length === 1
      ? `${clues[i]}显示 0，实际值非负，只能是 1 ${unit}`
      : `${clues[i]}实际为 ${domain(clue.allowed)} ${unit}`;
    const deduction = clue => multi ? `扣去已知雷的 ${clue.known} 点` : `扣去 ${clue.known} 颗已知雷`;
    const clueNeed = (i, clue) => clueActual(i, clue) + (clue.known
      ? `，${deduction(clue)}，未知邻格需 ${domain(afterKnown(clue))} ${unit}` : '');
    const sourceClues = [pair.left, pair.right], exclusiveGroups = [pair.a, pair.b];
    const sharedSums = Count.groupSums(ctx, pair.shared);
    const projected = [pair.ap, pair.bp];
    // A clue whose projection contains the other's adds no restriction here.
    const oneSide = [0, 1].filter(i => sameCells(pair.common, projected[i]))
      .sort((i, j) => exclusiveGroups[i].length - exclusiveGroups[j].length)[0];
    const sharedSides = sameCells(pair.common, sharedSums) ? [] : oneSide == null ? [0, 1] : [oneSide];
    const projectShared = i => {
      const clue = sourceClues[i], outside = exclusiveGroups[i], need = afterKnown(clue);
      const prefix = clueNeed(i, clue);
      if (!outside.length) {
        const limit = sameCells(need, projected[i]) ? '' : `，而${sharedName} ${capacity(pair.shared, sharedSums)}`;
        const origin = limit || !clue.known ? prefix : `${clueActual(i, clue)}，${deduction(clue)}`;
        return `${origin}；未知邻格全在${regions[0]}${limit}，所以${sharedName}只可能有 ${domain(projected[i])} ${unit}。`;
      }
      const outsideSums = Count.groupSums(ctx, outside);
      const differences = subtract(need, outsideSums);
      const trim = sameCells(differences, projected[i]) ? '' : `，再按${sharedName} ${capacity(pair.shared, sharedSums)} 筛选`;
      return `${prefix}；${regions[i + 1]}（${clues[i]}独有）有 ${capacity(outside, outsideSums)}。从未知邻格所需的数中扣去这一区的贡献${trim}，` +
        `${sharedName}只可能有 ${domain(projected[i])} ${unit}。`;
    };
    const shared = sharedSides.length ? [
      ...sharedSides.map(projectShared),
      ...(sharedSides.length > 1 ? [`取交集，${sharedName}只可能有 ${domain(pair.common)} ${unit}。`] : []),
    ].join(br) : `${regions[0]}有 ${capacity(pair.shared, sharedSums)}。`;
    const stated = new Set(sharedSides);
    const setup = exclusiveGroups.flatMap((_, j) => {
      if (stated.has(j)) return [];
      const i = j + 1;
      const used = cases.filter((c, k) => info.projection
        ? !sameCells(info.projection.insideCounts[k][i], info.projection.regions[i].insideSums)
        : c.parts.some(p => p.i === i));
      if (used.length < 2) return [];
      stated.add(j);
      return [clueNeed(j, sourceClues[j]) + '。'];
    }).join('');
    const exclusiveText = (i, count, totals) => {
      const area = regions[i + 1], cells = exclusiveGroups[i];
      const need = afterKnown(sourceClues[i]).map(v => v - count);
      const source = stated.has(i) ? `按${clues[i]}，` : clueNeed(i, sourceClues[i]) + '；';
      const lead = `${source}扣去${sharedName}计数，独有的${area}需 ${domain(need)} ${unit}`;
      if (!multi && totals.length === 1 && totals[0] === cells.length) {
        return lead + (sameCells(need, totals) ? '，且该区恰有' : '，但该区只有') + ` ${cells.length} 格`;
      }
      if (sameCells(need, totals)) return lead;
      return lead + `；该区 ${capacity(cells)}，只剩 ${domain(totals)} ${unit}`;
    };
    const budgetText = sign => {
      if (sign) return boundText(clues[2], budget, '未知邻格', sign) + '。';
      const lead = clueNeed(2, budget);
      return (sameCells(afterKnown(budget), budget.need) ? lead
        : lead + `；未知邻格共 ${capacity(budget.cells)}，只保留 ${domain(budget.need)} ${unit}`) + '。';
    };
    const all = (cells, val) => `${nameCells(cells)} ${cells.length > 1 ? '全' : '必'}为${valText(val)}`;
    const finish = (options, summary, close) => {
      const intro = [shared, setup].filter(Boolean).join(br);
      const byCount = new Map(options.map(({ count, text }) => [count, text]));
      const branches = cases.length > 1 ? cases.map(({ shared: count }) => ({
        title: `${caseRegion}=${count}时，`, text: byCount.get(count) || '这些格的可取范围不变。',
      })) : [];
      let title = `${sharedName}可取 ${domain(pair.common)} ${unit}`;
      if (!branches.length) {
        const groups = [pair.shared, ...exclusiveGroups];
        const whole = groups.findIndex(cells => cells.length === covered.length && cells.every(c => covered.includes(c)));
        const region = whole < 0 ? nameCells(covered) : regions[whole];
        const counts = Liar.quotaCoveredCounts(ctx, info);
        const result = counts.length === 1 ? `恰有 ${counts[0]}`
          : info.projection ? `只可能有 ${domain(counts)}` : `至少有 ${counts[0]}`;
        title = `${region} ${result} ${unit}`;
      }
      return { title, intro: branches.length ? intro : [intro, ...options.map(p => p.text), summary].filter(Boolean).join(br),
        branches, close: branches.length ? [summary, close].filter(Boolean).join(br) : close };
    };
    if (info.projection) {
      const { regions: groups, insideCounts, caseSums, occupied, remaining, rest } = info.projection;
      const coveredNames = nameCells(covered), restNames = nameCells(rest);
      const active = groups.filter(g => g.inside.length);
      const restSums = Count.groupSums(ctx, rest);
      const upper = occupied.at(-1);
      // For a saturated remainder, the lower limit of the clue and the
      // upper limit of the covered cells are sufficient on their own.
      const upperOnly = cases.length > 1 && budget.need[0] - upper === restSums.at(-1);
      const contributions = insideCounts.map(counts => {
        const narrowed = [], free = [];
        for (const g of active) {
          if (sameCells(counts[g.i], g.insideSums)) free.push(...g.inside);
          else narrowed.push(g);
        }
        const weights = free.map(cell => Count.clueWeight(ctx, cell)).sort((a, b) => a - b);
        return { narrowed, free, weights, subtotal: Liar.sumCountDomains(narrowed.map(g => counts[g.i])) };
      });
      const first = contributions[0];
      // With the same free weights in every case, add their possible contribution
      // once, after taking the union of the narrowed subtotals.
      const combineFree = !upperOnly && cases.length > 1 && first.free.length > 0 &&
        contributions.every(({ weights }) => sameCells(weights, first.weights));
      const branchTotals = combineFree ? contributions.map(c => c.subtotal) : caseSums;
      const union = combineFree ? Liar.distinctCounts(branchTotals.flat()) : occupied;
      const hasCaseTotals = branchTotals.some(sums => !sameCells(sums, union));
      const splits = cases.flatMap(({ shared: count, totals }, k) => {
        const { narrowed, free } = contributions[k];
        const parts = narrowed.map(g => {
          const { i } = g;
          const cells = nameCells(g.inside), values = insideCounts[k][i], area = regions[i];
          const from = i ? exclusiveText(i - 1, count, totals[i]) : '';
          const full = totals[i].length === 1 && totals[i][0] === g.capacity;
          if (full || (totals[i].length === 1 && totals[i][0] === 0)) {
            const limit = multi ? `${area}最多计 ${g.capacity} 点` : `${area}恰有 ${g.cells.length} 格`;
            const reason = i ? from + (full && multi ? `，恰好达到 ${g.capacity} 点上限` : '')
              : full ? limit : '';
            return reason ? `${reason}，所以 ${all(g.inside, Number(full))}` : all(g.inside, Number(full));
          }
          const prefix = from ? from + '；' : '';
          if (!g.outside) return `${prefix}${cells} 就是整个${area}，合计为 ${domain(values)} ${unit}`;
          const differences = subtract(totals[i], g.outsideSums);
          const trim = sameCells(differences, values) ? '' : `（只保留这些格能取到的 ${possible(g.insideSums)} 中的数）`;
          return `${prefix}用${area}的 ${domain(totals[i])} ${unit}扣去 ${cells} 之外可取的 ${possible(g.outsideSums)} ${unit}，` +
            `${cells} 只可能有 ${domain(values)} ${unit}${trim}`;
        });
        if (upperOnly) {
          const short = active.map(g => {
            const { i } = g, cells = nameCells(g.inside), top = insideCounts[k][i].at(-1);
            if (i === 0 && top === Math.min(count, g.insideSums.at(-1))) {
              return count === g.capacity ? `灰框已满，${cells} 共 ${top} ${unit}`
                : `${cells} 在灰框内，最多 ${top} ${unit}`;
            }
            if (i && !g.outside) {
              const clue = sourceClues[i - 1], need = afterKnown(clue);
              const from = stated.has(i - 1) ? '' : clueNeed(i - 1, clue) + '；';
              const values = need.length === 1 ? domain(need) : `(${domain(need)})`;
              const bound = g.sums.length === g.capacity + 1 ? `0 到 ${g.capacity}` : possible(g.sums);
              return `${from}${regions[i]}：${values} − ${count}，在 ${bound} 中只剩 ${domain(totals[i])}`;
            }
            return parts[narrowed.indexOf(g)] || `${cells} 至多 ${top} ${unit}`;
          });
          return [{ count, text: `<b>${coveredNames} 合计至多 ${caseSums[k].at(-1)} ${unit}。</b><br>${short.join('；')}。` }];
        }
        if (!combineFree && free.length) parts.push(`${nameCells(free)} 共 ${capacity(free)}`);
        if (!parts.length) return [];
        const add = hasCaseTotals && parts.length > 1
          ? `，${combineFree ? '受限部分' : ''}相加得 ${domain(branchTotals[k])} ${unit}` : '';
        return [{ count, text: `${parts.join('；')}${add}。` }];
      });
      const near = `${clues[2]}旁的 ${coveredNames}`;
      if (upperOnly) {
        return finish(splits, `${cases.length > 1 ? '合并各情况，' : ''}${coveredNames} 合计至多 ${upper} ${unit}。`,
          budgetText(1) + `${restNames} 至少有 ${budget.need[0]} − ${upper} = ${restSums.at(-1)} ${unit}，已达上限，所以 ${all(rest, MINE)}。`);
      }
      const occupiedText = combineFree
        ? splits.length
          ? `${hasCaseTotals ? '合并各情况，受限格共' : '各情况的受限格均计'} ${domain(union)} ${unit}，其余 ${capacity(first.free)}，相加得 ${coveredNames} 合计 ${domain(occupied)} ${unit}。`
          : `${near} 共 ${capacity(first.free)}。`
        : `${hasCaseTotals ? '合并各情况' : active.length > 1 ? '把各组相加' : '由此'}，${near} 合计只能是 ${domain(occupied)} ${unit}。`;
      const differences = subtract(budget.need, occupied);
      const trim = sameCells(differences, remaining) ? ''
        : sameCells(differences.filter(n => n >= 0), remaining) ? `，去掉负数只剩 ${domain(remaining)}`
        : `，${restNames} 这 ${capacity(rest, restSums)}，只剩 ${domain(remaining)} ${unit}`;
      const result = `扣掉 ${coveredNames} 的贡献，${restNames} 的${quantity}是 ${domain(budget.need)} 减去 ${domain(occupied)}，` +
        `得 ${possible(differences)}${trim}`;
      const last = remaining.length === 1 && (remaining[0] === 0 || remaining[0] === restSums.at(-1))
        ? `，${remaining[0] ? '已达上限，' : ''}所以 ${all(rest, Number(remaining[0] > 0))}。`
        : '。' + br + conclusions.map(({ cell, val }) => {
          const name = nameCells([cell]), weight = Count.clueWeight(ctx, cell);
          const others = rest.filter(c => c !== cell), sums = Count.groupSums(ctx, others);
          const contribution = val === SAFE ? weight : 0;
          return `若 ${name} 为${valText(1 - val)}（${contribution} 点），其余 ${capacity(others, sums)}，` +
            `总计 ${domain(sums.map(s => s + contribution))} 点，凑不出 ${domain(remaining)} 点，所以 ${all([cell], val)}。`;
        }).join(br);
      return finish(splits, occupiedText, budgetText() + result + last);
    }
    const options = cases.map(({ shared: count, totals, parts, min }) => {
      const lines = parts.map(p => {
        const name = regions[p.i], cells = nameCells(p.inside);
        const explanation = p.i ? exclusiveText(p.i - 1, count, totals[p.i]) : '';
        if (cases.length === 1 && !p.outside && totals[p.i].length === 1) {
          return explanation || `${name}恰有 ${totals[p.i][0]} ${unit}`;
        }
        const from = explanation ? explanation + '，' : '';
        if (p.demand === p.capacity) {
          const limit = multi ? `${name}已满 ${p.capacity} 点，` : p.i ? '' : `${name}恰有 ${p.cells.length} 格，`;
          return `${from}${limit}所以 ${all(p.inside, MINE)}`;
        }
        const amount=totals[p.i].length===1?'恰有':'至少有';
        if (!p.outside) return `${from}${name}这些格都邻接${clues[2]}，所以 ${cells} 中${amount} ${p.insideMin} ${unit}`;
        return `${from}${name}${amount} ${p.demand} ${unit}，其中不邻接${clues[2]}的格最多有 ${p.outside} ${unit}，` +
          `相减得 ${cells} 中至少有 ${p.insideMin} ${unit}`;
      }).join('；');
      return { count, text: lines + '。' +
        (parts.length > 1 ? `这些格互不重叠，合计${parts.every(p=>!p.outside&&totals[p.i].length===1)?'恰有':'至少有'} ${min} ${unit}。` : '') };
    });
    return finish(options, '', budgetText(-1) +
      `${nameCells(covered)} 中至少有 ${quota} ${unit}，已用完${clues[2]}的余量，所以 ${all(conclusions.map(c => c.cell), SAFE)}。`);
  }

  function describeLiarPair(ctx, info, names) {
    const { unit, domain: values, interval } = liarOverlapCountText(ctx);
    const [a, b, shared, left, right] = names;
    const side = (clue, domain, projected, extra, cells) => `${clue}的未知邻格合计须是 ${values(domain)} ${unit}` +
      (cells.length ? `；扣去 ${extra} 可贡献的 ${interval(Count.groupSums(ctx, cells))} ${unit}，${shared}可为 ${values(projected)} ${unit}。`
        : `，这就是 ${shared} 的计数。`);
    const text = side(a, info.left.need, info.ap, left, info.a) + side(b, info.right.need, info.bp, right, info.b);
    if (!info.common.length) return text + `矛盾：${shared}没有同时满足两条线索的值。`;
    const lines = [text, `取交集，${shared}只能有 ${values(info.common)} ${unit}。`];
    const settles = cells => info.conclusions.some(c => cells.includes(c.cell));
    const outside = (name, cells, need, result) => {
      const rest = [...new Set(need.flatMap(n => info.common.map(s => n - s)))]
        .filter(v => v >= 0).sort((a, b) => a - b);
      const sharedCount = info.common.length === 1 ? `的 ${info.common[0]} ${unit}` : '的计数';
      const after = `扣去 ${shared}${sharedCount}，${name}`;
      if (rest.length === 1) return `${after}合计为 ${values(result)} ${unit}。`;
      const limit = ctx.multi ? '按区内各格的计数权重' : `该区只有 ${cells.length} 格`;
      return `${after}还需 ${values(rest)} ${unit}；${limit}，只能是 ${values(result)} ${unit}。`;
    };
    if (settles(info.a)) lines.push(outside(left, info.a, info.left.need, info.av));
    if (settles(info.b)) lines.push(outside(right, info.b, info.right.need, info.bv));
    return lines.join('');
  }
  function describeLiarDifference(info, diff, multi, [a, b, left, right], conclusions) {
    const oneArea = !info.a.length || !info.b.length, reverse = !info.a.length && info.b.length > 0;
    const clues = [`${a}（${info.left.allowed.join(' 或 ')}）`, `${b}（${info.right.allowed.join(' 或 ')}）`];
    const known = reverse ? -diff.known : diff.known;
    const allowed = reverse ? diff.allowed.map(v => -v).reverse() : diff.allowed;
    const quantity = multi ? '点数' : '雷数', unit = multi ? '点' : '颗雷';
    const adjust = !known ? '' : multi
      ? `，${known > 0 ? '扣去' : '加回'}已知雷的 ${Math.abs(known)} ${unit}差额`
      : `，${known > 0 ? '扣去多出的' : '加回少算的'} ${Math.abs(known)} 颗已知雷`;
    const lead = `${(reverse ? clues.reverse() : clues).join('和')}作差${adjust}，得`;
    const values = allowed.join(' 或 ');
    const finish = conclusions ? `所以 ${conclusions}` : '无法满足，矛盾。';
    const size = info.a.length || info.b.length;
    if (!size) return `${lead}独有未知格的${quantity}之差为 ${values}。两边都没有独有的未知格，${finish}`;
    if (oneArea) {
      const area = reverse ? right : left;
      const limit = multi ? '按区内各格权重' : `这一区只有 ${size} 格`;
      return `${lead}${area}的${quantity}为 ${values}。${limit}，${finish}`;
    }
    const limit = multi ? '按两区各格的权重' : `两区分别只有 ${info.a.length} 格和 ${info.b.length} 格`;
    return `${lead}${left}的${quantity}减${right}的${quantity}为 ${values}。${limit}，${finish}`;
  }
  function renderLiarPair(proof, state, rule, opts) {
    const ctx = { N: proof.N, clues: proof.clues, multi: proof.multi, liar: proof.liar, adj: buildAdj(proof.N) };
    const info = Liar.inspectPair(ctx, state, rule);
    const diff = Liar.pairDifference(ctx, info);
    const lab = labeler(info.conclusions.map(c => c.cell));
    opts.letters = lab.map;
    opts.clueBadges = new Map([[rule.c1.cell, '①'], [rule.c2.cell, '②']]);
    opts.useCells = new Set(opts.clueBadges.keys());
    opts.regionColors = new Map([...(info.shared.map(c => [c, 'shared'])),
      ...(info.a.map(c => [c, 'orange'])), ...(info.b.map(c => [c, 'violet']))]);
    const conclusions = describeCellConclusions(info.conclusions, c => `<b>${escHtml(lab.of(c))}</b>`);
    if (diff) return describeLiarDifference(info, diff, proof.multi,
      ['线索①', '线索②', regionToken('orange'), regionToken('violet')], conclusions);
    const a = `线索①（${rule.c1.value}）`, b = `线索②（${rule.c2.value}）`;
    return describeLiarPair(ctx, info, [a, b, regionToken('shared'), regionToken('orange'), regionToken('violet')]) + conclusions;
  }

  return { weightedReason, describeLiarClue, describeCellConclusions, renderLiarCountChain,
    describeLiarCountChain, describeLiarPairQuota, describeLiarPair, describeLiarDifference,
    renderLiarPair };
});
