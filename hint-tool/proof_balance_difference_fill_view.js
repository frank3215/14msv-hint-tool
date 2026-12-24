/* A small, independent Writer view of the publicly replayed count chain. */
(function(root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(require('./proof_view.js'), require('./proof_certificate.js'),
      require('./proof_balance_count_source.js'));
  else root.HintProofBalanceDifferenceFillView =
    factory(root.HintProofView, root.HintProofCertificate, root.HintProofBalanceCountSource);
})(typeof self !== 'undefined' ? self : this, function(Writer, Certificate, Source) {
  'use strict';
  const stable = value => value && typeof value === 'object' ?
    Array.isArray(value) ? '[' + value.map(stable).join(',') + ']' :
      '{' + Object.keys(value).sort().map(k => JSON.stringify(k) + ':' + stable(value[k])).join(',') + '}' :
    JSON.stringify(value);
  const same = (a, b) => stable(a) === stable(b);
  const empty = value => Array.isArray(value) && value.length === 0;
  const fields = (value, keys) => value && typeof value === 'object' && !Array.isArray(value) &&
    Object.keys(value).every(k => keys.includes(k));
  const OPS = ['count.source', Source.OP, 'n.difference-upper-bound',
    'count.project', 'count.remainder', 'count.fill'];
  function analyze(proof, trace) {
    try { return analyzeComplete(proof, trace); } catch (_) { return null; }
  }
  function analyzeComplete(proof, trace) {
    if (proof?.version !== 2 || proof.mode !== 'direct' || proof.balance !== true ||
      proof.target?.value !== 1 || proof.total != null ||
      !fields(proof.root, ['scope', 'direct', 'imports', 'assumptions', 'steps', 'finish']) ||
      proof.root.scope !== 'root' || proof.root.direct !== true ||
      !empty(proof.root.imports) || !empty(proof.root.assumptions) ||
      !same(proof.root.finish, { type: 'goal' }) || !Array.isArray(trace?.steps) ||
      proof.root.steps?.length !== OPS.length ||
      !proof.root.steps.every((step, i) => step.kind === 'operator' &&
        step.op === OPS[i] && empty(step.children) && step.claims?.length === 1 &&
        same(step, trace.steps[i]?.step))) return null;
    const verified = Certificate.verifyProof(proof);
    // The entire replay envelope belongs to this certificate, not just its steps.
    // This covers root target/status/finish, before/assumed/after and every read,
    // resolved premise, publication and child boundary inside the steps.
    if (!verified.ok || !same(verified.trace, trace)) return null;
    const [source, line, upper, project, remainder, fill] = proof.root.steps;
    const ref = step => ({ kind: 'prop', scope: proof.root.scope, id: step.claims[0].id });
    if (!empty(line.premises) || !same(upper.premises, [ref(line)]) ||
      !same(project.premises, [ref(upper)]) ||
      !same(remainder.premises, [ref(source), ref(project)]) ||
      !same(fill.premises, [ref(remainder)])) return null;
    const body = step => step.claims[0].prop.body;
    const G = body(project).cells, rest = body(remainder).cells;
    const other = body(upper).cells.filter(c => !G.includes(c));
    if (!G.length || !same(rest, [proof.target.cell]) || body(fill).val !== 1 ||
      body(fill).cell !== proof.target.cell || !other.length ||
      body(source).side !== 'exact' || body(source).value !== 2 ||
      body(upper).side !== 'max' || body(upper).value !== 1 ||
      body(project).side !== 'max' || body(project).value !== 1 ||
      body(remainder).side !== 'min' || body(remainder).value !== 1 ||
      !same(G, body(source).cells.filter(c => body(upper).cells.includes(c))) ||
      !same(body(source).cells, [...G, ...rest].sort((a, b) => a - b))) return null;
    const refs = [line.args.a, line.args.b];
    const lines = refs.map(ref => Source.lineCells(proof.N, ref.kind, ref.index));
    const fixedIndex = lines.findIndex(cells => cells.every(c => trace.steps[1].before[c] !== -1));
    if (fixedIndex < 0) return null;
    const fixed = refs[fixedIndex], open = refs[1 - fixedIndex];
    const before = trace.steps[1].before;
    const openUnknown = lines[1 - fixedIndex].filter(c => before[c] === -1).sort((a, b) => a - b);
    if (!same(openUnknown, [...G, ...other].sort((a, b) => a - b))) return null;
    const fixedFlags = lines[fixedIndex].filter(c => before[c] === 1);
    const openFlags = lines[1 - fixedIndex].filter(c => before[c] === 1);
    if (fixedFlags.length - openFlags.length !== 1) return null;
    const clue = source.premises.find(ref => ref.kind === 'clue');
    if (!proof.clues.some(q => q.cell === clue?.cell && q.value === clue?.value)) return null;
    return { G, other, rest, clue, fixed, open, fixedFlags, openFlags, source,
      line, upper, project, remainder, fill };
  }
  function render(proof, trace) {
    const a = analyze(proof, trace);
    if (!a) return null;
    const writer = Writer.createProofWriter(proof);
    const ref = line => ({ kind: line.kind === 'column' ? 'col' : 'row', index: line.index });
    const reserved = [{ cells: a.G, color: 'blue' }, { cells: a.other, color: 'orange' }];
    const first = writer.card({ number: 1, before: trace.steps[3].before, reserved,
      describe(api) {
        const fixed = api.boardLine(ref(a.fixed)), open = api.boardLine(ref(a.open));
        const blue = api.group(a.G), B = a.other.length === 1 ?
          api.letter(a.other[0]) : api.group(a.other);
        return { title: `${blue}至多有1颗雷`, text: [
          `[B]使${fixed}与${open}雷数相同。${fixed}只有${a.fixedFlags.length}面旗，其他格已知空；` +
            `${open}有${a.openFlags.length}面旗，还剩${blue}与${B}。`,
          `两边各去掉同样多的旗，${fixed}余下一面旗，` +
            `所以${blue}与${B}还要1颗雷；${blue}自己至多有1颗雷。`,
        ] };
      } });
    const second = writer.card({ number: 2, before: trace.steps[5].before, reserved,
      conclusions: [{ cell: proof.target.cell, val: 1 }],
      describe(api) {
        const blue = api.group(a.G), A = api.letter(proof.target.cell);
        return { title: `${A}是雷`, text: [
          `${api.clue(a.clue.cell)}看到的未知格只有${blue}与${A}，还要${a.source.claims[0].prop.body.value}颗雷。`,
          `${blue}至多有1颗雷，余下的1颗雷只能在${A}，所以${A}是雷。`,
        ] };
      } });
    if (!same(first.after, trace.steps[3].after) || !same(second.after, trace.steps[5].after)) return null;
    first.proof = { atoms: [a.line.op, a.upper.op, a.project.op] };
    second.proof = { atoms: [a.source.op, a.remainder.op, a.fill.op] };
    return { analysis: a, writer, cards: [first, second], html: writer.html(proof, [first, second]),
      text: writer.text([first, second]) };
  }
  return Object.freeze({ OPS, analyze, render });
});
