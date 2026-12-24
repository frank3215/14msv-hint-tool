importScripts('balance_core.js?v=1','engine.js?v=20','minisat_js.js','theory_conn.js?v=2','outside_rules.js?v=11','ihs.js?v=18');
self.onmessage = ({data}) => {
  try { self.postMessage(HintIhs.computeHintsJs(data.N,data.rows,data.options)); }
  catch (error) { self.postMessage({err:error.message}); }
};
