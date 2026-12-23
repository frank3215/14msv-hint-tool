importScripts('engine.js?v=18','minisat_js.js','theory_conn.js','outside_rules.js','ihs.js?v=16');
self.onmessage = ({data}) => {
  try { self.postMessage(HintIhs.computeHintsJs(data.N,data.rows,data.options)); }
  catch (error) { self.postMessage({err:error.message}); }
};
