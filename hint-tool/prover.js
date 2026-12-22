/* Public proof API for the browser, Node and the game worker. */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) {
    module.exports = factory(require('./proof_core.js'), require('./proof_search.js'), require('./proof_certificate.js'),
      require('./proof_render.js'),require('./property_search.js'));
  } else {
    root.HintProver = factory(root.HintProofCore, root.HintProofSearch, root.HintProofCertificate, root.HintProofRender,root.HintProperties);
  }
})(typeof self !== 'undefined' ? self : this, function (Core, Search, Certificate, Render, Properties) {
  'use strict';
  const { parseRows, cellName } = Core;
  const { proveHint, hasOneStepProof } = Search;
  const { verifyProof } = Certificate;
  const { proofComplexity, renderProofHtml, renderProofText } = Render;

  return { proveHint, hasOneStepProof, verifyProof, proofComplexity, renderProofHtml, renderProofText,
    searchProperties:Properties.search,queryProperty:Properties.query,verifyProperty:Properties.verify,
    parseRows, cellName };
});
