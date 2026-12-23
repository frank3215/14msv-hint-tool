/* Public Count compatibility facade. Mathematical modules import the core. */
(function(root,factory){
  if(typeof module==='object'&&module.exports)module.exports=factory(require('./count_bounds_core.js'),require('./proof_cases.js'),require('./proof_certificate.js'));
  else root.HintCountBounds=factory(root.HintCountBoundsCore,root.HintProofCases,root.HintProofCertificate);
})(typeof self!=='undefined'?self:this,function(Core,Cases,Certificate){
  'use strict';
  function proveOverlapCases(ctx,initial,target,smallGroups=false,excludedPivots=[]){
    return Cases.proveOverlapCases(ctx,initial,target,smallGroups,excludedPivots,{replayLegacyBranch:Certificate.replayLegacyBranch,inspectOverlapCases:Certificate.inspectOverlapCases,
      nodeCost:(ctx,st,node)=>Certificate.nodeComplexity(ctx,st,node,true,true).steps});
  }
  return {...Core,proveOverlapCases,verifyOverlapBranch:Certificate.verifyOverlapBranch,inspectOverlapCases:Certificate.inspectOverlapCases};
});
