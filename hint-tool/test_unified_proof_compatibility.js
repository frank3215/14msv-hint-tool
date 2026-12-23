'use strict';
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const P=require('./prover'),Certificate=require('./proof_certificate');
const fixtures=require('./unified_proof_fixtures.json');
const baseline=JSON.parse(fs.readFileSync(process.env.UNIFIED_BASELINE||path.join(__dirname,'unified_proof_v1_fixtures.json'),'utf8'));
const report=[];
for(const {name,proof} of baseline){
  assert(Certificate.verifyProof(proof).ok,name+': old certificate rejected');
  const before=JSON.stringify(proof),html=P.renderProofHtml(proof),text=P.renderProofText(proof);
  assert(!/undefined|NaN/.test(html+text),name+': broken old presentation');
  assert.equal(JSON.stringify(proof),before,name+': reader or presentation mutated input');
  report.push({name,oldCertificate:true,oldRendering:true});
}
for(const f of fixtures){
  const property=P.queryProperty(f,[f.target.cell]);assert(property.ok,f.name+': '+property.error);
  assert.equal(property.min,f.target.value,f.name+': SAT lower bound');
  assert.equal(property.max,f.target.value,f.name+': SAT upper bound');
  const r=P.proveHint(f);assert(r.ok,f.name+': '+r.error);assert(Certificate.verifyProof(r.proof).ok);
  const before=JSON.stringify(r.proof),html=P.renderProofHtml(r.proof),text=P.renderProofText(r.proof);
  assert(!/undefined|NaN/.test(html+text),f.name+': broken public presentation');
  assert.equal(JSON.stringify(r.proof),before);
  report.find(x=>x.name===f.name).publicVersion=r.proof.version;
}
console.log(JSON.stringify(report));
console.log('PASS: seven old certificates, readonly HTML/text, public generation and independent SAT');
