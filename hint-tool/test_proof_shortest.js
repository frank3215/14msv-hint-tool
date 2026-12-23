'use strict';
const assert=require('node:assert/strict'),S=require('./proof_shortest');
// Discover the expensive goal first, and the same intermediate state by
// several routes. Neither discovery order nor duplicate insertion may win.
const edges={start:[['goal',7],['a',1],['b',2]],a:[['b',4],['c',1]],b:[['goal',2]],c:[['b',1]]};
const run=options=>S.search({start:'start',key:x=>x,goal:x=>x==='goal',
  expand:x=>(edges[x]||[]).map(([state,cost])=>({state,cost})),...options});
assert.equal(run().cost,4);assert.equal(run().complete,true);
assert.equal(run({limit:1}).complete,false);
assert.equal(run({deadline:0}).complete,false);
assert.equal(run({upper:4}).state,undefined);assert.equal(run({upper:4}).complete,true);
assert.equal(S.search({start:0,key:String,goal:x=>x===2,expand:x=>x<2?[{state:x+1,cost:0}]:[]}).cost,0);
assert.throws(()=>S.search({start:0,key:String,goal:()=>false,expand:()=>[{state:1,cost:-1}]}));
console.log('PASS: weighted shortest path, duplicate states, upper bound and budget truncation');
