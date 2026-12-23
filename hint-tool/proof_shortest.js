/* Uniform-cost search over proof states, including zero-cost source edges. */
(function(root,factory){
  if(typeof module==='object'&&module.exports)module.exports=factory();
  else root.HintProofShortest=factory();
})(typeof self!=='undefined'?self:this,function(){
  'use strict';
  function search({start,key,expand,goal,limit=2000,deadline=Infinity,upper=Infinity}) {
    const heap=[],best=new Map(),push=node=>{
      heap.push(node);let i=heap.length-1;
      while(i){const p=(i-1)>>1;if(heap[p].cost<=node.cost)break;heap[i]=heap[p];i=p;}heap[i]=node;
    },pop=()=>{
      const first=heap[0],last=heap.pop();if(heap.length){let i=0;
        while(2*i+1<heap.length){let c=2*i+1;if(c+1<heap.length&&heap[c+1].cost<heap[c].cost)c++;
          if(heap[c].cost>=last.cost)break;heap[i]=heap[c];i=c;}heap[i]=last;}return first;
    };
    best.set(key(start),0);push({state:start,cost:0});let expanded=0;
    while(heap.length){
      if(Date.now()>=deadline||expanded>=limit)return {complete:false,expanded};
      const node=pop();if(node.cost!==best.get(key(node.state)))continue;
      if(node.cost>=upper)return {complete:true,expanded};
      if(goal(node.state))return {complete:true,state:node.state,cost:node.cost,expanded};
      expanded++;
      for(const edge of expand(node.state)){
        if(Date.now()>=deadline)return {complete:false,expanded};
        if(!Number.isInteger(edge.cost)||edge.cost<0)throw new Error('证明转移代价必须是非负整数');
        const cost=node.cost+edge.cost,k=key(edge.state);
        if(cost>=upper||cost>=(best.get(k)??Infinity))continue;
        best.set(k,cost);push({state:edge.state,cost});
      }
    }
    return {complete:true,expanded};
  }
  return {search};
});
