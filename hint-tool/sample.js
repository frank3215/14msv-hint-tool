// Synthetic board for the import demo; rendered locally from geometry and text.
(() => {
  const c=document.createElement('canvas');c.width=600;c.height=540;
  const g=c.getContext('2d');g.fillStyle='#090909';g.fillRect(0,0,c.width,c.height);
  const x=140,y=115,s=64;
  g.fillStyle='#666600';g.fillRect(x+2*s,y+2*s,s,s);
  g.fillStyle='#006600';g.fillRect(x+s,y+s,s,s);
  g.strokeStyle='white';g.lineWidth=2;g.beginPath();
  for(let i=0;i<=5;i++){g.moveTo(x+i*s,y);g.lineTo(x+i*s,y+5*s);g.moveTo(x,y+i*s);g.lineTo(x+5*s,y+i*s);}
  g.stroke();g.fillStyle='white';g.font='bold 40px Arial';g.textAlign='center';g.textBaseline='middle';
  g.fillText('0',x+2.5*s,y+2.5*s);
  window.HINT_SAMPLE_DATAURL=c.toDataURL('image/png');
})();
