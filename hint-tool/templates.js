// Generate OCR reference glyphs locally. No game texture, font or sampled mask.
(() => {
  function glyph(ch, weight) {
    const c=document.createElement('canvas'); c.width=c.height=100;
    const g=c.getContext('2d'); g.fillStyle='white';
    if(ch==='F') {
      g.strokeStyle='white'; g.lineWidth=6; g.beginPath();
      g.moveTo(23,86);g.lineTo(23,14);g.lineTo(73,32);g.lineTo(23,51);g.stroke();
    } else {
      g.font=weight+' 76px Arial, sans-serif';g.fillText(ch,8,76);
    }
    const pixels=g.getImageData(0,0,100,100).data;
    let l=100,t=100,r=0,b=0;
    for(let y=0;y<100;y++)for(let x=0;x<100;x++)if(pixels[4*(100*y+x)+3]>=128){
      l=Math.min(l,x);r=Math.max(r,x);t=Math.min(t,y);b=Math.max(b,y);
    }
    const out=document.createElement('canvas');out.width=out.height=24;
    const ctx=out.getContext('2d');ctx.drawImage(c,l,t,r-l+1,b-t+1,0,0,24,24);
    const a=ctx.getImageData(0,0,24,24).data;
    return Array.from({length:24},(_,y)=>Array.from({length:24},(_,x)=>a[4*(24*y+x)+3]>=128?'1':'0').join(''));
  }
  window.HINT_TEMPLATES=Object.fromEntries([...'0123456789?CR!F@cMLTVWQOx[]'].map(ch=>[ch,glyph(ch,'bold')]));
  window.CELL_DIGIT_TEMPLATES=Object.fromEntries([...'0123456789'].map(ch=>['cell:'+ch,glyph(ch,'normal')]));
})();
