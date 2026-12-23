module.exports={board:{outside:true,rows:['..F.....','?4.3....','F31?.5..','F.2?.3.F','FF5..43.','3FFFFF21','?355533.','0?FF?F2.'],clues:[{cell:21,value:5},{cell:29,value:3}],target:{cell:12,value:1}},find:'outside-quota-exit',
  uses:['count.outside-quota-exit','bool.count-combination'],reject:{op:'count.outside-quota-exit',change:b=>{b.rows[1]='?4......';b.rows[2]='F31..5..';}}};
