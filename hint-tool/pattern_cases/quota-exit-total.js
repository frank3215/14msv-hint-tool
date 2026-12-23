module.exports={board:{outside:true,rows:['??.??','??.??','??.??','??.??','?????'],total:3,target:{cell:7,value:1}},find:'outside-quota-exit',
  uses:['count.outside-quota-exit','bool.count-combination'],reject:{op:'count.outside-quota-exit',change:b=>{b.rows[4]='??.??';}}};
