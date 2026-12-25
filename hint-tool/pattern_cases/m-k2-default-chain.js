'use strict';
const Support = require('./m-k2-default-chain-support.js');
module.exports = {
  board: structuredClone(Support.K2),
  find() {
    Support.runOnce();
    return Support.defaultResult(Support.K2).proof.root;
  },
  uses: ['weighted.group-bounds', 'partition-tight', 'count-fill'],
};
