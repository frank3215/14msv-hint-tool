'use strict';
const Support = require('./m-k2-default-chain-support.js');
module.exports = {
  board: structuredClone(Support.PROMOTED),
  find() {
    Support.runOnce();
    return Support.defaultResult(Support.PROMOTED).proof.root;
  },
  uses: ['weighted.group-bounds', 'partition-tight', 'count-fill'],
};
