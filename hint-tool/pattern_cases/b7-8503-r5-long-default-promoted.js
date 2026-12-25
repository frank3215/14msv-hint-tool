'use strict';

const Support = require('./b7-8503-r5-long-default-support');

module.exports = {
  id: 'promotion:count-relay:changed-readings-and-groups',
  board: Support.promotedBoard(),
  find: Support.findPromoted,
  uses: ['remainder'],
  maxSteps: 4,
};
