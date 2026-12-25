'use strict';

const Support = require('./b7-8503-r5-long-default-support');

module.exports = {
  id: 'normal:B:7x7/[B]7x7-21-8503@r5',
  board: Support.board(),
  find: Support.find,
  uses: ['remainder'],
  maxSteps: 4,
};
