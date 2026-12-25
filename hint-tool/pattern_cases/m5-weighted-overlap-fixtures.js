'use strict';

// Minimal inputs and expected v1 roots from the 17 M5 failures at 5fd42c8.
// No scan statistics, cached verification results or replay traces are stored.
module.exports = [
  {
    id: "normal:M:5x5/[M][@c]5x5-10-12885@r10",
    input: {
      N: 5, rows: [".1?..","2.443","F3...","35...","2F..."],
      multi: true, target: {"cell":6,"value":1},
      evidence: [{"kind":"clue","cell":7,"value":4},{"kind":"clue","cell":9,"value":3}],
    },
    expectedRoot: {
      assume: null, direct: true, steps: [{
        kind: "weighted-overlap",
        rule: {"type":"weighted-overlap","source":9,"clue":7,"method":"domain-intersection","region":"rest"},
        conclusions: [{"cell":6,"val":1},{"cell":12,"val":1}],
      }],
    },
  },
  {
    id: "normal:M:5x5/[M][@c]5x5-10-7610@r8",
    input: {
      N: 5, rows: [".....","..6..",".33FF","..4.4","..21."],
      multi: true, target: {"cell":16,"value":0},
      evidence: [{"kind":"clue","cell":12,"value":3},{"kind":"clue","cell":17,"value":4}],
    },
    expectedRoot: {
      assume: null, direct: true, steps: [{
        kind: "weighted-overlap",
        rule: {"type":"weighted-overlap","source":17,"clue":12,"method":"domain-intersection","region":"shared"},
        conclusions: [{"cell":16,"val":0},{"cell":18,"val":0}],
      }],
    },
  },
  {
    id: "normal:M:5x5/[M][@c]5x5-10-8994@r8",
    input: {
      N: 5, rows: [".4F..","1.F..","2436.","..2..","....."],
      multi: true, target: {"cell":6,"value":0},
      evidence: [{"kind":"clue","cell":10,"value":2},{"kind":"clue","cell":12,"value":3}],
    },
    expectedRoot: {
      assume: null, direct: true, steps: [{
        kind: "weighted-overlap",
        rule: {"type":"weighted-overlap","source":12,"clue":10,"method":"domain-intersection","region":"shared"},
        conclusions: [{"cell":6,"val":0},{"cell":16,"val":0}],
      }],
    },
  },
  {
    id: "normal:M:5x5/[M][@c]5x5-10-8637@r10",
    input: {
      N: 5, rows: ["...F.","..?.4","FF52.","4.4..",".12.."],
      multi: true, target: {"cell":16,"value":1},
      evidence: [{"kind":"clue","cell":12,"value":5},{"kind":"clue","cell":17,"value":4}],
    },
    expectedRoot: {
      assume: null, direct: true, steps: [{
        kind: "weighted-overlap",
        rule: {"type":"weighted-overlap","source":12,"clue":17,"method":"bound-transfer","region":"shared"},
        conclusions: [{"cell":16,"val":1},{"cell":18,"val":1}],
      }],
    },
  },
  {
    id: "normal:M:5x5/[M][@c]5x5-10-7143@r6",
    input: {
      N: 5, rows: [".4...","2.FF.","2.7?.","...4.","...4."],
      multi: true, target: {"cell":0,"value":1},
      evidence: [{"kind":"clue","cell":1,"value":4},{"kind":"clue","cell":5,"value":2}],
    },
    expectedRoot: {
      assume: null, direct: true, steps: [{
        kind: "weighted-overlap",
        rule: {"type":"weighted-overlap","source":1,"clue":5,"method":"bound-transfer","region":"shared"},
        conclusions: [{"cell":0,"val":1},{"cell":6,"val":1}],
      }],
    },
  },
  {
    id: "normal:M:5x5/[M][@c]5x5-10-10378@r4",
    input: {
      N: 5, rows: [".....","..F.3",".F74.","..6..","..4.."],
      multi: true, target: {"cell":16,"value":1},
      evidence: [{"kind":"clue","cell":12,"value":7},{"kind":"clue","cell":17,"value":6}],
    },
    expectedRoot: {
      assume: null, direct: true, steps: [{
        kind: "weighted-overlap",
        rule: {"type":"weighted-overlap","source":12,"clue":17,"method":"bound-transfer","region":"shared"},
        conclusions: [{"cell":16,"val":1},{"cell":18,"val":1}],
      }],
    },
  },
  {
    id: "normal:M:5x5/[M][@c]5x5-10-7243@r9",
    input: {
      N: 5, rows: ["...F5","...FF","...FF","2?765","...F2"],
      multi: true, target: {"cell":10,"value":0},
      evidence: [{"kind":"clue","cell":15,"value":2},{"kind":"clue","cell":17,"value":7}],
    },
    expectedRoot: {
      assume: null, direct: true, steps: [{
        kind: "weighted-overlap",
        rule: {"type":"weighted-overlap","source":17,"clue":15,"method":"domain-intersection","region":"rest"},
        conclusions: [{"cell":10,"val":0},{"cell":20,"val":0}],
      }],
    },
  },
  {
    id: "normal:M:5x5/[M][@c]5x5-10-7294@r10",
    input: {
      N: 5, rows: ["...2.","5..4.",".FF4.",".F7.1",".F.1?"],
      multi: true, target: {"cell":2,"value":0},
      evidence: [{"kind":"clue","cell":3,"value":2},{"kind":"clue","cell":13,"value":4}],
    },
    expectedRoot: {
      assume: null, direct: true, steps: [{
        kind: "weighted-overlap",
        rule: {"type":"weighted-overlap","source":13,"clue":3,"method":"domain-intersection","region":"rest"},
        conclusions: [{"cell":2,"val":0},{"cell":4,"val":0}],
      }],
    },
  },
  {
    id: "normal:M:5x5/[M][@c]5x5-10-7532@r5",
    input: {
      N: 5, rows: ["..3..","..3.3",".554.","..F..","....."],
      multi: true, target: {"cell":16,"value":1},
      evidence: [{"kind":"clue","cell":2,"value":3},{"kind":"clue","cell":12,"value":5}],
    },
    expectedRoot: {
      assume: null, direct: true, steps: [{
        kind: "weighted-overlap",
        rule: {"type":"weighted-overlap","source":2,"clue":12,"method":"domain-intersection","region":"rest"},
        conclusions: [{"cell":16,"val":1},{"cell":18,"val":1}],
      }],
    },
  },
  {
    id: "normal:M:5x5/[M][@c]5x5-10-8101@r4",
    input: {
      N: 5, rows: [".....","..3..",".?13.","..2..","..2.."],
      multi: true, target: {"cell":16,"value":0},
      evidence: [{"kind":"clue","cell":12,"value":1},{"kind":"clue","cell":17,"value":2}],
    },
    expectedRoot: {
      assume: null, direct: true, steps: [{
        kind: "weighted-overlap",
        rule: {"type":"weighted-overlap","source":17,"clue":12,"method":"domain-intersection","region":"shared"},
        conclusions: [{"cell":16,"val":0},{"cell":18,"val":0}],
      }],
    },
  },
  {
    id: "normal:M:5x5/[M][@c]5x5-10-9101@r8",
    input: {
      N: 5, rows: [".333.","1.F.4","269F.","..F..","....."],
      multi: true, target: {"cell":6,"value":1},
      evidence: [{"kind":"clue","cell":10,"value":2},{"kind":"clue","cell":12,"value":9}],
    },
    expectedRoot: {
      assume: null, direct: true, steps: [{
        kind: "weighted-overlap",
        rule: {"type":"weighted-overlap","source":12,"clue":10,"method":"bound-transfer","region":"shared"},
        conclusions: [{"cell":6,"val":1},{"cell":16,"val":1}],
      }],
    },
  },
  {
    id: "normal:M:5x5/[M][@c]5x5-10-11022@r9",
    input: {
      N: 5, rows: ["..F4.","F.F.1",".7342","..4..","....."],
      multi: true, target: {"cell":8,"value":0},
      evidence: [{"kind":"clue","cell":12,"value":3},{"kind":"clue","cell":13,"value":4}],
    },
    expectedRoot: {
      assume: null, direct: true, steps: [{
        kind: "weighted-overlap",
        rule: {"type":"weighted-overlap","source":13,"clue":12,"method":"domain-intersection","region":"shared"},
        conclusions: [{"cell":8,"val":0},{"cell":18,"val":0}],
      }],
    },
  },
  {
    id: "normal:M:5x5/[M][@c]5x5-10-12112@r7",
    input: {
      N: 5, rows: [".....","..2..",".?342","..F.1","...4."],
      multi: true, target: {"cell":8,"value":0},
      evidence: [{"kind":"clue","cell":12,"value":3},{"kind":"clue","cell":13,"value":4}],
    },
    expectedRoot: {
      assume: null, direct: true, steps: [{
        kind: "weighted-overlap",
        rule: {"type":"weighted-overlap","source":13,"clue":12,"method":"domain-intersection","region":"shared"},
        conclusions: [{"cell":8,"val":0},{"cell":18,"val":0}],
      }],
    },
  },
  {
    id: "normal:M:5x5/[M][@c]5x5-10-8404@r6",
    input: {
      N: 5, rows: [".F.F.","..5..","221?.","..5..","....."],
      multi: true, target: {"cell":6,"value":0},
      evidence: [{"kind":"clue","cell":10,"value":2},{"kind":"clue","cell":12,"value":1}],
    },
    expectedRoot: {
      assume: null, direct: true, steps: [{
        kind: "weighted-overlap",
        rule: {"type":"weighted-overlap","source":12,"clue":10,"method":"domain-intersection","region":"shared"},
        conclusions: [{"cell":6,"val":0},{"cell":16,"val":0}],
      }],
    },
  },
  {
    id: "normal:M:5x5/[M][@c]5x5-10-9835@r8",
    input: {
      N: 5, rows: [".2F3.","1.2..","2456.","..F..","....."],
      multi: true, target: {"cell":6,"value":1},
      evidence: [{"kind":"clue","cell":10,"value":2},{"kind":"clue","cell":12,"value":5}],
    },
    expectedRoot: {
      assume: null, direct: true, steps: [{
        kind: "weighted-overlap",
        rule: {"type":"weighted-overlap","source":12,"clue":10,"method":"bound-transfer","region":"shared"},
        conclusions: [{"cell":6,"val":1},{"cell":16,"val":1}],
      }],
    },
  },
  {
    id: "normal:M:5x5/[M][@c]5x5-10-12910@r7",
    input: {
      N: 5, rows: ["..F2.","F63.1","...1.","..?.3","....."],
      multi: true, target: {"cell":8,"value":0},
      evidence: [{"kind":"clue","cell":7,"value":3},{"kind":"clue","cell":13,"value":1}],
    },
    expectedRoot: {
      assume: null, direct: true, steps: [{
        kind: "weighted-overlap",
        rule: {"type":"weighted-overlap","source":13,"clue":7,"method":"domain-intersection","region":"shared"},
        conclusions: [{"cell":8,"val":0},{"cell":12,"val":0}],
      }],
    },
  },
  {
    id: "normal:M:5x5/[M][@c]5x5-10-7595@r10",
    input: {
      N: 5, rows: ["23F2.","F53.1","...6?","..F.F","...?."],
      multi: true, target: {"cell":8,"value":1},
      evidence: [{"kind":"clue","cell":7,"value":3},{"kind":"clue","cell":13,"value":6}],
    },
    expectedRoot: {
      assume: null, direct: true, steps: [{
        kind: "weighted-overlap",
        rule: {"type":"weighted-overlap","source":13,"clue":7,"method":"bound-transfer","region":"shared"},
        conclusions: [{"cell":8,"val":1},{"cell":12,"val":1}],
      }],
    },
  },
];
