'use strict';
// Real frozen minimal inputs: all 20 families, two genuine promotions, one reader rejection.
module.exports = [
  {
    "id": "normal:L:5x5/[L]5x5-10-12550@r3",
    "count": 1066,
    "chain": [
      "l.count-source",
      "count-fill"
    ],
    "input": {
      "N": 5,
      "rows": [
        "104F.",
        "0....",
        "....2",
        "...4.",
        ".321."
      ],
      "target": {
        "cell": 6,
        "value": 0
      },
      "evidence": [
        {
          "kind": "clue",
          "cell": 0,
          "value": 1
        }
      ],
      "liar": true
    },
    "supported": true
  },
  {
    "id": "normal:L:5x5/[L]5x5-10-12550@r7",
    "count": 199,
    "chain": [
      "l.count-source",
      "l.count-source",
      "bool.unique-intersection"
    ],
    "input": {
      "N": 5,
      "rows": [
        "104F.",
        "03FF.",
        "..5.2",
        "...4.",
        ".321."
      ],
      "target": {
        "cell": 13,
        "value": 1
      },
      "evidence": [
        {
          "kind": "clue",
          "cell": 18,
          "value": 4
        },
        {
          "kind": "clue",
          "cell": 23,
          "value": 1
        }
      ],
      "liar": true
    },
    "supported": true
  },
  {
    "id": "normal:L:5x5/[L]5x5-10-12550@r1",
    "count": 81,
    "chain": [
      "l.count-source",
      "l.count-source",
      "remainder"
    ],
    "input": {
      "N": 5,
      "rows": [
        "104..",
        ".....",
        "....2",
        "...4.",
        ".321."
      ],
      "target": {
        "cell": 3,
        "value": 1
      },
      "evidence": [
        {
          "kind": "clue",
          "cell": 1,
          "value": 0
        },
        {
          "kind": "clue",
          "cell": 2,
          "value": 4
        }
      ],
      "liar": true
    },
    "supported": true
  },
  {
    "id": "normal:L:5x5/[L]5x5-10-10754@r2",
    "count": 76,
    "chain": [
      "l.count-source",
      "group-parity.combine",
      "group-parity.tight",
      "bool.unique-intersection"
    ],
    "input": {
      "N": 5,
      "rows": [
        "0...2",
        "3...0",
        "..401",
        ".....",
        "....."
      ],
      "target": {
        "cell": 8,
        "value": 0
      },
      "evidence": [
        {
          "kind": "clue",
          "cell": 13,
          "value": 0
        },
        {
          "kind": "clue",
          "cell": 14,
          "value": 1
        }
      ],
      "liar": true
    },
    "supported": false
  },
  {
    "id": "normal:L:5x5/[L]5x5-10-12550@r14",
    "count": 48,
    "chain": [
      "l.count-source",
      "bool.unique-intersection"
    ],
    "input": {
      "N": 5,
      "rows": [
        "104F.",
        "03FF.",
        "F55F2",
        "F?F4.",
        "2321."
      ],
      "target": {
        "cell": 4,
        "value": 1
      },
      "evidence": [
        {
          "kind": "clue",
          "cell": 14,
          "value": 2
        },
        {
          "kind": "total",
          "value": 10
        }
      ],
      "liar": true,
      "total": 10
    },
    "supported": true
  },
  {
    "id": "normal:L:5x5/[L]5x5-10-7415@r6",
    "count": 32,
    "chain": [
      "l.count-source",
      "l.count-source",
      "remainder",
      "bool.unique-intersection"
    ],
    "input": {
      "N": 5,
      "rows": [
        ".203.",
        "F....",
        "F64..",
        "4F.4.",
        "?F..."
      ],
      "target": {
        "cell": 8,
        "value": 0
      },
      "evidence": [
        {
          "kind": "clue",
          "cell": 2,
          "value": 0
        },
        {
          "kind": "clue",
          "cell": 11,
          "value": 6
        }
      ],
      "liar": true
    },
    "supported": true
  },
  {
    "id": "normal:L:5x5/[L]5x5-10-12550@r2",
    "count": 19,
    "chain": [
      "group-parity.combine",
      "group-parity.tight",
      "l.count-source",
      "bool.unique-intersection"
    ],
    "input": {
      "N": 5,
      "rows": [
        "104F.",
        ".....",
        "....2",
        "...4.",
        ".321."
      ],
      "target": {
        "cell": 5,
        "value": 0
      },
      "evidence": [
        {
          "kind": "clue",
          "cell": 0,
          "value": 1
        },
        {
          "kind": "clue",
          "cell": 1,
          "value": 0
        }
      ],
      "liar": true
    },
    "supported": false
  },
  {
    "id": "normal:L:5x5/[L]5x5-10-12550@r0",
    "count": 12,
    "chain": [
      "l.count-source",
      "l.count-source",
      "count.source",
      "bool.count-implication",
      "count.remainder",
      "bool.cover"
    ],
    "input": {
      "N": 5,
      "rows": [
        ".04..",
        ".....",
        "....2",
        "...4.",
        ".321."
      ],
      "target": {
        "cell": 0,
        "value": 0
      },
      "evidence": [
        {
          "kind": "clue",
          "cell": 1,
          "value": 0
        },
        {
          "kind": "clue",
          "cell": 2,
          "value": 4
        }
      ],
      "liar": true
    },
    "supported": false
  },
  {
    "id": "normal:L:5x5/[L]5x5-10-7068@r6",
    "count": 11,
    "chain": [
      "l.count-source",
      "group-parity.combine",
      "count.project",
      "group-parity.tight",
      "bool.count-implication",
      "bool.cover"
    ],
    "input": {
      "N": 5,
      "rows": [
        "...41",
        "...FF",
        "...F5",
        ".1F..",
        "1.310"
      ],
      "target": {
        "cell": 15,
        "value": 0
      },
      "evidence": [
        {
          "kind": "clue",
          "cell": 16,
          "value": 1
        },
        {
          "kind": "clue",
          "cell": 20,
          "value": 1
        }
      ],
      "liar": true
    },
    "supported": false
  },
  {
    "id": "normal:L:5x5/[L]5x5-10-8898@r11",
    "count": 11,
    "chain": [
      "source",
      "l.count-source",
      "remainder"
    ],
    "input": {
      "N": 5,
      "rows": [
        "2??41",
        "..FFF",
        "243..",
        "02F..",
        "F2F42"
      ],
      "target": {
        "cell": 5,
        "value": 1
      },
      "evidence": [
        {
          "kind": "clue",
          "cell": 12,
          "value": 3
        },
        {
          "kind": "total",
          "value": 10
        }
      ],
      "liar": true,
      "total": 10
    },
    "supported": true
  },
  {
    "id": "normal:L:5x5/[L]5x5-10-9716@r14",
    "count": 10,
    "chain": [
      "l.count-source",
      "source",
      "source",
      "partition-tight"
    ],
    "input": {
      "N": 5,
      "rows": [
        ".....",
        "FF23?",
        "5F?1F",
        "F34F2",
        "021F1"
      ],
      "target": {
        "cell": 0,
        "value": 1
      },
      "evidence": [
        {
          "kind": "clue",
          "cell": 7,
          "value": 2
        },
        {
          "kind": "total",
          "value": 10
        }
      ],
      "liar": true,
      "total": 10
    },
    "supported": true
  },
  {
    "id": "normal:L:5x5/[L]5x5-10-10185@r4",
    "count": 6,
    "chain": [
      "l.count-source",
      "l.count-source",
      "remainder",
      "reduce-known",
      "remainder"
    ],
    "input": {
      "N": 5,
      "rows": [
        "0..11",
        ".....",
        "...51",
        "?..?0",
        ".?.F2"
      ],
      "target": {
        "cell": 2,
        "value": 0
      },
      "evidence": [
        {
          "kind": "clue",
          "cell": 3,
          "value": 1
        },
        {
          "kind": "clue",
          "cell": 13,
          "value": 5
        }
      ],
      "liar": true
    },
    "supported": true
  },
  {
    "id": "normal:L:5x5/[L]5x5-10-9716@r6",
    "count": 5,
    "chain": [
      "l.count-source",
      "l.count-source",
      "bool.count-implication",
      "count.source",
      "count.remainder",
      "bool.cover"
    ],
    "input": {
      "N": 5,
      "rows": [
        ".....",
        "..23.",
        "...1F",
        "F34.2",
        "021.1"
      ],
      "target": {
        "cell": 9,
        "value": 0
      },
      "evidence": [
        {
          "kind": "clue",
          "cell": 13,
          "value": 1
        },
        {
          "kind": "clue",
          "cell": 17,
          "value": 4
        }
      ],
      "liar": true
    },
    "supported": false
  },
  {
    "id": "normal:L:5x5/[L]5x5-10-10533@r14",
    "count": 5,
    "chain": [
      "source",
      "l.count-source",
      "remainder",
      "group-parity.combine",
      "group-parity.tight",
      "bool.unique-intersection"
    ],
    "input": {
      "N": 5,
      "rows": [
        "0F31F",
        "235F5",
        "21FFF",
        "..??.",
        "221.."
      ],
      "target": {
        "cell": 16,
        "value": 1
      },
      "evidence": [
        {
          "kind": "clue",
          "cell": 22,
          "value": 1
        },
        {
          "kind": "total",
          "value": 10
        }
      ],
      "liar": true,
      "total": 10
    },
    "supported": false
  },
  {
    "id": "normal:L:5x5/[L]5x5-10-12142@r1",
    "count": 5,
    "chain": [
      "l.count-source",
      "l.count-source",
      "count.source",
      "remainder",
      "remainder"
    ],
    "input": {
      "N": 5,
      "rows": [
        "F....",
        "5.1..",
        ".....",
        ".....",
        "...4."
      ],
      "target": {
        "cell": 2,
        "value": 0
      },
      "evidence": [
        {
          "kind": "clue",
          "cell": 5,
          "value": 5
        },
        {
          "kind": "clue",
          "cell": 7,
          "value": 1
        }
      ],
      "liar": true
    },
    "supported": true
  },
  {
    "id": "normal:L:5x5/[L]5x5-10-12439@r9",
    "count": 2,
    "chain": [
      "l.count-source",
      "l.count-source",
      "remainder",
      "count-fill"
    ],
    "input": {
      "N": 5,
      "rows": [
        "F2...",
        ".5.FF",
        ".3234",
        "FF.3F",
        "14.3."
      ],
      "target": {
        "cell": 2,
        "value": 1
      },
      "evidence": [
        {
          "kind": "clue",
          "cell": 6,
          "value": 5
        },
        {
          "kind": "clue",
          "cell": 11,
          "value": 3
        }
      ],
      "liar": true
    },
    "supported": true
  },
  {
    "id": "normal:L:5x5/[L]5x5-10-12588@r10",
    "count": 2,
    "chain": [
      "l.count-source",
      "l.count-source",
      "group-parity.combine",
      "remainder",
      "group-parity.tight",
      "bool.unique-intersection"
    ],
    "input": {
      "N": 5,
      "rows": [
        ".....",
        ".F6..",
        "..312",
        ".3F0?",
        ".2001"
      ],
      "target": {
        "cell": 8,
        "value": 1
      },
      "evidence": [
        {
          "kind": "clue",
          "cell": 7,
          "value": 6
        },
        {
          "kind": "clue",
          "cell": 12,
          "value": 3
        }
      ],
      "liar": true
    },
    "supported": false
  },
  {
    "id": "normal:L:5x5/[L]5x5-10-7497@r0",
    "count": 2,
    "chain": [
      "l.count-source",
      "l.count-source",
      "remainder",
      "group-parity.combine",
      "group-parity.tight",
      "bool.unique-intersection"
    ],
    "input": {
      "N": 5,
      "rows": [
        "1.2..",
        ".554.",
        ".....",
        ".....",
        "..?11"
      ],
      "target": {
        "cell": 1,
        "value": 1
      },
      "evidence": [
        {
          "kind": "clue",
          "cell": 0,
          "value": 1
        },
        {
          "kind": "clue",
          "cell": 6,
          "value": 5
        }
      ],
      "liar": true
    },
    "supported": false
  },
  {
    "id": "normal:L:5x5/[L]5x5-10-7786@r2",
    "count": 1,
    "chain": [
      "l.count-source",
      "remainder",
      "l.count-source",
      "group-parity.combine",
      "group-parity.tight",
      "count-fill"
    ],
    "input": {
      "N": 5,
      "rows": [
        "FF.?.",
        "37...",
        ".....",
        ".2...",
        "2..0."
      ],
      "target": {
        "cell": 10,
        "value": 1
      },
      "evidence": [
        {
          "kind": "clue",
          "cell": 5,
          "value": 3
        },
        {
          "kind": "clue",
          "cell": 6,
          "value": 7
        }
      ],
      "liar": true
    },
    "supported": false
  },
  {
    "id": "normal:L:5x5/[L]5x5-10-8938@r8",
    "count": 1,
    "chain": [
      "l.count-source",
      "group-parity.combine",
      "count.source",
      "group-parity.tight",
      "bool.unique-intersection"
    ],
    "input": {
      "N": 5,
      "rows": [
        ".....",
        "??...",
        "4FF11",
        "FF5.2",
        "331.2"
      ],
      "target": {
        "cell": 7,
        "value": 1
      },
      "evidence": [
        {
          "kind": "clue",
          "cell": 13,
          "value": 1
        },
        {
          "kind": "clue",
          "cell": 14,
          "value": 1
        }
      ],
      "liar": true
    },
    "supported": false
  },
  {
    "id": "normal:L:5x5/[L]5x5-10-10754@r3",
    "promotion": "mine-group",
    "chain": [
      "l.count-source",
      "count-fill"
    ],
    "input": {
      "N": 5,
      "rows": [
        "0...2",
        "3..40",
        "..401",
        ".....",
        "....."
      ],
      "target": {
        "cell": 2,
        "value": 1
      },
      "evidence": [
        {
          "kind": "clue",
          "cell": 8,
          "value": 4
        }
      ],
      "liar": true
    },
    "supported": true
  },
  {
    "id": "normal:L:5x5/[L]5x5-10-10754@r6",
    "promotion": "safe-group",
    "chain": [
      "l.count-source",
      "count-fill"
    ],
    "input": {
      "N": 5,
      "rows": [
        "0.FF2",
        "3.F40",
        "..401",
        ".....",
        "....."
      ],
      "target": {
        "cell": 17,
        "value": 0
      },
      "evidence": [
        {
          "kind": "clue",
          "cell": 13,
          "value": 0
        }
      ],
      "liar": true
    },
    "supported": true
  },
  {
    "id": "normal:L:5x5/[L]5x5-10-9004@r0",
    "unsupported": "non-simple-remainder",
    "chain": [
      "l.count-source",
      "l.count-source",
      "remainder"
    ],
    "input": {
      "N": 5,
      "rows": [
        ".5...",
        ".....",
        "...13",
        ".....",
        "..2.3"
      ],
      "target": {
        "cell": 7,
        "value": 0
      },
      "evidence": [
        {
          "kind": "clue",
          "cell": 13,
          "value": 1
        },
        {
          "kind": "clue",
          "cell": 14,
          "value": 3
        }
      ],
      "liar": true
    },
    "supported": false
  }
];
