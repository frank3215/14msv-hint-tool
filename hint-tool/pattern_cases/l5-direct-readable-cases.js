'use strict';
// Portable minimal-evidence inputs for the direct [L] source chain (no DATA paths).
// Each fixture is fed unchanged to the public P.proveHint entry; no proof is stored.
module.exports = [
  {
    "id": "normal:L:5x5/[L]5x5-10-12550@r0",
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
    "promotion": null,
    "expect": {
      "chain": [
        "l.count-source",
        "l.count-source",
        "remainder",
        "bool.unique-intersection"
      ],
      "cards": 4,
      "targetValue": 0
    }
  },
  {
    "id": "normal:L:5x5/[L]5x5-10-9716@r6",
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
    "promotion": "flag-subtraction",
    "expect": {
      "chain": [
        "l.count-source",
        "l.count-source",
        "remainder",
        "bool.unique-intersection"
      ],
      "cards": 4,
      "targetValue": 0
    }
  },
  {
    "id": "normal:L:5x5/[L]5x5-10-10779@r5",
    "input": {
      "N": 5,
      "rows": [
        "?.2..",
        "..0..",
        ".65..",
        "...FF",
        "3..F4"
      ],
      "target": {
        "cell": 1,
        "value": 0
      },
      "evidence": [
        {
          "kind": "clue",
          "cell": 7,
          "value": 0
        },
        {
          "kind": "clue",
          "cell": 12,
          "value": 5
        }
      ],
      "liar": true
    },
    "promotion": "two-readings",
    "expect": {
      "chain": [
        "l.count-source",
        "l.count-source",
        "remainder",
        "bool.unique-intersection"
      ],
      "cards": 4,
      "targetValue": 0
    }
  }
];
