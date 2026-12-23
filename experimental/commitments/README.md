# Experimental commitments

A pool inclusion proof is only useful if the client already trusts its root. This package explores the cost of computing a single block commitment to transaction IDs, unspent outputs and active pool stake. It runs outside the ledger rules. Cardano headers do not authenticate these roots.

The [research repository](https://github.com/jtranq/cardano-consensus-commitments) specifies the encoding, pins the replay inputs and describes how to run the benchmark. Include this directory as a local package in the matching consensus checkout. Run `cabal test cardano-commitment-poc:commitment-tests` there.

`commitment-index` reads the pinned v1 in-memory snapshot tables directly to measure the heap used by the index alone. It assumes a checked fixture and skips ledger decoding. Use `db-analyser` for the full replay.

Use `commitment-index TABLES TRACE CSV +RTS -T -A32m` to time only the updates. Supply the trace from the same snapshot at slot `205977556`. The benchmark advances through 12,511 blocks. It measures the following 1,024 blocks five times starting at the same immutable root. It emits one row per block with the pass number, slot, elapsed nanoseconds and resulting UTxO root. Compare every row with the audited replay. Use only local fixture files.
