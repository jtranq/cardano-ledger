# Experimental commitments

A pool inclusion proof is only useful if the client already trusts its root. This package explores the cost of computing a single block commitment to transaction IDs, unspent outputs and active pool stake. It runs outside the ledger rules. Cardano headers do not authenticate these roots.

The [research repository](https://github.com/jtranq/cardano-consensus-commitments) specifies the encoding, pins the replay inputs and describes how to run the benchmark. Include this directory as a local package in the matching consensus checkout. Run `cabal test cardano-commitment-poc:commitment-tests` there.

`commitment-index` reads the pinned v1 in-memory snapshot tables directly to measure the heap used by the index alone. It assumes a checked fixture and skips ledger decoding. Use `db-analyser` for the full replay.
