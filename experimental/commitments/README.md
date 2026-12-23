# Experimental commitments

A pool inclusion proof is only useful if the client already trusts its root. This package explores the cost of computing a single block commitment to transaction IDs, unspent outputs and active pool stake. It runs outside the ledger rules. Cardano headers do not authenticate these roots.

The [research repository](https://github.com/jtranq/cardano-consensus-commitments) specifies the encoding, pins the replay inputs and describes how to run the benchmark. Include this directory as a local package in the matching consensus checkout. Run `cabal test cardano-commitment-poc:commitment-tests` there.

`commitment-index` reads the pinned v1 in-memory snapshot tables directly to measure the heap used by the index alone. It assumes a checked fixture and skips ledger decoding. Use `db-analyser` for the full replay.

Use `commitment-index TABLES TRACE CSV +RTS -T -A32m` to time only the updates. Supply the trace from the same snapshot at slot `205977556`. The benchmark advances through 12,511 blocks. It measures the following 1,024 blocks five times starting at the same immutable root. It emits one row per block with the pass number, slot, elapsed nanoseconds and resulting UTxO root. Compare every row with the audited replay. Use only local fixture files.

Append `SCRATCH-DIR direct` or `SCRATCH-DIR buffered` before the RTS flags to move bucket bodies to a temporary file. Both modes keep the branch hashes and offsets in memory. Both build and advance the checkpoint using direct writes. The buffered run then holds changed buckets for one 1,024-block window. It computes every intermediate root and writes only the final changed buckets. Include `finish_ns` when comparing runtimes. The extra untimed pass measures the heap with the starting and ending versions both live.

The file has one writer and grows by appending new bucket versions. It is deleted when the benchmark exits normally. The code checks a bucket against its cached hash on read. An abandoned update can leave unreachable data. This experiment has no compaction, recovery or durability guarantee. The caller is responsible for bounding staged data and the lifetime of older versions.

## Persistent replay

`Cardano.Ledger.Commitment.Storage` keeps the latest two published checkpoints in a dedicated POSIX directory. Each records the network magic, slot, block hash, UTxO root, data file number and committed length. The manifest starts with `CCS1`. Its offset table contains a big-endian 64-bit byte offset and a 32-bit record count for each of the 262,144 prefixes. The final BLAKE2b-256 digest covers the preceding bytes. The checksum detects damage. Only the caller can supply a trusted chain point and root.

A single writer appends changed buckets. It syncs the data and temporary manifest before replacing the older manifest by rename and syncing the directory. Reopening rehashes the reachable records and checks the supplied root. Unpublished tails are ignored. If a write fails, close the store before trying to recover. If neither checkpoint matches, rebuild from the ledger. The index cannot reconstruct ledger state.

`checkpoint` copies the entire live set once stale bytes exceed the supplied threshold. `incrementalCheckpoint` instead starts copying a frozen version. Each subsequent call to `stage` copies one of 512 prefix ranges. At the next checkpoint after the copy completes the writer reconciles changed subtrees and publishes the new offsets. A crash can discard a partially copied file. Up to three data files may coexist during a switch. An older file is removed only when neither published checkpoint needs it.

These are replay experiments. Call operations sequentially and use a local filesystem. The stale threshold triggers work and can be exceeded while a copy is running. It is not a hard disk limit. Tests include an abrupt child-process exit, corrupt data, rollback across compaction and edits during a copy. They do not exercise power loss or a failing filesystem.
