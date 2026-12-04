You fix track T's merkle cut predicates after review round 1, for round 2. No proofs; `MerkleC` unchanged.

**Read first.** `formal/rv64mc/campaign/faithful/WFcommon.md` (binding); the review `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/review-wt4-merkle-cuts.md` in full, with its scratch driver `wt3_adv.py` and logs in the same directory; `campaign/briefs/brief-merkle-cuts.md` (round 1's brief: rules, builds, deliverables); `Rv64mcFaithful/ProofF/Transcript/Merkle/Defs.lean`, `contract-fuzz/contracts/t3mk.py`, `contract-fuzz/wt3_merkle.py`, `liveness_merkle.*`, and the defence section "Merkle's cut predicates" in `campaign/faithful/wt4-defence.md`.

**Where, rules.** Worktree `/home/devops/leanEthereum/leanVM-t7`, branch `formal/rv64mc-faithful-wt4` (checked out; do not switch; leave `campaign/faithful/wip/` and any `Transcript/Sumcheck` files alone). Do NOT commit. No nested sub-agents. Every Lean command through `campaign/scripts/lean-slot.sh` with a timeout (`LEAN_SLOTS=12 LEAN_SLOT_MIN_FREE=40 LEAN_SLOT_NOSCOPE=1`), check every rc; `python3 -I`; wait on PIDs, never `pgrep -f` loops; leave nothing running.

**Fixes** (the review's ids):
- B1: add `DigestAtH M (X.regs .x12) X.root` to `Loop` (so `PathAt`, `SibAt`, `Chk'`, `Chk`), its twin check in `t3mk.loop`, and correct the docstring claim at `Defs.lean:59`. Then audit every other input region a later load or callee reads (queries, the transcript's proof and blocks, the leaves) for the same gap: restated at each cut before its read, or apart by `Pre` from everything written in between; say which for each.
- M1: fold the review's ten adversarial placements (`wt3_adv.py`, `PL=mix`) into `wt3_merkle.py`; run at least 3000 cases; commit-ready log; name it in the defence.
- m1: add the `Ck` off-by-one and the `Chk` node mutations (and the review's `Tr` and `Coll` ones if cheap) to `t3mk.py`; run each, logs.
- m2: add `X.n = X.qs.length` to `Coll`, with its twin.
- m3: take track L's `liveness.py` whole from faithful (`git show 284e5b94af:formal/rv64mc/campaign/faithful/contract-fuzz/liveness.py`), keep no local edit; rerun merkle's and next_scalars' liveness with its `--ret` (and `--arity` if still needed), drop the `325 x10,x11` dead entry; both `gaps: 0`; rewrite both logs (command and output).
- m4: shape `Ret` so each exit's part can prove `ErrSlot` in a lemma of its own (rule 18); say how in the defence.
- m5: the review's "thirteen saves" fix (read it there).
Update the map and the defence section (what changed, evidence with commands and last lines). Rebuild `Rv64mcFaithful.ProofF.Transcript.Merkle.Defs` rc 0; rerun the fixtures capture (as round 1, 0 cut failures).

**Report:** per finding what changed; the region audit; commands with last lines and rc; files touched.
