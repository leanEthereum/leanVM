You apply the proof review's fixes to track T's two concats (`Rv64mcFaithful/ProofF/Runtime/ConcatSlice/`, `ConcatVec/`, `VecPost.lean`), at the faithful image already; no statement changes.

**Where, rules, builds.** Worktree `/home/devops/leanEthereum/leanVM-t7`, branch `formal/rv64mc-faithful-wt4` (checked out; do not switch). Lean project `formal/rv64mc`. Read `formal/rv64mc/campaign/faithful/WFcommon.md` (binding: sections 6, 7, 8, 12, rule 18) and the review `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/review-wt4-concats.md` in full. Do NOT commit, never push, never change git config. No nested sub-agents. No `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`. Every Lean command through the slot script with a timeout, from `formal/rv64mc`: `LEAN_SLOTS=12 LEAN_SLOT_MIN_FREE=40 LEAN_SLOT_NOSCOPE=1 campaign/scripts/lean-slot.sh --timeout 3600 lake build <targets>; echo rc=$?`; check every rc. Wait on PIDs, never `pgrep -f` loops; leave nothing running. Do not edit `Layout/` (track L's) nor the `Transcript/NextScalars*` files.

**Fixes** (the review's ids):
- M1: one `Stg` core and one set of `Fx`/`StepW`/live-block lemmas shared by `ConcatSlice` and `ConcatVec` (no copy between them). The lemmas track L also has (`flatten_take_succ` generic over the element type, `live_bound`, `not_stepW_above`, `not_stepW_live`, `not_stepW_in` stated over their real hypotheses as the review's item 2 says, and `memP_ok` in its `hstk` form) go in a NEW module `Rv64mcFaithful/ProofF/Shared/Lemmas/Concat.lean` (you may add it; the lead approves this one Shared addition). Do not delete L's copies; list them (file and line) in your report for the lead's dedup at merge.
- m1: use `Shared/Lemmas/Store.lean`'s `shl4`; one shared `shl4_eq`.
- m2: merge `elist_copy` with `Shared/Lemmas/Store.lean`'s `copy_elems` (use it rather than restate).
- m3: one lemma `allocP (eB * N) = alignSize (16 * N)`, used in both `Entry`s.
- m6 (code part): the two lines over 120 characters (`ConcatVec/Copy.lean:30`, `Exit.lean:102`).
Keep every declaration under the default heartbeat limit if possible; any raise must be measured and about 1.5x, with a reason comment and no number.

**Final check.** `lake build Rv64mcFaithful.ProofF.Runtime.ConcatSlice.ConcatSliceImage Rv64mcFaithful.ProofF.Runtime.ConcatVec.ConcatVecImage Rv64mcFaithful.ProofF.Shared.Lemmas.Concat` rc 0, axiom pins passing; then `#count_heartbeats in` (scratch copy, `set_option Elab.async false`) for the top ten declarations.

**Report:** per fix what changed; the Shared module's lemma list with signatures; L's duplicate copies (file:line) for the lead; heartbeat table; build command and rc; pins.
