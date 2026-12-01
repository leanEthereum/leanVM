# Defence: wave 8, track B2c batch 8 (verify_bus_balance's claims with no abort)

- Worktree `/home/devops/leanEthereum/leanVM-t7`, branch `formal/rv64mc-boolb-b2c8`.
- Base `adeba5692`. Head `854144980`. Diff `adeba5692..854144980` (one commit, `feat(formal): rv64mc verify_bus_balance's claims with no abort (wave 8 track B2c batch 8)`).
- Paths relative to `formal/rv64mc/`. 30 new Lean files in `Rv64mc/Proof/Bus/BusBalBC/` (5471 lines), `Rv64mc/Table/BoolB2c8.lean`; `README.md`, `notes/total-status.md` (+1 row), `notes/walk-obligations.md` (+1 bullet). No existing Lean file touched.

## The new post conjunct (exact)

```lean
def PostCl (_env : Env) (regs : Reg → Word) (m m' : MachineState) : Prop :=
  m'.getMem (regs .x10) ≠ 18446744073709551615#64 →
    ClaimsV m m' (regs .x10) (regs .x11) ∧
      (PlFit m m' (regs .x11) → (vecLen m' (regs .x10)).toNat ≤ 4 ∧ ∀ j, j < (vecLen m' (regs .x10)).toNat →
        ClaimOk (vecPtr m' (regs .x10) + BitVec.ofNat 64 (48 * j)) (regs .x11) m')
```

`ClaimsV m M a la`: `vecLen M a = 4`, `vecPtr M a + 192 < 2^64`, and claim `j < 4` has column word `ofNat j` (`c + 24`) and point length word `clLog m la j` (`c + 16`): the entry `Layout`'s `log_memory` word (`la + 152`) for `j < 3`, `log_bytecode` (`la + 160`) for `j = 3` (Rust `bus.rs`: columns `MEMORY_0, MEMORY_1, MEMORY_FINAL_COUNTERS, BYTECODE_FINAL_COUNTERS` at `memory_low`, `memory_low`, `memory_low`, `bytecode_low`). `PlFit m M la`: placements count (`la + 112`) above `3`, and each of the placements `0` to `3` (`la + 104`, 24 bytes each) off the stack (tag bit clear) or of `variables` at most `stack_log` (`la + 168`) and equal to `clLog m la j`. `PostBC := BusBalBX.PostBX ∧ PostCl`, `specBC := HoldsT env p i need (PreB env) (PostBC env) Out`.

## Decisions

### D1. ClaimOk under `PlFit`, not in a new precondition
- **What.** The post gives the words unconditionally (`ClaimsV`) and `ClaimOk` under `PlFit` at the return's memory (`claimsOk_of`, proved in `Defs`).
- **Why.** `ClaimOk` reads the `Layout`'s placements, which `PreB`'s `Spec.Bus.LayoutAt` does not cover (b2c7's finding). Putting `PlFit` in the precondition would change `PreB` (the brief keeps the contract's pre and budget); as an implication in the post, `walk` discharges it where it holds `BuiltLayoutAt`. The brief's "each `ClaimOk`" is met under this premise.
- **Claims.** `claimsOk_of : ClaimsV m M a la → PlFit m M la → len ≤ 4 ∧ ∀ j < len, ClaimOk …`; `col24` (`ofNat j <<< 4 + ofNat j <<< 3 = ofNat (24 j)` for `j < 4`, `interval_cases; decide`) matches `OnStackBL.plAt`.

### D2. The join parameter (`Defs`)
- **What.** `ClaimW top M a`: `a` in the claims' header `[sp + 0x1f8, + 24)` or in its buffer (`48 * len` from the header's pointer). `KeepJ top J := ∀ M M', J M → (∀ a, ClaimW top M a → M'.getMem a = M.getMem a) → J M'`. `PartBG`, `PartCG`: for every `J` with `KeepJ top J`, `PartB`/`PartC` with each join `∧ J M` (part C ending at `BusBalBX.OInvBX`). One carrying lemma, `keepJ_low` (agreement below `N`, where `ClLow top M N` bounds the buffer, plus `FR` of the header range). This contract instantiates `J := JCl m (regs .x11) top` (`keepJ_JCl`).
- **Why.** The claims' words are not in any existing join after pc 532 (`LInv`'s snapshot is an existential, b2c7's finding), and statements cannot change, so every step from 532 to 1686 that changes memory is re-run with `J` added. Making it generic (R1-4 of the b2c7 review) means a later contract of 48 reusing these parts writes only part A's and part D's pieces. `PartBG`/`PartCG` drop the epilogue's continuation, which the old parts never read.
- **Lifting with no run.** Inside a side, the head's steps after `t1eB` are parametric in the side's start `M1` and carry `BodyK` (the heap below `NEXT M1` kept), so they carry `J M1` without re-running (`CH2.side_eB` is the old chain at a fixed `M1`), and `sdG` derives `J M` from `J M1` (`CH1.j_bodyK`). The block loop and tail joins carry `DMem`, whose snapshot is existential, so those steps are re-run (`CB1` to `CB9`, `CT1` to `CT3`).

### D3. The error paths over the `Err` tag
`ErrStmtG`: the ten paths end at `FInvB ∧ sret = Err` (`DErr.errG`, `BusBalBX/Err.lean` with the vacuous `PostXX` replaced by the tag equation, the same `tag_rd`). `errCont_of` gives the error continuation for any join that `FInvB` and the tag imply; `totalBC` uses it for `FInvBC` (both `PostXX` and `PostCl` vacuous). Later contracts reuse `errG` unchanged.

### D4. Part A (`ADefs`, `ACl1` to `ACl2e`, `A`)
`bl_okB`, `gk_okB`, `sc_okB` reused; `cl1_okC` .. `pe_okC` carry `ClP n` (the first `n` claims at the buffer) and `ClT j` (the closure's temporary at `sp + 0x2c8`) to `C2InvB ∧ JCl` at 532. Two sealed wrappers `TmPostC`, `CcPostC` add the column and length words that `TmPostB`, `CcPostB` drop, from `TryMapT.PostT`'s `ClaimT` and `ColumnClaimT.ClaimPostT`; `From` and `grow_one` copies are read byte by byte (`word_copy`, `claimV_copy`, `clP_grown`). The pushes' store chains are named (`St3`, `St4`) with one read lemma each, to stay within the default heartbeats. `partAC` has exactly `partA`'s hypotheses.

### D5. Part D (`DOk`)
`okBC` is `okBX` with `JCl` hidden; `ClaimsV` moves from the frame header to `sret + 0` (`claimsV_copy`, `ok_clPtr`, `ok_clLen`); the buffer is below `NEXT`, so `BusBalT.ok_lo` keeps it. `ok_ptC`, `ok_totC` restate `BusBalBX.ok_pt`, `ok_tot` word for word to avoid importing `BusBalBX.Total` (a duplicate of two short lemmas; can be dropped for the import).

### D6. Budget and satisfiability
Unchanged: `bbB = 850000000 < 2^30` (`BusBalB.bbB_lt`, pinned again in `BoolB2c8`); precondition `PreB`, so batch 6's satisfiability argument holds; part of `walk`'s `Fits` as before (B3d's `wB`).

## New `Pre` conjuncts
None (`PreB`). `sites2.py verifyBusBalance`: one site, `Verifier/Walk` 133 (as in b2c7).

## New `Post` conjuncts: which caller uses each
`PostCl`: `walk`'s `P48B` for `I138B`'s `BusX` conjunct `ClaimsFit (vecPtr M a) la (vecLen M a).toNat 4 M` (`a = slot top = a0`, `la = lay top = a1`), with `PlFit` owed by `walk` (`notes/walk-obligations.md`, new bullet). `ClaimsV` is there for a later functional use.

## Evidence

```
export LEAN_SLOTS=16 LEAN_SLOT_NOSCOPE=1 LEAN_SLOT_MIN_FREE=24 LEAN_SLOT_DIR=/tmp/rv64mc-lean-slots
timeout 3700 campaign/scripts/lean-slot.sh --timeout 3600 lake build <all 30 Rv64mc.Proof.Bus.BusBalBC.* modules> \
  Rv64mc.Table.BoolB2c8 > runW8b2c8/final.log 2>&1; echo rc=$?
rc=0
Build completed successfully (7512 jobs).
```

- Warnings in `final.log`: none from the new modules (only the existing `Field/Reverse`, `ESumBlockT` notes).
- Each sub-agent also checked each file with `lean-check.sh` (warnings as errors), rc 0; logs in `runW8b2c8/{A,B,C1,C2}/`.
- `grep -nE "sorry|admit|native_decide|bv_decide|implemented_by|^axiom|maxHeartbeats"` over the new files: empty. No heartbeat raise.
- Lines at most 120 characters, no en or em dash (Python check over the new files and the added notes lines).
- Axioms pinned `[propext, Classical.choice, Quot.sound]` on every run theorem, `partAC`, `partBG`, `bloopG`, `partCG`, `errG`, `okBC`, `finBC`, `totalBC`, `withinC`, and the `Table` theorems `partAIC`, `partBIG`, `partCIG`, `verifyBusBalanceBC`, `verifyBusBalanceWC`, plus `bbB_lt`; `keepJ_low` `[propext, Quot.sound]`.

## Not done
- `PlFit` at `walk` (the Model lemma that `buildLayoutRust` places columns `0` to `3` with `log_memory`/`log_bytecode` variables at most `stack_log`): recorded in `notes/walk-obligations.md`, not proved.
- No `walk` work.
- The batch was done in one commit with four parallel sub-agents; no separate adversarial review run.

## Where to look hardest
1. `Defs.keepJ_JCl` and `KeepJ`: that `JCl` reads only header words `+ 8`, `+ 16` and buffer words `c + 16`, `c + 24` for `c < 4` claims, and that `ClaimW`'s `InRange` (in `toNat`) covers them without wrap (`ptr + 192 < 2^64` carried in `ClaimsV`).
2. `CB6.keepJ_x` (the forms' pieces at or above the snapshot's `NEXT`, the header off the writes) and `CT1.j_push` (the totals' buffer at or above `NEXT M0`).
3. `ACl2b.St3`, `ACl2d.St4`: the named store chains must unify with the executor's goal; their fixed values at `+ 112`/`+ 120` and `+ 160`/`+ 168` are the temporary's words.
4. `CH2.headG_ok`: `J M1` taken from `t1eG` and passed to `sdG` explicitly, and `CH1.j_bodyK`'s use of `BodyK`'s heap keep.
5. `DOk.okBC`: the result's header `sret + 0, 8, 16` as copies of `sp + 0x1f8, 0x200, 0x208`.

## Coordinator note (review R1)

Clean; squash-merged. `ClaimW` covers the claims' header and 48-byte records, not their points' buffers, so the parts are reusable by any later no-abort contract about those words, not by a functional one about point elements. 33 new files in `BusBalBC` (5471 lines). `ok_ptC`/`ok_totC` duplicate `BusBalBX`'s; `PartCG`'s `ErrCont` is unused.
