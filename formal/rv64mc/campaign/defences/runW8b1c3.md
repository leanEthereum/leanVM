# Defence: wave 8, track B1c (MainSpecB: transcript), batch 3

- Worktree `/home/devops/leanEthereum/leanVM-t8`, branch `formal/rv64mc-boolb-b1c3`.
- Base `bbe77e9f3`. Head `d0555dc50`.
- Commits (oldest first):
  - `c06366b58` feat(formal): rv64mc's next_scalars with its Ok length at most the count (NextScalarsB.specBL)
  - `c1cc14e01` feat(formal): rv64mc's Transcript::sumcheck_round_poly with no abort under a heap budget
  - `14463fe7d` feat(formal): rv64mc's verifier::transcript::sumcheck with no abort under a heap budget
  - `8a72d9ac4` chore(formal): rv64mc's ScalarsIterB.tail at 600000 and NextScalarsB.loop at 800000 heartbeats
  - `2df4bd6bd` feat(formal): rv64mc's sumcheck promises no ground challenge waiting unless Err (SumcheckB.PostB)
  - `d0555dc50` docs(formal): rv64mc's B1c batch 3 no-abort rows and README

Paths are relative to `formal/rv64mc/`.

## Summary

All three items of the list are done.

| # | function | proof | budget (`Fits`) | `Table` theorems (`Table/BoolB1c4.lean`) |
| --- | --- | --- | --- | --- |
| 44 | `Transcript::next_scalars`, a third contract | `Proof/Transcript/NextScalarsB.totalL` (`specBL`) | `nsBudget`, unchanged | `nextScalarsBL`, `nextScalarsWL` |
| 107 | `Transcript::sumcheck_round_poly` | `Proof/Transcript/SumcheckRoundPolyB.total` (parts in `SumcheckRoundPolyB/Parts.lean`) | `srpBudget = ns c + 144 c + 583`, `ns c = 71 + (48 c + 151) c` | `sumcheckRoundPolyB`, `sumcheckRoundPolyW` |
| 85 | `verifier::transcript::sumcheck` | `Proof/Transcript/SumcheckB.total` (parts in `SumcheckB/Parts.lean`) | `scBudget = 16 n + 7 + n S`, `S = srpS count` | `sumcheckB`, `sumcheckW` |
| 35, 25, 108 | `E::sum` (copied), `E::mul`, `poly_eval`'s safety: `within` only | their total contracts, budget 0 | 0 | `eSumCopiedW`, `eMulW`, `polySafeW` |

Heartbeat nits (item 3): `ScalarsIterB.tail` 1000000 to 600000, `NextScalarsB.loop` 1000000 to 800000.

## Decisions

### D1. A third `next_scalars` contract with the result's length (`NextScalarsB.specBL`)

- **What.** `LenOk regs m' := m'.getMem (regs .x10) ≠ -1 → (m'.getMem (regs .x10 + 16)).toNat ≤ (regs .x12).toNat`; `PostBL := PostB ∧ LenOk`; `specBL`. `FinInvB` gains `(R .x19).toNat ≤ (regs .x12).toNat` (the length register), from `LInvB`'s `len + k = count` at the loop's exit and `0` at the first call's exit; `PostKB` gains `LenOk`. `totalL : specBL`; `total : specB` is now `totalL` with `LenOk` dropped (statement unchanged).
- **Why.** `sumcheck_round_poly`'s `concat` charges `144 (len₀ + len₁) + 544` over the two vectors' lengths, and `NextScalarsT.PostT` (`OkVec`) says nothing of the result's length, so no budget over `count` follows from the stated contracts. A second contract beside `specB` (the brief: no statement changes; a too narrow spec gets a corrected one beside it).
- **Claims.** `specB`, `PreB`, `PostB` are unchanged, so `BoolB1c3.nextScalarsB`/`W` and `ShuntScalarsB` are untouched (they build).
- **The Err branch of `fin_ok`.** With `LenOk` added, `rv_symT`'s closer left the `Err` branch's whole `Holds.post` unsplit (the `Ok` branch's `LenOk` it closed itself); a manual `refine` with `sret_spongeT`, the tag and `fun h => absurd ?_ h`, then `rv_closeT`, closes it. Raising `maxRecDepth`/`maxHeartbeats` did not change the behaviour (tried, removed in `8a72d9ac4`: commit `c06366b58` had left the two options on `fin_ok` by mistake; it needs neither).
- **Evidence.** `campaign/scripts/lean-check.sh Rv64mc/Proof/Transcript/NextScalarsB.lean` -> `time 53.84 s, peak 5794872 KB`, no message (after `8a72d9ac4`).

### D2. `sumcheck_round_poly` (107, `SumcheckRoundPolyB`)

- **What.** `PreB = SumcheckRoundPolyT.PreT ∧ Ground false ∧ StreamPlaced ∧ 2 ≤ count ∧ Fits srpBudget`, post `SumcheckRoundPolyT.PostT` (no ground state). The T proof's parts re-proved with no stop: `pro_okB`, `a_nsB`, `a_asB`, `a_mulB`, `a_catB`, `b_n1B`, `b_nsB`, `b_asB`, `b_catB`, `join_bB`, `join_cB`; `err74`, `err128`, `err132`, `ok136` reused. Invariants: `BaseB b` (`BaseM`, the tag word `0`, `NEXT ≤ NEXT₀ + b`), `HRegsB k` (the result's length `s10` plus `k` at most the count), `CInvB` (at `concat`: both headers, their lengths summing to at most the count, `NEXT ≤ NEXT₀ + ns c + 39`), `JInvB` (after `concat`: the tag), `PRegsB` (the count in `a2` after the prologue).
- **The count.** Some path: `x12 := x20 - 1` before `next_scalars` (`a_nsB`, `R .x12 = regs .x12 + (-1)`, `(..).toNat = c - 1` by `sub_toNat` from `2 ≤ c`); None path: `x20 = count` kept through `next_scalar` (callee-saved), `x12 := x20 - 2` (`b_nsB`). `nsBudget` at the call is `ns (c - 1)` or `ns (c - 2)`, at most `ns c` (`ns_mono`).
- **The budget.** `next_scalars` at most `ns c` (its `within` post), `alloc(16)`/`alloc(32)` at most `39` (`allocBudget`), `E::sum`/`E::mul` `0`, `concat` `144 (k + l) + 544` with `k` the first block's length (`1` or `2`, `lens_hdrStores`) and `l ≤ c - k` (`LenOk` read back at `sp + 0x28` = slot `+ 16`): `ns c + 39 + 144 c + 544 = srpBudget`. `cat_fit` is the arithmetic (a `calc`: plain `omega` hit `maximum recursion depth` on this goal in this toolchain, tested in isolation).
- **The tag.** Through `next_scalar` and `next_scalars` from their B posts; through `alloc`, `E::sum`, `E::mul`, `concat`, `grinding_bits` by `tag_keep` (each writes nothing of the transcript: their frames' keep facts over words below `NEXT` or above `sp`, the transcript owned); through the stores into the block and the headers by `getMem_setMem_ne` (fresh or frame addresses, apart from the transcript by `tr_words`). `grind_check` takes it at its call.
- **Why `2 ≤ count`.** The code computes `count - 2` and `count - 1` as words; a smaller count asks `next_scalars` for about `2^64` elements, which `Fits` (of the quadratic `ns`) cannot hold anyway. Rust's `count - 2` would panic in debug; the release image wraps.
- **Why no ground state after.** `grind_check` of nonzero bits ends on `absorb_nonce`, leaving `some`; its one caller (`sumcheck`) samples next.
- **maxHeartbeats.** None.
- **Evidence.** `lean-check.sh Rv64mc/Proof/Transcript/SumcheckRoundPolyB/Parts.lean` -> `time 17.16 s, peak 4835160 KB`, no message; `SumcheckRoundPolyB.lean` -> `time 3.88 s`, no message.

### D3. `sumcheck` (85, `SumcheckB`)

- **What.** `PreB = SumcheckT.PreT ∧ Ground false ∧ StreamPlaced ∧ 2 ≤ count (a4) ∧ Fits scBudget`, `PostB = SumcheckT.PostT ∧ (Ok → Ground false)`. Parts `ent_okB`, `rp_okB`, `smp_okB`, `push_okB`, `loopB`, `err_okB`, `fin_okB`; invariants `LInvB j` (`LInv`, the count in `s2`, the tag, `NEXT ≤ NEXT₀ + 16 n + 7 + j S`), `PInvB j` (after the round polynomial, `(j + 1) S`, no tag), `QInvB j` (after the sample, the tag again), `FInvB` (the tag at the final stores), `ERegsB` (the count in `a4` after the prologue).
- **The budget.** `alloc(16 n)` (`16 n + 7`), then per round `srpBudget` at `x12 = s2 = count` (`rp_fit`, `round_le`: `j < n` gives `(j + 1) S ≤ n S`); the sample and `poly_eval`'s safety keep `NEXT` (`within`, budget 0); the pushes never grow (capacity `n`, `grow_one` refuted as in the T proof).
- **The stream.** `StreamPlaced` at each round from the entry's by `StreamPlaced.frame` over `SumcheckT.out_miss` (`hSP` in `kept`).
- **`PostB`'s tag (`2df4bd6bd`).** On `Ok` the last transcript step is a sample (or nothing, `n = 0`), so the tag is `0`; the callers (`table_sumcheck`, `verify_bus_balance`, ...) read `next_scalars` or `absorb` next and need it. `err_okB`/`fin_okB` are `SumcheckT`'s returns with the extra conjunct (`tag5`: the five result stores miss the transcript).
- **Evidence.** `lean-check.sh Rv64mc/Proof/Transcript/SumcheckB.lean` -> `time 18.34 s, peak 4397112 KB`, no message; `SumcheckB/Parts.lean` -> `time 9.13 s`, no message. No heartbeat option.

### D4. `within` corollaries with nothing new to prove (`eSumCopiedW`, `eMulW`, `polySafeW`)

- **What.** `HoldsT.within` at budget 0 on `TranscriptT7b.eSumCopiedSafe`, `FieldT.eMul`, `PolyEvalSafeT.polySafe (MultilinearT6e.polyEvalOwn ..)`: their total contracts have no stop already. Lowering: `preS_lower` (`E::sum`'s slice is `Live`, so `Placed`, `InWin.lower`), `True` (`E::mul`), `OwnSliceB.lower` (`poly_eval`, as `BoolB1b.polyEvalW`).
- **Why.** The callers' heap accounting needs `NEXT` kept across these calls; `Frame` does not bound `NEXT` above.

### D5. `Table` theorems (`BoolB1c4`)

- `sumcheckRoundPolyB` over `HashT.KeccakTables env` (`hd`), `hnext`, `FieldT.ClmulTable env` (`hc`), callees `nextScalarsWL`, `BoolB1c.nextScalarW`, `BoolB1a.allocW`, `eSumCopiedW`, `eMulW`, `BoolB1b3.concatVecEW`, `TranscriptT.grindingBits`, `BoolB1c.grindCheckB`; `sumcheckB` over the same, callees `BoolB1a.allocW`, `sumcheckRoundPolyW`, `BoolB1c.sampleW`, `polySafeW`. No `hend`. Each `...W` is `HoldsT.within`. `#guard_msgs` pins `[propext, Classical.choice, Quot.sound]` on all 11 and on `NextScalarsB.totalL`, `SumcheckRoundPolyB.total`, `SumcheckB.total`.
- The callee shapes in the proof modules (`NsW`, `N1W`, `SumW`, `MulW`, `CatW`, `GcB`, `SrpW`, `SmpW`, `PolyW`) are the Table theorems' types with `Ground` and `PreB` unfolded; the Table file passes the theorems directly (definitional).

## Call sites: which fact discharges each new `Pre` conjunct, and who uses each `Post`

(`python3 campaign/scripts/sites2.py <name>`.)

- **107** (`sites2.py sumcheckRoundPoly`: one site, `sumcheck` 85 step 61, `x12 := s2`): discharged inside `SumcheckB.rp_okB`: the tag by `LInvB` (entry or the previous round's sample), the stream by `hSP`, `2 ≤ count` by `SumcheckB.PreB`, `Fits srpBudget` by `rp_fit`. Post: `PostT` as the T proof's `rp_ok`; the heap use by `PInvB`.
- **85** (`sites2.py sumcheck`: `TableSumcheck` 59, `VerifyBusBalance` 288, `VerifyGkrGrandProducts` 118, `Keccak::Open` 57, `VerifyKeccak` 450, `VerifyLayer` 210 and 224, WHIR's stacked-opening closure 772): owed by the callers' second contracts: the tag `none` (each follows the protocol: its previous transcript step is a read, a sample or `Transcript::new`), the stream `Placed` (decoded before the verifier), `2 ≤ count` (the Rust counts are `(1 << step) + 1`, `3` or `4`: `bus.rs:48`, `172`, `267`, `keccak.rs:166`, `169`, `214`, `290`, `whir.rs:311`), `Fits scBudget` (`n` the rounds: `BUS_BITS`, `LOCAL_BITS`, `PACK_BITS`, `mu`, slot bits, a table's rounds). Post: `PostT` as before; the tag on `Ok` for the caller's next read; heap use `scBudget`.
- **44** (`specBL`): used by `sumcheck_round_poly` only (`a_nsB`, `b_nsB`: `LenOk` gives the tail's length). `specB`'s callers unchanged.
- **35, 25, 108** (`within` only): used by `SumcheckRoundPolyB.a_asB`, `b_asB`, `a_mulB` and `SumcheckB.push_okB`.

## Evidence

- `campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Table.BoolB1c4 Rv64mc.Table.BoolB1c3 Rv64mc.Proof.Transcript.NextScalarsB Rv64mc.Proof.Transcript.ScalarsIterB Rv64mc.Proof.Transcript.SumcheckRoundPolyB Rv64mc.Proof.Transcript.SumcheckRoundPolyB.Parts Rv64mc.Proof.Transcript.SumcheckB Rv64mc.Proof.Transcript.SumcheckB.Parts Rv64mc.Proof.Bus.ShuntScalarsB` -> `Build completed successfully (5914 jobs).`; the log grepped for `warning|error` outside the pre-existing `Proof/Field/Reverse.lean` note: empty.
- Heartbeat nits: `lean-check.sh Rv64mc/Proof/Transcript/NextScalarsB.lean` at `loop` 800000 -> `time 53.84 s, peak 5794872 KB`, no message; `ScalarsIterB.lean` at `tail` 600000 -> `time 26.19 s, peak 4912188 KB`, no message.
- `git diff --name-only bbe77e9f3..HEAD | xargs grep -nE "sorry|admit|native_decide|bv_decide|implemented_by|^axiom|maxHeartbeats|maxRecDepth"` (Lean files): only `NextScalarsB.lean:301` (800000), `:510` (400000, unchanged), `ScalarsIterB.lean:66` (600000). No line over 120 characters (Python `len`), no em- or en-dash in the changed files.
- `git status` clean.

## Not done

Nothing of the list. Left for the callers: `sumcheck`'s eight call sites owe `PreB`'s new conjuncts (above); `notes/total-status.md`'s owed paragraph lists them.

## Where to look hardest

1. `NextScalarsB.fin_ok`'s `Err` branch closed by hand (D1) and `LenOk` at the loop's exit (`case ln`, `hcnt`).
2. `SumcheckRoundPolyB.a_nsB`/`b_nsB`: the count word at the call (`sub_toNat`, `2 ≤ c`) and `LenOk` read at `top + 0x..1480` (slot `+ 16`, `BitVec.add_assoc`); `a_catB`/`b_catB`'s `Fits` (`cat_fit`) over `CInvB`'s lengths, `lens_hdrStores`.
3. The heap invariant through `a_asB`/`b_asB` (`NEXT ≤ NEXT₀ + ns c + 39` after `alloc`, `E::sum`) and `a_mulB` (`E::mul` keeps it).
4. `SumcheckB.rp_okB`'s `Fits` (`rp_fit`: `j < n`) and the `NEXT` step (`round_le`); `QInvB`'s tag from `SampleB` (`hret1_20`).
5. `SumcheckB.PostB`'s tag (D3), and that `n = 0` gives it from the entry (`ent_okB`'s first branch).
