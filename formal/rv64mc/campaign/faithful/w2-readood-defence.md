# Track W, wave 2: `read_ood`'s map, cuts and twin (to its cut review)

Worktree `/home/devops/leanEthereum/leanVM-t10/formal/rv64mc`, branch `formal/rv64mc-faithful-ww2`, uncommitted on HEAD `f58cd70b70` (base when started `3e227b8970`). Brief: `scratchpad/briefs/w2-callee-cuts.md` with the spawning brief's note on straight-line functions. Function `Verifier.ReadOod` (154 instructions), frozen contract `ReadOodC` (`Shared/Contracts/Whir.lean`, not edited).

## 1. Where everything is

| file | what |
| --- | --- |
| `campaign/faithful/maps/read_ood.md` | the map: arguments, frame, regions, the loop, liveness, parts and cuts, allocator and call sites, findings |
| `Rv64mcFaithful/ProofF/Whir/ReadOod/Cuts.lean` | `Ctx`, `roOut`, `restK`, `restFail`, `Rest`, `PRest`, `Fr`, `Kp`, `BodyE`, `Buf`, `Hp`, `Tr`, `grindCheck_nPending`, `sample_nPending`, the cuts `R0At`, `R1At`, `R2At` |
| `Rv64mcFaithful/ProofF/Whir/ReadOod/Parts.lean` | `Fx`, `AtV`, `Stops`, `Rets`, `Entry`, `Hyp`, `R0Goal`, `R1Goal`, `R2Goal` |
| `campaign/faithful/contract-fuzz/contracts/readood_cuts.py` | the twin of each cut, conjunct by conjunct, and thirteen mutations |
| `campaign/faithful/contract-fuzz/fuzz_ro.py` | the random-state fuzzer (ten perturbation kinds, `--bound`) |
| `campaign/faithful/contract-fuzz/liveness/read_ood.args` | the liveness pass's options |
| `scratchpad/w2parts/ro_sanity.lean` | scratch checks of derivability and side conditions (not in the tree) |
| `scratchpad/w2parts/ro_npend.lean` | round 2: `nPending = 0` from `GrindCheckC`'s `some` arm, `TM.sample` and `DuplexC`'s `r.duplex` (not in the tree) |

Both Lean modules build: `lake build Rv64mcFaithful.ProofF.Whir.ReadOod.Parts` rc 0 (round 2 log `scratchpad/w2parts/ro_b2.log`), no warning from them. No `sorry`, `axiom`, `native_decide`, `bv_decide`, `implemented_by`.

## 2. Decisions

### 2.1 One internal cut, at the loop head, and one join

**What.** `read_ood` has one loop (the inlined `Transcript::samples`, labels 67 to 84, back-edge 84 to 67), so it is not straight-line: R1 is the loop's head (label 72). R2 (label 85) joins the loop's exit and the `vars = 0` path (62). Three goals: R0 (0 to 66 and the grind's `Err` return), R1 (one iteration), R2 (the value's inlined `next_scalar`, the `Ok` and the `Err` with the buffer freed). No exit cut: the epilogue (21 to 31) is 11 instructions shared by every return, so R0 and R2 run through it to `Rets`.

**Why.** The loop needs an invariant at its head; R2 avoids proving the value's 60 instructions twice (once from R0 for `vars = 0`, once from R1). The alternative, R2 folded into R1's exit and R0's `vars = 0` branch, doubles that run. Parts: R0 about 75 instructions and 4 calls on its longest path, R1 19 and 1, R2 about 70 and 4: each one executor run per call segment, under the 100 to 150 guide.

**Claims.** Every path from 0 reaches R1, R2, the return or a stop without another loop; R1's every path reaches R1 or R2; R2's reaches the return or a stop.

### 2.2 The Model's rest as `restK`, the panic as `restFail`

**What.** `restK n zs := do let ys ← samples n; let v ← nextScalar; pure (zs ++ ys, v)`; `Rest X k t' := X.run = k.run t'` (VSO's form); `restFail n t' := ∃ z t₂, (samples n).run t' = some (z, t₂) ∧ nextScalarFail t₂`; `PRest X P t' := readOodFail X.vars X.t ↔ P t'` (VSO's round 2 form, kept apart from the `Ok` path). R1 at `k` states `restK (vars - k) zs`, R2 `restK 0 zs`.

**Why.** One definition serves both cuts; `restFail` is the second disjunct of `readOodFail` after a good grind. The samples never fail (`TM.sample` is total), so the panic is only the value's.

**Evidence** (`ro_sanity.lean`, `run.sh` rc 0, log `ro_s8.log`): R0's exit, `(grindCheck 15).run X.t = some ((), t₁) → Rest X (restK X.vars []) t₁` and `→ PRest X (restFail X.vars) t₁` (with `grindFail_none`); R1's step, `Rest X (restK (n + 1) zs) t' → Rest X (restK n (zs ++ [s.1])) {t' with sponge := s.2}` for `s = t'.sponge.sample`, and the same for `PRest`; `restFail 0 t ↔ nextScalarFail t`.

### 2.3 `s8` to `s11` in `Fr`

**What.** `Fr` states `r .x24 = X.regs .x24` to `x27`.

**Why.** `read_ood` saves only `ra`, `s0` to `s7`; `s8` to `s11` stay in their registers, and `AbiRegs` at the return needs them. The first liveness run found the gap (section 3.3); VSO, which saves all twelve, needed nothing of the kind.

### 2.4 The buffer by registers, `BodyE`

**What.** `Buf X r M bP zs := r .x20 = X.regs .x12 ∧ BodyE M X.vars (r .x19) zs bP`, with `BodyE` VSO's `BodyAtH` specialised to `E` (`|zs| ≤ cap`, `ptr + 16 cap < 2^64`, `BufH ptr (16 cap) bs`, `EListAtH`). Defined locally rather than importing VSO's `Cuts.lean` (a large cone).

**Why.** The header lives in `s3`, `s4` until 117; the capacity is pinned (`vars`), as the post's `cap = vars` conjunct and the `Err` path's free of `16 s4` need. For `vars = 0` the pointer is `8` and `BufH 8 0 []` holds; nothing constrains the empty buffer's pointer.

### 2.5 The budget `readOodP vars` from the allocation on

**What.** `Hp X M bP (readOodP X.vars)` at R1 and R2; R0 has the top at most `τ`.

**Why.** The only allocation is the buffer's, charged `allocP (16 vars) = readOodP vars`, which is the contract's `P` and `D`; for `vars = 0` it is `0` and `bP = []`.

### 2.6 What is not stated, on purpose

Round 2 (RO1-1) adds `t'.sponge.nPending = 0` to R1 and R2 (section 7); R2's part closes 101 to 104 and 149 by contradiction at 100. The slot's facts (`DstOk`, `OffFree`, apartness) come from `Hyp`'s `Entry`, as in VSO.

## 3. Evidence

### 3.1 Shapes against the contract

`ro_sanity.lean`: `hC X.t X.bs X.live [] X.τ` for `hC : ReadOodC X.env p i need` has exactly the type `HoldsTH X.env p i need <Entry's pre> <Rets' post> (HeapW X.env X.live [] roOut) <Stops' stop>` (accepted by `exact`, rc 0), so the goals' continuations are the contract's.

### 3.2 Fuzz

All from `campaign/faithful/contract-fuzz/`, fixtures `chain4-rate1`, `hash-slices-rate1`, `fibonacci-rate4`, `chain1000-rate3`, `conditionals-rate2`, `hint-rate4` (`scratchpad/run-wi/capture/words/`), `--jobs 16` (mutations `--jobs 12`).

- **The main run** (round 2, on the new cuts): `python3 -I fuzz_ro.py 2000 301 --jobs 16 <six fixtures>` gives `run_w2ro_fuzz_301.log`, last line `summary: 2000 cases, 0 failures, 0 lost, mutations -`. Cut visits with `Pre` held: R0 1914, R1 7762, R2 753. Labels without a cut: 20 (grind `Err`) 539, 41 (`capacity_overflow`) 199, 123 and 127 (`next_scalar`'s `Err`) 124, 135 (the free) 106, 140 (`absorb`'s panic) 134, 148 (the allocation failure's `halt`) 176; 59, 103, 149 never (3.5). `Pre` refused 86 cases, every one the `slot hole` placement (the slot in the free hole the buffer takes: `OffFree`).
- **The bound mode**: `python3 -I fuzz_ro.py 1000 302 --jobs 16 --bound <six fixtures>` gives `run_w2ro_fuzz_bound_302.log`, last line `summary: 1000 cases, 0 failures, 0 lost, mutations -`; bound checks passed `ro-r0>ro-r1 299, ro-r0>ro-r2 71, ro-r1>ro-r1 3602, ro-r1>ro-r2 299`; `Pre` refused 33 cases, all `slot hole`.
- Round 1's runs (`run_w2ro_fuzz_105.log`, 360 cases, and `run_w2ro_fuzz_bound_106.log`, 180, both 0 failures, their harness-lost seeds rerun to 0 failures) are on the old cuts and kept for the record.
- **Mutations** (`--kinds unchecked,frag,slot`, 24 cases each, seed 303, one per conjunct class), each caught:

| mutation | class | log | result |
| --- | --- | --- | --- |
| `ro-fr-slot` | frame save | `run_w2ro_fuzz_mut_ro-fr-slot_303.log` | 22 of 24 (`Fr: saved x9 at 0x40`) |
| `ro-s8` | unsaved callee-saved | `run_w2ro_fuzz_mut_ro-s8_303.log` | 22 of 24 (`Fr: x24 as at the entry`) |
| `ro-kp` | argument register | `run_w2ro_fuzz_mut_ro-kp_303.log` | 22 of 24 (`Kp: x18 = a1`) |
| `ro-cursor` | loop cursor | `run_w2ro_fuzz_mut_ro-cursor_303.log` | 22 of 24 |
| `ro-left` | loop counter | `run_w2ro_fuzz_mut_ro-left_303.log` | 22 of 24 |
| `ro-tag` | the ground's tag word | `run_w2ro_fuzz_mut_ro-tag_303.log` | 22 of 24 |
| `ro-cap` | the buffer's capacity | `run_w2ro_fuzz_mut_ro-cap_303.log` | 22 of 24 |
| `ro-elem` | buffer contents | `run_w2ro_fuzz_mut_ro-elem_303.log` | 22 of 24 (`EListAtH: sample 0`) |
| `ro-tr-k` | transcript, the Model's state | `run_w2ro_fuzz_mut_ro-tr-k_303.log` | 22 of 24 (`Tr: sponge`) |
| `ro-npend` | the queue's count | `run_w2ro_fuzz_mut_ro-npend_303.log` | 22 of 24 (`nPending: t'.sponge.nPending = 0`) |
| `ro-r2-len` | R2's length | `run_w2ro_fuzz_mut_ro-r2-len_303.log` | 22 of 24 |
| `ro-r0-tau` | R0's heap bound | `run_w2ro_fuzz_mut_ro-r0-tau_303.log` | 22 of 24 |
| `ro-hp-delta` | the budget | `run_w2ro_fuzz_mut_ro-hp-delta_303.log` (plain) | 0 of 24: not caught without `--bound`, the real top stays under `τ` where first fit reuses a hole |
| `ro-hp-delta` | the budget | `run_w2ro_fuzz_bound_mut_ro-hp-delta_303.log` (`--bound`) | 22 of 24 (`bound: ro-r0's stated bound plus ... charged ... above ro-r1's`) |

The cases a mutation misses are those that never reach R1 (the grind's `Err` or a stop, from the kinds' random `vars` or `slot hole`).

`run_w2ro_fuzz_102_gap8.log` is an earlier run, kept for the record: its 3 failures were the harness's `noroom` leaving an 8-byte hole (below `minSize`), which the allocator cannot hold; fixed before run 105.

### 3.3 Liveness

`python3 -I liveness.py Rv64mc/GenF/Tmpl/Verifier/ReadOod.lean --cuts Rv64mcFaithful/ProofF/Whir/ReadOod/Cuts.lean $(cat liveness/read_ood.args) 72:R1At 85:R2At` gives `run_w2ro_live_1.log`, last line `gaps: 0`. Options: `--exact-args`, the actual arguments of `panic_fmt` and `panic_bounds_check` (`a0` to `a2`) and of both `duplex` calls (`a0`), `--saved 0x18:0x60`; without the call arities the tool reports `a3` at 85 (written at 32 on the `vars = 0` path, read by no callee). The first run, before `s8` to `s11` were in `Fr`, reported them at both labels. R0 states `r = X.regs ∧ M = X.m`. Nothing is dead on purpose; no free has a constant size.

### 3.4 The twin's conjuncts

`readood_cuts.py` checks, in the Lean's order: R0 the register file, `TranscSlotPre` (as `ReadOodC.pre`: a refused `Pre` binds nothing, and the call's later cuts are skipped), the top at most `τ`; R1 and R2 `Fr` (sp, the nine saves, `s8` to `s11`; `FrameW` and `Static` by capture's frame check), `Kp`, R1's `k < vars`, `|zs| = k`, `x21`, `x22`, `x10`, R2's `|zs| = vars`, `Buf` with `BodyE`'s side conditions (length, bound, `BufH`'s block and size, `EListAtH`'s bound and elements), `Hp` (the function's blocks exactly `bP`, fresh, every entry block kept, the top, `bound_cut`), `Tr` (proof, offsets, checked, sponge, `proofAddr`), R1's and R2's `nPending = 0` (the Model state's count). `Rest`, `PRest` hold by construction: the twin's state is the Model port's (`grind_ref`, then one `sample` per R1 visit, `k` counted by visits, not read from the registers).

### 3.5 Paths

Visited (labels without a cut, `Pre` held, run 301): see 3.2. Unvisited: 59 (dead: `16 vars != 0` there), 62's fall-through to 63 (dead: 60 is reached only from 42 with `16 vars = 0` past the capacity check, so `vars = 0`; 63 is reached from 58 alone), 101 to 104 and 149: `grind_check` at 15 bits ends with `absorb_nonce`'s `duplex` (`n_pending = 0`), every sample after the first `duplex`es, so the value's `absorb` never sees a full queue; the fuzzer's `npend` kind sets the queue before the grind, which empties it. R1 and R2 now state `nPending = 0` (section 7), so R2's part closes them by contradiction.

The first `read_ood` call of every fixture is `walk`'s (track E), so the fuzz exercises `walk`'s call site; VSO's calls are later in the run.

## 4. The two sweeps

### 4.1 Callee-produced conjuncts, traced to frozen posts

| cut conjunct | callee | its post |
| --- | --- | --- |
| R1/R2 `Tr` after the grind | `grind_check` (16) | `GrindCheckC`'s `some` arm: `TranscriptAtH env m' a0 t' bs ∧ proofAddr m' a0 = proofAddr m a0` |
| R1 `Tr` after a sample's `duplex` (80) | `duplex` | `DuplexC`: `SpongeAt m' a0 r.duplex`; the rest of `TranscriptAtH` (proof reference, offsets, checked, the `Proof` and its blocks) by its write set (the stack and the sponge's 328 bytes), the proof apart (`TranscriptAtH.proof_apart`, `TranscPre`'s block apartness) |
| R1/R2 `Buf`: `BufH`, the block's size `alignSize (16 vars)` | `allocate_first_fit` (49) | `AffSpecT` (site lemma `AffSpecT.site`): a fresh block of `alignSize` of the request, the out-parameter's pointer at `sp + 0`; the capacity is the code's own `s4 = vars` (57), not returned by the callee |
| R1/R2 `Hp`: `lv ~ bP ++ live`, `bP` fresh, top at most `τ + readOodP vars` | `allocate_first_fit` | `AffSpecT`'s `AllocAt` with the block added and its bound; kept by `duplex` (`HoldsTH`, no heap: `allocAt_keep`, the sponge off the allocator's static by `TranscSlotPre`'s `OffFree`) and by `grind_check` likewise |
| R1/R2 `EListAtH` across a `duplex` | `duplex` | the buffer is a fresh heap block, the sponge `OffFree` at the entry (outside the heap or in an entry block), so apart; the stack below `sp` |
| R1/R2 `t'.sponge.nPending = 0` | `grind_check` (16), `duplex` (80) | R0's exit: `GrindCheckC`'s `some` arm at `a1 = 15` pins `(grindCheck 15).run X.t = some ((), t₁)`, and `grindCheck_nPending` (`Cuts.lean`) gives `t₁.sponge.nPending = 0`; R1's step: the next state is `TM.sample`'s, `{t' with sponge := t'.sponge.sample.2}`, and `sample_nPending` keeps 0 (the code's state is tied to it by `DuplexC`'s `SpongeAt m' a0 r.duplex` and `Tr`) |
| `Fr`'s `s8` to `s11`, the saves | every callee | `AbiRegs` in `HoldsH.post`; the saves are above every callee's `sp` (`StackW`) |

No conjunct states a value a callee returns beyond these.

### 4.2 Side conditions satisfiable as instantiated

- `BodyE M 0 8 [] []` (the `vars = 0` instance at R2): proved in `ro_sanity.lean`. For `vars > 0`: `BufH` needs `0 < 16 vars` (R1 has `k < vars`; R2 with `vars > 0` comes only through R1) and the block's size `alignSize (16 vars)`, `AffSpecT`'s; `ptr + 16 vars < 2^64` holds of a heap block (the heap ends at `0x78000000`); `EListAtH`'s bound follows.
- `readOodP 0 = 0` (proved): `Hp` with `bP = []` at R2 for `vars = 0` asks the top at most `τ`, which R0 gives.
- `k < vars` and `|zs| = k` at R1 for `k = 0` (R0's exit): the loop is entered only for `vars != 0` (62).
- `x21 = x19 + (16 k + 8)`: the cursor's initial `s3 + 8` (64) at `k = 0`, `+ 16` per iteration (70).
- `TranscriptAtH` at R1 inside the loop: the ground's tag is stored 0 (75) before the `duplex`, so `SpongeAt` holds of `{r with ground := none}` (`SampleQueries/Sponge.lean`'s `ground_none`) and then of its `duplex`.
- `Rest`, `PRest` at each exit of R0 and R1: the derivations of 2.2 (proved).
- Every check of `BodyE` and `Hp`'s side conditions is in the twin (3.4) and held at every visit (3.2).

## 5. Not done

The parts (R0Goal, R1Goal, R2Goal) are not started: they wait for the cuts' freeze.

## 6. Where to look hardest

- `Hp`'s budget at R1 and R2 is the whole `readOodP vars`, charged before the loop; the bound mode checks the chain R0 to R1 to R2 against the allocator's stand-in charge.
- The fuzz's `ReadOodC` reference skips drawing samples for `vars >= 2^59` (`fuzz_ro.ROC`), where `16 vars > 0x7ffffffffffffff8`, so a call past a good grind stops at `capacity_overflow` (the reviewer's `rev.lean` proves `¬ Room` there). Counts between are drawn in full; no generator produces one above 40 and below `2^59`.

## 7. Round 2: answers to `review-w2-ro-r1.md`

### RO1-1: `t'.sponge.nPending = 0` at R1 and R2

Done. `R1At` and `R2At` state `t'.sponge.nPending = 0` beside `Tr`. The derivation uses only frozen posts and the Model, and both Model facts are proved in `Cuts.lean`. They are the reviewer's `rev.lean` proofs, with one change: the grind's lemma is stated at `15`, which is `readOodBits` (an `abbrev`).
- **R0 to R1 and R0 to R2 (`vars = 0`).** At 16, `GrindCheckC` is instantiated at `a1 = 15`. Its post matches on `(grindCheck 15).run X.t`, and the only arm that reaches 21's fall-through is `some ((), t₁)` (the `Err` arm returns at 20). In that arm `grindCheck_nPending` gives `t₁.sponge.nPending = 0`. `t₁` is the state that R1 at `k = 0` and R2 at `zs = []` name, because `Rest` from `t₁` is the run after the grind (2.2).
- **R1 to R1 and R1 to R2.** The next state is `TM.sample`'s, `{t' with sponge := t'.sponge.sample.2}` (the `Rest` step of 2.2). `sample_nPending` gives its queue empty from R1's `t'.sponge.nPending = 0`. The code's sponge is tied to that state by `Tr`: on the ground arm, `SpongeAt` of `{r with ground := none}`; on the duplex arm, `DuplexC`'s `SpongeAt m' a0 r.duplex`, whose `nPending` is `0` for every `r`.
- **Scratch check.** `scratchpad/w2parts/ro_npend.lean`, which imports `Parts`, has rc 0. It checks each step against the posts' shapes: the `GrindCheckC` arm at `readOodBits`, `TM.sample.run`, and `r.duplex.nPending = 0`.
- **Effect on R2's part.** R2's part reads `n_pending = 0` at 98 through `SpongeAt`, so 100 branches to 105. Labels 101 to 104 and 149 then close by contradiction.

No Shared contract was touched.

In the twin, `readood_cuts.npend` checks the cut's Model state (`rec['t']['sponge']['n'] == 0`) at R1 and R2, after `Tr`, which ties it to the word at `a1 + 320`. The mutation `ro-npend` (the count `1`) is caught: 22 of 24 in `run_w2ro_fuzz_mut_ro-npend_303.log`. The cases it misses never reach R1.

Section 2.6 and section 3.5 are corrected: the old reason, "only the Model's run implies it", was no obstacle. The map's section 5 and section 9 are corrected too.

### RO1-2: fuzz size

Rerun on the new cuts with new seeds (section 3.2):
- the main run: 2,000 cases, seed 301;
- the bound run: 1,000 cases, seed 302;
- the thirteen mutations, seed 303.

Main: 0 failures, 0 lost; the error paths 123, 127, 135 have 106 to 124 visits. Bound: 0 failures, 0 lost, with 299 transitions from R0 to R1 and 71 from R0 to R2. Every mutation is caught except plain `ro-hp-delta`, which is caught under `--bound` (22 of 24), as in round 1. Rerun chain: `scratchpad/w2parts/ro_runs.sh`.

### RO1-3: `ROC`'s threshold

`fuzz_ro.ROC` now shortcuts only for `vars >= 2^59`. That is exactly where `16 vars > 0x7ffffffffffffff8`, so a call past a good grind stops at `capacity_overflow` (41). Every smaller count goes through the frozen `whir2.ReadOodC.snap` with its samples drawn in full. Its docstring and section 6 now say so.

### RO1-4: stale references

- The map's region 98 to 116 now cites section 9.
- `fuzz_ro.py`'s header now says "walk's first call", in agreement with section 3.5.
- The dead fall-through from 62 to 63 is recorded in section 3.5 and in the map's region 60 to 62. 60 is reached only from 42 with `16 vars = 0` past the capacity check, so `vars = 0` there, and 62 always branches to 85. 63 is reached from 58 alone.

### RO1-5: rebuild and tautology probe

- `lake build Rv64mcFaithful.ProofF.Whir.ReadOod.Parts` (through `lean-slot.sh`) has rc 0, and neither module warns (`scratchpad/w2parts/ro_b2.log`).
- From `formal/rv64mc`, `goal-taut-probe.sh --selftest` reports "all 8 controls as expected", rc 0 (`scratchpad/w2parts/ro_taut_self2.log`).
- `goal-taut-probe.sh Rv64mcFaithful/ProofF/Whir/ReadOod/Parts.lean` reports `goals: 3, ok: 3, tautologies: 0, inconclusive: 0`, rc 0 (`scratchpad/w2parts/ro_taut2.log`).
- The appendix below is regenerated from the files.

## Appendix: the statements

`Cuts.lean` (from its namespace on):

```lean
namespace Rv64mc.ProofF.Whir.ReadOod

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff LeanVM.Parameters Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts (EListAtH)

/-- **One call of `read_ood`**: the entry's registers and memory and the contract's ghosts (the transcript's state
and its proof's blocks, the blocks in use, the top's bound). -/
structure Ctx where
  env : EnvH
  regs : Reg → Word
  m : MachineState
  t : Model.TState
  bs : List Hole
  live : List Hole
  τ : Nat

/-- **What `read_ood` may write besides its stack** (`ReadOodC`'s `Out`): the result slot and the transcript. -/
def roOut (regs : Reg → Word) (_ : MachineState) (a : Word) : Prop :=
  ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.ResultVecEE.byteSize) ∨
    ((regs .x11).toNat ≤ a.toNat ∧ a.toNat < (regs .x11).toNat + GenF.Layouts.Transcript.byteSize)

namespace Ctx

variable (X : Ctx)

/-- The frame's base: the entry's `sp - 0x60`. -/
def sp : Word := X.regs .x2 + 0xffffffffffffffa0#64

/-- A frame slot. -/
def at_ (o : Nat) : Word := X.sp + BitVec.ofNat 64 o

/-- `vars`, the samples' count. -/
def vars : Nat := (X.regs .x12).toNat

/-- The entry's write set (`ReadOodC`'s). -/
def Wr : Word → Prop := HeapW X.env X.live [] roOut X.regs X.m

/-- The function's Model run from the entry's state. -/
def run : Option ((List E × E) × Model.TState) := (Model.readOodRust X.vars readOodBits).run X.t

end Ctx

/-! ## The Model -/

/-- **The run after the grind and `vars - n` samples `zs`**: the `n` samples left, the value, the pair. -/
def restK (n : Nat) (zs : List E) : Model.TM (List E × E) := do
  let ys ← Model.TM.samples n
  let v ← Model.TM.nextScalar
  pure (zs ++ ys, v)

/-- **`restK`'s panic**: the value's `next_scalar` at `absorb`'s assertion after the `n` samples left (which never
fail). -/
def restFail (n : Nat) (t' : Model.TState) : Prop :=
  ∃ z t₂, (Model.TM.samples n).run t' = some (z, t₂) ∧ nextScalarFail t₂

/-- **The rest of the run from `t'` is `k`**: the function's Model run from the entry's state is `k`'s from `t'`. -/
def Rest (X : Ctx) (k : Model.TM (List E × E)) (t' : Model.TState) : Prop := X.run = k.run t'

/-- **The panic from `t'` is `P`** (`BoolVerdict`'s side, WFcommon rule 18, kept apart from the `Ok` path): the call
panics (`readOodFail`) exactly where `P` holds of `t'`. -/
def PRest (X : Ctx) (P : Model.TState → Prop) (t' : Model.TState) : Prop := readOodFail X.vars X.t ↔ P t'

/-! ## The frame, the buffer, the heap, the transcript -/

/-- **The frame** after the prologue: `sp`, the nine saved registers, the four callee-saved registers the function
never saves (`s8` to `s11`, which no instruction writes and every callee keeps); the memory outside the entry's write
set kept, the static data, the code. -/
def Fr (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = X.sp ∧
    M.getMem (X.at_ 0x58) = X.regs .x1 ∧ M.getMem (X.at_ 0x50) = X.regs .x8 ∧
    M.getMem (X.at_ 0x48) = X.regs .x9 ∧ M.getMem (X.at_ 0x40) = X.regs .x18 ∧
    M.getMem (X.at_ 0x38) = X.regs .x19 ∧ M.getMem (X.at_ 0x30) = X.regs .x20 ∧
    M.getMem (X.at_ 0x28) = X.regs .x21 ∧ M.getMem (X.at_ 0x20) = X.regs .x22 ∧
    M.getMem (X.at_ 0x18) = X.regs .x23 ∧
    r .x24 = X.regs .x24 ∧ r .x25 = X.regs .x25 ∧ r .x26 = X.regs .x26 ∧ r .x27 = X.regs .x27 ∧
    FrameW X.Wr X.m M ∧ X.env.Static M ∧ M.code = X.m.code

/-- **The arguments' registers** (labels 10 to 12): the slot in `x8`, `vars` in `x9`, the transcript in `x18`. -/
def Kp (X : Ctx) (r : Reg → Word) : Prop :=
  r .x8 = X.regs .x10 ∧ r .x9 = X.regs .x12 ∧ r .x18 = X.regs .x11

/-- **A buffer of `cap` `E`s at `ptr`** owning `bs`, holding `zs` from its start. -/
def BodyE (M : MachineState) (cap : Nat) (ptr : Word) (zs : List E) (bs : List Hole) : Prop :=
  zs.length ≤ cap ∧ ptr.toNat + GenF.Layouts.E.byteSize * cap < 2 ^ 64 ∧
    BufH ptr (GenF.Layouts.E.byteSize * cap) bs ∧ EListAtH M ptr (zs.map Model.limbs)

/-- **The samples' buffer** (labels 42 to 61): capacity `vars` in `x20`, the pointer in `x19` (`8` for `vars = 0`),
owning `bP`, holding `zs`. -/
def Buf (X : Ctx) (r : Reg → Word) (M : MachineState) (bP : List Hole) (zs : List E) : Prop :=
  r .x20 = X.regs .x12 ∧ BodyE M X.vars (r .x19) zs bP

/-- **The ghost allocator** with the function's blocks `own` (fresh) and the caller's in use, the top at most
`τ + δ`. -/
def Hp (X : Ctx) (M : MachineState) (own : List Hole) (δ : Nat) : Prop :=
  ∃ h lv, AllocAt X.env.alloc M h lv ∧ lv.Perm (own ++ X.live) ∧ (∀ b ∈ own, b ∉ X.live) ∧
    h.list.hi ≤ X.τ + δ

/-- **The transcript at `t'`**, owning the entry's proof blocks, its proof where it was. -/
def Tr (X : Ctx) (M : MachineState) (t' : Model.TState) : Prop :=
  TranscriptAtH X.env M (X.regs .x11) t' X.bs ∧ proofAddr M (X.regs .x11) = proofAddr X.m (X.regs .x11)

/-! ## The queue at R1 and R2

`R1At` and `R2At` say the sponge's queue is empty: the grind's `some` state (`GrindCheckC`'s post) has it empty,
and each sample keeps it so. Their parts then close `absorb`'s full-queue arm (labels 101 to 104, 149) at 100. -/

/-- **A good grind leaves the queue empty.** -/
theorem grindCheck_nPending {t t₁ : Model.TState} (h : (Model.TM.grindCheck 15).run t = some ((), t₁)) :
    t₁.sponge.nPending = 0 := by
  simp only [Model.TM.grindCheck, StateT.run] at h
  simp only [show (15 : Nat) ≠ 0 by decide, ite_false] at h
  split at h
  · split at h
    · rename_i pow s hs
      split at h
      · cases h
        simp only [Model.SpongeRust.absorbNonce] at hs
        generalize t.sponge.absorb _ Model.dsPowNonceR = o at hs
        cases o with
        | none => cases hs
        | some r =>
          simp only [Option.bind_eq_bind, Option.bind_some] at hs
          injection hs with hs
          show s.nPending = 0
          rw [← (Prod.mk.inj hs).2]
          simp only [Model.SpongeRust.duplex]
      · cases h
    · cases h
  · cases h

/-- **A sample keeps an empty queue empty.** -/
theorem sample_nPending {r : Model.SpongeRust} (h : r.nPending = 0) : r.sample.2.nPending = 0 := by
  unfold Model.SpongeRust.sample
  split <;> simp [Model.SpongeRust.duplex, h]

/-! ## The cuts -/

/-- **R0, the entry** (label 0): the contract's `Pre`, the entry's registers and memory. -/
def R0At (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  r = X.regs ∧ M = X.m ∧
    TranscSlotPre X.env X.live X.bs (X.regs .x2) (X.regs .x11) (X.regs .x10) GenF.Layouts.ResultVecEE.byteSize X.t
      X.m ∧
    (∃ h, AllocAt X.env.alloc X.m h X.live ∧ h.list.hi ≤ X.τ)

/-- **R1, the samples loop's head** (label 72) with `k < vars` samples `zs` drawn: the cursor `x21` past the next
sample's first limb (`ptr + 16 k + 8`), the samples left `x22 = vars - k`, the sponge's ground tag word in `x10`;
the buffer, the heap with it, the transcript at `t'` with its queue empty (`grindCheck_nPending`,
`sample_nPending`), the rest `restK (vars - k) zs` from `t'`. -/
def R1At (X : Ctx) (k : Nat) (zs : List E) (t' : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Kp X r ∧ k < X.vars ∧ zs.length = k ∧
    r .x21 = r .x19 + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * k + 8) ∧ r .x22 = BitVec.ofNat 64 (X.vars - k) ∧
    r .x10 = M.getMem (X.regs .x11) ∧
    ∃ bP, Buf X r M bP zs ∧ Hp X M bP (readOodP X.vars) ∧ Tr X M t' ∧ t'.sponge.nPending = 0 ∧
      Rest X (restK (X.vars - k) zs) t' ∧ PRest X (restFail (X.vars - k)) t'

/-- **R2, the samples done** (label 85, from the loop's exit at 71 or from `vars = 0` at 62): all `vars` samples
`zs` in the buffer, the heap with it, the transcript at `t'` with its queue empty, the rest `restK 0 zs` (the value)
from `t'`. -/
def R2At (X : Ctx) (zs : List E) (t' : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Kp X r ∧ zs.length = X.vars ∧
    ∃ bP, Buf X r M bP zs ∧ Hp X M bP (readOodP X.vars) ∧ Tr X M t' ∧ t'.sponge.nPending = 0 ∧
      Rest X (restK 0 zs) t' ∧ PRest X (restFail 0) t'

end Rv64mc.ProofF.Whir.ReadOod
```

`Parts.lean` (from its namespace on):

```lean
namespace Rv64mc.ProofF.Whir.ReadOod

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.GenF.Verifier.ReadOod (Link tmpl)

/-- **The program and its callees**: the function's template at `i`, its links, the image's allocator (both data
references of the inlined allocation and free), every callee's contract at the one need `n`, and room for the frame
(`0x60` bytes) and the deepest callee. -/
structure Fx (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (n : Nat) (top : Word) (m : MachineState) :
    Prop where
  hp : p[i]? = some (tmpl L)
  hL : L.WF p
  hae : env.alloc = AllocEnv.image
  /-- The allocation's `ALLOCATOR` (labels 43, 44) is the image's allocator static. -/
  hDA : L.d_ALLOCATOR.addr = 0xa0002008#64
  /-- The free's `ALLOCATOR` (labels 129, 130) is the same static. -/
  hDA1 : L.d_ALLOCATOR_1.addr = 0xa0002008#64
  hA : AffSpecT env p L.allocateFirstFit.idx
  hD : DeallocSpecTC env p L.deallocate.idx n
  hDx : DuplexC env p L.duplex.idx n
  hGr : GrindCheckC env p L.grindCheck.idx n
  hCO : AbortsH env p L.capacityOverflow.idx 0
  hPF : AbortsH env p L.panicFmt.idx 0
  hPB : AbortsH env p L.panicBoundsCheck.idx 0
  hH : HaltH env p L.halt.idx
  room : env.stackLimit.toNat + 0x60 + n ≤ top.toNat
  al : top.toNat % 16 = 0
  win : WindowsH env top m

/-- The run from the frame `⟨i, pc, ret, top⟩` is total. -/
abbrev AtV (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame)
    (pc : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, r, M⟩

/-- **The stop continuation** `ReadOodC` gives, its exact stop: `a0 = 2`, without `Room` at `readOodP vars` or at
the panic (`readOodFail`). Its disjunct is `BoolVerdict`-only work (WFcommon rule 18): a part discharges it at each
stop site by a named lemma, never inside the `Ok` path. -/
def Stops (X : Ctx) (p : Lprog (Op Reg) Reg) (Q : State rvIsa → Prop) : Prop :=
  ∀ fr st r' m', r' .x10 = 2 ∧ (¬ Room X.env.alloc X.τ (readOodP X.vars) ∨ readOodFail X.vars X.t) →
    rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩

/-- **The return continuation** `ReadOodC` gives: `ReadOodPost` under `HeapPost` at the drift `readOodP vars`, the
frame `HeapW` with `roOut`. -/
def Rets (X : Ctx) (p : Lprog (Op Reg) Reg) (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame) : Prop :=
  ∀ r' m', HoldsTH.post X.env
      (fun regs m _ m' => HeapPost X.env.alloc X.live [] X.τ (readOodP (regs .x12).toNat)
        (fun live' => ReadOodPost X.env X.t X.bs X.live regs m m' live') m')
      (HeapW X.env X.live [] roOut) ret top X.regs X.m r' m' →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩

/-- The entry's facts, as `ReadOodC` gives them (`HoldsTH.pre`, own `[]`). -/
def Entry (X : Ctx) (need : Nat) (ret top : Word) : Prop :=
  HoldsTH.pre X.env need (fun regs m => (([] : List Hole) = [] ∧
    TranscSlotPre X.env X.live X.bs (regs .x2) (regs .x11) (regs .x10) GenF.Layouts.ResultVecEE.byteSize X.t m) ∧
    HeapPre X.env.alloc X.live [] X.τ m) ret top X.regs X.m

variable (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (n need : Nat)

/-- What every goal assumes of the call: the context's environment, the program, the entry, the stop. -/
def Hyp (X : Ctx) (Q : State rvIsa → Prop) (ret top : Word) : Prop :=
  X.env = env ∧ Fx env p i L n top X.m ∧ Entry X need ret top ∧ Stops X p Q

/-- **R0** (labels 0 to 66, 21 to 31, 147, 148): the grind, the capacity check, the samples' buffer allocated, to
the loop's head; on the grind's `Err` through the epilogue to the return. -/
def R0Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest, Hyp env p i L n need X Q ret top → Rets X p Q ret top rest →
    (∀ t' r M, R1At X 0 [] t' r M → AtV p i Q ret top rest 144 r M) →
    (∀ t' r M, R2At X [] t' r M → AtV p i Q ret top rest 170 r M) →
    ∀ r M, R0At X r M → AtV p i Q ret top rest 0 r M

/-- **R1** (labels 72 to 84, 67 to 71): one sample, from the ground or after a `duplex`, stored; to the next sample
or the samples done. -/
def R1Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest k zs, Hyp env p i L n need X Q ret top →
    (∀ z t' r M, R1At X (k + 1) (zs ++ [z]) t' r M → AtV p i Q ret top rest 144 r M) →
    (∀ z t' r M, R2At X (zs ++ [z]) t' r M → AtV p i Q ret top rest 170 r M) →
    ∀ t' r M, R1At X k zs t' r M → AtV p i Q ret top rest 144 r M

/-- **R2** (labels 85 to 146, 149 to 153, 21 to 31): the value's inlined `next_scalar` (the stream's next scalar
absorbed, a `duplex` for a full queue), the `Ok` stored; on the stream's end the `Err` stored and the buffer freed;
through the epilogue to the return. -/
def R2Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest zs, Hyp env p i L n need X Q ret top → Rets X p Q ret top rest →
    ∀ t' r M, R2At X zs t' r M → AtV p i Q ret top rest 170 r M

end Rv64mc.ProofF.Whir.ReadOod
```
