# W2: `novel_eval`'s cuts, defence

The function is `Verifier.Whir.NovelEval` (`verifier::whir::novel_eval` with `novel_basis`, `E::sum` and the basis loop's `K` products inlined; 520 instructions, 10 call sites to 7 callees, frame `0x1c0`, entry `0x8001dae0`, need 672). Its frozen contract is `NovelEvalC` (`Rv64mcFaithful/ProofF/Whir/Callees.lean`), unchanged. Everything here is uncommitted in the worktree `/home/devops/leanEthereum/leanVM-t10/formal/rv64mc` (branch `formal/rv64mc-faithful-ww2`).

Files:

- map: `campaign/faithful/maps/novel_eval.md` (arguments, frame, regions, liveness, parts, budget, call sites, findings);
- cuts: `Rv64mcFaithful/ProofF/Whir/NovelEval/Cuts.lean`; goals: `Rv64mcFaithful/ProofF/Whir/NovelEval/Parts.lean` (both build: `lake build Rv64mcFaithful.ProofF.Whir.NovelEval.Parts`, rc 0, no warning; log `scratchpad/w2parts/nv/build.log`);
- twin: `campaign/faithful/contract-fuzz/contracts/novel_eval_cuts.py`; fuzzer: `contract-fuzz/fuzz_nv.py`; capture wrapper: `contract-fuzz/capture_nv.py`;
- liveness: `contract-fuzz/liveness/novel_eval.args`, `liveness/novel_eval.dead`.

## 1. Decisions and reasons

1. **Internal cuts are needed.** 520 instructions with two nested loops (passes over `what`, products inside a pass) and a third loop (the dot product): one executor run does not cover it. Eight cuts: the entry N0 (label 0), a pass's head N1 (91), the products' head N2 (176), the products' straight-line middle N3 (253), the products done N4 (388), the basis done N5 (431), the sum's head N6 (444), the sum done N7 (482). Parts are 89, 89, 77, 135, 43, 20, 38 and 29 instructions (total 520), each with at most 3 calls.
2. **N3 splits the 212-instruction product body.** Chosen by liveness at the point with the fewest live words in the middle (11 registers): every live register and spill is named as a term of `b = basis[t]` and `v = what[k]` in the vocabulary of `clmul_low` (`cls`, `tm`, `zp`), the same definitions as `GluedEval/Cuts.lean`'s.
3. **The Model's running values.** `basK what k` is `Model.novelBasisLoop`'s step applied `k` times to `[1]`; `dblW` is pass `k`'s products; `dotK X k i` is `sumRust` over the first `i` pairs of the zip. `Passed count what k` (every pass begun below `count`, `k <= |what|`) and `Done` (`Passed` and the loop left) carry the loop's control facts. `Cuts.lean` now proves that these agree with the Model: `loop_done` (the loop from `[K(1)]` is `basK` at `Done`) and `novelEvalRust_done` (`novelEvalRust cs wk = if count <= 2^k then some (dotK X k count) else none`), so P6's `assert!` stop and P8's return have their Model fact as a named lemma.
4. **The budget `spentP k = allocP 8 + growP k`.** `vec![K(1)]`, then per pass the products' buffer and the reserve's new buffer where it grows (`passP`); no credit for frees. While the products' buffer is live (N2 to N4) the bound is `spentP k + allocP (8 2^k)`. `novelP_split` (at a pass's head, `novelP = spentP k + novelGrowP count (what.drop k) (2^k) (capK k)`) and `novelP_done` (`novelP = spentP k` at `Done`) are proved in `Cuts.lean`.
5. **Capacities.** The basis' capacity is `capK k`: 1 from the code's own store after `vec![K(1)]`, then `stepCap`, which is exactly `DoReserveSpecT`'s new capacity `max (max (2 cap) (len + additional)) 4` with `additional = len` (the call site passes `a1 = a2 = len`). The products' buffer's capacity is its length `2^k` (the inline allocation's size `8 len`). No capacity comes from an existential.
6. **Ghost indices.** `k`, `t`, `i` are universally quantified; the twin reads `k` from `x21` (N1) or slot `0x50` (N2 to N4) or from the basis' length at N5 to N7, `t` from the cursors, `i` from `x25`, then checks every other conjunct.
7. **Dead branches.** `len == 0` (92 to 87) is refuted by `2^k >= 1`; `cap == 0` (483) by `capK k >= 1` (`pow_le_capK`). Both remain in the parts' label ranges (P2, P8).
8. **Mks only in `LF`.** The masks are stored at 43 to 86, after the `what`-empty test at 42; N5 (reached from 42) and the sum's frame `SF` state no mask slot, and `0x120` changes meaning at 433 (from `0x2222…` to the basis' capacity), which `SF` states.
9. **P7's index.** Review feedback (the lead's taut probe) found P7's first draft a tautology; `i'` is now quantified outside the continuations, as in the statement in Appendix B.

## 2. Evidence

All logs are in `campaign/faithful/contract-fuzz/` unless a path says otherwise.

| check | log | result |
| --- | --- | --- |
| Lean build of `Cuts.lean` and `Parts.lean` | `scratchpad/w2parts/nv/build.log` | rc 0, no warning in either module |
| goal tautology probe (`campaign/scripts/goal-taut-probe.sh Parts.lean`) | `run_nv_taut.log` | 8 goals, 8 ok, 0 tautologies, 0 inconclusive |
| random fuzz, 2500 cases, seed 7, every kind | `run_nv_fuzz.log` | 0 failures; visits N0 2500, N1 6097, N2 26615, N3 26615, N4 4889, N5 2265, N6 19624, N7 1780; 1780 returns, 720 stops (536 halts in the `short` and `w0` kinds, which aim at the `assert!` but include allocation failures; 184 more allocation failures without `Room`; the reviewer's per-callee census, below, splits them) |
| bound-carrying fuzz (`--bound`), 1500 cases, seed 11 | `run_nv_bound.log` | 0 failures, 53378 cut-to-cut segments checked |
| fixture capture, 4 fixtures (fibonacci-rate4, chain1000-rate3, hash-slices-rate1, chain4-rate1), every `nv-*` cut | `run_nv_capture.log` | 976 contract calls checked (937 `NovelEvalC`), 0 failures, 0 cut failures; visits N0 937, N1 3400, N2 5699, N3 5699, N4 2596, N5 937, N6 5458, N7 937 |
| fixture capture with the bound-carrying twin (`capture_nv.py --bound-cuts`) | `run_nv_capture_bound.log` | 0 failures, 0 cut failures; 2995 + 3831 + 8950 + 8950 segments checked |
| mutations, 200 cases each (seed 23) | `run_nv_mut.log` (per mutation: `scratchpad/nvm_<name>.log`) | 20 of 20 caught |
| liveness at every cut | `run_nv_liveness.log` | 0 gaps (one dead-map line: N0's `r = X.regs`) |
| constant-size frees | `run_nv_frees.log` | none; both frees' sizes (`0x40`, `0x120`) stated |

The taut probe's output (`run_nv_taut.log`, rerun after the last change to `Cuts.lean`):

```
ok Rv64mc.ProofF.Whir.NovelEval.P1Goal
ok Rv64mc.ProofF.Whir.NovelEval.P2Goal
ok Rv64mc.ProofF.Whir.NovelEval.P3Goal
ok Rv64mc.ProofF.Whir.NovelEval.P4Goal
ok Rv64mc.ProofF.Whir.NovelEval.P5Goal
ok Rv64mc.ProofF.Whir.NovelEval.P6Goal
ok Rv64mc.ProofF.Whir.NovelEval.P7Goal
ok Rv64mc.ProofF.Whir.NovelEval.P8Goal
goals: 8, ok: 8, tautologies: 0, inconclusive: 0
rc=0
```

Fuzz kinds (`fuzz_nv.py`): `ok`, `short` (`count > 2^|what|`, the assert), `w0` (`what` empty), `c0` (`count = 0`), `pow` (`count = 2^j`), `frag` (fragmented heap, so the reserve moves the basis), `place` (slices on the caller's stack or in the input region); a quarter of the heaps are generated without `Room`.

Mutations (one per conjunct class; each a deliberate error in the twin's stated value):

| mutation | class | caught at |
| --- | --- | --- |
| `nv-fr-off` | frame saves (`Fr`) | N1 |
| `nv-ar-what` | arguments kept (`Ar`) | N1 |
| `nv-sl0-heap` | slots from 41 (`Sl0`) | N1 |
| `nv-mks-mask` | masks (`Mks`) | N1 |
| `nv-bas-cap` | the basis' capacity (`BasAt`) | N1 |
| `nv-bas-len` | the basis' length | N1 |
| `nv-kbuf-word` | buffer contents (`KBuf`) | N1 |
| `nv-passed` | control fact `Passed` | N1 |
| `nv-n1-k` | ghost `k` | N1 |
| `nv-ps-v` | per-pass value classes (`PS`) | N2 |
| `nv-ps-dbl` | products' contents | N4 |
| `nv-n2-cursor` | cursor registers | N2 |
| `nv-n3-tm` | N3 class terms | N3 |
| `nv-n3-zp` | N3 partial sums | N3 |
| `nv-n5-done` | control fact `Done` | N5 |
| `nv-dot-i` | the running sum `dotK` | N6 |
| `nv-own-bd` | owned blocks (`Hp`) | N2 |
| `nv-delta-pass` (`--bound`) | the products' buffer's charge left out of N2's bound | N2 |
| `nv-grow-charge` (`--bound`) | the reserve's charge left out of `growP` | N1 |
| `w2-novel-p` (the contract's own) | `novelP` without the reserve's buffers | contract peak check |

## 3. Sweep 1: every callee-produced conjunct traced to the callee's frozen post

| conjunct (cut) | producer | post that gives it |
| --- | --- | --- |
| the basis' pointer at `0x130` and its block `bB` (N1 at `k = 0`, N5 at 0) | s0 `allocate_first_fit` | `AffPost`'s `some (p, hs')` arm: `memNat m' (sp + 0x140) = p`, size word `alignSize 8`, `HolesAt` of `hs'`; the code copies `p` to `0x130` (38). `BufH p 8 [⟨p, alignSize 8⟩]` and freshness from `firstFit`'s block through the ghost allocation lemma (as in GE's `inverses`). The capacity 1 and length 1 are the code's stores (37, 39), the word 1 its store at 36. |
| the products' buffer `bD` at `0x38`, its `8 len` and end (N2 to N4) | s1 `allocate_first_fit` | `AffPost` as above at size `8 2^k`; `0x38`, `0x40`, `0x58` are the code's stores of the result and the request size. |
| the basis' words `2^k .. 2^(k+1) - 1` equal to `dblW` (N1 at `k + 1`) | s2 `memcpy` | `MemcpyGH`'s post: every byte of `[dst, dst + 8 len)` is the source's; every byte outside it and outside the callee's stack kept, so the basis' first `2^k` words, the products, the frame and the arguments are unchanged. Its `Pre` (`ReadOk`, `DstOk`, disjointness) holds: the source is `bD`, the destination inside the basis' block past its length, distinct blocks in use. |
| the basis' capacity `capK (k + 1)`, its new pointer and block (N1, N5 at `k + 1`) | s4 `do_reserve_and_handle` | `DoReserveSpecT` = `GrowSpecT` with `nc = max (max (2 cap) (a1 + a2)) 4`: `GrowPost`'s `some (q, h')` arm gives `memNat m' (sp + 0x128) = nc` and `memNat m' (sp + 0x130) = q`, `AllocMem` of `h'`, `Copied m m' oldPtr q (8 capK k)` (so the first `2^k` words move, as `2^k <= capK k`). `nc = stepCap (2^k) (capK k)` exactly. The block and the live list from `growStep_post` (`growLive`, `PostRel` at `alignSize (8 nc)`, fresh). `GrowW` writes only the header's two words, the allocator's static, the free heap and the old buffer: the length at `0x138`, the products' buffer `bD` (in use) and the frame are kept. |
| `bD` gone from the live list (N1 at `k + 1`) | s3 `deallocate` | `DeallocSpecTC`'s post: the block removed, at no drift. |
| the running sum in `x21`, `x20` (N6 at `i + 1`, N7) | s5, s6 `clmul` | `ClmulC`'s `Clmul.Post` (the 128-bit carry-less product's limbs); the inline reduction's `hi >> 63` is omitted by the code (zero for `clmul`'s high word), a parts lemma like GE's `hi128_clmul_shr63`. |
| the entry's live list back (`Rets`, after P8) | s7 `deallocate` | `DeallocSpecTC`'s post on `bB` (capacity from `0x120 = capK k`, stated in `SF`). |
| the stops' `a0 = 2` | s8 `panic_fmt`, s9 `halt`, s4's `GrowStop` | `AbortsH`, `HaltH` (`a0 = 2` from any state); `GrowStop`'s `r' .x10 = 2`. |
| the stops' disjunct | s9 after s0, s1; s4; s8 | s0: `AffPost`'s `none` arm (no fit) at the entry's top `<= τ` gives no `Room` for `allocP 8`, which `novelP` contains. s1: the same at `Hp`'s `top <= τ + spentP k`, for `allocP (8 2^k)`; `novelP_split` at `k + 1` (its `Passed` from `LF` and the test at 91's `2^k < count`) puts `spentP k + allocP (8 2^k)` inside `novelP`, so `¬ Room τ (novelP count what)`. s4: `GrowOvf nc` or `growStep = none`, at N4's bound `spentP k + allocP (8 2^k)`; the request `allocP (8 nc)` completes `spentP (k + 1) <= novelP` (`novelP_split` at `k + 1`, its `Passed` from `LF` and `PS`'s `2^k < count`). s8: `len < count` at `Done` gives `novelEvalRust = none` by `novelEvalRust_done`. |

## 4. Sweep 2: every predicate's side conditions satisfiable as instantiated

- `KBuf` at `BasAt`: `BufH ptr (8 capK k) bs` needs `0 < 8 capK k`, given by `pow_le_capK` (`2^k <= capK k`, proved); then `bs = [b]` with `b.size = alignSize (8 capK k)`, which `growStep`'s block and `AffPost`'s size word give. `|basW X k| = 2^k <= capK k` (`basK_length`, `pow_le_capK`). `ptr + 8 capK k < 2^64`: the block lies in the heap window below `0xc0000000`.
- `KBuf` of the products: `|dblW X k| = 2^k <= 2^k`; `0 < 8 2^k`; the first `t <= 2^k` words.
- `PS`'s `2^k < count`: the pass is entered only past the test at 91 (`len < count`).
- `LF`'s `Passed` and `k < |what|`: N1 at `k + 1` is reached from P5 only where the cursor is not at `what`'s end (421), and `Passed (k + 1)` adds `2^k < count` from `PS`. At `k = 0` both hold when `what` is not empty (42).
- `Done` at N5: from 91 by `count <= 2^k`, from 42 by `k = 0 = |what|`, from 422 by `k + 1 = |what|`.
- `SF`'s `count <= 2^k`: after the `assert!` passes (431).
- `N6`'s `i < count`: from 436 (`count != 0`) and the back-edge test 481.
- `BitVec.ofNat 64 (capK k)`, `BitVec.ofNat 64 (2^k)`: both at most the buffer's bytes, below `2^64` by the window.
- `Hp`'s `own` lists: `bB`, `bD` distinct blocks, neither in the entry's `live` (fresh by the allocation lemmas).
- N3's terms: every one checked by the twin on 26615 fuzz and 5699 fixture visits.

The twin checks these side conditions as stated (`kbuf`: the end below `2^64`, `|ks| <= cap`, the block in use of `alignSize`; `hp`: own blocks fresh, distinct, exactly the new ones).

## 5. Not done here

- The parts' proofs (by design: they start after the cuts freeze).
- The class vocabulary `cls`, `tm`, `zp` duplicates GluedEval's; it could move to a shared module when both freeze.
- `KBuf` states no alignment of the pointer (no part reads one: every access is an 8-byte load at `ptr + 8 j`, and the executor needs none).

## 6. Where to look hardest

- P5 (the reserve's stop and the transfer of the basis' words through `Copied` then `memcpy`), and its budget: the reserve runs while `bD` is still in use, so its room fact is taken at N4's bound.
- N3's term table (the twin's agreement is empirical; the proof of P3 and P4 is where a wrong name would surface).
- Whether `NovelEvalC` is right: I found nothing suspect. `novelP` charges every pass's products' buffer and every reserve without credit for the frees, which over-approximates the real peak and matches what the cuts can derive.

## Appendix A: `Rv64mcFaithful/ProofF/Whir/NovelEval/Cuts.lean`, verbatim

```lean
/-
  Rv64mcFaithful.ProofF.Whir.NovelEval.Cuts

  **The cut predicates of `novel_eval`** (`novel_basis` inlined; the map `campaign/faithful/maps/novel_eval.md`,
  section 5), at the program counters where its parts (`Parts.lean`) meet: the entry N0 (label 0), a pass's head N1
  (91), the products' loop head N2 (176) and its straight-line middle N3 (253), the products done N4 (388), the basis
  done N5 (431), the sum's loop head N6 (444) and the sum done N7 (482). The executor's pc is twice the label.

  Each cut names the frame's words and the registers the next part reads (the map's section 4 lists the liveness
  pass), the ghost allocator with the function's own blocks (the basis `bB`, a pass's products `bD`) and the top's bound
  `τ + δ`, and the Model's values so far: the basis after `k` passes (`basK`, `Model.novelBasisLoop`'s steps), its
  capacity (`capK`, `extend`'s `do_reserve_and_handle`), the products of pass `k`, the sum after `i` terms (`dotK`).
  `δ` is the partial sum of `novelP`'s terms (`spentP`): `vec![K(1)]`, then per pass the products' buffer and the
  reserve's new buffer; `novelP_split` and `novelP_done` relate it to `novelP`. N3 names every live word of the
  products' body as a term over the basis element `b` and the pass's value `v` in the vocabulary of `clmul_low` (`cls`,
  `tm`, `zp`, the same as `GluedEval/Cuts.lean`'s).

  `fuzz_nv.py` and `capture_nv.py` (`contracts/novel_eval_cuts.py`) check the Python twin of each at every visit.

  ## Main definitions

  * `Ctx`, `basK`, `basW`, `dblW`, `bOf`, `vOf`, `Passed`, `Done`, `dotK`
  * `stepCap`, `capK`, `passP`, `growP`, `spentP`
  * `cls`, `tm`, `zp`
  * `Fr`, `Ar`, `Hp`, `Sl0`, `Mks`, `KBuf`, `BasAt`, `LF`, `PS`
  * `N0At`, `N1At`, `N2At`, `N3At`, `N4At`, `N5At`, `N6At`, `N7At`

  ## Main results

  * `novelP_split`, `novelP_done`: `δ` at a pass's head and at the basis done, against `novelP`
  * `pow_le_capK`: the basis' length within its capacity
  * `basK_length`, `loop_passed`, `loop_done`, `novelEvalRust_done`: `basK` and `dotK` against the Model at the basis
    done
-/

import Rv64mcFaithful.ProofF.Whir.Callees

namespace Rv64mc.ProofF.Whir.NovelEval

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff LeanVM.Parameters Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Whir
open Rv64mc.ProofF.Shared.Contracts (EListAtH)

/-- **One call of `novel_eval`**: the entry's registers and memory and the contract's ghosts (the coefficients,
`what`'s words, the blocks in use, the top's bound). -/
structure Ctx where
  env : EnvH
  regs : Reg → Word
  m : MachineState
  cs : List E
  what : List Word
  live : List Hole
  τ : Nat

namespace Ctx

variable (X : Ctx)

/-- The frame's base: the entry's `sp - 0x1c0`. -/
def sp : Word := X.regs .x2 + 0xfffffffffffffe40#64

/-- A frame slot. -/
def at_ (o : Nat) : Word := X.sp + BitVec.ofNat 64 o

/-- `novel_basis`'s `count`: the coefficients' length. -/
def count : Nat := X.cs.length

/-- `what` as the Model's `K`s. -/
def wk : List K := X.what.map BF64.ofBitVec

/-- What the call may write (`NovelEvalC`'s `HeapW`). -/
def Wr : Word → Prop := HeapW X.env X.live [] (fun _ _ _ => False) X.regs X.m

end Ctx

/-! ## The Model's values -/

/-- **The basis after `k` passes** from `[K(1)]`: each pass appends the basis times `what[j]` (the step of
`Model.novelBasisLoop`). -/
def basK (what : List K) : Nat → List K
  | 0 => [1]
  | k + 1 => basK what k ++ (basK what k).map (· * what.getD k 0)

/-- The basis after `k` passes, as words. -/
def basW (X : Ctx) (k : Nat) : List Word := (basK X.wk k).map BF64.toBitVec

/-- **Pass `k`'s products** `basis[t] * what[k]`, as words. -/
def dblW (X : Ctx) (k : Nat) : List Word := ((basK X.wk k).map (· * X.wk.getD k 0)).map BF64.toBitVec

/-- The basis element `t` of pass `k`. -/
def bOf (X : Ctx) (k t : Nat) : Word := (basW X k).getD t 0

/-- Pass `k`'s value `what[k]`. -/
def vOf (X : Ctx) (k : Nat) : Word := X.what.getD k 0

/-- **`k` passes done**: `k` values of `what` read, every pass begun with the basis below `count`. -/
def Passed (count : Nat) (what : List Word) (k : Nat) : Prop := k ≤ what.length ∧ ∀ j < k, 2 ^ j < count

/-- **The loop left after `k` passes**: `what` exhausted, or the basis at least `count` long. -/
def Done (count : Nat) (what : List Word) (k : Nat) : Prop :=
  Passed count what k ∧ (k = what.length ∨ count ≤ 2 ^ k)

/-- **The sum after `i` terms**: `E::sum` of `p * b` over the first `i` pairs of the coefficients and the basis after
`k` passes. -/
def dotK (X : Ctx) (k i : Nat) : E :=
  Model.sumRust (((X.cs.zip (basK X.wk k)).take i).map fun pb => Model.mulKE pb.1 pb.2)

/-! ## The budget -/

/-- **`extend`'s capacity** after a pass from `len` elements in `cap` (`novelGrowP`'s `cap'`). -/
def stepCap (len cap : Nat) : Nat := if cap < 2 * len then max (max (2 * cap) (2 * len)) 4 else cap

/-- **The basis' capacity after `k` passes**: `vec![K(1)]`'s `1`, then `stepCap` at `2^j` elements. -/
def capK : Nat → Nat
  | 0 => 1
  | k + 1 => stepCap (2 ^ k) (capK k)

/-- **The basis fits its capacity**: `2^k ≤ capK k` (so `KBuf`'s length condition holds at `BasAt`, and `capK k`
is never zero). -/
theorem pow_le_capK (k : Nat) : 2 ^ k ≤ capK k := by
  induction k with
  | zero => simp [capK]
  | succ k ih =>
    simp only [capK, stepCap, pow_succ]
    split <;> omega

/-- **One pass's charge** from `len` elements in `cap`: the products' buffer, the reserve's new buffer where it grows
(`novelGrowP`'s summand). -/
def passP (len cap : Nat) : Nat :=
  allocP (GenF.Layouts.K.byteSize * len) +
    (if cap < 2 * len then allocP (GenF.Layouts.K.byteSize * stepCap len cap) else 0)

/-- **The passes' charges** for the first `k` passes. -/
def growP : Nat → Nat
  | 0 => 0
  | k + 1 => growP k + passP (2 ^ k) (capK k)

/-- **The top's bound after `k` passes**: `vec![K(1)]`, then the passes' charges. -/
def spentP (k : Nat) : Nat := allocP GenF.Layouts.K.byteSize + growP k

/-- **`novelP` at a pass's head**: after `k` passes, the spent charges and `novelGrowP` from the basis of `2^k` in
`capK k`. -/
theorem novelP_split {count : Nat} {what : List Word} {k : Nat} (h : Passed count what k) :
    novelP count what = spentP k + novelGrowP count (what.drop k) (2 ^ k) (capK k) := by
  induction k with
  | zero => simp [novelP, spentP, growP, capK]
  | succ k ih =>
    have hk : k < what.length := by have := h.1; omega
    have hc : 2 ^ k < count := h.2 k (by omega)
    rw [ih ⟨by omega, fun j hj => h.2 j (by omega)⟩, List.drop_eq_getElem_cons hk]
    simp only [novelGrowP, show ¬ count ≤ 2 ^ k by omega, ↓reduceIte, spentP, growP, passP, capK, stepCap,
      pow_succ, mul_comm (2 ^ k) 2]
    omega

/-- **`novelP` at the basis done**: no charge is left. -/
theorem novelP_done {count : Nat} {what : List Word} {k : Nat} (h : Done count what k) :
    novelP count what = spentP k := by
  rw [novelP_split h.1]
  rcases h.2 with hk | hk
  · simp [hk, novelGrowP]
  · cases what.drop k with
    | nil => simp [novelGrowP]
    | cons _ _ => simp [novelGrowP, hk]

/-! ## The Model at the basis done -/

/-- The basis after `k` passes has `2^k` words. -/
theorem basK_length (w : List K) (k : Nat) : (basK w k).length = 2 ^ k := by
  induction k with
  | zero => simp [basK]
  | succ k ih => simp [basK, ih, pow_succ]; omega

/-- **`k` passes of `Model.novelBasisLoop`** from `[K(1)]` leave `basK` and `what`'s rest. -/
theorem loop_passed {count : Nat} {w : List K} {k : Nat} (hk : k ≤ w.length) (h : ∀ j < k, 2 ^ j < count) :
    Model.novelBasisLoop count w [1] = Model.novelBasisLoop count (w.drop k) (basK w k) := by
  induction k with
  | zero => simp [basK]
  | succ k ih =>
    rw [ih (by omega) fun j hj => h j (by omega), List.drop_eq_getElem_cons (by omega)]
    have hc : ¬ count ≤ 2 ^ k := by have := h k (by omega); omega
    simp only [Model.novelBasisLoop, basK_length, hc, ↓reduceIte, basK]
    rw [List.getD_eq_getElem _ _ (show k < w.length by omega)]

/-- **The loop left**: `Model.novelBasisLoop` from `[K(1)]` is `basK` at `Done`. -/
theorem loop_done {count : Nat} {what : List Word} {k : Nat} (h : Done count what k) :
    Model.novelBasisLoop count (what.map BF64.ofBitVec) [1] = basK (what.map BF64.ofBitVec) k := by
  rw [loop_passed (by simpa using h.1.1) h.1.2]
  rcases h.2 with hk | hk
  · rw [hk, show (what.map BF64.ofBitVec).drop what.length = [] by simp]; rfl
  · cases (what.map BF64.ofBitVec).drop k with
    | nil => simp [Model.novelBasisLoop]
    | cons _ _ => simp [Model.novelBasisLoop, basK_length, hk]

/-- **The Model's value at the basis done**: the sum of every term where the basis covers `count` (N7's `dotK`, the
return's value), `none` otherwise (the `assert!`'s stop). -/
theorem novelEvalRust_done {X : Ctx} {k : Nat} (h : Done X.count X.what k) :
    Model.novelEvalRust X.cs X.wk = if X.count ≤ 2 ^ k then some (dotK X k X.count) else none := by
  unfold Model.novelEvalRust Model.novelBasisRust
  simp only [show X.cs.length = X.count from rfl, Ctx.wk, loop_done h, basK_length]
  split
  · rename_i hc
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, dotK, Option.some.injEq]
    congr 2
    simp [Ctx.count, Ctx.wk, List.zip_eq_zipWith, List.take_zipWith]
  · rfl

/-! ## The products' vocabulary -/

/-- **`clmul_low`'s class `i`** of an operand. -/
def cls (a : Word) (i : Nat) : Word := a &&& Model.classMask i

/-- **Term `i` of `clmul_low`'s class-`k` sum**: `x_i * y_{(k - i) mod 4}`, the Rust's order. -/
def tm (a b : Word) (k i : Nat) : Word := cls a i * cls b ((k + 4 - i) % 4)

/-- **The first `q + 1` terms** of the class-`k` sum `z_k`. -/
def zp (a b : Word) (k : Nat) : Nat → Word
  | 0 => tm a b k 0
  | q + 1 => zp a b k q ^^^ tm a b k (q + 1)

/-! ## The frame -/

/-- **The frame** after the prologue: `sp`, the thirteen saved registers; the memory outside the entry's write set
kept, the static data, the code. -/
def Fr (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = X.sp ∧
    M.getMem (X.at_ 0x1b8) = X.regs .x1 ∧ M.getMem (X.at_ 0x1b0) = X.regs .x8 ∧
    M.getMem (X.at_ 0x1a8) = X.regs .x9 ∧ M.getMem (X.at_ 0x1a0) = X.regs .x18 ∧
    M.getMem (X.at_ 0x198) = X.regs .x19 ∧ M.getMem (X.at_ 0x190) = X.regs .x20 ∧
    M.getMem (X.at_ 0x188) = X.regs .x21 ∧ M.getMem (X.at_ 0x180) = X.regs .x22 ∧
    M.getMem (X.at_ 0x178) = X.regs .x23 ∧ M.getMem (X.at_ 0x170) = X.regs .x24 ∧
    M.getMem (X.at_ 0x168) = X.regs .x25 ∧ M.getMem (X.at_ 0x160) = X.regs .x26 ∧
    M.getMem (X.at_ 0x158) = X.regs .x27 ∧
    FrameW X.Wr X.m M ∧ X.env.Static M ∧ M.code = X.m.code

/-- **The arguments**, kept: the coefficients' limbs at `a0`, `what`'s words at `a2`. -/
def Ar (X : Ctx) (M : MachineState) : Prop :=
  EListAtH M (X.regs .x10) (X.cs.map Model.limbs) ∧ KListAtH M (X.regs .x12) X.what

/-- **The ghost allocator** with the function's blocks `own` (fresh) and the caller's in use, the top at most
`τ + δ`. -/
def Hp (X : Ctx) (M : MachineState) (own : List Hole) (δ : Nat) : Prop :=
  ∃ h lv, AllocAt X.env.alloc M h lv ∧ lv.Perm (own ++ X.live) ∧ (∀ b ∈ own, b ∉ X.live) ∧
    h.list.hi ≤ X.τ + δ

/-- **The slots from label 41**: `a0`, the allocator's hole list and static. -/
def Sl0 (X : Ctx) (M : MachineState) : Prop :=
  M.getMem (X.at_ 0x8) = X.regs .x10 ∧ M.getMem (X.at_ 0x20) = BitVec.ofNat 64 X.env.alloc.heap + 8#64 ∧
    M.getMem (X.at_ 0x28) = BitVec.ofNat 64 X.env.alloc.heap

/-- **The passes' slots** (labels 43 to 85, where `what` is not empty): `count`, `what`'s end, the masks. -/
def Mks (X : Ctx) (M : MachineState) : Prop :=
  M.getMem (X.at_ 0x10) = 0x0000000055555555#64 ∧ M.getMem (X.at_ 0x18) = X.regs .x11 ∧
    M.getMem (X.at_ 0x30) = X.regs .x12 + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * X.what.length) ∧
    M.getMem (X.at_ 0x90) = 0x000000000000ff00#64 ∧ M.getMem (X.at_ 0x98) = 0x3333333333333333#64 ∧
    M.getMem (X.at_ 0xa0) = 0x0f0f0f0f0f0f0f0f#64 ∧ M.getMem (X.at_ 0xa8) = 0x1111111111111111#64 ∧
    M.getMem (X.at_ 0xe8) = 0x4444444444444444#64 ∧ M.getMem (X.at_ 0xf0) = 0x00000000ff000000#64 ∧
    M.getMem (X.at_ 0x118) = 0x8888888888888888#64 ∧ M.getMem (X.at_ 0x120) = 0x2222222222222222#64

/-- **A buffer of `cap` words at `ptr`** owning `bs` (`BufH`), its first `t` words `ks`'s. -/
def KBuf (M : MachineState) (ptr : Word) (cap : Nat) (ks : List Word) (t : Nat) (bs : List Hole) : Prop :=
  BufH ptr (GenF.Layouts.K.byteSize * cap) bs ∧ ptr.toNat + GenF.Layouts.K.byteSize * cap < 2 ^ 64 ∧
    ks.length ≤ cap ∧
    ∀ j (h : j < ks.length), j < t → M.getMem (ptr + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * j)) = ks[j]

/-- **The basis after `k` passes** in its header at `0x128` (capacity `capK k`, pointer, length `2^k`), owning
`bB`. -/
def BasAt (X : Ctx) (M : MachineState) (k : Nat) (bB : List Hole) : Prop :=
  M.getMem (X.at_ 0x128) = BitVec.ofNat 64 (capK k) ∧ M.getMem (X.at_ 0x138) = BitVec.ofNat 64 (2 ^ k) ∧
    KBuf M (M.getMem (X.at_ 0x130)) (capK k) (basW X k) (2 ^ k) bB

/-- **The passes' frame** (labels 86 to 430) at pass `k`: the frame, the arguments, the slots, `k` passes done and
a value left, the basis. -/
def LF (X : Ctx) (k : Nat) (bB : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Ar X M ∧ Sl0 X M ∧ Mks X M ∧ Passed X.count X.what k ∧ k < X.what.length ∧ BasAt X M k bB

/-- **Pass `k`'s slots** (labels 93 to 430) with `t` products stored: the basis below `count`, the products' buffer
at `0x38` of `2^k` words owning `bD`, its size, length and end, `what`'s cursor, the value's classes and its
reversal's. -/
def PS (X : Ctx) (k t : Nat) (bD : List Hole) (M : MachineState) : Prop :=
  2 ^ k < X.count ∧ KBuf M (M.getMem (X.at_ 0x38)) (2 ^ k) (dblW X k) t bD ∧
    M.getMem (X.at_ 0x40) = BitVec.ofNat 64 (GenF.Layouts.K.byteSize * 2 ^ k) ∧
    M.getMem (X.at_ 0x48) = BitVec.ofNat 64 (2 ^ k) ∧
    M.getMem (X.at_ 0x50) = X.regs .x12 + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * k) ∧
    M.getMem (X.at_ 0x58) = M.getMem (X.at_ 0x38) + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * 2 ^ k) ∧
    M.getMem (X.at_ 0x60) = cls (vOf X k).reverse 3 ∧ M.getMem (X.at_ 0x68) = cls (vOf X k).reverse 2 ∧
    M.getMem (X.at_ 0x70) = cls (vOf X k).reverse 1 ∧ M.getMem (X.at_ 0x78) = cls (vOf X k).reverse 0 ∧
    M.getMem (X.at_ 0x80) = cls (vOf X k) 3 ∧ M.getMem (X.at_ 0x88) = 0x5555555555555555#64 ∧
    M.getMem (X.at_ 0x100) = cls (vOf X k) 2 ∧ M.getMem (X.at_ 0x108) = cls (vOf X k) 1 ∧
    M.getMem (X.at_ 0x110) = cls (vOf X k) 0

/-! ## The cuts -/

/-- **N0, the entry** (label 0): the contract's `Pre`, the entry's registers and memory, the allocator. -/
def N0At (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  r = X.regs ∧ M = X.m ∧ NovelEvalPre X.env X.cs X.what X.live X.τ X.regs X.m ∧
    (∃ h, AllocAt X.env.alloc X.m h X.live ∧ h.list.hi ≤ X.τ)

/-- **N1, pass `k`'s head** (label 91): the basis' length `2^k` in `x19`, `count` in `x20`, `what`'s cursor in `x21`,
the basis' pointer in `x26`, the allocator's static and hole list in `x9`, `x18`, the masks in `x8`, `x25`, `x27`. -/
def N1At (X : Ctx) (k : Nat) (bB : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  LF X k bB r M ∧
    r .x8 = 0x0000000000ff0000#64 ∧ r .x9 = BitVec.ofNat 64 X.env.alloc.heap ∧
    r .x18 = BitVec.ofNat 64 X.env.alloc.heap + 8#64 ∧ r .x19 = BitVec.ofNat 64 (2 ^ k) ∧ r .x20 = X.regs .x11 ∧
    r .x21 = X.regs .x12 + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * k) ∧ r .x25 = 0x000000000000ff00#64 ∧
    r .x26 = M.getMem (X.at_ 0x130) ∧ r .x27 = 0x4444444444444444#64 ∧
    Hp X M bB (spentP k)

/-- **N2, the products' loop head** (label 176) at product `t < 2^k`: the products' cursor in `x7`, the basis' in
`x26`, the masks in `x8`, `x9`, `x23`, `x27`, `x29`. -/
def N2At (X : Ctx) (k t : Nat) (bB bD : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  LF X k bB r M ∧ PS X k t bD M ∧ t < 2 ^ k ∧
    r .x7 = M.getMem (X.at_ 0x38) + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * t) ∧
    r .x26 = M.getMem (X.at_ 0x130) + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * t) ∧
    r .x8 = 0x8888888888888888#64 ∧ r .x9 = 0x1111111111111111#64 ∧ r .x23 = 0x0f0f0f0f0f0f0f0f#64 ∧
    r .x27 = 0x4444444444444444#64 ∧ r .x29 = 0x2222222222222222#64 ∧
    Hp X M (bB ++ bD) (spentP k + allocP (GenF.Layouts.K.byteSize * 2 ^ k))

/-- **N3, the products' body** (label 253) at product `t < 2^k`, with `b = basis[t]`, `v = what[k]`: the cursors at
`0xd0`, `0xf8`, `b`'s classes spilled, `z_0`, `z_1` spilled, `z_2`'s four terms, `b` reversed, `v`'s class 3, the
masks; every live word a term of `b` and `v`. -/
def N3At (X : Ctx) (k t : Nat) (bB bD : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  LF X k bB r M ∧ PS X k t bD M ∧ t < 2 ^ k ∧
    M.getMem (X.at_ 0xd0) = M.getMem (X.at_ 0x38) + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * t) ∧
    M.getMem (X.at_ 0xf8) = M.getMem (X.at_ 0x130) + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * t) ∧
    Hp X M (bB ++ bD) (spentP k + allocP (GenF.Layouts.K.byteSize * 2 ^ k)) ∧
    let b := bOf X k t
    let v := vOf X k
    r .x1 = 0x000000000000ff00#64 ∧
    r .x6 = b.reverse ∧
    r .x9 = 0x1111111111111111#64 ∧
    r .x18 = tm b v 2 0 ∧
    r .x19 = tm b v 2 1 ∧
    r .x20 = cls v 3 ∧
    r .x21 = tm b v 2 2 ∧
    r .x22 = tm b v 2 3 ∧
    r .x30 = 0x3333333333333333#64 ∧
    r .x31 = 0x5555555555555555#64 ∧
    M.getMem (X.at_ 0xb0) = cls b 3 ∧
    M.getMem (X.at_ 0xb8) = cls b 2 ∧
    M.getMem (X.at_ 0xc0) = cls b 1 ∧
    M.getMem (X.at_ 0xc8) = cls b 0 ∧
    M.getMem (X.at_ 0xd8) = zp b v 0 3 ∧
    M.getMem (X.at_ 0xe0) = zp b v 1 3

/-- **N4, pass `k`'s products done** (label 388): every product stored, the mask in `x27`. -/
def N4At (X : Ctx) (k : Nat) (bB bD : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  LF X k bB r M ∧ PS X k (2 ^ k) bD M ∧ r .x27 = 0x4444444444444444#64 ∧
    Hp X M (bB ++ bD) (spentP k + allocP (GenF.Layouts.K.byteSize * 2 ^ k))

/-- **N5, the basis done** (label 431) after `k` passes: the frame, the loop left (`Done`), the basis' length in
`x19`, `count` in `x20`, its pointer in `x26`. -/
def N5At (X : Ctx) (k : Nat) (bB : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Ar X M ∧ Sl0 X M ∧ Done X.count X.what k ∧ BasAt X M k bB ∧
    r .x19 = BitVec.ofNat 64 (2 ^ k) ∧ r .x20 = X.regs .x11 ∧ r .x26 = M.getMem (X.at_ 0x130) ∧
    Hp X M bB (spentP k)

/-- **The sum's frame** (labels 434 to 494): the frame, the loop left with `count ≤ 2^k`, the basis at the pointer
in `0xf8`, its capacity in `0x120`. -/
def SF (X : Ctx) (k : Nat) (bB : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Ar X M ∧ Sl0 X M ∧ Done X.count X.what k ∧ X.count ≤ 2 ^ k ∧
    M.getMem (X.at_ 0x120) = BitVec.ofNat 64 (capK k) ∧
    KBuf M (M.getMem (X.at_ 0xf8)) (capK k) (basW X k) (2 ^ k) bB ∧
    Hp X M bB (spentP k)

/-- **N6, the sum's loop head** (label 444) at term `i < count`: the sum after `i` terms in `x21`, `x20`, the
coefficients' cursor (eight past the term's) in `x23`, the basis' cursor and end in `x25`, `x24`. -/
def N6At (X : Ctx) (k i : Nat) (bB : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  SF X k bB r M ∧ i < X.count ∧
    r .x21 = (Model.limbs (dotK X k i)).1 ∧ r .x20 = (Model.limbs (dotK X k i)).2 ∧
    r .x23 = X.regs .x10 + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * i + 8) ∧
    r .x24 = M.getMem (X.at_ 0xf8) + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * X.count) ∧
    r .x25 = M.getMem (X.at_ 0xf8) + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * i)

/-- **N7, the sum done** (label 482): every term's sum in `x21`, `x20`. -/
def N7At (X : Ctx) (k : Nat) (bB : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  SF X k bB r M ∧ r .x21 = (Model.limbs (dotK X k X.count)).1 ∧ r .x20 = (Model.limbs (dotK X k X.count)).2

end Rv64mc.ProofF.Whir.NovelEval
```

## Appendix B: `Rv64mcFaithful/ProofF/Whir/NovelEval/Parts.lean`, verbatim

```lean
/-
  Rv64mcFaithful.ProofF.Whir.NovelEval.Parts

  **`novel_eval`'s parts as statements** (VSO's discipline, `StackedOpening/Parts.lean`: each part a `def …Goal :
  Prop`, proved later as a theorem of that type by its own agent). Each goal runs from one cut predicate of
  `Cuts.lean` to the next, in continuation form: from the cut's state at its pc, given a continuation from each cut it
  may reach, the run is total. The executor's pc is twice the listing's label.

  | goal | from (label) | to (labels) |
  | --- | --- | --- |
  | `P1Goal` | N0 (0) | N1 at pass 0 (91), N5 after no pass (431, `what` empty); `halt` (518) |
  | `P2Goal` | N1 (91) | N2 at product 0 (176), N5 (431, the basis at least `count` long); `halt` (518) |
  | `P3Goal` | N2 (176) | N3 (253) |
  | `P4Goal` | N3 (253) | N2 at product `t + 1` (176), N4 (388) |
  | `P5Goal` | N4 (388) | N1 at pass `k + 1` (91), N5 after `k + 1` passes (431); the reserve's stop |
  | `P6Goal` | N5 (431) | N6 at term 0 (444), N7 (482, no coefficient); the `assert!` (511) |
  | `P7Goal` | N6 (444) | N6 at term `i + 1` (444), N7 (482) |
  | `P8Goal` | N7 (482) | the return |

  ## Main definitions

  * `Fx`, `AtV`, `Stops`, `Rets`, `Entry`, `Hyp`, `P1Goal` to `P8Goal`
-/

import Rv64mcFaithful.ProofF.Whir.NovelEval.Cuts
import Rv64mcFaithful.ProofF.Shared.Contracts.Field
import Rv64mcFaithful.ProofF.Shared.Contracts.Mem
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitDefs
import Rv64mcFaithful.ProofF.Alloc.DeallocateDefs
import Rv64mcFaithful.ProofF.Alloc.Hyps
import Rv64mc.GenF.Tmpl.Verifier.Whir.NovelEval

namespace Rv64mc.ProofF.Whir.NovelEval

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts Rv64mc.ProofF.Whir
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.ProofF.Alloc.Hyps (DoReserveSpecT)
open Rv64mc.GenF.Verifier.Whir.NovelEval (Link tmpl)

/-- **The program and its callees**: the function's template at `i`, its links, the image's allocator, every callee's
contract (the map's section 7) at the one need `n`, and room for the frame (`0x1c0` bytes) and the deepest callee. -/
structure Fx (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (n : Nat) (top : Word) (m : MachineState) :
    Prop where
  hp : p[i]? = some (tmpl L)
  hL : L.WF p
  hae : env.alloc = AllocEnv.image
  /-- The link's `ALLOCATOR` is the image's allocator static (the inlined `used` updates load it). -/
  hDA : L.d_ALLOCATOR.addr = 0xa0002008#64
  /-- The class mask `0x8888…` the prologue loads (label 48) is static data. -/
  hD8 : (L.d_c8_d07a1b83.addr, 0x8888888888888888#64) ∈ env.data
  hA : AffSpecT env p L.allocateFirstFit.idx
  hM : MemcpyGH env p L.memcpy.idx n
  hD : DeallocSpecTC env p L.deallocate.idx n
  hR : DoReserveSpecT env p L.doReserveAndHandleGlobal.idx n
  hC : ClmulC env p L.clmul.idx n
  hPF : AbortsH env p L.panicFmt.idx n
  hH : HaltH env p L.halt.idx
  room : env.stackLimit.toNat + 0x1c0 + n ≤ top.toNat
  al : top.toNat % 16 = 0
  win : WindowsH env top m

/-- The run from the frame `⟨i, pc, ret, top⟩` is total. -/
abbrev AtV (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame)
    (pc : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, r, M⟩

/-- **The stop continuation** `NovelEvalC` gives, its exact stop: `a0 = 2`, without `Room` at `novelP` or where the
Model is `none` (`novel_basis`'s `assert!`). A part discharges its disjunct at each stop site by a named lemma (a
callee's stop condition to `¬ Room` at `novelP`, or the `assert!`'s test to the Model's `none`), never inside the
`Ok` path. -/
def Stops (X : Ctx) (p : Lprog (Op Reg) Reg) (Q : State rvIsa → Prop) : Prop :=
  ∀ fr st r' m', r' .x10 = 2 ∧ (¬ Room X.env.alloc X.τ (novelP X.count X.what) ∨
      Model.novelEvalRust X.cs X.wk = none) →
    rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩

/-- **The return continuation** `NovelEvalC` gives: its post with the blocks in use the entry's, under `HeapPost` at
no drift, the frame `HeapW`. -/
def Rets (X : Ctx) (p : Lprog (Op Reg) Reg) (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame) : Prop :=
  ∀ r' m', HoldsTH.post X.env
      (fun _regs _m r' m' => HeapPost X.env.alloc X.live [] X.τ 0
        (fun live' => live' = X.live ∧ ∃ v, Model.novelEvalRust X.cs X.wk = some v ∧
          r' .x10 = (Model.limbs v).1 ∧ r' .x11 = (Model.limbs v).2) m')
      (HeapW X.env X.live [] (fun _ _ _ => False)) ret top X.regs X.m r' m' →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩

/-- The entry's facts, as `NovelEvalC` gives them (`HoldsTH.pre`, own `[]`). -/
def Entry (X : Ctx) (need : Nat) (ret top : Word) : Prop :=
  HoldsTH.pre X.env need (fun regs m => (([] : List Hole) = [] ∧
    NovelEvalPre X.env X.cs X.what X.live X.τ regs m) ∧ HeapPre X.env.alloc X.live [] X.τ m) ret top X.regs X.m

variable (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (n need : Nat)

/-- What every goal assumes of the call: the context's environment, the program, the entry, the stop. -/
def Hyp (X : Ctx) (Q : State rvIsa → Prop) (ret top : Word) : Prop :=
  X.env = env ∧ Fx env p i L n top X.m ∧ Entry X need ret top ∧ Stops X p Q

/-- **P1** (labels 0 to 86, 518, 519): the prologue, `vec![K(1)]` (its failure to `halt`), the masks; to pass 0, or
with `what` empty to the basis done. -/
def P1Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest, Hyp env p i L n need X Q ret top →
    (∀ bB r M, N1At X 0 bB r M → AtV p i Q ret top rest 182 r M) →
    (∀ bB r M, N5At X 0 bB r M → AtV p i Q ret top rest 862 r M) →
    ∀ r M, N0At X r M → AtV p i Q ret top rest 0 r M

/-- **P2** (87 to 175): the pass' test (`len >= count` to the basis done; `len == 0`, 87 to 90, refuted), the
products' buffer (its failure to `halt`), `what[k]`'s classes and its reversal's; to product 0. -/
def P2Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest k bB, Hyp env p i L n need X Q ret top →
    (∀ bD r M, N2At X k 0 bB bD r M → AtV p i Q ret top rest 352 r M) →
    (∀ r M, N5At X k bB r M → AtV p i Q ret top rest 862 r M) →
    ∀ r M, N1At X k bB r M → AtV p i Q ret top rest 182 r M

/-- **P3** (176 to 252): the cursors spilled, `basis[t]` loaded, its classes, `z_0`, `z_1` and `z_2`'s terms, its
reversal. -/
def P3Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest k t bB bD, Hyp env p i L n need X Q ret top →
    (∀ r M, N3At X k t bB bD r M → AtV p i Q ret top rest 506 r M) →
    ∀ r M, N2At X k t bB bD r M → AtV p i Q ret top rest 352 r M

/-- **P4** (253 to 387): the reversed products, `z_3`, the high word and the reduction (`basis[t] * what[k]`), the
store; to product `t + 1`, or after the last to the products done. -/
def P4Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest k t bB bD, Hyp env p i L n need X Q ret top →
    (∀ r M, N2At X k (t + 1) bB bD r M → AtV p i Q ret top rest 352 r M) →
    (∀ r M, N4At X k bB bD r M → AtV p i Q ret top rest 776 r M) →
    ∀ r M, N3At X k t bB bD r M → AtV p i Q ret top rest 506 r M

/-- **P5** (388 to 430): `extend`: the reserve where `cap - len < len` (`do_reserve_and_handle`, its stop), the copy
(`memcpy`), the products' buffer freed, the length doubled; to pass `k + 1`, or at `what`'s end to the basis done. -/
def P5Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest k bB bD, Hyp env p i L n need X Q ret top →
    (∀ bB' r M, N1At X (k + 1) bB' r M → AtV p i Q ret top rest 182 r M) →
    (∀ bB' r M, N5At X (k + 1) bB' r M → AtV p i Q ret top rest 862 r M) →
    ∀ r M, N4At X k bB bD r M → AtV p i Q ret top rest 776 r M

/-- **P6** (431 to 443, 511 to 517): the `assert!` (to `panic_fmt` where the basis is shorter than `count`); to term
0, or with no coefficient to the sum done. -/
def P6Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest k bB, Hyp env p i L n need X Q ret top →
    (∀ r M, N6At X k 0 bB r M → AtV p i Q ret top rest 888 r M) →
    (∀ r M, N7At X k bB r M → AtV p i Q ret top rest 964 r M) →
    ∀ r M, N5At X k bB r M → AtV p i Q ret top rest 862 r M

/-- **P7** (444 to 481): term `i`, `p * b` by two `clmul` and their reductions, added; to term `i + 1`, or after the
last to the sum done. -/
def P7Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest k i' bB, Hyp env p i L n need X Q ret top →
    (∀ r M, N6At X k (i' + 1) bB r M → AtV p i Q ret top rest 888 r M) →
    (∀ r M, N7At X k bB r M → AtV p i Q ret top rest 964 r M) →
    ∀ r M, N6At X k i' bB r M → AtV p i Q ret top rest 888 r M

/-- **P8** (482 to 510): the basis freed (`cap == 0`, 483, refuted), the sum returned, the epilogue. -/
def P8Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest k bB, Hyp env p i L n need X Q ret top → Rets X p Q ret top rest →
    ∀ r M, N7At X k bB r M → AtV p i Q ret top rest 964 r M

end Rv64mc.ProofF.Whir.NovelEval
```


## Review round 1 (`review-w2-nv-r1.md`): freeze, five low or info findings

- **NV1-1.** The side-condition sweep omitted `AffPre`'s `size + align ≤ 2^63` at s1 (label 102). It holds: the basis block lies in the heap below the image's top (`Hp`'s `AllocAt`), which bounds `8 · 2^k` far below `2^63`. The same route gives the windows for the basis loads and `memcpy`'s `ReadOk` and `DstOk`. The twin does not check this bound; capture's `AffPre` check covers it at every call.
- **NV1-2.** Refuting `len == 0` at label 92 needs `2^k < 2^64` besides `2^k ≥ 1`, and so does reading the unsigned tests at 91, 393 and 431 (and `capK` at 483) as comparisons of naturals. `KBuf` gives `2^k < 2^64` (section 4).
- **NV1-3.** The `hi >> 63` fact is not new: `hi128_clmul_shr63` (`Shared/Lemmas/FieldBlocks.lean:36`). P4's in-loop reduction does not need it.
- **NV1-4.** The 536 halts in the evidence table are those of the `short` and `w0` kinds, not all at the `assert!`; the reviewer's census (`fuzz_nv.py 600 31 --bound`, rc 0) splits halts into 135 through `panic_fmt`, 41 directly to `halt` and 28 inside `do_reserve_and_handle`, so the reserve's stop in P5 is reached.
- **NV1-5.** Slot `0x120`'s reuse begins with the store at label 433; the map said 432 and is corrected.
