/-
  LeanVM.Guest.B1.Main.AggComplete

  `aggregate_claims`, completely: its body with the values its placement names pinned, and the
  honest words that satisfy it.
-/

module

public import LeanVM.Guest.B1.Main.AggLoops
public import LeanVM.Guest.B1.Main.Aggregate
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.aggregate_claims
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Core.Vc
import LeanVM.KernelRfl
import LeanVM.Core.Value.FieldBits
import LeanVM.Core.Value.Bits
import LeanVM.Core.Value.Tower
import Mathlib.Data.List.GetD

/-!
# `aggregate_claims`, completely

A placed completeness proof (`Common.Demands.completeAt_flatDem`) needs the valuation's words at the
values its path places: the `HeapBuf`s' pointers and sizes, the frame runs' addresses, the callees'
arguments, results and guards, the loads' pointers. `aggFnW`
is `aggregate_claims` with these values as more parameters (`AggPins`), so that a valuation its
relation gives holds them, and `aggW_iff` its condition (`AggW`, its calls in any `C`, `vc`, then the
kernel compares).

`aggW_complete`: on a memory holding the words the body reads itself (`AggMem`: the batching's hints,
the absorbing rows, each a pointer `tk c` and its rate cells (`aggRow`), the runs of the first and last
rows' states and of the last row's permutation, the records `[λ^(2c), bcClaimAt c]`, the sumcheck's
point and the point plus one, the weights `bcWeightAt c`, the claim at `defer_stmt`), an accepting
batching satisfies `AggW` at the honest pins (`aggPinsAt`), its calls unconstrained: the callees are
placed on their own.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest LeanVM.Node
open LeanVM.Core.Value.Keccak (stateOfCells)

@[expose] public section

/-! ## The pinned body -/

/-- The words of `aggregate_claims`' pinned values, in the order of `aggFnW`'s parameters. -/
structure AggPins where
  msgs : E
  star : E
  fr : E
  cr : E
  az : E
  ab : E
  c0 : E
  o0 : E
  abd : E
  lam : E
  pN : E
  lsq : E
  cz : E
  ch : E
  c1 : E
  o1 : E
  be : E
  run : E
  pt : E
  tf : E
  fin : E
  pt1 : E
  wz : E
  ws : E
  c2 : E
  o2 : E
  we : E
  sa : E
  rq : E

/-- The pins as `aggFnW`'s last arguments. -/
def AggPins.vals (p : AggPins) : List E :=
  [p.msgs, p.star, p.fr, p.cr, p.az, p.ab, p.c0, p.o0, p.abd, p.lam, p.pN, p.lsq, p.cz, p.ch, p.c1,
    p.o1, p.be, p.run, p.pt, p.tf, p.fin, p.pt1, p.wz, p.ws, p.c2, p.o2, p.we, p.sa, p.rq]

/-- The pinned values: the buffers (`bc_msgs`, `fresh_row`, `carried_row`, `absorb`, `bc_chain`,
`bc_point`, `bc_point1`, `bc_wsum`) and their sizes' words, the hint `bc_star_hint`, the loops'
guards and first indices, the last row, `λ`, the address of the last row's permutation's run, `λ²`,
the last record, the sumcheck's arguments and results, the last weight, the address of the seed's
run, the last row's pointer. -/
def aggPinVs : List V :=
  [.n (val% «aggregate_claims» "bc_msgs"),
    .n (val% «aggregate_claims» "bytecode_star"),
    .n (val% «aggregate_claims» "fresh_row"),
    .n (val% «aggregate_claims» "carried_row"),
    .n (val% «aggregate_claims» "absorb~5"),
    .n (val% «aggregate_claims» "absorb"),
    .n (val% «aggregate_claims» "s13#1"),
    .n (val% «aggregate_claims» "s13#2"),
    .n (val% «aggregate_claims» "absorbed"),
    .n (val% «aggregate_claims» "lam"),
    .n (val% «aggregate_claims» "s25#3"),
    .n (val% «aggregate_claims» "lam_sq"),
    .n (val% «aggregate_claims» "bc_chain~2"),
    .n (val% «aggregate_claims» "bc_chain"),
    .n (val% «aggregate_claims» "s21#1"),
    .n (val% «aggregate_claims» "s21#2"),
    .n (val% «aggregate_claims» "bc_end"),
    .n (val% «aggregate_claims» "bc_running@1"),
    .n (val% «aggregate_claims» "bc_point"),
    .n (val% «aggregate_claims» "fs0"),
    .n (val% «aggregate_claims» "bc_running@2"),
    .n (val% «aggregate_claims» "bc_point1"),
    .n (val% «aggregate_claims» "bc_wsum~1"),
    .n (val% «aggregate_claims» "bc_wsum"),
    .n (val% «aggregate_claims» "s30#1"),
    .n (val% «aggregate_claims» "s30#2"),
    .n (val% «aggregate_claims» "s31#0"),
    .n (val% «aggregate_claims» "s11.i0:fs_store.s1#0"),
    .n (val% «aggregate_claims» "sp")]

/-- A pinned value, by its place in `aggPinVs`. -/
def pv (i : ℕ) : V := aggPinVs.getD i default

/-- A parameter of `aggregate_claims`. -/
noncomputable def prm (i : ℕ) : V := (fn% «aggregate_claims»).params.getD i default

/-- `aggregate_claims` with its pinned values (`aggPinVs`) as more parameters. -/
noncomputable def aggFnW : Fn :=
  { fn% «aggregate_claims» with params := (fn% «aggregate_claims»).params ++ aggPinVs }

/-- The weights and the claim written: `w[0] = 0`, `aggregate_claims_loop2`, the final claim the
hint times the last weight, the point and the hint at `dst`. -/
def AggWP (C : CallRel) (rd : Reader) (ncg dst : E) (p : AggPins) (rets : List E) : Prop :=
  p.wz = ncg * gen ∧ LoadHolds rd p.ws 0 0 ∧ p.c2 = 1 + ncg ∧ p.o2 = 1 ∧ IsInK p.c2 ∧
    (p.c2 ≠ 0 → C fn_idx% «aggregate_claims_loop2» [p.o2, ncg, p.fr, p.cr, p.pt1, p.ch, p.ws, p.lam] []) ∧
    p.we = p.ws * ncg ∧ ∃ x, LoadHolds rd p.we 0 x ∧ p.fin + p.star * x = 0 ∧
      DstV rd p.pt dst (LoadHolds rd dst 23 p.star ∧ [] = rets) 0 23

/-- After `λ`: `λ²`, record `0` of `bc_chain`, `aggregate_claims_loop1`, the last record's claim,
the address of the last row's permutation's run, `batch_sumcheck__L23` from it, the point plus
one, the weights. -/
def AggTP (C : CallRel) (rd : Reader) (ncg dst : E) (p : AggPins) (N : KeccakState) (rets : List E) :
    Prop :=
  p.lsq = p.lam * p.lam ∧ p.cz = ncg * gen * (ncg * gen) ∧ LoadHolds rd p.ch 0 1 ∧
    LoadHolds rd p.ch 1 0 ∧ p.c1 = 1 + ncg ∧ p.o1 = 1 ∧ IsInK p.c1 ∧
    (p.c1 ≠ 0 → C fn_idx% «aggregate_claims_loop1» [p.o1, ncg, p.ch, p.fr, p.cr, p.lsq, p.lam] []) ∧
    p.be = p.ch * (ncg * ncg) ∧ LoadHolds rd p.be 1 p.run ∧ IsInK p.pN ∧
    (∀ k < 13, ∀ w : E, rd (p.pN.limb 0 * addressOfIndex k) = some w → w = (cellsList N).getD k 0) ∧
    C fn_idx% «batch_sumcheck__L23» [p.pN, p.msgs, p.run, p.pt] [p.tf, p.fin] ∧
    PtV rd p.pt p.pt1 (AggWP C rd ncg dst p rets) 0 23

/-- **`aggregate_claims`' condition, its values pinned**, its calls in `C`. -/
def AggW (C : CallRel) (rd : Reader) (ncg cpi cf cc dst : E) (p : AggPins) (rets : List E) : Prop :=
  readsEven (seedWords.take 8) (seedWords.drop 8) <| p.az = p9 (ncg * gen) ∧ IsInK p.sa ∧
  (∀ k < 13, ∀ w : E, rd (p.sa.limb 0 * addressOfIndex k) = some w → w = (cellsList seedState).getD k 0) ∧
  LoadHolds rd p.ab 0 p.sa ∧ LoadHolds rd p.ab 1 ncg ∧ LoadHolds rd p.ab 2 (word 0 1) ∧
    LoadHolds rd p.ab 3 0 ∧ LoadHolds rd p.ab 4 (word 0 1) ∧ LoadHolds rd p.ab 5 0 ∧
    LoadHolds rd p.ab 6 (word 0 1) ∧ LoadHolds rd p.ab 7 0 ∧ LoadHolds rd p.ab 8 (word 0 1) ∧
    p.c0 = 1 + ncg ∧ p.o0 = 1 ∧ IsInK p.c0 ∧
    (p.c0 ≠ 0 → C fn_idx% «aggregate_claims_loop0» [p.o0, ncg, p.ab, cf, p.fr, cc, p.cr, cpi] []) ∧
    p.abd = p.ab * p9 ncg ∧ LoadHolds rd p.abd 0 p.rq ∧
  ∃ r0, LoadHolds rd p.abd 1 r0 ∧ ∃ r1, LoadHolds rd p.abd 2 r1 ∧
  ∃ r2, LoadHolds rd p.abd 3 r2 ∧ ∃ r3, LoadHolds rd p.abd 4 r3 ∧
  ∃ r4, LoadHolds rd p.abd 5 r4 ∧ ∃ r5, LoadHolds rd p.abd 6 r5 ∧
  ∃ r6, LoadHolds rd p.abd 7 r6 ∧ ∃ r7, LoadHolds rd p.abd 8 r7 ∧
  PermFrom rd p.rq [r0, r1, r2, r3, r4, r5, r6, r7] none fun N ↦
    p.lam = lamOf N ∧ AggTP C rd ncg dst p N rets

/-- **`aggregate_claims`' body, its values pinned, is its condition.** -/
theorem aggW_iff (C : CallRel) (rd : Reader) (ncg cpi cf cc dst : E) (p : AggPins) (rets : List E) :
    aggFnW.Sem C rd ([ncg, cpi, cf, cc, dst] ++ p.vals) rets ↔
      AggW C rd ncg cpi cf cc dst p rets := by
  simp only [AggPins.vals, List.cons_append, List.nil_append]
  unfold aggFnW aggPinVs
  vc [B1.word_gen, word_zero, word_one, word_y_sq]
  kernel_rfl

/-- **A valuation of the pinned body**: the parameters, the body, the pins. -/
theorem aggW_val {C : CallRel} {rd : Reader} {args : List E} {p : AggPins} {rets : List E}
    (h : aggFnW.Sem C rd (args ++ p.vals) rets) :
    ∃ σ : Val, (fn% «aggregate_claims»).params.map σ = args ∧ aggPinVs.map σ = p.vals ∧
      Stmt.HoldsList C rd σ (fn% «aggregate_claims»).body False (· = rets) := by
  obtain ⟨σ, hp, hh⟩ := h
  have hl : ((fn% «aggregate_claims»).params.map σ).length = args.length := by
    have := congrArg List.length hp
    simp only [aggFnW, List.map_append, List.length_append, AggPins.vals, aggPinVs, List.length_map,
      List.length_cons, List.length_nil] at this
    simpa using by omega
  simp only [aggFnW, List.map_append] at hp
  obtain ⟨h1, h2⟩ := List.append_inj hp hl
  exact ⟨σ, h1, h2, hh⟩

/-! ## The honest words -/

/-- The batching's challenge `λ`: the squeeze after the batching's words. -/
def lamA (cs : List ChildClaims) : E := (aggAbs cs).squeeze.1

/-- The running claim after `c` children. -/
def bcClaimAt (cs : List ChildClaims) (c : ℕ) : E :=
  sumE (List.zipWith (fun c l ↦ l.1 * c.freshClaim.bytecodeValue + l.2 * c.carriedClaim.bytecodeValue)
    (cs.take c) (Batch.lambdaPowers (lamA cs) c))

/-- The running weight after `c` children, at the sumcheck's point. -/
def bcWeightAt (cs : List ChildClaims) (h : BatchingHints) (c : ℕ) : E :=
  sumE (List.zipWith (fun c l ↦ l.1 * eqEval c.freshClaim.bytecodePoint (aggRun cs h).1.1 +
    l.2 * eqEval c.carriedClaim.bytecodePoint (aggRun cs h).1.1) (cs.take c)
    (Batch.lambdaPowers (lamA cs) c))

/-- The claim `aggregate_claims` writes: the sumcheck's point, the hinted value. -/
def aggOut (cs : List ChildClaims) (h : BatchingHints) : BytecodeClaim :=
  ⟨(aggRun cs h).1.1, h.finalBytecodeValue⟩

/-- `aggregate_claims`' `HeapBuf` sizes, in allocation order. -/
def aggSizes (m : ℕ) : List ℕ := [46, m, m, 9 * (m + 1), 2 * (m + 1), 23, 23, m + 1]

/-- The buffers' first words, from `b0`. -/
def axLf (b0 : ℕ) : ℕ := b0 + 46
def axLc (m b0 : ℕ) : ℕ := axLf b0 + m
def axAbs (m b0 : ℕ) : ℕ := axLc m b0 + m
def axCh (m b0 : ℕ) : ℕ := axAbs m b0 + 9 * (m + 1)
def axPt (m b0 : ℕ) : ℕ := axCh m b0 + 2 * (m + 1)
def axPt1 (m b0 : ℕ) : ℕ := axPt m b0 + 23
def axW (m b0 : ℕ) : ℕ := axPt1 m b0 + 23

/-- **The honest pins**, the buffers from `b0`: `λ`, the sumcheck's claims, the rows' pointers `tk`
(the seed's run's address `tk 0`), the addresses of the last row's permutation's run `pN` and of
the sumcheck's last run `tf`. -/
def aggPinsAt (m b0 : ℕ) (cs : List ChildClaims) (h : BatchingHints) (tk : ℕ → E) (pN tf : E) :
    AggPins where
  msgs := gen ^ b0
  star := h.finalBytecodeValue
  fr := gen ^ axLf b0
  cr := gen ^ axLc m b0
  az := gen ^ (9 * (m + 1))
  ab := gen ^ axAbs m b0
  c0 := 1 + gen ^ m
  o0 := 1
  abd := gen ^ axAbs m b0 * gen ^ (9 * m)
  lam := lamA cs
  pN := pN
  lsq := lamA cs * lamA cs
  cz := gen ^ (2 * (m + 1))
  ch := gen ^ axCh m b0
  c1 := 1 + gen ^ m
  o1 := 1
  be := gen ^ axCh m b0 * gen ^ (2 * m)
  run := bcClaimAt cs m
  pt := gen ^ axPt m b0
  tf := tf
  fin := (aggRun cs h).1.2
  pt1 := gen ^ axPt1 m b0
  wz := gen ^ (m + 1)
  ws := gen ^ axW m b0
  c2 := 1 + gen ^ m
  o2 := 1
  we := gen ^ axW m b0 * gen ^ m
  sa := tk 0
  rq := tk m

/-- The batching's sponge after the count and the first `c` children's words, as row `c` of the
absorbing table holds it. -/
def aggRow (cs : List ChildClaims) (c : ℕ) : Fs :=
  aggS0.absorbAll (Batch.childCountCells cs.length ++ (cs.take c).flatMap Batch.childCells) dsObserve

/-- **What the memory holds for `aggregate_claims`' own reads** at the buffers from `b0`: the hints, the
absorbing rows (`aggRow`, each a pointer `tk c`, then its rate cells), the runs of the first and last rows' states
and of the last row's permutation at `pN`, the records, the point and the point plus one, the weights, the claim at
`dst`. -/
structure AggMem (rd : Reader) (m b0 : ℕ) (dst : E) (cs : List ChildClaims) (h : BatchingHints)
    (tk : ℕ → E) (pN : E) : Prop where
  msgs : ReadsAt rd (gen ^ b0) (h.sumcheckMessages.flatMap fun g ↦ [g.1, g.2])
  rows : ∀ c ≤ m, LoadHolds rd (gen ^ axAbs m b0 * gen ^ (9 * c)) 0 (tk c) ∧
    ReadsAt rd (gen ^ axAbs m b0 * gen ^ (9 * c) * gen) (rateOf (aggRow cs c).pend)
  run0 : ReadsAt rd (tk 0) (cellsList (aggRow cs 0).state)
  runm : ReadsAt rd (tk m) (cellsList (aggRow cs m).state)
  perm : ReadsAt rd pN (cellsList (aggAbs cs).perm)
  chain : ∀ c ≤ m, ReadsAt rd (gen ^ axCh m b0 * gen ^ (2 * c)) [lamA cs ^ (2 * c), bcClaimAt cs c]
  pt : ReadsAt rd (gen ^ axPt m b0) (aggRun cs h).1.1
  pt1 : ReadsAt rd (gen ^ axPt1 m b0) ((aggRun cs h).1.1.map (1 + ·))
  ws : ∀ c ≤ m, LoadHolds rd (gen ^ axW m b0 * gen ^ c) 0 (bcWeightAt cs h c)
  dst : ReadsAt rd dst (aggOut cs h).toWords

/-! ## Bookkeeping -/

theorem bcClaimAt_zero (cs : List ChildClaims) : bcClaimAt cs 0 = 0 := by
  simp [bcClaimAt, sumE, Batch.lambdaPowers]

theorem bcClaimAt_succ {cs : List ChildClaims} {c : ℕ} (hc : c < cs.length) :
    bcClaimAt cs (c + 1) = bcClaimAt cs c + lamA cs ^ (2 * c) *
      (cs[c].freshClaim.bytecodeValue + lamA cs * cs[c].carriedClaim.bytecodeValue) := by
  simp only [bcClaimAt, lambdaPowers_eq]
  rw [zip_prefix _ _ _ hc]
  ring

theorem bcWeightAt_zero (cs : List ChildClaims) (h : BatchingHints) : bcWeightAt cs h 0 = 0 := by
  simp [bcWeightAt, sumE, Batch.lambdaPowers]

theorem bcWeightAt_succ {cs : List ChildClaims} {h : BatchingHints} {c : ℕ} (hc : c < cs.length) :
    bcWeightAt cs h (c + 1) = bcWeightAt cs h c + lamA cs ^ (2 * c) *
      (eqEval cs[c].freshClaim.bytecodePoint (aggRun cs h).1.1 +
        lamA cs * eqEval cs[c].carriedClaim.bytecodePoint (aggRun cs h).1.1) := by
  simp only [bcWeightAt, lambdaPowers_eq]
  rw [zip_prefix _ _ _ hc]
  ring

theorem aggLam_fst {m : ℕ} {cs : List ChildClaims} (hcl : cs.length = m) :
    (aggLam cs).1 = Batch.lambdaPowers (lamA cs) m := by
  rw [aggLam, hcl]
  rfl

theorem bcClaimAt_last {m : ℕ} {cs : List ChildClaims} (hcl : cs.length = m) :
    bcClaimAt cs m = Batch.batchedClaim cs (aggLam cs).1 := by
  rw [bcClaimAt, aggLam_fst hcl, List.take_of_length_le (by omega)]
  rfl

theorem bcWeightAt_last {m : ℕ} {cs : List ChildClaims} (hcl : cs.length = m) (h : BatchingHints) :
    bcWeightAt cs h m = Batch.batchedBytecodeWeight cs (aggLam cs).1 (aggRun cs h).1.1 := by
  rw [bcWeightAt, aggLam_fst hcl, List.take_of_length_le (by omega)]
  rfl

/-- The claim an accepting batching writes and its final check. -/
theorem batch_out {cs : List ChildClaims} {h : BatchingHints} {out : BytecodeClaim}
    (hb : Batch.batchCore cs h = some out) :
    out = aggOut cs h ∧
      (aggRun cs h).1.2 = h.finalBytecodeValue * Batch.batchedBytecodeWeight cs (aggLam cs).1 (aggRun cs h).1.1 := by
  rw [batch_fs] at hb
  split at hb
  · rename_i hc
    exact ⟨(Option.some.inj hb).symm, hc⟩
  · exact absurd hb (by simp)

theorem eqFold_cons (a b : E) (u v : List E) (k n : ℕ) (e : E) :
    eqFold (a :: u) (b :: v) (k + 1) n e = eqFold u v k n e := by
  rw [eqFold, eqFold, List.range'_succ_left, List.foldl_map]
  rfl

theorem eqEval_fold : ∀ (u r : List E) (e : E), u.length = r.length →
    (List.zipWith (fun x z ↦ 1 + x + z) u r).foldl (· * ·) e = eqFold u (r.map (1 + ·)) 0 u.length e
  | [], [], _, _ => rfl
  | a :: u, b :: r, e, hl => by
    have ih := eqEval_fold u r (e * (1 + a + b)) (by simpa using hl)
    rw [List.zipWith_cons_cons, List.foldl_cons, ih]
    have e1 : eqFold (a :: u) ((1 + b) :: r.map (1 + ·)) 0 (u.length + 1) e =
        eqFold (a :: u) ((1 + b) :: r.map (1 + ·)) 1 u.length (e * (a + (1 + b))) := rfl
    rw [List.length_cons, List.map_cons, e1, eqFold_cons, show (1 : E) + a + b = a + (1 + b) by ring]
  | [], _ :: _, _, hl | _ :: _, [], _, hl => by simp at hl

/-- **`eqProd` at the point plus one is `eqEval`.** -/
theorem eqProd_eq {u r : List E} (hl : u.length = r.length) (h0 : u ≠ []) :
    eqProd u (r.map (1 + ·)) = eqEval u r := by
  obtain ⟨n, hn⟩ : ∃ n, u.length = n + 1 := ⟨u.length - 1, by have := List.length_pos_of_ne_nil h0; omega⟩
  rw [eqEval, eqEval_fold u r 1 hl, eqProd, hn, Nat.add_sub_cancel]
  have e1 : eqFold u (r.map (1 + ·)) 0 (n + 1) 1 =
      eqFold u (r.map (1 + ·)) 1 n (1 * (u.getD 0 0 + (r.map (1 + ·)).getD 0 0)) := rfl
  rw [e1, one_mul]

theorem readsAt_tail {rd : Reader} {p x : E} {xs : List E} (h : ReadsAt rd p (x :: xs)) : ReadsAt rd (p * gen) xs :=
  fun k hk => by
    rw [← pow_one gen, loadHolds_mul_gen_pow]
    have hk' : 1 + k < (x :: xs).length := by simp; omega
    have := h (1 + k) hk'
    rwa [show (x :: xs)[1 + k]'hk' = xs[k] by simp [Nat.add_comm]] at this

/-- **The point plus one, completely**: from `k`, `n` coordinates `rs` at `pt` and `1 +` them at
`pt1`, then `K`. -/
theorem ptV_complete {rd : Reader} {pt pt1 : E} {rs : List E} {K : Prop} (hK : K) :
    ∀ {n k : ℕ}, (∀ j < n, LoadHolds rd pt (k + j) (rs.getD (k + j) 0) ∧
      LoadHolds rd pt1 (k + j) (1 + rs.getD (k + j) 0)) → PtV rd pt pt1 K k n
  | 0, _, _ => hK
  | n + 1, k, hl => by
    obtain ⟨h1, h2⟩ := hl 0 (by omega)
    exact ⟨_, h1, h2, ptV_complete hK fun j hj => by
      have := hl (j + 1) (by omega); rwa [show k + (j + 1) = k + 1 + j by omega] at this⟩

/-- **The words copied, completely**: from `k`, `n` words `rs` at `pt` and at `dst`, then `K`. -/
theorem dstV_complete {rd : Reader} {pt dst : E} {rs : List E} {K : Prop} (hK : K) :
    ∀ {n k : ℕ}, (∀ j < n, LoadHolds rd pt (k + j) (rs.getD (k + j) 0) ∧
      LoadHolds rd dst (k + j) (rs.getD (k + j) 0)) → DstV rd pt dst K k n
  | 0, _, _ => hK
  | n + 1, k, hl => by
    obtain ⟨h1, h2⟩ := hl 0 (by omega)
    exact ⟨_, h1, h2, dstV_complete hK fun j hj => by
      have := hl (j + 1) (by omega); rwa [show k + (j + 1) = k + 1 + j by omega] at this⟩

/-! ## The condition, completely -/

theorem readsAt_prefix {rd : Reader} {p : E} {xs ys : List E} (h : ReadsAt rd p (xs ++ ys)) : ReadsAt rd p xs :=
  fun k hk => by
    have := h k (by simp; omega)
    rwa [List.getElem_append_left hk] at this

theorem isInK_one_add (m : ℕ) : IsInK (1 + gen ^ m) := by
  have := isInK_add (gen_pow_isInK 0) (gen_pow_isInK m); rwa [pow_zero] at this

theorem getD_map0 {α : Type} {l : List α} (f : α → E) {c : ℕ} (hc : c < l.length) :
    (l.map f).getD c 0 = f l[c] := by
  rw [List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_map]

theorem getD_mapL {α : Type} {l : List α} (f : α → List E) {c : ℕ} (hc : c < l.length) :
    (l.map f).getD c [] = f l[c] := by
  rw [List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_map]

variable {rd : Reader} {m b0 : ℕ} {cs : List ChildClaims} {h : BatchingHints} {cpi cf cc dst : E} {tk : ℕ → E}
  {pN tf : E}

/-- **The rows' sponges**: each the one before after its child's words. -/
theorem aggRow_succ {c : ℕ} (hc : c < cs.length) (hw : ChildWordsAt rd cpi cf cc c cs[c]) :
    aggRow cs (c + 1) = (aggRow cs c).absorbAll (l25Words rd cpi cf cc (gen ^ c)) dsObserve := by
  obtain ⟨-, -, -, -, hw'⟩ := kid_words hw
  rw [aggRow, aggRow, List.take_succ_eq_append_getElem hc, List.flatMap_append, List.flatMap_singleton,
    ← List.append_assoc, absorbAll_append, hw']

/-- Every row's sponge has four scalars waiting. -/
theorem aggRow_pend (hcw : ∀ c (hc : c < cs.length), ChildWordsAt rd cpi cf cc c cs[c]) :
    ∀ c ≤ cs.length, (aggRow cs c).pend.length = 4
  | 0, _ => by rw [aggRow, List.take_zero, List.flatMap_nil, List.append_nil, absorb_head]; rfl
  | c + 1, hc => by
    rw [aggRow_succ (by omega) (hcw c (by omega)), l25Words_eq, absorb_blocks rfl dsObserve
      (aggRow_pend hcw c (by omega)) (fun bl hbl ↦ by
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hbl
        simp [l25Blk])]
    rfl

/-- The seed's words are as the even layout says. -/
theorem seedWords_even : (∀ w ∈ seedWords.take 8, w.limb 2 = 0) ∧
    (∀ w ∈ seedWords.drop 8, w.limb 2 = 0) ∧ ((seedWords.drop 8).getD 0 0).limb 1 = 0 := by
  simp [seedWords, word, limb_zero, K.ofBits_zero]

/-- **`aggregate_claims`' pinned condition, completely**: on `m ≥ 1` children of an accepting
batching and a memory holding the honest words (`AggMem`), at the honest pins. -/
theorem aggW_complete {rd : Reader} {m b0 : ℕ} (hm0 : 0 < m)
    {cs : List ChildClaims} (hcl : cs.length = m) {h : BatchingHints} (hrl : h.sumcheckMessages.length = 23)
    {out : BytecodeClaim} (hb : Batch.batchCore cs h = some out)
    {cpi cf cc dst : E} {tk : ℕ → E} {pN tf : E} (hmem : AggMem rd m b0 dst cs h tk pN) :
    AggW (fun _ _ _ ↦ True) rd (gen ^ m) cpi cf cc dst (aggPinsAt m b0 cs h tk pN tf) [] := by
  obtain ⟨-, hfin⟩ := batch_out hb
  have hrs : (aggRun cs h).1.1.length = 23 := by rw [aggRun, bsRun_len, hrl]
  -- row 0: the seed's run, the count and three zeros
  obtain ⟨r00, rate0⟩ := hmem.rows 0 (by omega)
  have s0 := hmem.run0
  rw [Nat.mul_zero, pow_zero, mul_one] at r00 rate0
  have hrow0 : aggRow cs 0 = ⟨Batch.batchSeed, [gen ^ m, 0, 0, 0].map (·, dsObserve)⟩ := by
    rw [aggRow, List.take_zero, List.flatMap_nil, List.append_nil, hcl, absorb_head]
  have hr0 : rateOf ([gen ^ m, 0, 0, 0].map (·, dsObserve)) =
      [gen ^ m, word 0 1, 0, word 0 1, 0, word 0 1, 0, word 0 1] := by
    rw [rateOf_four _ _ rfl (by simp [(gen_pow_isInK m).2, limb_zero])]; rfl
  rw [hrow0, hr0] at rate0
  rw [hrow0, ← seedState_eq] at s0
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := loads8 rate0
  -- row `m`: the last sponge
  obtain ⟨rmm, ratem⟩ := hmem.rows m le_rfl
  have sm := hmem.runm
  have hrowm : aggRow cs m = aggAbs cs := by
    rw [aggRow, List.take_of_length_le (by omega)]
    rfl
  rw [hrowm] at sm ratem
  have hz := rateOf_limb2 (aggAbs cs).pend
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, hr⟩ : ∃ r0 r1 r2 r3 r4 r5 r6 r7,
      rateOf (aggAbs cs).pend = [r0, r1, r2, r3, r4, r5, r6, r7] := by
    have hrl8 : (rateOf (aggAbs cs).pend).length = 8 := by simp [rateOf]
    match rateOf (aggAbs cs).pend, hrl8 with
    | [r0, r1, r2, r3, r4, r5, r6, r7], _ => exact ⟨_, _, _, _, _, _, _, _, rfl⟩
  rw [hr] at ratem hz
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := loads8 ratem
  have hN : keccakF1600 (stateOfCells (cellsOf ([r0, r1, r2, r3, r4, r5, r6, r7] ++
      capOf (aggAbs cs).state)) false) = (aggAbs cs).perm := by
    rw [← hr]; exact permOf_carried (aggAbs cs).state (aggAbs cs).pend
  -- the records, the weights, the point
  have C0 := hmem.chain 0 (by omega)
  rw [Nat.mul_zero, pow_zero, mul_one, pow_zero, bcClaimAt_zero] at C0
  have W0 := hmem.ws 0 (by omega)
  rw [pow_zero, mul_one, bcWeightAt_zero] at W0
  have Pt : ∀ j < 23, LoadHolds rd (gen ^ axPt m b0) (0 + j) ((aggRun cs h).1.1.getD (0 + j) 0) ∧
      LoadHolds rd (gen ^ axPt1 m b0) (0 + j) (1 + (aggRun cs h).1.1.getD (0 + j) 0) := fun j hj => by
    refine ⟨readsAt_load hmem.pt (by omega), ?_⟩
    have := readsAt_load hmem.pt1 (k := 0 + j) (by simp; omega)
    rwa [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, ← List.getD_eq_getElem] at this
  have hK0 := isInK_one_add m
  have hdl : (aggOut cs h).toWords.length = 24 := by
    simp only [aggOut, BytecodeClaim.toWords, List.length_append, hrs, List.length_singleton]
  have Dst : ∀ j < 23, LoadHolds rd dst (0 + j) ((aggRun cs h).1.1.getD (0 + j) 0) := fun j hj => by
    have := readsAt_load hmem.dst (k := 0 + j) (by rw [hdl]; omega)
    simp only [aggOut, BytecodeClaim.toWords] at this
    rwa [List.getD_append _ _ _ _ (by rw [hrs]; omega)] at this
  have D23 : LoadHolds rd dst 23 h.finalBytecodeValue := by
    have := readsAt_load hmem.dst (k := 23) (by rw [hdl]; omega)
    simp only [aggOut, BytecodeClaim.toWords] at this
    rwa [List.getD_append_right _ _ _ _ (by rw [hrs]), hrs, Nat.sub_self, List.getD_cons_zero] at this
  -- after `λ`
  have hTP : AggTP (fun _ _ _ ↦ True) rd (gen ^ m) dst (aggPinsAt m b0 cs h tk pN tf) (aggAbs cs).perm [] := by
    refine ⟨rfl, by show gen ^ (2 * (m + 1)) = gen ^ m * gen * (gen ^ m * gen); rw [← pow_succ, ← pow_add, two_mul],
      C0 0 (by simp), C0 1 (by simp), rfl, rfl, hK0, fun _ => ?_,
      by show gen ^ axCh m b0 * gen ^ (2 * m) = gen ^ axCh m b0 * (gen ^ m * gen ^ m); rw [two_mul, pow_add],
      ?_, (hmem.perm 0 (by simp [cellsList])).1, cells_of_reads hmem.perm, ?_, ptV_complete ?_ Pt⟩
    · trivial
    · exact readsAt_load (hmem.chain m le_rfl) (k := 1) (by simp)
    · trivial
    · refine ⟨pow_succ gen m, W0, rfl, rfl, hK0, fun _ => ?_, rfl, _, hmem.ws m le_rfl, ?_,
        dstV_complete (rs := (aggRun cs h).1.1) ⟨D23, rfl⟩ fun j hj => ⟨(Pt j hj).1, Dst j hj⟩⟩
      · trivial
      · show (aggRun cs h).1.2 + h.finalBytecodeValue * bcWeightAt cs h m = 0
        rw [hfin, bcWeightAt_last hcl, e_add_self]
  have hlam : lamA cs = lamOf (aggAbs cs).perm := by
    rw [lamOf, ← Keccak.challengeOf_cells]
    rfl
  refine (readsEven_iff _ _ _).mpr ⟨seedWords_even.1, seedWords_even.2, ?_, (s0 0 (by simp [cellsList])).1,
    cells_of_reads s0, r00, a1, a2, a3, a4, a5, a6, a7, a8, rfl, rfl, hK0, fun _ => trivial, ?_, rmm, r0, b1, r1, b2, r2, b3, r3, b4,
    r4, b5, r5, b6, r6, b7, r7, b8, permFrom_of_reads sm hz ?_⟩
  · show gen ^ (9 * (m + 1)) = p9 (gen ^ m * gen)
    rw [p9_eq, ← pow_succ, ← pow_mul, Nat.mul_comm]
  · show gen ^ axAbs m b0 * gen ^ (9 * m) = gen ^ axAbs m b0 * p9 (gen ^ m)
    rw [p9_eq, ← pow_mul, Nat.mul_comm]
  · rw [hN]
    exact ⟨hlam, hTP⟩

end
end LeanVM.Guest.B1.Main
