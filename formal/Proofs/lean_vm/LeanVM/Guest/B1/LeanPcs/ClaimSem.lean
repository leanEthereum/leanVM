/-
  LeanVM.Guest.B1.LeanPcs.ClaimSem

  `lean_pcs_claim`'s honest valuation: its forward condition with its observed values given, on the
  loads of a claim's honest memory.
-/

module

public import LeanVM.Guest.B1.LeanPcs.Obs
public import LeanVM.Guest.B1.LeanPcs.ClaimWalk
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Core.Vc
import LeanVM.Core.Value.Bits
import LeanVM.Core.Value.Tower

/-!
# `lean_pcs_claim`, at its honest valuation

`lean_pcs_claim`'s observed function (`Obs.lean`) takes, beside its five arguments, the thirty-three
values a placed proof reads of its body, in the body's order: its three buffers, the root's five
lanes, the pointer of `n`'s byte, the eight words its `match` on the size sets (odd, the pad, the
pairs, the last cell, the claim hash's pairs and tail, the seed's pairs and tail), the loops'
conditions and arguments, the branch's condition, the pointer of the record's value cell, the
pointer of the last element, the hashes' message pointers and the out-of-domain words. `claimObsW`
gives each its honest word, written as the body computes it, so that every equation of the forward
condition on an observed value holds by definition.

* `claimC`: the call relation that gives each callee's returns: a lane's pieces, the two hashes'
  words, told apart by their tails (`rowAt_sel_ne`), nothing for the loops and `lean_pcs_odd_value`;
* `claim_arms`: the condition of a `match` of seventeen arms of constants, each followed by the
  same rest, at the arm of the size; `claim_branch`: a branch whose two arms end alike, the
  nonzero one after two copies;
* `ClaimLoads`: what the condition asks of the memory, as loads;
* **`lean_pcs_claim_sem`**: on those loads, the observed function's relation holds at the honest words.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.B1
open LeanVM.Protocol.Verifier (gen kToNat)

@[expose] public section

/-! ## The callees' returns -/

/-- What each callee of `lean_pcs_claim` returns: a lane's pieces, the claim hash's words `kw` for the
hash whose tail is `ks`, the seed's words `sw` for the other, nothing for the others. -/
noncomputable def claimH (ks : E) (kw sw : List E) : FnId → List E → List E := fun f as ↦
  if f = fn_idx% «lean_pcs_lane» then lanePieces (kToNat ((as.getD 1 0).limb 0))
  else if f = fn_idx% «lean_pcs_shake» then (if as.getD 2 0 = ks then kw else sw) else []

/-- The call relation of `lean_pcs_claim`'s honest valuation. -/
def claimC (ks : E) (kw sw : List E) : CallRel := fun f as rs ↦ rs = claimH ks kw sw f as

theorem claimC_lane {ks : E} {kw sw : List E} {tabs : E} {r : ℕ} (hr : r < 2 ^ 64) :
    claimC ks kw sw fn_idx% «lean_pcs_lane» [tabs, word r 0] (lanePieces r) := by
  have e : claimH ks kw sw fn_idx% «lean_pcs_lane» [tabs, word r 0] =
      lanePieces (kToNat ((word r 0).limb 0)) := ite_pos' rfl
  show lanePieces r = claimH ks kw sw fn_idx% «lean_pcs_lane» [tabs, word r 0]
  rw [e, kToNat_word hr]

/-- The hash at the tail `ks` returns the claim hash's words. -/
theorem claimH_hash (ks : E) (kw sw : List E) (msg kp pad : E) :
    claimH ks kw sw fn_idx% «lean_pcs_shake» [msg, kp, ks, pad] = kw := by
  rw [claimH, ite_neg' (by decide), ite_pos' rfl]
  exact ite_pos' rfl

/-- The hash at another tail returns the seed's words. -/
theorem claimH_seed {ks ss : E} (h : ss ≠ ks) (kw sw : List E) (cells sp pad : E) :
    claimH ks kw sw fn_idx% «lean_pcs_shake» [cells, sp, ss, pad] = sw := by
  rw [claimH, ite_neg' (by decide), ite_pos' rfl]
  exact ite_neg' h

theorem claimH_nil (ks : E) (kw sw : List E) {f : FnId} (h1 : f ≠ fn_idx% «lean_pcs_lane»)
    (h2 : f ≠ fn_idx% «lean_pcs_shake») (as : List E) : claimH ks kw sw f as = [] := by
  rw [claimH, ite_neg' h1, ite_neg' h2]

/-- **The two hashes' tails differ at every size**: the tag is two cells of the claim hash's last
block. -/
theorem rowAt_sel_ne {i : ℕ} (hi : i ≤ 16) : rowAt i 6 ≠ rowAt i 4 := by
  have h : ((List.range 17).all fun i ↦ decide (rowAt i 6 ≠ rowAt i 4)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr (by omega)))

/-! ## A `match` of constants and a branch -/

/-- **The seventeen arms of `lean_pcs_claim`'s `match`**, each its selector's word, its eight constants
and the same rest `R`: at the arm `i`, whose constants are the observed words. -/
theorem claim_arms {a0 o9 o10 o11 o12 o13 o14 o15 o16 : E} {R : Prop} {i : ℕ}
    (hi : i ≤ 16) (h0 : a0 = ofK (addressOfIndex i)) (e9 : o9 = rowAt i 1)
    (e10 : o10 = rowAt i 7) (e11 : o11 = rowAt i 0) (e12 : o12 = rowAt i 2)
    (e13 : o13 = rowAt i 3) (e14 : o14 = rowAt i 4) (e15 : o15 = rowAt i 5)
    (e16 : o16 = rowAt i 6) (hR : R) :
    disjFrom (fun j ↦ a0 = ofK (addressOfIndex j) ∧ o9 = rowAt j 1 ∧ o10 = rowAt j 7 ∧
      o11 = rowAt j 0 ∧ o12 = rowAt j 2 ∧ o13 = rowAt j 3 ∧ o14 = rowAt j 4 ∧ o15 = rowAt j 5 ∧
      o16 = rowAt j 6 ∧ R) 0 16 :=
  (disjFrom_zero_iff _ 16).mpr ⟨i, hi, h0, e9, e10, e11, e12, e13, e14, e15, e16, hR⟩

/-- **A branch whose two arms end with the same rest `T`**, its nonzero arm two copies of a
word. -/
theorem claim_branch {c : E} {B T : Prop} {L1 L2 L3 L4 : E → Prop} {w : E} (hT : T)
    (hz : c = 0 → B) (hnz : c ≠ 0 → ∃ v, L1 v ∧ L2 v ∧ L3 w ∧ L4 w) :
    (c = 0 → B ∧ T) ∧ (c ≠ 0 → ∃ v, L1 v ∧ L2 v ∧ ∃ w, L3 w ∧ L4 w ∧ T) :=
  ⟨fun h ↦ ⟨hz h, hT⟩, fun h ↦
    let ⟨v, h1, h2, h3, h4⟩ := hnz h
    ⟨v, h1, h2, w, h3, h4, hT⟩⟩

/-! ## The honest words and loads -/

/-- **The honest words of `lean_pcs_claim`'s observed values**, in their order, for a claim of `2^n`
words whose root's lanes are `r0`, …, `r4`: the buffers `el`, `msg`, `carry`, then each value as
the body computes it. -/
noncomputable def claimObsW (n : ℕ) (tabs out el msg carry : E) (r0 r1 r2 r3 r4 : ℕ) : List E :=
  [
    el, msg, carry, word r0 0, word r1 0, word r2 0, word r3 0, word r4 0,
    tabs * (gen ^ (n - 16) * word 65536 0), rowAt (n - 16) 1, rowAt (n - 16) 7,
    rowAt (n - 16) 0, rowAt (n - 16) 2, rowAt (n - 16) 3, rowAt (n - 16) 4,
    rowAt (n - 16) 5, rowAt (n - 16) 6, word 1 0 + rowAt (n - 16) 0, word 1 0, msg * word 4 0,
    rowAt (n - 16) 1 + word 1 0, out * word 64 0,
    carry * rowAt (n - 16) 0, msg * rowAt (n - 16) 2, el * (gen ^ (n - 16) * word 65536 0),
    msg * word 4 0, word 1 0 + gen ^ (n - 16) * word 65536 0, word 1 0,
    gen ^ (n - 16) * word 65536 0,
    oodHead + word 0 1 *
        (word n 0 * word 4294967296 0 + word (r0 % 2 ^ 24) 0 * word 1099511627776 0),
    word (r0 / 2 ^ 24) 0 + word (r1 % 2 ^ 24) 0 * word 1099511627776 0 + word 0 1 *
        (word (r1 / 2 ^ 24) 0 + word (r2 % 2 ^ 24) 0 * word 1099511627776 0),
    word (r2 / 2 ^ 24) 0 + word (r3 % 2 ^ 24) 0 * word 1099511627776 0 + word 0 1 *
        (word (r3 / 2 ^ 24) 0 + word (r4 % 2 ^ 24) 0 * word 1099511627776 0),
    word (r4 / 2 ^ 24) 0]

/-- **What `lean_pcs_claim`'s forward condition asks of the memory**, as loads: the tag's cells, the
range checks' reads, the root's lanes at `out`, `n`'s byte, the claim's first two cells and its
first carry as the body sums them, at an even number of variables the claim's last cell and the
value `xv` copied from the elements to `out`, the first element `x0` copied to `out`, and the
hashes' words `k0`, `k1`, `k2`, `s0`, `s1`, `s2` split into `out`. -/
structure ClaimLoads (rd : Reader) (n : ℕ) (tabs out el msg carry : E) (r0 r1 r2 r3 r4 : ℕ)
    (x0 xv k0 k1 k2 s0 s1 s2 : E) : Prop where
  hr0 : r0 < 2 ^ 64
  hr1 : r1 < 2 ^ 64
  hr2 : r2 < 2 ^ 64
  hr3 : r3 < 2 ^ 64
  hr4 : r4 < 2 ^ 64
  tag0 : LoadHolds rd msg 0 claimTag0
  tag1 : LoadHolds rd msg 1 claimTag1
  rcn : ∃ y t1, LoadHolds rd (gen ^ (n - 16)) 0 t1 ∧ word 65536 0 = gen ^ (n - 16) * y ∧
    ∃ t2, LoadHolds rd y 0 t2
  out0 : LoadHolds rd out 0 (word r0 0)
  out1 : LoadHolds rd out 1 (word r1 0)
  out2 : LoadHolds rd out 2 (word r2 0)
  out3 : LoadHolds rd out 3 (word r3 0)
  out4 : LoadHolds rd out 4 (word r4 0)
  nv : LoadHolds rd (tabs * (gen ^ (n - 16) * word 65536 0)) 0 (word n 0)
  cell0 : LoadHolds rd msg 2
      (word 1 0 + word n 0 * word 256 0 + word (r0 % 2 ^ 48) 0 * word 65536 0 +
    word 0 1 * (word (r0 / 2 ^ 48) 0 + word (r1 % 2 ^ 48) 0 * word 65536 0))
  cell1 : LoadHolds rd msg 3 (word (r1 / 2 ^ 48) 0 + word (r2 % 2 ^ 48) 0 * word 65536 0 +
    word 0 1 * (word (r2 / 2 ^ 48) 0 + word (r3 % 2 ^ 48) 0 * word 65536 0))
  carry0 : LoadHolds rd carry 0 (word (r3 / 2 ^ 48) 0 + word (r4 % 2 ^ 48) 0 * word 65536 0 +
    word 0 1 * word (r4 / 2 ^ 48) 0)
  rcp : ∃ y t1, LoadHolds rd (rowAt (n - 16) 0) 0 t1 ∧ word 131072 0 = rowAt (n - 16) 0 * y ∧
    ∃ t2, LoadHolds rd y 0 t2
  inK19 : IsInK (word 1 0 + rowAt (n - 16) 0)
  inK22 : IsInK (rowAt (n - 16) 1 + word 1 0)
  even : rowAt (n - 16) 1 + word 1 0 ≠ 0 → ∃ v, LoadHolds rd (carry * rowAt (n - 16) 0) 0 v ∧
    LoadHolds rd (msg * rowAt (n - 16) 2) 2 v ∧
    LoadHolds rd (el * (gen ^ (n - 16) * word 65536 0)) 1 xv ∧ LoadHolds rd out 6 xv
  el0 : LoadHolds rd el 0 x0
  out5 : LoadHolds rd out 5 x0
  tops : s2.limb 2 = 0
  topk0 : k0.limb 2 = 0
  topk1 : k1.limb 2 = 0
  topk2 : k2.limb 2 = 0
  out7 : LoadHolds rd out 7 s0
  out8 : LoadHolds rd out 8 s1
  out9 : LoadHolds rd out 9 (ofK (s2.limb 0))
  out10 : LoadHolds rd out 10 (ofK (k0.limb 0))
  out11 : LoadHolds rd out 11 ((k0 + ofK (k0.limb 0)) * word 1 0 1)
  out12 : LoadHolds rd out 12 (ofK (k1.limb 0))
  out13 : LoadHolds rd out 13 ((k1 + ofK (k1.limb 0)) * word 1 0 1)
  out14 : LoadHolds rd out 14 (ofK (k2.limb 0))
  inK28 : IsInK (word 1 0 + gen ^ (n - 16) * word 65536 0)

/-- A word split from one with a zero top limb: its low limb, and the rest in `K`. -/
theorem split_low {x : E} (h : x.limb 2 = 0) :
    IsInK (ofK (x.limb 0)) ∧ IsInK ((x + ofK (x.limb 0)) * word 1 0 1) := by
  rw [word_y_inv]
  exact (split_iff x _).mpr ⟨h, rfl⟩

/-- **`lean_pcs_claim`'s observed function on the honest words**, at a size `16 ≤ n ≤ 32`, on the
loads of the claim's memory. -/
theorem lean_pcs_claim_sem {rd : Reader} {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32)
    {tabs point oodp out el msg carry : E} {r0 r1 r2 r3 r4 : ℕ}
    {x0 xv k0 k1 k2 s0 s1 s2 : E}
    (h : ClaimLoads rd n tabs out el msg carry r0 r1 r2 r3 r4 x0 xv k0 k1 k2 s0 s1 s2) :
    (obsFn fn% «lean_pcs_claim» (fnObs fn% «lean_pcs_claim»)).Sem
      (claimC (rowAt (n - 16) 4) [k0, k1, k2] [s0, s1, s2]) rd
      ([gen ^ (n - 16), tabs, point, oodp, out] ++
        claimObsW n tabs out el msg carry r0 r1 r2 r3 r4) [] := by
  show (obsFn fn% «lean_pcs_claim» (fnObs fn% «lean_pcs_claim»)).Sem
    (claimC (rowAt (n - 16) 4) [k0, k1, k2] [s0, s1, s2]) rd
    [
    gen ^ (n - 16), tabs, point, oodp, out, el, msg, carry, word r0 0, word r1 0, word r2 0,
    word r3 0, word r4 0, tabs * (gen ^ (n - 16) * word 65536 0), rowAt (n - 16) 1,
    rowAt (n - 16) 7, rowAt (n - 16) 0, rowAt (n - 16) 2,
    rowAt (n - 16) 3, rowAt (n - 16) 4, rowAt (n - 16) 5, rowAt (n - 16) 6,
    word 1 0 + rowAt (n - 16) 0, word 1 0, msg * word 4 0, rowAt (n - 16) 1 + word 1 0,
    out * word 64 0, carry * rowAt (n - 16) 0, msg * rowAt (n - 16) 2,
    el * (gen ^ (n - 16) * word 65536 0), msg * word 4 0,
    word 1 0 + gen ^ (n - 16) * word 65536 0, word 1 0, gen ^ (n - 16) * word 65536 0,
    oodHead + word 0 1 *
        (word n 0 * word 4294967296 0 + word (r0 % 2 ^ 24) 0 * word 1099511627776 0),
    word (r0 / 2 ^ 24) 0 + word (r1 % 2 ^ 24) 0 * word 1099511627776 0 + word 0 1 *
        (word (r1 / 2 ^ 24) 0 + word (r2 % 2 ^ 24) 0 * word 1099511627776 0),
    word (r2 / 2 ^ 24) 0 + word (r3 % 2 ^ 24) 0 * word 1099511627776 0 + word 0 1 *
        (word (r3 / 2 ^ 24) 0 + word (r4 % 2 ^ 24) 0 * word 1099511627776 0),
    word (r4 / 2 ^ 24) 0] []
  vc []
  obtain ⟨yn, t1n, an, bn, t2n, cn⟩ := h.rcn
  obtain ⟨yp, t1p, ap, bp, t2p, cp⟩ := h.rcp
  obtain ⟨is, js⟩ := split_low h.tops
  obtain ⟨i0, j0⟩ := split_low h.topk0
  obtain ⟨i1, j1⟩ := split_low h.topk1
  obtain ⟨i2, j2⟩ := split_low h.topk2
  refine ⟨h.tag0, h.tag1, yn, t1n, an, bn, t2n, cn,
    _, _, _, _, _, claimC_lane h.hr0, h.out0,
    _, _, _, _, _, claimC_lane h.hr1, h.out1,
    _, _, _, _, _, claimC_lane h.hr2, h.out2,
    _, _, _, _, _, claimC_lane h.hr3, h.out3,
    _, _, _, _, _, claimC_lane h.hr4, h.out4,
    rfl, word n 0, h.nv, h.cell0, h.cell1, h.carry0, ?_⟩
  refine claim_arms (i := n - 16) (by omega) (gen_pow_eq_ofK _) rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine ⟨yp, t1p, ap, bp, t2p, cp, h.inK19, fun _ ↦ rfl, h.inK22,
    claim_branch (w := xv) ?_ (fun _ ↦ rfl) h.even⟩
  exact ⟨k0, k1, k2, (claimH_hash _ _ _ _ _ _).symm, s0, s1, s2,
    (claimH_seed (rowAt_sel_ne (by omega)) _ _ _ _ _).symm, x0, h.el0, h.out5,
    ofK (s2.limb 0), is, js, h.out7, h.out8, h.out9, ofK (k0.limb 0), i0, j0, ofK (k1.limb 0), i1,
    j1, ofK (k2.limb 0), i2, j2, h.out10, h.out11, h.out12, h.out13, h.out14, rfl, rfl, rfl,
    h.inK28, fun _ ↦ rfl, trivial⟩

end
end LeanVM.Guest.B1.LeanPcs
