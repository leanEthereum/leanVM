module

public import X86Bridge.FieldLanes
public import X86Bridge.BatchRows
public import X86.Pilot.FieldDot

/-!
# `field::dot`: the x86 model is `formal/`'s `dot`

`DeferredBytecodeClaim::from_sums` is `dot(eq_table_serial(point[..BLOCK_VARS]), sums)` (`FvEntry.Batch.claimFromSums`,
`bytecodeValue`: `dot (eqKernel (point.take blockVars)) sums`). `field::dot`'s contract (`FieldDot`, at its address
`Program.fieldDot`) returns `rv`: the chunks of eight accumulated unreduced (`mul_unreduced`'s Karatsuba words) and
reduced once, then the tail's products (`lanes::mul`). Here, with `G_SPILL` the table `field::mul` reads (`GSpill`),
`rv_eq`: its two limbs are `formal/`'s `dot` of the two slices read as elements (`elems`).
-/

@[expose] public section

namespace X86Bridge.Batch

open LeanVM.Parameters X86 X86.Pilot.FieldDot
open X86.Pilot.ReduceMap (red64)
open X86.Pilot.LayerMulAdd (mulE)

/-! ## Sums -/

theorem red64_xs (f g : Nat → BitVec 64) : ∀ n : Nat, red64 (xs n f) (xs n g) = xs n fun k => red64 (f k) (g k)
  | 0 => red64_zero
  | n + 1 => by rw [xs, xs, xs, red64_xor, red64_xs f g n]

theorem kOf_xsD (f : Nat → BitVec 64) : ∀ n : Nat,
    BF64.ofBitVec (xs n f) = ((List.range n).map fun k => BF64.ofBitVec (f k)).sum
  | 0 => rfl
  | n + 1 => by
    rw [xs, kOf_xor, kOf_xsD f n, List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton]

/-- Chunks of eight, in order, are the range. -/
theorem sum_chunks (f : Nat → K) : ∀ nb : Nat,
    ((List.range nb).map fun t => ((List.range 8).map fun e => f (8 * t + e)).sum).sum =
      ((List.range (8 * nb)).map f).sum
  | 0 => rfl
  | nb + 1 => by
    rw [List.range_succ (n := nb), List.map_append, List.sum_append, sum_chunks f nb, List.map_singleton,
      List.sum_singleton,
      Nat.mul_succ, List.range_add, List.map_append, List.sum_append, List.map_map]
    rfl

theorem sum_split (f : Nat → K) (a b : Nat) :
    ((List.range a).map f).sum + ((List.range b).map fun i => f (a + i)).sum = ((List.range (a + b)).map f).sum := by
  rw [List.range_add, List.map_append, List.sum_append, List.map_map]
  rfl

theorem foldl_add (l : List E) : ∀ a : E, l.foldl (· + ·) a = a + l.sum := by
  induction l with
  | nil => exact fun a => (add_zero a).symm
  | cons x l ih => exact fun a => by rw [List.foldl_cons, ih, List.sum_cons, add_assoc]

/-- Limbwise sums are a sum in `E`. -/
theorem ofLimbs_sumL (f g : Nat → K) : ∀ n : Nat,
    E.ofLimbs ((List.range n).map f).sum ((List.range n).map g).sum =
      ((List.range n).map fun j => E.ofLimbs (f j) (g j)).sum
  | 0 => X86Bridge.Field.ofLimbs_zero
  | n + 1 => by
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    rw [← ofLimbs_sumL f g n]
    simp only [ofLimbs_eq, ofK_add]
    ring

/-! ## The dot product -/

/-- Coefficient `c` of the product of element `i` of `A` by element `i` of `B`. -/
def prodW (d : DataMem) (A B : BitVec 64) (i c : Nat) : BitVec 64 :=
  mulE (eW d A i 0) (eW d A i 1) (eW d B i 0) (eW d B i 1) c

/-- The `n` elements at `P`. -/
def elems (d : DataMem) (P : BitVec 64) (n : Nat) : List E :=
  (List.range n).map fun i => Hash.eOf (eW d P i 0) (eW d P i 1)

/-- The chunks' sum, reduced: the products of the first `8 nb` elements. -/
theorem kOf_vsum (d : DataMem) (A B : BitVec 64) (nb c : Nat) :
    BF64.ofBitVec (red64 (vsum d A B nb c 0) (vsum d A B nb c 1)) =
      ((List.range (8 * nb)).map fun i => BF64.ofBitVec (prodW d A B i c)).sum := by
  unfold vsum
  rw [red64_xs, kOf_xsD, ← sum_chunks]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  rw [red64_xs, kOf_xsD]
  rfl

theorem pair_lo (hi lo : BitVec 64) : (X86.Model.pair hi lo).extractLsb' 0 64 = lo :=
  BitVec.extractLsb'_append_eq_right

theorem pair_hi (hi lo : BitVec 64) : (X86.Model.pair hi lo).extractLsb' 64 64 = hi :=
  BitVec.extractLsb'_append_eq_left

section
variable {hHost : XHost}

/-- A tail product's coefficient `c` is the product's. -/
theorem tprod_lane {m : MachineData} (hg : X86Bridge.Field.GSpill (gOf m)) (i : Nat) {c : Nat} (hc : c < 2) :
    (tprod (gOf m) m.dmem (aP m) (bP m) i).extractLsb' (64 * c) 64 = prodW m.dmem (aP m) (bP m) i c := by
  rw [show tprod (gOf m) m.dmem (aP m) (bP m) i = X86.Model.mulF128 (gOf m)
      (X86.Model.pair (eW m.dmem (aP m) i 1) (eW m.dmem (aP m) i 0))
      (X86.Model.pair (eW m.dmem (bP m) i 1) (eW m.dmem (bP m) i 0)) from rfl,
    X86Bridge.Field.mulF128_lane _ _ _ hg hc, pair_lo, pair_hi, pair_lo, pair_hi]
  rfl

/-- Coefficient `c` of the result: the sum of the products' coefficients, both slices non-empty. -/
theorem kOf_part {m : MachineData} (hg : X86Bridge.Field.GSpill (gOf m)) {c : Nat} (hc : c < 2) :
    BF64.ofBitVec (part m c (nOf m % 8)) =
      ((List.range (nOf m)).map fun i => BF64.ofBitVec (prodW m.dmem (aP m) (bP m) i c)).sum := by
  rw [part, kOf_xor, kOf_vsum, kOf_xsD]
  have e : ∀ k, (tprod (gOf m) m.dmem (aP m) (bP m) (8 * nb m + k)).extractLsb' (64 * c) 64 =
      prodW m.dmem (aP m) (bP m) (8 * nb m + k) c := fun k => tprod_lane hg _ hc
  simp only [e]
  rw [sum_split, nb, Nat.div_add_mod]

/-- **`field::dot` is `formal/`'s `dot`** of the two slices, under `G_SPILL` and the Rust's length assertion. -/
theorem rv_eq {m : MachineData} (hg : X86Bridge.Field.GSpill (gOf m))
    (heq : nOf m ≠ 0 → mOf m ≠ 0 → nOf m = mOf m) :
    Hash.eOf (rv m 0) (rv m 1) =
      LeanVM.Protocol.Verifier.dot (elems m.dmem (aP m) (nOf m)) (elems m.dmem (bP m) (mOf m)) := by
  by_cases h0 : nOf m = 0 ∨ mOf m = 0
  · rw [rv, rv, ite_eq_left h0, ite_eq_left h0]
    rcases h0 with h0 | h0
    · rw [elems, h0]
      exact X86Bridge.Field.ofLimbs_zero
    · rw [elems, elems, h0, List.range_zero, List.map_nil, LeanVM.Protocol.Verifier.dot, List.zipWith_nil_right]
      exact X86Bridge.Field.ofLimbs_zero
  · have hn : nOf m = mOf m := heq (fun h => h0 (Or.inl h)) (fun h => h0 (Or.inr h))
    rw [rv, rv, ite_eq_right h0, ite_eq_right h0, Hash.eOf, kOf_part hg (by decide), kOf_part hg (by decide),
      ofLimbs_sumL,
      LeanVM.Protocol.Verifier.dot, foldl_add, zero_add, elems, elems, ← hn, List.zipWith_map, List.zipWith_self]
    refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
    exact X86Bridge.Field.mulE_toE _ _ _ _

end

end X86Bridge.Batch

end
