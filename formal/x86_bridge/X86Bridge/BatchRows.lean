module

public import X86Bridge.FieldInvE
public import X86Bridge.HashSponge
public import LeanVM.Parameters.Field
public import X86.Pilot.DotRowsTask
public import X86.Pilot.NC15Model
public import LeanVM.FvEntry.Batch

/-!
# `dot_rows`: the x86 model is `formal/`'s row dot product

`aggregate_deferred_claims` reduces the table's rows against the low challenges' `eq` table with `Prover::dot_rows`
(`FvEntry.Batch.aggregateDeferredClaims`' `rows`: `Σ_low ofK(table[r·block + low]) · lowEq[low]`). Its pool task's
contract (`DotRowsTask`, at its address `Program.dotRowsTask`) writes, per row, each limb's unreduced sum of carry-less
products reduced once (`dotOf`). Here:

* `red64_xor`: the reduction is linear;
* `kOf_dot`: a limb's reduced sum is the sum in `K` of the limb's products;
* `dotOf_eq`: the row's two limbs are, in `E`, the dot product `Σ_j w_j · ofK(row_j)`;
* `foldl_range_eq`: `formal/`'s loop (`Array.range`, `foldl`) is that sum;
* `slot_eq`: `bytecode_sums`' `combine_rows` fold block task (`NC15Model`, at its address `SweepFProgram`) leaves in
  slot `t` the unreduced sum whose two limbs, reduced, are `Σ_k w_k · ofK(row_k[t])` over the block's rows, the
  products `formal/`'s `bytecodeSums` adds (`Σ_r eq[r] · ofK(table[r·block + low])`).
-/

@[expose] public section

namespace X86Bridge.Batch

open LeanVM.Parameters X86 X86.Pilot.DotRowsTask
open X86.Pilot.ReduceMap (red64)

/-- **`gf2_64::reduce` is linear.** -/
theorem red64_xor (a b c d : BitVec 64) : red64 (a ^^^ b) (c ^^^ d) = red64 a c ^^^ red64 b d := by
  simp only [red64, BitVec.ushiftRight_xor_distrib, BitVec.shiftLeft_xor_distrib]
  ac_rfl

theorem red64_zero : red64 0 0 = 0 := by decide

theorem kOf_xor (a b : BitVec 64) : BF64.ofBitVec (a ^^^ b) = BF64.ofBitVec a + BF64.ofBitVec b := rfl

/-- **A limb's reduced sum is the sum in `K` of its products.** -/
theorem kOf_dot (m : MachineData) (c i : Nat) : ∀ k : Nat,
    BF64.ofBitVec (red64 (aLo m c i k) (aHi m c i k)) =
      ((List.range k).map fun j => BF64.ofBitVec (wt m c j) * BF64.ofBitVec (rowW m i j)).sum
  | 0 => by
    rw [aLo, aHi, red64_zero]
    rfl
  | k + 1 => by
    rw [aLo, aHi, red64_xor, kOf_xor, kOf_dot m c i k, List.range_succ, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton, pLo, pHi, ← X86.Pilot.XmulXAt.mulF64, X86Bridge.Field.kOf_mulF64]

/-- Limbwise sums of products are a sum of products in `E`. -/
theorem ofLimbs_sum (f g h : Nat → K) : ∀ n : Nat,
    E.ofLimbs ((List.range n).map fun j => f j * h j).sum ((List.range n).map fun j => g j * h j).sum =
      ((List.range n).map fun j => E.ofLimbs (f j) (g j) * ofK (h j)).sum
  | 0 => X86Bridge.Field.ofLimbs_zero
  | n + 1 => by
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    rw [← ofLimbs_sum f g h n]
    simp only [ofLimbs_eq, ofK_add, ofK_mul]
    ring

/-- **Row `i`'s slot holds its dot product with the weights**, in `E`. -/
theorem dotOf_eq (m : MachineData) (i : Nat) :
    Hash.eOf (dotOf m i 0) (dotOf m i 1) =
      ((List.range (nOf m)).map fun j => Hash.eOf (wt m 0 j) (wt m 1 j) * ofK (BF64.ofBitVec (rowW m i j))).sum := by
  rw [Hash.eOf, dotOf, dotOf, kOf_dot, kOf_dot]
  exact ofLimbs_sum _ _ _ _

/-- Post: each slot of the task's range holds its row's dot product. -/
theorem post_rows {m m' : MachineData} (hq : Post m m') {i : Nat} (hs : sOf m ≤ i)
    (he : i < X86.Pilot.DotRowsTask.eOf m) :
    Hash.eOf (word m'.dmem (outAt m i)) (word m'.dmem (outAt m i + BitVec.ofNat 64 8)) =
      ((List.range (nOf m)).map fun j => Hash.eOf (wt m 0 j) (wt m 1 j) * ofK (BF64.ofBitVec (rowW m i j))).sum := by
  rw [(hq.1 i hs he).1, (hq.1 i hs he).2]
  exact dotOf_eq m i

/-- `formal/`'s row loop is the dot product. -/
theorem foldl_range_eq (r : Nat → K) (w : Nat → E) (n : Nat) :
    (Array.range n).foldl (fun acc j => acc + ofK (r j) * w j) 0 =
      ((List.range n).map fun j => w j * ofK (r j)).sum := by
  rw [← Array.foldl_toList, Array.toList_range]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, List.foldl_cons, List.foldl_nil, mul_comm]

/-! ## `combine_rows`' fold block -/

/-- An XOR of carry-less products' halves, reduced, is the sum in `K` of the products. -/
theorem kOf_xs (a b : Nat → BitVec 64) : ∀ n : Nat,
    BF64.ofBitVec (red64 (X86.Pilot.NC15Model.xs n fun k => (BitVec.clmul (a k) (b k)).extractLsb' 0 64)
        (X86.Pilot.NC15Model.xs n fun k => (BitVec.clmul (a k) (b k)).extractLsb' 64 64)) =
      ((List.range n).map fun k => BF64.ofBitVec (a k) * BF64.ofBitVec (b k)).sum
  | 0 => by
    rw [X86.Pilot.NC15Model.xs, X86.Pilot.NC15Model.xs, red64_zero]
    rfl
  | n + 1 => by
    rw [X86.Pilot.NC15Model.xs, X86.Pilot.NC15Model.xs, red64_xor, kOf_xor, kOf_xs a b n, List.range_succ,
      List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ← X86.Pilot.XmulXAt.mulF64,
      X86Bridge.Field.kOf_mulF64]

section
open X86.Pilot.NC15Model

/-- Limb `h` of slot `t` after block `b`, reduced: the sum in `K` of the block's limb-`h` products. -/
theorem slot_limb (m : MachineData) (b t h : Nat) (ht : t < wF m) :
    BF64.ofBitVec (red64 (slotV m b t (2 * h)) (slotV m b t (2 * h + 1))) =
      ((List.range (hiT m b - loT m b)).map fun k =>
        BF64.ofBitVec (X86.Pilot.NC15Model.wt m (loT m b + k) h) * BF64.ofBitVec (row m (loT m b + k) t)).sum := by
  have e0 : (fun k => termW m (loT m b + k) t (2 * h)) = fun k =>
      (BitVec.clmul (X86.Pilot.NC15Model.wt m (loT m b + k) h) (row m (loT m b + k) t)).extractLsb' 0 64 :=
    funext fun k => by
      rw [termW, ite_eq_left ht, show 2 * h / 2 = h by omega, show 64 * (2 * h % 2) = 0 by omega]
  have e1 : (fun k => termW m (loT m b + k) t (2 * h + 1)) = fun k =>
      (BitVec.clmul (X86.Pilot.NC15Model.wt m (loT m b + k) h) (row m (loT m b + k) t)).extractLsb' 64 64 :=
    funext fun k => by
      rw [termW, ite_eq_left ht, show (2 * h + 1) / 2 = h by omega, show 64 * ((2 * h + 1) % 2) = 64 by omega]
  rw [slotV, slotV, accV, accV, e0, e1]
  exact kOf_xs (fun k => X86.Pilot.NC15Model.wt m (loT m b + k) h) (fun k => row m (loT m b + k) t) _

/-- **Slot `t` after block `b`, reduced limb by limb, is `Σ_k w_k · ofK(row_k[t])`** over the block's rows. -/
theorem slot_eq (m : MachineData) (b t : Nat) (ht : t < wF m) :
    Hash.eOf (red64 (slotV m b t 0) (slotV m b t 1)) (red64 (slotV m b t 2) (slotV m b t 3)) =
      ((List.range (hiT m b - loT m b)).map fun k =>
        Hash.eOf (X86.Pilot.NC15Model.wt m (loT m b + k) 0) (X86.Pilot.NC15Model.wt m (loT m b + k) 1) *
          ofK (BF64.ofBitVec (row m (loT m b + k) t))).sum := by
  have h0 := slot_limb m b t 0 ht
  have h1 := slot_limb m b t 1 ht
  rw [Hash.eOf, h0, h1]
  exact ofLimbs_sum _ _ _ _

end

end X86Bridge.Batch

end
