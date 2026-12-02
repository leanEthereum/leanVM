module

public import X86Bridge.PinBusShare
public import X86Bridge.PinEqSums
public import X86.Pilot.LeafBalanceEqTab
public import X86.Pilot.DRdFoldKit

/-!
# `prove_balance`'s `eq_sums` (`LeafBalanceModel.eqSumsV`) and P8d's slots

`eqSumsV_col`: one column of `2^n` words at a point of `n` coordinates sums, read as `E`, to
`Σ_x eqAt(z, x) · col[x]`: `SplitEq`'s tables are `eq_table`'s model (`eqTable_eqTab_all`), `eqAt` of the low and the
high coordinates (`elE_eqTab`), the rows' tiles cover `[0, 2^n)` (as `eqSums_ok`). `mleK_sum`: `formal/`'s `mleK` is
that sum. `slots_pin`: `SlotsPin` from `PubsBc` (the slot columns are the stacked bytecode's chunks).
-/

@[expose] public section

namespace X86Bridge.Pin

open Finset
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open LeanVM.Protocol.KeccakGkr (eqAt eqAt_append eqAt_mod)
open X86.Model (V)
open X86.Model.Primitives.Multilinear (rOf lb nh loT hiT)
open X86Bridge.BatchAD (vE)
open X86Bridge.BatchSums (elE)
open X86.Pilot.LeafBalanceModel (In)

/-! ## Sums of registers -/

theorem foldl_add (l : List E) (a : E) : l.foldl (· + ·) a = a + l.sum := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons, ih, List.sum_cons, add_assoc]

theorem vE_sumE (l : List V) : vE (X86.Pilot.StackOpenModel.sumE l) = (l.map vE).sum := by
  unfold X86.Pilot.StackOpenModel.sumE
  rw [vE_foldl_xor, foldl_add, BatchAD.vE_zero, zero_add]

/-- `w.mul_base(v)` is `w · v`. -/
theorem vE_mulBase (w : V) (v : BitVec 64) :
    vE (X86.Pilot.LeafBalanceModel.mulBase w v) = vE w * ofK (BF64.ofBitVec v) := by
  unfold X86.Pilot.LeafBalanceModel.mulBase
  rw [BatchAD.vE_pair]
  unfold vE X86Bridge.Hash.eOf
  rw [X86Bridge.Field.kOf_mulF64, X86Bridge.Field.kOf_mulF64]
  simp only [ofLimbs_eq, ofK_mul]
  have e1 : X86.Pilot.FieldPowers.lo w = X86.Pilot.ADModel.lo w := rfl
  have e2 : X86.Pilot.FieldPowers.hi w = X86.Pilot.ADModel.hi w := rfl
  rw [e1, e2]
  ring

theorem vE_mulE (a b : V) : vE (X86.Pilot.StackOpenModel.mulE a b) = vE a * vE b := BatchAD.vE_mul a b

theorem lsum_range (f : ℕ → E) (n : ℕ) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := lsum_fsum f n

/-! ## `SplitEq`'s tables -/

theorem toV_rOf (z : List V) (k : ℕ) : X86.Pilot.EqTableSerial.toV (rOf z k) = z.getD k 0 := by
  unfold rOf X86.Pilot.EqTableSerial.toV
  exact X86.Pilot.DRd.F2.pair_hl _

theorem take_rOf (z : List V) {L : ℕ} (hL : L ≤ z.length) :
    z.take L = (List.range L).map (X86.Pilot.EqTableSerial.toV ∘ rOf z) := by
  apply List.ext_getElem (by simp; omega)
  intro k h1 h2
  simp only [List.getElem_take, List.getElem_map, List.getElem_range, Function.comp_apply, toV_rOf,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k < z.length by simp at h1; omega), Option.getD_some]

theorem drop_rOf (z : List V) (L : ℕ) :
    z.drop L = (List.range (z.length - L)).map (X86.Pilot.EqTableSerial.toV ∘ fun k => rOf z (k + L)) := by
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp only [List.getElem_drop, List.getElem_map, List.getElem_range, Function.comp_apply, toV_rOf,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k + L < z.length by simp at h1; omega),
    Option.getD_some, Nat.add_comm L k]

theorem splitEq_lo (z : List V) :
    (X86.Pilot.LeafBalanceModel.splitEq z).lo = (List.range (2 ^ lb z.length)).map
      (X86.Pilot.EqTableSerial.toV ∘ loT z) := by
  unfold X86.Pilot.LeafBalanceModel.splitEq
  simp only
  rw [take_rOf z (by omega), X86.Pilot.LeafBalanceEqTab.eqTable_eqTab_all]
  rfl

theorem splitEq_hi (z : List V) :
    (X86.Pilot.LeafBalanceModel.splitEq z).hi = (List.range (2 ^ nh z.length)).map
      (X86.Pilot.EqTableSerial.toV ∘ hiT z) := by
  unfold X86.Pilot.LeafBalanceModel.splitEq
  simp only
  rw [drop_rOf z, X86.Pilot.LeafBalanceEqTab.eqTable_eqTab_all]
  rfl

theorem splitEq_bits (z : List V) : (X86.Pilot.LeafBalanceModel.splitEq z).loBits = lb z.length := rfl

theorem lo_getD (z : List V) {i : ℕ} (hi : i < 2 ^ lb z.length) :
    vE ((X86.Pilot.LeafBalanceModel.splitEq z).lo.getD i 0) = eqAt (zL z) i := by
  rw [splitEq_lo, X86.Pilot.LeafBalanceEqTab.getD_map_range hi, Function.comp_apply, BatchSums.vE_toV, loT,
    elE_eqTab _ _ hi]

theorem hi_getD (z : List V) {h : ℕ} (hh : h < 2 ^ nh z.length) :
    vE ((X86.Pilot.LeafBalanceModel.splitEq z).hi.getD h 0) = eqAt (zH z) h := by
  rw [splitEq_hi, X86.Pilot.LeafBalanceEqTab.getD_map_range hh, Function.comp_apply, BatchSums.vE_toV, hiT,
    elE_eqTab _ _ hh]

theorem splitEq_lo_len (z : List V) : (X86.Pilot.LeafBalanceModel.splitEq z).lo.length = 2 ^ lb z.length := by
  rw [splitEq_lo, List.length_map, List.length_range]

theorem splitEq_hi_len (z : List V) : (X86.Pilot.LeafBalanceModel.splitEq z).hi.length = 2 ^ nh z.length := by
  rw [splitEq_hi, List.length_map, List.length_range]

/-! ## One column -/

/-- **`eq_sums` of one column of `2^n` words** at a point of `n` coordinates. -/
theorem eqSumsV_col (z : List V) (c : List (BitVec 64)) (hc : c.length = 2 ^ z.length) :
    (X86.Pilot.LeafBalanceModel.eqSumsV z [c]).map vE =
      [∑ x ∈ range (2 ^ z.length), eqAt (z.map vE) x * ofK (BF64.ofBitVec (c.getD x 0))] := by
  have hLH : 2 ^ lb z.length * 2 ^ nh z.length = 2 ^ z.length := by
    rw [← Nat.pow_add]
    unfold nh lb
    congr 1
    omega
  unfold X86.Pilot.LeafBalanceModel.eqSumsV
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, splitEq_hi_len, splitEq_lo_len]
  rw [vE_sumE, List.map_map, lsum_range, ← hLH, ← sum_tiles]
  refine Finset.sum_congr rfl fun h hh => ?_
  have hh' := Finset.mem_range.mp hh
  have hrow : h * 2 ^ (X86.Pilot.LeafBalanceModel.splitEq z).loBits < c.length := by
    rw [splitEq_bits, hc, ← hLH, Nat.mul_comm (2 ^ lb z.length)]
    exact Nat.mul_lt_mul_of_pos_right hh' (Nat.two_pow_pos _)
  rw [Function.comp_apply, ite_eq_left hrow, vE_mulE, hi_getD z hh', vE_sumE, List.map_map, lsum_range,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  have hx : h * 2 ^ (X86.Pilot.LeafBalanceModel.splitEq z).loBits + j < c.length := by
    rw [splitEq_bits, hc, ← hLH]
    calc h * 2 ^ lb z.length + j < h * 2 ^ lb z.length + 2 ^ lb z.length := by omega
      _ = (h + 1) * 2 ^ lb z.length := by rw [Nat.succ_mul]
      _ ≤ 2 ^ nh z.length * 2 ^ lb z.length := Nat.mul_le_mul_right _ hh'
      _ = 2 ^ lb z.length * 2 ^ nh z.length := Nat.mul_comm _ _
  rw [Function.comp_apply, ite_eq_left hx, vE_mulBase, lo_getD z hj', splitEq_bits]
  rw [← split_point, eqAt_append, eqAt_mod (zL z) (j + 2 ^ lb z.length * h), List.length_map, List.length_range,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj', Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt hj', Nat.zero_add, Nat.mul_comm (2 ^ lb z.length) h, Nat.add_comm j]
  ring

/-- **`eq_sums` of columns of `2^n` words**, each the sum of its words against `eqAt`. -/
theorem eqSumsV_map (z : List V) (cols : List (List (BitVec 64))) (h : ∀ c ∈ cols, c.length = 2 ^ z.length) :
    (X86.Pilot.LeafBalanceModel.eqSumsV z cols).map vE =
      cols.map fun c => ∑ x ∈ range (2 ^ z.length), eqAt (z.map vE) x * ofK (BF64.ofBitVec (c.getD x 0)) := by
  unfold X86.Pilot.LeafBalanceModel.eqSumsV
  rw [List.map_map]
  refine List.map_congr_left fun c hc => ?_
  have e := eqSumsV_col z c (h c hc)
  unfold X86.Pilot.LeafBalanceModel.eqSumsV at e
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at e
  exact e

/-- `formal/`'s `mleK` of `2^n` words is the sum against `eqAt`. -/
theorem mleK_sum (t : Array K) (p : List E) {n : ℕ} (ht : t.size = 2 ^ n) (hp : p.length = n) :
    mleK t p = ∑ x ∈ range (2 ^ n), eqAt p x * ofK (t.getD x 0) := by
  have hl : (t.toList.map ofK).length = 2 ^ n := by rw [List.length_map, Array.length_toList, ht]
  rw [mleK_eq, LeanVM.Protocol.Whir.Complete.multilinearEval_eq_sum n _ p hl hp]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := Finset.mem_range.mp hx
  rw [eqEval_boolPoint hp hx', mul_comm]
  congr 1
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, Array.getD_eq_getD_getElem?, Array.getElem?_toList]
  simp [Array.getElem?_eq_getElem (show x < t.size by omega)]

/-- **The slot columns are the stacked bytecode's chunks**: sixteen columns of `2^log_bytecode` words, column `s`
word `x` the bytecode's word `s 2^log_bytecode + x`, within the GKR's depth. -/
def PubsBc (L : LeanVM.Protocol.Verifier.Layout) (I : In) : Prop :=
  I.pubs.length = 16 ∧ 16 * 2 ^ L.logBytecode ≤ L.bytecode.length ∧ L.logBytecode ≤ busD L ∧
    ∀ s < 16, (I.pubs.getD s []).length = 2 ^ L.logBytecode ∧
      ∀ x < 2 ^ L.logBytecode, BF64.ofBitVec ((I.pubs.getD s []).getD x 0) =
        L.bytecode.getD (s * 2 ^ L.logBytecode + x) 0

theorem extract_getD (bc : List K) {a n x : ℕ} (hx : x < n) (hb : a + n ≤ bc.length) :
    (bc.toArray.extract a (a + n)).getD x 0 = bc.getD (a + x) 0 := by
  have hs : x < (bc.toArray.extract a (a + n)).size := by simp; omega
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hs, Option.getD_some, Array.getElem_extract,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  rfl

/-- **P8d's slots**: `SlotsPin` from `PubsBc`. -/
theorem slots_pin {L : LeanVM.Protocol.Verifier.Layout} {I : In} (h : PubsBc L I) : SlotsPin L I := by
  obtain ⟨h16, hbc, hlb, hs⟩ := h
  intro zeta hz
  have hzl : (zeta.take L.logBytecode).length = L.logBytecode := by rw [List.length_take]; omega
  have hcols : ∀ c ∈ I.pubs, c.length = 2 ^ (zeta.take L.logBytecode).length := by
    intro c hc
    obtain ⟨s, hs16, rfl⟩ := List.getElem_of_mem hc
    rw [hzl, ← (hs s (h16 ▸ hs16)).1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs16, Option.getD_some]
  rw [eqSumsV_map _ _ hcols]
  simp only [hzl]
  apply List.ext_getElem
  · simp [busSlots, bytecodeSlotsA, h16]
    rfl
  intro s h1 h2
  have hs16 : s < 16 := by simpa [h16] using h1
  obtain ⟨hlen, hw⟩ := hs s hs16
  simp only [List.getElem_map, busSlots, bytecodeSlotsA, Array.toList_ofFn, List.getElem_ofFn]
  have hb : s * 2 ^ L.logBytecode + 2 ^ L.logBytecode ≤ L.bytecode.length := by
    have : (s + 1) * 2 ^ L.logBytecode ≤ 16 * 2 ^ L.logBytecode := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at this
    omega
  have hsize : (L.bytecode.toArray.extract (s * 2 ^ L.logBytecode) ((s + 1) * 2 ^ L.logBytecode)).size =
      2 ^ L.logBytecode := by
    rw [Array.size_extract, List.size_toArray, Nat.succ_mul]
    omega
  rw [mleK_sum _ _ hsize (by rw [List.length_take, List.length_map]; omega), ← List.map_take]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := Finset.mem_range.mp hx
  have hp : I.pubs[s] = I.pubs.getD s [] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  rw [hp, hw x hx', show (s + 1) * 2 ^ L.logBytecode = s * 2 ^ L.logBytecode + 2 ^ L.logBytecode by
    rw [Nat.succ_mul], extract_getD _ hx' hb]

/-- **P8d**: `prove_bytecode_share` is `bytecodeShareA`'s moves, given the slot columns. -/
theorem share_of_pubs {L : LeanVM.Protocol.Verifier.Layout} {I : In} (h : PubsBc L I) : SharePin L I :=
  share_pin ⟨(h.2.2.2 0 (by decide)).1, h.2.2.1⟩ (slots_pin h)

end X86Bridge.Pin

end
