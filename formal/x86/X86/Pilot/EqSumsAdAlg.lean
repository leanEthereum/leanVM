module

public import X86.Pilot.EqSumsModel
public import X86.Pilot.LeafBalanceEqTab
public import X86.Pilot.LeafBalanceCallees

/-!
# `eq_sums`' adapter: the block sums are `eqSumsV`

`EqSums.sumV` (the XOR over the pool's blocks of each block's sums, `Ins.slotV`) is the callee model's `eqSumsV`:
the blocks split the tasks and the tasks split `hi`'s rows (`sumV_rows`, by telescoping XORs, `xv_tele`); a row's
products, reduced limb by limb after the XOR, are the sum of the reduced products (`red64` is linear, `xs_red`); `lo`
and `hi` are `eqTable` of the point's halves (`eqTable_eqTab_all`). With at most 40 coordinates no task bound
overflows a word.
-/

namespace X86.Pilot.EqSumsAd

open X86 X86.Model X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.EqSums
open X86.Pilot.NC39Model (xv xs)
open X86.Pilot.EqTableSerial (El toV toV_lo toV_hi)
open X86.Pilot.StackOpenDefs (esAt eAt wsAt)
open X86.Pilot.LeafBalanceEqTab (eqTable_eqTab_all take_map_range drop_map_range)

@[expose] public section

/-! ## XORs over ranges -/

theorem xz (x : V) : x ^^^ 0 = x := BitVec.xor_zero

theorem xv_zero : ∀ {n : Nat} {f : Nat → V}, (∀ k < n, f k = 0) → xv n f = 0
  | 0, _, _ => rfl
  | n + 1, f, h => by
    show xv n f ^^^ f n = 0
    rw [xv_zero fun k hk => h k (by omega), h n (by omega)]
    exact xz 0

theorem xv_add (f : Nat → V) (a : Nat) : ∀ n, xv (a + n) f = xv a f ^^^ xv n fun k => f (a + k)
  | 0 => (xz _).symm
  | n + 1 => by
    show xv (a + n) f ^^^ f (a + n) = xv a f ^^^ (xv n (fun k => f (a + k)) ^^^ f (a + n))
    rw [xv_add f a n, BitVec.xor_assoc]

/-- **Telescoping**: consecutive ranges `s b .. s (b + 1)` from `s 0 = 0`. -/
theorem xv_tele (f : Nat → V) (s : Nat → Nat) (h0 : s 0 = 0) : ∀ B, (∀ b < B, s b ≤ s (b + 1)) →
    xv B (fun b => xv (s (b + 1) - s b) fun k => f (s b + k)) = xv (s B) f
  | 0, _ => by rw [h0]; rfl
  | B + 1, hs => by
    show xv B _ ^^^ xv (s (B + 1) - s B) (fun k => f (s B + k)) = _
    rw [xv_tele f s h0 B (fun b hb => hs b (by omega)), ← xv_add, Nat.add_sub_cancel' (hs B (by omega))]

/-- Zero terms past `c`. -/
theorem xv_ext {f : Nat → V} {n c : Nat} (hc : c ≤ n) (h : ∀ k, c ≤ k → k < n → f k = 0) :
    xv n f = xv c f := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hc
  rw [xv_add, xv_zero (n := d) (f := fun k => f (c + k)) (fun k hk => h (c + k) (by omega) (by omega)), xz]

theorem foldl_range (f : Nat → V) : ∀ n, ((List.range n).map f).foldl (· ^^^ ·) 0 = xv n f
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.foldl_append, foldl_range f n]
    rfl

theorem sumE_range (f : Nat → V) (n : Nat) : sumE ((List.range n).map f) = xv n f := foldl_range f n

theorem pair_lo (a b : BitVec 64) : (pair a b).extractLsb' 0 64 = b := BitVec.extractLsb'_append64_lo _ _
theorem pair_hi (a b : BitVec 64) : (pair a b).extractLsb' 64 64 = a := BitVec.extractLsb'_append64_hi _ _

theorem pair_xor (a b c d : BitVec 64) : pair a b ^^^ pair c d = pair (a ^^^ c) (b ^^^ d) := by
  apply BitVec.eq_of_lanes128
  · rw [BitVec.extractLsb'_xor, pair_lo, pair_lo, pair_lo]
  · rw [BitVec.extractLsb'_xor, pair_hi, pair_hi, pair_hi]

theorem xv_pair (a b : Nat → BitVec 64) : ∀ n, xv n (fun k => pair (a k) (b k)) = pair (xs n a) (xs n b)
  | 0 => by show (0 : V) = pair (0 : BitVec 64) 0; decide
  | n + 1 => by
    show xv n _ ^^^ pair (a n) (b n) = pair (xs n a ^^^ a n) (xs n b ^^^ b n)
    rw [xv_pair a b n, pair_xor]

/-- **`reduce` is linear.** -/
theorem red64_xor (a b c d : BitVec 64) :
    ReduceMap.red64 (a ^^^ c) (b ^^^ d) = ReduceMap.red64 a b ^^^ ReduceMap.red64 c d := by
  simp only [ReduceMap.red64, BitVec.ushiftRight_xor_distrib, BitVec.shiftLeft_xor_distrib]
  ac_rfl

theorem xs_red (f g : Nat → BitVec 64) :
    ∀ n, xs n (fun j => ReduceMap.red64 (f j) (g j)) = ReduceMap.red64 (xs n f) (xs n g)
  | 0 => by show (0 : BitVec 64) = ReduceMap.red64 0 0; decide
  | n + 1 => by
    show xs n _ ^^^ ReduceMap.red64 (f n) (g n) = ReduceMap.red64 (xs n f ^^^ f n) (xs n g ^^^ g n)
    rw [xs_red f g n, red64_xor]

theorem getD_mr {α : Type} {f : Nat → α} {n i : Nat} {z : α} (h : i < n) :
    ((List.range n).map f).getD i z = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  rfl

theorem tn {x : Nat} (h : x < 2 ^ 64) : (BitVec.ofNat 64 x).toNat = x := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

theorem tn_mul {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : x * y < 2 ^ 64) :
    (BitVec.ofNat 64 x * BitVec.ofNat 64 y).toNat = x * y := by
  rw [BitVec.toNat_mul, tn hx, tn hy]; exact Nat.mod_eq_of_lt h

theorem ofNat_succ {b : Nat} : BitVec.ofNat 64 b + 1 = BitVec.ofNat 64 (b + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 from rfl]
  omega

/-! ## The block sums' numbers -/

section
variable (m : MachineData)

theorem pow_le {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) h

/-- The numbers with at most 40 coordinates. -/
theorem nums (hk : nOf m ≤ 40) : lb m + nh m = nOf m ∧ rows m * nT m = 2 ^ nh m ∧ 1 ≤ rows m ∧ 1 ≤ nT m ∧
    bk m ≤ nT m ∧ 1 ≤ bk m ∧ bk m ≤ 128 ∧ 2 ^ nh m ≤ 2 ^ 40 ∧ 2 ^ lb m * 2 ^ nh m ≤ 2 ^ 40 ∧
      rows m ≤ 2 ^ 40 ∧ nT m ≤ 2 ^ 40 := by
  have hl : lb m + nh m = nOf m := by unfold nh lb; omega
  have hp : 0 < 2 ^ nh m := Nat.two_pow_pos _
  have hH : 2 ^ nh m ≤ 2 ^ 40 := pow_le (by omega)
  have hrn : rows m * nT m = 2 ^ nh m := by
    unfold nT rows
    split
    · rw [Nat.div_self hp, Nat.mul_one]
    · rw [Nat.div_one, Nat.one_mul]
  have hr : 1 ≤ rows m := by unfold rows; split <;> omega
  have hn : 1 ≤ nT m := by
    rcases Nat.eq_zero_or_pos (nT m) with h | h
    · rw [h, Nat.mul_zero] at hrn; omega
    · exact h
  have hLH : 2 ^ lb m * 2 ^ nh m ≤ 2 ^ 40 := by rw [← Nat.pow_add, hl]; exact pow_le hk
  have h1 : rows m ≤ 2 ^ 40 := by have := Nat.le_mul_of_pos_right (rows m) (show 0 < nT m by omega); omega
  have h2 : nT m ≤ 2 ^ 40 := by have := Nat.le_mul_of_pos_left (nT m) (show 0 < rows m by omega); omega
  refine ⟨hl, hrn, hr, hn, Nat.min_le_left _ _, ?_, Nat.min_le_right _ _, hH, hLH, h1, h2⟩
  unfold bk; omega

theorem loB_eq (hk : nOf m ≤ 40) {b : Nat} (hb : b ≤ 128) : (insE m).loB b = nT m * b / bk m := by
  obtain ⟨-, hrn, hr, hn, hbn, hb1, hb128, hH, -, -, hnT⟩ := nums m hk
  have hm : nT m * b ≤ 2 ^ 40 * 128 := Nat.mul_le_mul hnT hb
  unfold Ins.loB
  show (BitVec.ofNat 64 (nT m) * BitVec.ofNat 64 b / BitVec.ofNat 64 (bk m)).toNat = _
  rw [BitVec.toNat_udiv, tn_mul (by omega) (by omega) (by omega), tn (by omega)]

theorem hiB_eq (hk : nOf m ≤ 40) {b : Nat} (hb : b < 128) : (insE m).hiB b = nT m * (b + 1) / bk m := by
  have e := loB_eq m hk (b := b + 1) (by omega)
  unfold Ins.loB at e
  unfold Ins.hiB
  rw [ofNat_succ]
  exact e

theorem h0_eq (hk : nOf m ≤ 40) {i : Nat} (hi : i ≤ nT m) : (insE m).h0 i = rows m * i := by
  obtain ⟨-, hrn, hr, hn, -, -, -, hH, -, hr40, hn40⟩ := nums m hk
  have : rows m * i ≤ 2 ^ 40 := by have := Nat.mul_le_mul_left (rows m) hi; omega
  unfold Ins.h0
  show (BitVec.ofNat 64 (rows m) * BitVec.ofNat 64 i).toNat = _
  rw [tn_mul (by omega) (by omega) (by omega)]

theorem h1_eq (hk : nOf m ≤ 40) {i : Nat} (hi : i < nT m) : (insE m).h1 i = rows m * (i + 1) := by
  obtain ⟨-, hrn, hr, hn, -, -, -, hH, -, hr40, hn40⟩ := nums m hk
  have h1 : rows m * (i + 1) ≤ 2 ^ nh m := by
    have := Nat.mul_le_mul_left (rows m) (show i + 1 ≤ nT m by omega); omega
  have e : ((insE m).rows * (BitVec.ofNat 64 i + 1)).toNat = rows m * (i + 1) := by
    show (BitVec.ofNat 64 (rows m) * (BitVec.ofNat 64 i + 1)).toNat = _
    rw [ofNat_succ, tn_mul (by omega) (by omega) (by omega)]
  have eH : (insE m).hiL.toNat = 2 ^ nh m := tn (by omega)
  unfold Ins.h1
  rw [ite_eq_right_iff.mpr fun h => absurd (BitVec.lt_def.mp h) (by rw [e, eH]; omega), e]

theorem z0_eq (hk : nOf m ≤ 40) {h : Nat} (hh : h < 2 ^ nh m) : (insE m).z0 h = h * 2 ^ lb m := by
  obtain ⟨-, -, -, -, -, -, -, hH, hLH, -, -⟩ := nums m hk
  have hlt : h * 2 ^ lb m < 2 ^ 64 := by
    have := Nat.mul_lt_mul_of_pos_right hh (Nat.two_pow_pos (lb m)); rw [Nat.mul_comm (2 ^ nh m)] at this; omega
  unfold Ins.z0
  show (BitVec.ofNat 64 h <<< lb m).toNat = _
  rw [BitVec.toNat_shiftLeft, tn (by omega), Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt hlt

/-- **The blocks split the tasks, the tasks `hi`'s rows.** -/
theorem sumV_rows (hk : nOf m ≤ 40) (t : Nat) : sumV m t = xv (2 ^ nh m) fun h => (insE m).term h t := by
  obtain ⟨-, hrn, hr, hn, hbn, hb1, hb128, -, -, -, -⟩ := nums m hk
  have s1 : sumV m t = xv (bk m) fun b => xv (nT m * (b + 1) / bk m - nT m * b / bk m) fun k =>
      (insE m).hs (nT m * b / bk m + k) ((insE m).h1 (nT m * b / bk m + k)) t :=
    xv_congr fun b hb => by
      unfold Ins.slotV Ins.isv
      rw [loB_eq m hk (by omega), hiB_eq m hk (by omega)]
  have t1 := xv_tele (fun i => (insE m).hs i ((insE m).h1 i) t) (fun b => nT m * b / bk m) (by simp) (bk m)
    fun b _ => Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.le_succ b))
  have e1 : nT m * bk m / bk m = nT m := Nat.mul_div_cancel _ (by omega)
  have s2 : xv (nT m) (fun i => (insE m).hs i ((insE m).h1 i) t) =
      xv (nT m) fun i => xv (rows m * (i + 1) - rows m * i) fun k => (insE m).term (rows m * i + k) t :=
    xv_congr fun i hi => by
      unfold Ins.hs
      rw [h1_eq m hk hi, h0_eq m hk (by omega)]
  have t2 := xv_tele (fun h => (insE m).term h t) (fun i => rows m * i) (by simp) (nT m)
    fun i _ => Nat.mul_le_mul_left _ (Nat.le_succ i)
  rw [s1, t1, e1, s2, t2, hrn]

end

/-! ## A row's products -/

section
variable (m : MachineData)

/-- A row's term in the callee model's form. -/
def rowM (t h : Nat) : V :=
  xv (2 ^ lb m) fun i => if h * 2 ^ lb m + i < colL m t then mulBase (toV (loT m i)) (colW m t (h * 2 ^ lb m + i))
    else 0

theorem row_eq (hk : nOf m ≤ 40) {h t : Nat} (hh : h < 2 ^ nh m) : (insE m).rowV h t = rowM m t h := by
  have hz := z0_eq m hk hh
  have hc : (insE m).cnt h t = min (2 ^ lb m) (colL m t - h * 2 ^ lb m) := by
    unfold Ins.cnt; rw [hz]; rfl
  unfold rowM
  rw [xv_ext (c := min (2 ^ lb m) (colL m t - h * 2 ^ lb m)) (Nat.min_le_left _ _) fun k h1 h2 => by
    rw [ite_eq_right_iff.mpr fun h3 => absurd h3 (by omega)]]
  rw [xv_congr (g := fun i => pair (XmulXAt.mulF64 (loT m i).2 (colW m t (h * 2 ^ lb m + i)))
      (XmulXAt.mulF64 (loT m i).1 (colW m t (h * 2 ^ lb m + i)))) fun i hi => by
    rw [ite_eq_left_iff.mpr fun h3 => absurd (by omega) h3]
    unfold mulBase FieldPowers.hi FieldPowers.lo
    rw [toV_hi, toV_lo], xv_pair]
  unfold XmulXAt.mulF64
  rw [xs_red, xs_red]
  unfold Ins.rowV Ins.uw
  rw [hc, hz]
  rfl

/-- **A row's term**: `hi[h]` times its row, zero past the column. -/
theorem term_eq (hk : nOf m ≤ 40) {h t : Nat} (hh : h < 2 ^ nh m) (ht : t < cN m) :
    (insE m).term h t = if h * 2 ^ lb m < colL m t then mulE (toV (hiT m h)) (rowM m t h) else 0 := by
  have hz := z0_eq m hk hh
  have hnz : (insE m).nz = cN m := Nat.min_self _
  unfold Ins.term
  rw [hnz, hz]
  by_cases hc : h * 2 ^ lb m < colL m t
  · rw [ite_eq_left_iff.mpr fun h3 => absurd ⟨ht, hc⟩ h3, ite_eq_left_iff.mpr fun h3 => absurd hc h3]
    unfold Ins.prod
    rw [row_eq m hk hh]
    rfl
  · rw [ite_eq_right_iff.mpr fun h3 => absurd h3.2 hc, ite_eq_right_iff.mpr fun h3 => absurd h3 hc]

end

/-! ## `eqSumsV` -/

section
variable (m : MachineData)

theorem esAt_rV : esAt m.dmem (pP m) (nOf m) = (List.range (nOf m)).map (toV ∘ rV m) := by
  unfold esAt
  refine List.map_congr_left fun i _ => ?_
  simp only [eAt, Function.comp, toV, rV, BitVec.add_assoc, BitVec.ofNat_add]

theorem splitEq_eq : splitEq (esAt m.dmem (pP m) (nOf m)) =
    ⟨(List.range (2 ^ lb m)).map (toV ∘ loT m), (List.range (2 ^ nh m)).map (toV ∘ hiT m), lb m⟩ := by
  unfold splitEq
  rw [esAt_rV, List.length_map, List.length_range, take_map_range (Nat.min_le_left _ _),
    drop_map_range (Nat.min_le_left _ _), eqTable_eqTab_all,
    show (fun i => (toV ∘ rV m) (i + min (nOf m) 10)) = toV ∘ fun k => rV m (k + min (nOf m) 10) from rfl,
    eqTable_eqTab_all]
  rfl

/-- **`eq_sums`' sums are the callee model's**, with at most 40 coordinates. -/
theorem eqSumsV_eq (hk : nOf m ≤ 40) :
    eqSumsV (esAt m.dmem (pP m) (nOf m)) (LeafBalanceCallees.EqSums.colsOf m) = (List.range (cN m)).map (sumV m) := by
  unfold eqSumsV
  rw [splitEq_eq]
  unfold LeafBalanceCallees.EqSums.colsOf
  rw [List.map_map]
  refine List.map_congr_left fun t ht => ?_
  have ht := List.mem_range.mp ht
  rw [sumV_rows m hk]
  simp only [Function.comp, List.length_map, List.length_range]
  rw [sumE_range]
  refine xv_congr fun h hh => ?_
  rw [term_eq m hk hh ht]
  have hl : (wsAt m.dmem (LeafBalanceCallees.EqSums.colP m t) (LeafBalanceCallees.EqSums.colN m t)).length =
      colL m t := by unfold wsAt; rw [List.length_map, List.length_range]; rfl
  rw [hl]
  by_cases hc : h * 2 ^ lb m < colL m t
  · rw [ite_eq_left_iff.mpr fun h3 => absurd hc h3, ite_eq_left_iff.mpr fun h3 => absurd hc h3, getD_mr hh, sumE_range]
    unfold rowM
    refine congrArg _ (xv_congr fun i hi => ?_)
    by_cases hc2 : h * 2 ^ lb m + i < colL m t
    · rw [ite_eq_left_iff.mpr fun h3 => absurd hc2 h3, ite_eq_left_iff.mpr fun h3 => absurd hc2 h3, getD_mr hi]
      unfold wsAt
      rw [getD_mr (n := LeafBalanceCallees.EqSums.colN m t) hc2]
      rfl
    · rw [ite_eq_right_iff.mpr fun h3 => absurd h3 hc2, ite_eq_right_iff.mpr fun h3 => absurd h3 hc2]
  · rw [ite_eq_right_iff.mpr fun h3 => absurd h3 hc, ite_eq_right_iff.mpr fun h3 => absurd h3 hc]

end

end

end X86.Pilot.EqSumsAd
