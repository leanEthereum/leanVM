module

public import X86.Pilot.EqTabModel
public import X86.Pilot.EqTableSerialLanes
public import X86.Pilot.StackOpenDefs

/-!
# `prove_balance`'s `eq_table` calls by `EqTab`'s contract

`prove_balance` calls `eq_table` (`SplitEq::new`) under `EqTab`'s contract (`EqTab.Pre`, `EqTab.Post`, the stack of
`dispatch`'s frames `D` the same as `prove_balance`'s). Its value `eqTab` is the model's `eqTable`
(`eqTable_eqTab_all`: `eq_table_serial` is `eqT`, `eqSerial_eqT`; both recursive in the high half), and its output
a vector holding it (`post_vec`).
-/

namespace X86.Pilot.LeafBalanceEqTab

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.StackOpenModel
open X86.Pilot.StackOpenDefs (esAt eAt vecE)
open X86.Pilot.EqTableSerial (El mulEl eqT TblAt toV toV_xor mulF128_toV gSpill_ok rV rP nOf outOf lenOf szOf blk)
open X86.Pilot.EqTab (eqTab eqTab_lt eqTab_ge)

@[expose] public section

theorem mulE_toV (a b : El) : mulE (toV a) (toV b) = toV (mulEl a b) := mulF128_toV _ gSpill_ok a b

theorem eqSerial_snoc (l : List V) (x : V) : eqSerial (l ++ [x]) = eqStep (eqSerial l) x := by
  simp only [eqSerial, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- **`eq_table_serial` is `eqT`.** -/
theorem eqSerial_eqT (r : Nat → El) : ∀ n,
    eqSerial ((List.range n).map (toV ∘ r)) = (List.range (2 ^ n)).map (toV ∘ eqT r n)
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, eqSerial_snoc, eqSerial_eqT r n, eqStep,
      show 2 ^ (n + 1) = 2 ^ n + 2 ^ n by rw [Nat.pow_succ]; omega, List.range_add, List.map_append, List.map_map,
      List.map_map, List.map_map]
    congr 1
    · refine List.map_congr_left fun j hj => ?_
      have hj := List.mem_range.mp hj
      simp only [Function.comp, eqT, hj, ↓reduceIte, toV_xor, mulE_toV]
    · refine List.map_congr_left fun j hj => ?_
      have hj := List.mem_range.mp hj
      have h2 : 2 ^ n + j < 2 ^ (n + 1) := by rw [Nat.pow_succ]; omega
      simp only [Function.comp, eqT, show ¬2 ^ n + j < 2 ^ n by omega, h2, ↓reduceIte, Nat.add_sub_cancel_left,
        mulE_toV]

theorem take_map_range {f : Nat → V} {n k : Nat} (h : k ≤ n) :
    ((List.range n).map f).take k = (List.range k).map f := by
  rw [← List.map_take, List.take_range, Nat.min_eq_left h]

theorem drop_map_range {f : Nat → V} {n k : Nat} (h : k ≤ n) :
    ((List.range n).map f).drop k = (List.range (n - k)).map fun i => f (i + k) := by
  have e : List.range n = List.range k ++ (List.range (n - k)).map (k + ·) := by
    rw [← List.range_add, Nat.add_sub_cancel' h]
  rw [e, List.map_append, List.drop_left' (by simp), List.map_map]
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp, Nat.add_comm k i]

theorem getD_map_range {f : Nat → V} {n i : Nat} (h : i < n) : ((List.range n).map f).getD i 0 = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  rfl

/-- **`eq_table` is the model's `eqTable`.** -/
theorem eqTable_eqTab_all (r : Nat → El) (n : Nat) :
    eqTable ((List.range n).map (toV ∘ r)) = (List.range (2 ^ n)).map (toV ∘ eqTab r n) := by
  rw [eqTable]
  rw [List.length_map, List.length_range]
  by_cases h16 : n < 16
  · simp only [h16, ↓reduceDIte]
    rw [eqSerial_eqT]
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp, eqTab_lt r h16]
  · simp only [h16, ↓reduceDIte]
    rw [take_map_range (by omega : 10 ≤ n), drop_map_range (by omega : 10 ≤ n), eqSerial_eqT,
      show (fun i => (toV ∘ r) (i + 10)) = toV ∘ fun k => r (k + 10) from rfl, eqTable_eqTab_all _ (n - 10)]
    refine List.map_congr_left fun j hj => ?_
    have hj := List.mem_range.mp hj
    have hp : 2 ^ n = 2 ^ (n - 10) * 1024 := by
      rw [show (1024 : Nat) = 2 ^ 10 from rfl, ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    rw [getD_map_range ((Nat.div_lt_iff_lt_mul (by decide)).mpr (hp ▸ hj)), getD_map_range (Nat.mod_lt _ (by decide))]
    simp only [Function.comp_apply]
    rw [eqTab_ge r h16]
    exact mulE_toV _ _
termination_by n
decreasing_by omega

/-- **`eq_table` is the model's `eqTable`** (here below 26 variables, as `post_vec` needs). -/
theorem eqTable_eqTab (r : Nat → El) {n : Nat} (_hn : n < 26) :
    eqTable ((List.range n).map (toV ∘ r)) = (List.range (2 ^ n)).map (toV ∘ eqTab r n) :=
  eqTable_eqTab_all r n

theorem esAt_rV [XHostV] (m : MachineData) (n : Nat) : esAt m.dmem (rP m) n = (List.range n).map (toV ∘ rV m) := by
  unfold esAt
  refine List.map_congr_left fun i _ => ?_
  simp only [eAt, Function.comp, toV, rV, BitVec.add_assoc, BitVec.ofNat_add]

theorem pow_lt {n : Nat} (hn : n < 26) : 2 ^ n * 16 < 2 ^ 63 :=
  calc 2 ^ n * 16 < 2 ^ 26 * 16 := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide) hn) (by decide)
    _ ≤ 2 ^ 63 := by decide

section
variable [XHostV] [AllocModel]

/-- **`eq_table`'s output**: a vector of `2^n` elements in its fresh block, holding the model's `eqTable`. -/
theorem post_vec {D : Nat} {m m' : MachineData} (hpre : EqTab.Pre D m) (h : EqTab.Post D m m') (hn : nOf m < 26) :
    capAt m'.dmem (outOf m) = 2 ^ nOf m ∧ lenAt m'.dmem (outOf m) = 2 ^ nOf m ∧
      ptrAt m'.dmem (outOf m) = blk m m' ∧
      VecAt m'.dmem (outOf m) 16 ∧ vecE m'.dmem (outOf m) = eqTable (esAt m.dmem (rP m) (nOf m)) := by
  obtain ⟨hc, hl, hnz, -, hF, hlive, -, hT, -⟩ := h
  have hlt : 2 ^ nOf m < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hc' : capAt m'.dmem (outOf m) = 2 ^ nOf m := by
    unfold capAt; rw [hc, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt
  have hl' : lenAt m'.dmem (outOf m) = 2 ^ nOf m := by
    unfold lenAt; rw [hl, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt
  have hp : ptrAt m'.dmem (outOf m) = blk m m' := rfl
  have hsz : capAt m'.dmem (outOf m) * 16 = szOf m := by rw [hc', szOf, lenOf, Nat.mul_comm]
  refine ⟨hc', hl', hp, ⟨by rw [hc', hl']; exact Nat.le_refl _, by rw [hc']; exact pow_lt hn, fun _ => ?_⟩, ?_⟩
  · rw [hp, hsz]
    obtain ⟨hnw, hnone, hmap, hg⟩ := hF
    refine ⟨hnz, hlive, hmap, hnw, hg, ?_⟩
    have ho := hpre.oNw
    refine apart_of_out hnw (by unfold szOf lenOf; exact Nat.mul_pos (by decide) (Nat.two_pow_pos _)) (by decide)
      fun i hi hin => ?_
    have e := hnone _ hin
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at e
    have := hpre.oMap i hi
    rw [e] at this
    exact absurd this (by decide)
  · rw [vecE, esAt, hl', hp, esAt_rV, eqTable_eqTab _ hn]
    refine List.map_congr_left fun j hj => ?_
    obtain ⟨h1, h2⟩ := hT j (List.mem_range.mp hj)
    simp only [eAt, Function.comp, toV, ← h1, ← h2, BitVec.add_assoc, BitVec.ofNat_add]

end

end

end X86.Pilot.LeafBalanceEqTab
