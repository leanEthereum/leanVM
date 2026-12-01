module

public import X86.Pilot.LeafBalanceEqTab
public import X86.Pilot.ConstraintsProveModel
public import X86.Pilot.ADCallees

/-!
# `constraints::prove`'s `eq_table` call by `EqTab`'s contract

`constraints::prove` calls `eq_table(zeta[..n-1])` under `EqTab`'s contract (`EqTab.Pre D`, `EqTab.Post D`, `D` the
pool's frames, as for `constraints::prove`). Its value `EqTab.eqTab` is the model's `eqTab` (`eqTabF_eqTab`, by
`eqSerial_eqT`; both recursive in the high half), and its output a vector holding it (`post_vec`).
-/

namespace X86.Pilot.ConstraintsProveEqTab

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees X86.Pilot.StackOpenModel
open X86.Pilot.EqTableSerial (El TblAt toV rV rP nOf outOf lenOf szOf blk)
open X86.Pilot.EqTab (eqTab eqTab_lt eqTab_ge)
open X86.Pilot.LeafBalanceEqTab (eqSerial_eqT mulE_toV take_map_range drop_map_range getD_map_range)

@[expose] public section

/-- **The model's `eqTabF` is `eqTab`**, given fuel at least the coordinates. -/
theorem eqTabF_eqTab (r : Nat → El) : ∀ (f n : Nat), n ≤ f →
    ConstraintsProveModel.eqTabF f ((List.range n).map (toV ∘ r)) = (List.range (2 ^ n)).map (toV ∘ eqTab r n)
  | 0, n, h => by
    obtain rfl : n = 0 := by omega
    rw [ConstraintsProveModel.eqTabF, eqSerial_eqT r 0]
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp, eqTab_lt r (by omega : 0 < 16)]
  | f + 1, n, h => by
    rw [ConstraintsProveModel.eqTabF, List.length_map, List.length_range]
    by_cases h16 : n < 16
    · simp only [h16, ↓reduceIte]
      rw [eqSerial_eqT]
      refine List.map_congr_left fun j _ => ?_
      simp only [Function.comp, eqTab_lt r h16]
    · simp only [h16, ↓reduceIte]
      rw [take_map_range (by omega : 10 ≤ n), drop_map_range (by omega : 10 ≤ n), eqSerial_eqT,
        show (fun i => (toV ∘ r) (i + 10)) = toV ∘ fun k => r (k + 10) from rfl,
        eqTabF_eqTab _ f (n - 10) (by omega)]
      refine List.map_congr_left fun j hj => ?_
      have hj := List.mem_range.mp hj
      have hp : 2 ^ n = 2 ^ (n - 10) * 1024 := by
        rw [show (1024 : Nat) = 2 ^ 10 from rfl, ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      rw [getD_map_range ((Nat.div_lt_iff_lt_mul (by decide)).mpr (hp ▸ hj)),
        getD_map_range (Nat.mod_lt _ (by decide))]
      simp only [Function.comp_apply]
      rw [eqTab_ge r h16]
      exact mulE_toV _ _

/-- **The model's `eq_table` is `eqTab`.** -/
theorem eqTab_eq (r : Nat → El) (n : Nat) :
    ConstraintsProveModel.eqTab ((List.range n).map (toV ∘ r)) = (List.range (2 ^ n)).map (toV ∘ eqTab r n) := by
  unfold ConstraintsProveModel.eqTab
  rw [List.length_map, List.length_range]
  exact eqTabF_eqTab r n n (Nat.le_refl n)

/-- `r`'s elements as `rV`. -/
theorem elV_rV [XHostV] (m : MachineData) (n : Nat) : elV m.dmem (rP m) n = (List.range n).map (toV ∘ rV m) := by
  unfold elV
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp, toV, rV, word128]

theorem pow_lt {n : Nat} (hn : n ≤ 58) : 2 ^ n * 16 < 2 ^ 63 :=
  calc 2 ^ n * 16 ≤ 2 ^ 58 * 16 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hn)
    _ < 2 ^ 63 := by decide

section
variable [XHostV] [AllocModel]

/-- **`eq_table`'s output**: a vector of `2^n` elements in its fresh block, holding the model's `eqTab` of `r`. -/
theorem post_vec {D : Nat} {m m' : MachineData} (hpre : EqTab.Pre D m) (h : EqTab.Post D m m') :
    capAt m'.dmem (outOf m) = 2 ^ nOf m ∧ lenAt m'.dmem (outOf m) = 2 ^ nOf m ∧
      ptrAt m'.dmem (outOf m) = blk m m' ∧ VecAt m'.dmem (outOf m) 16 ∧
      vecV m'.dmem (outOf m) = ConstraintsProveModel.eqTab (elV m.dmem (rP m) (nOf m)) := by
  obtain ⟨hc, hl, hnz, -, hF, hlive, -, hT, -⟩ := h
  have hn := hpre.n58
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
    refine apart_of_out hnw (by unfold szOf lenOf; exact Nat.mul_pos (by decide) (Nat.two_pow_pos _)) (by decide)
      fun i hi hin => ?_
    have e := hnone _ hin
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at e
    have := hpre.oMap i hi
    rw [e] at this
    exact absurd this (by decide)
  · rw [vecV, hl', hp, elV_rV, eqTab_eq]
    unfold elV
    refine List.map_congr_left fun j hj => ?_
    obtain ⟨h1, h2⟩ := hT j (List.mem_range.mp hj)
    simp only [Function.comp, toV, word128, ← h1, ← h2]

end

end

end X86.Pilot.ConstraintsProveEqTab
