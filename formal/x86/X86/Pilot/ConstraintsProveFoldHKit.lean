module

public import X86.Pilot.ConstraintsProveFoldHDefs
public import X86.Pilot.ConstraintsProveBind1

/-!
# `constraints::prove`: table `t` at 656, joined

Its state (`tfacts`): `2 ^ (n - j)` rows, an even length of at least two vectors, its block among the owned ones.
-/

namespace X86.Pilot.ConstraintsProveFoldHKit

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProveSteps X86.Pilot.ConstraintsProveKit
open X86.Pilot.ConstraintsProveBindDefs X86.Pilot.ConstraintsProveFoldDefs X86.Pilot.ConstraintsProveFoldHDefs
open X86.Pilot.ConstraintsProveBind1 (getD_bt)
open X86.Pilot.StackOpenDefs (at')

@[expose] public section

/-- A state's length at `2 ^ a` rows (`a ≥ 1`), `w ≥ 1` columns: even, at least two. -/
theorem len_even {a w L : Nat} {P Q : Prop} (ha : 1 ≤ a) (hw : 1 ≤ w)
    (h' : if 8 < 2 ^ a then L = 2 ^ a / 8 * w ∧ P else L = 2 ^ a * w ∧ Q) : 2 ≤ L ∧ L % 2 = 0 := by
  split at h'
  · rename_i h8
    have h := h'.1
    have h4 : 4 ≤ a := by
      refine Nat.le_of_not_lt fun h3 => ?_
      have : 2 ^ a ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have e : 2 ^ a = 16 * 2 ^ (a - 4) := by
      rw [show (16 : Nat) = 2 ^ 4 from rfl, ← Nat.pow_add]; congr 1; omega
    have hp := Nat.one_le_two_pow (n := a - 4)
    rw [e, show 16 * 2 ^ (a - 4) / 8 = 2 * 2 ^ (a - 4) by omega, Nat.mul_assoc] at h
    have : 1 ≤ 2 ^ (a - 4) * w := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    omega
  · have h := h'.1
    have e : 2 ^ a = 2 * 2 ^ (a - 1) := by
      rw [← Nat.pow_succ']; congr 1; omega
    rw [e, Nat.mul_assoc] at h
    have hp := Nat.one_le_two_pow (n := a - 1)
    have : 1 ≤ 2 ^ (a - 1) * w := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    omega

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **Table `t` at 656, joined.** -/
theorem tfacts {k : Nat} {tp : BitVec 64} {j : Nat} {s : RS} {r : V} {t : Nat} {st : MachineState}
    (h : C656 k K m tp j s r t st) (hj : mOf m j < (tbOf m j s t).air.tau) :
    ∃ st0, (tbOf m j s t).state = some st0 ∧
      TabAt m.dmem st.data.dmem (tabA tp t) (airA m t) (tbOf m j s t) (2 ^ (nOf m - j)) ∧
      word st.data.dmem (tabA tp t) ≠ BitVec.allOnes 64 ∧
      lenAt st.data.dmem (tabA tp t) ≤ capAt st.data.dmem (tabA tp t) ∧
      (ptrAt st.data.dmem (tabA tp t)).toNat % 32 = 0 ∧
      StateAt st.data.dmem (ptrAt st.data.dmem (tabA tp t)) (lenAt st.data.dmem (tabA tp t))
        (tbOf m j s t).air.form.width (2 ^ (nOf m - j)) st0 ∧
      2 ≤ lenAt st.data.dmem (tabA tp t) ∧ lenAt st.data.dmem (tabA tp t) % 2 = 0 ∧
      blkR st.data.dmem (tabA tp t) 128 ∈ blks m st.data.dmem tp := by
  have hR := h.rd
  have htl := h.tl
  have hgt := getD_bt m j s r htl h.sl
  have hTt := hR.tabs.tab t htl
  rw [hgt] at hTt
  simp only [Nat.lt_irrefl, ↓reduceIte] at hTt
  have hjn := (hR.tabs.joined t htl).mpr (by rw [hgt]; exact hj)
  rw [hgt] at hjn
  obtain ⟨st0, hs0⟩ := Option.isSome_iff_exists.mp hjn
  have hst := hTt.state
  rw [hs0] at hst
  obtain ⟨hne, hlc, hal, hSt⟩ := hst
  have hw1 : 1 ≤ (tbOf m j s t).air.form.width := by unfold Form.width; omega
  have hlt := h.lt
  obtain ⟨hL2, hLe⟩ := len_even (a := nOf m - j) (by omega) hw1 hSt.2.2
  exact ⟨st0, hs0, hTt, hne, hlc, hal, hSt, hL2, hLe,
    List.mem_append_right _ (ConstraintsProveKit.mem_stBlks htl hne)⟩

end

end

end X86.Pilot.ConstraintsProveFoldHKit
