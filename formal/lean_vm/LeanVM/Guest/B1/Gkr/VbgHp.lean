/-
  LeanVM.Guest.B1.Gkr.VbgHp

  `verify_bus_gkr`'s partial heap: the Spec's states at its slots' and round records' token cells.
-/

module

public import LeanVM.Guest.B1.Gkr.VbgKDefs
public import LeanVM.Guest.B1.Gkr.VbgPlaced
public import LeanVM.Guest.B1.Common.KSpecOn
import LeanVM.Guest.Memory.LowDef
import LeanVM.Parameters.Generator

/-!
# The bus GKR's heap

`vbgHp depth S xs L R`: slot `k`'s token cell (`gkSlotCell L sh k`, `1 - sh ≤ k ≤ depth / 2`, `sh = depth % 2`)
holds `gkSlotS S xs sh k`, radix-four layer `j`'s record `y` (`gkRecCell R sh j y`, `j < (depth - 1) / 2`,
`y ≤ j / 4`) `gkRecS S xs sh j y`, nothing else.

With `layers` at `g^b` and `rounds` at `g^(vbgER depth b)` (`vbgLay`'s placement), the cells are
`g^(b + o)` for distinct offsets `o` below the generator's order: the slots' below `6 (depth + 2)`, the records'
past it (`vbgSlotOff`, `vbgRecOff`). So every heap extending `vbgHp` holds those states (`vbgHp_ext`).
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier

@[expose] public section

/-! ## The heap -/

/-- Slot `k` of the walk at parity `sh` reaches up to `depth / 2`, from `1 - sh`. -/
def SlotIn (depth k : ℕ) : Prop := 1 ≤ k + depth % 2 ∧ k ≤ depth / 2

/-- Radix-four layer `j`'s record `y`. -/
def RecIn (depth j y : ℕ) : Prop := j < (depth - 1) / 2 ∧ y ≤ j / 4

open Classical in
/-- **`verify_bus_gkr`'s heap**: the Spec's states at its slots' and round records' token cells, `layers` at `L`,
`rounds` at `R`. -/
noncomputable def vbgHp (depth : ℕ) (S : KeccakState) (xs : List E) (L R : E) (A : K) : Option KeccakState :=
  if h : ∃ k, SlotIn depth k ∧ A = gkSlotCell L (depth % 2) k then some (gkSlotS S xs (depth % 2) h.choose)
  else if h : ∃ jy : ℕ × ℕ, RecIn depth jy.1 jy.2 ∧ A = gkRecCell R (depth % 2) jy.1 jy.2 then
    some (gkRecS S xs (depth % 2) h.choose.1 h.choose.2)
  else none

theorem vbgHp_support {depth : ℕ} {S : KeccakState} {xs : List E} {L R : E} {A : K}
    (h : (vbgHp depth S xs L R A).isSome = true) :
    (∃ k, SlotIn depth k ∧ A = gkSlotCell L (depth % 2) k) ∨
      ∃ j y, RecIn depth j y ∧ A = gkRecCell R (depth % 2) j y := by
  unfold vbgHp at h
  split_ifs at h with h1 h2
  · exact Or.inl h1
  · obtain ⟨⟨j, y⟩, hjy, e⟩ := h2
    exact Or.inr ⟨j, y, hjy, e⟩
  · simp at h

/-! ## The cells' offsets -/

/-- The records before radix-four layer `j`'s. -/
def vbgCnt (j : ℕ) : ℕ := ((List.range j).map fun j' ↦ j' / 4 + 1).sum

theorem vbgCnt_succ (j : ℕ) : vbgCnt (j + 1) = vbgCnt j + (j / 4 + 1) := by
  simp [vbgCnt, List.range_succ]

theorem vbgCnt_mono {a b : ℕ} (h : a ≤ b) : vbgCnt a ≤ vbgCnt b := by
  induction b with
  | zero => rw [Nat.le_zero.mp h]
  | succ b ih =>
    rcases Nat.lt_or_ge a (b + 1) with h' | h'
    · rw [vbgCnt_succ]; have := ih (by omega); omega
    · rw [show a = b + 1 by omega]

theorem gkPos_cnt {sh : ℕ} (hsh : sh < 2) : ∀ j, gkPos sh (j + 1 - sh) = 1 + vbgCnt j
  | 0 => by interval_cases sh <;> rfl
  | j + 1 => by
    rw [show j + 1 + 1 - sh = (j + 1 - sh) + 1 by omega, gkPos, gkPos_cnt hsh j, vbgCnt_succ,
      show j + 1 - sh + sh - 1 = j by omega]
    ring

theorem vbgCnt_le : ∀ d ≤ 32, 1 + vbgCnt ((d - 1) / 2) ≤ gkRecCount d ∧ vbgCnt ((d - 1) / 2) ≤ 40 ∧
    gkRecCount d ≤ 100 := by
  decide +kernel

/-- Slot `k`'s token cell's offset in `layers`. -/
def vbgSlotOff (depth k : ℕ) : ℕ := 6 * (2 * k + depth % 2)

/-- Layer `j`'s record `y`'s token cell's offset past `layers`' base: `rounds` starts `6 (depth + 2) + 66` past it. -/
def vbgRecOff (depth j y : ℕ) : ℕ := 6 * (depth + 2) + 66 + 3 * (1 + vbgCnt j + y)

theorem vbgER_add (d b : ℕ) : vbgER d b = b + (6 * (d + 2) + 66) := by
  simp only [vbgER, vbgES]; omega

theorem slotCell_eq (depth b k : ℕ) :
    gkSlotCell (ofK (addressOfIndex b)) (depth % 2) k = addressOfIndex (b + vbgSlotOff depth k) := by
  rw [gkSlotCell, recCell, Main.addr_ofK]; rfl

theorem recCell_eq {depth b j y : ℕ} (hd : depth % 2 < 2) :
    gkRecCell (ofK (addressOfIndex (vbgER depth b))) (depth % 2) j y = addressOfIndex (b + vbgRecOff depth j y) := by
  rw [gkRecCell, recCell, Main.addr_ofK, gkPos_cnt hd, vbgER_add, vbgRecOff, Nat.add_assoc]

theorem recPos_lt {depth j y : ℕ} (hd : depth ≤ 32) (h : RecIn depth j y) :
    1 + vbgCnt j + y < gkRecCount depth := by
  obtain ⟨hj, hy⟩ := h
  have h1 := vbgCnt_succ j
  have h2 := vbgCnt_mono (show j + 1 ≤ (depth - 1) / 2 by omega)
  have h3 := (vbgCnt_le depth hd).1
  omega

theorem recOff_lt {depth j y : ℕ} (hd : depth ≤ 32) (h : RecIn depth j y) : vbgRecOff depth j y < 1000 := by
  have := recPos_lt hd h
  have h40 := (vbgCnt_le depth hd).2.1
  have h100 := (vbgCnt_le depth hd).2.2
  have h2 := vbgCnt_mono (show j ≤ (depth - 1) / 2 by have := h.1; omega)
  unfold vbgRecOff
  obtain ⟨-, hy⟩ := h
  omega

/-- Distinct offsets below the generator's order past one base are distinct addresses. -/
theorem addr_off_inj {b o o' : ℕ} (ho : o < 2 ^ 64 - 1) (ho' : o' < 2 ^ 64 - 1)
    (h : addressOfIndex (b + o) = addressOfIndex (b + o')) : o = o' := by
  rw [← gpow_add', ← gpow_add'] at h
  exact gpow_injOn (by simpa using ho) (by simpa using ho') (mul_left_cancel₀ (gpow_ne_zero b) h)

theorem recOff_inj {depth j y j' y' : ℕ} (h : RecIn depth j y) (h' : RecIn depth j' y')
    (e : vbgRecOff depth j y = vbgRecOff depth j' y') : j = j' ∧ y = y' := by
  unfold vbgRecOff at e
  obtain ⟨-, hy⟩ := h
  obtain ⟨-, hy'⟩ := h'
  have key : ∀ a a' z z', a < a' → z ≤ a / 4 → vbgCnt a + z < vbgCnt a' + z' := fun a a' z z' ha hz => by
    have := vbgCnt_succ a
    have := vbgCnt_mono (show a + 1 ≤ a' by omega)
    omega
  rcases Nat.lt_trichotomy j j' with hlt | rfl | hgt
  · have := key j j' y y' hlt hy; omega
  · exact ⟨rfl, by omega⟩
  · have := key j' j y' y hgt hy'; omega

/-! ## Heaps extending it -/

/-- **A heap extending `vbgHp` holds the Spec's states** at the slots' and the round records' token cells,
`layers` at `g^b`, `rounds` at `g^(vbgER depth b)`. -/
theorem vbgHp_ext {depth b : ℕ} (hd : depth ≤ 32) {S : KeccakState} {xs : List E} {H : K → KeccakState}
    (hH : HExt (vbgHp depth S xs (ofK (addressOfIndex b)) (ofK (addressOfIndex (vbgER depth b)))) H) :
    (∀ k, SlotIn depth k → H (gkSlotCell (ofK (addressOfIndex b)) (depth % 2) k) = gkSlotS S xs (depth % 2) k) ∧
    ∀ j y, RecIn depth j y →
      H (gkRecCell (ofK (addressOfIndex (vbgER depth b))) (depth % 2) j y) = gkRecS S xs (depth % 2) j y := by
  have hsh : depth % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have hslot : ∀ k k', SlotIn depth k → SlotIn depth k' →
      gkSlotCell (ofK (addressOfIndex b)) (depth % 2) k = gkSlotCell (ofK (addressOfIndex b)) (depth % 2) k' →
        k = k' := fun k k' hk hk' e => by
    rw [slotCell_eq, slotCell_eq] at e
    have := addr_off_inj (by unfold vbgSlotOff; have := hk.2; omega) (by unfold vbgSlotOff; have := hk'.2; omega) e
    unfold vbgSlotOff at this
    omega
  have hsr : ∀ k j y, SlotIn depth k → RecIn depth j y →
      gkRecCell (ofK (addressOfIndex (vbgER depth b))) (depth % 2) j y ≠
        gkSlotCell (ofK (addressOfIndex b)) (depth % 2) k := fun k j y hk hjy e => by
    rw [slotCell_eq, recCell_eq hsh] at e
    have := addr_off_inj (by have := recOff_lt hd hjy; omega) (by unfold vbgSlotOff; have := hk.2; omega) e
    unfold vbgRecOff vbgSlotOff at this
    have := hk.2
    omega
  refine ⟨fun k hk => hH _ _ ?_, fun j y hjy => hH _ _ ?_⟩
  · unfold vbgHp
    split_ifs with h1
    · exact congrArg (fun k => some (gkSlotS S xs (depth % 2) k))
        (hslot k _ hk h1.choose_spec.1 h1.choose_spec.2).symm
    all_goals exact absurd ⟨k, hk, rfl⟩ h1
  · unfold vbgHp
    split_ifs with h1 h2
    · obtain ⟨k, hk, e⟩ := h1
      exact absurd e (hsr k j y hk hjy)
    · have h2' : addressOfIndex (b + vbgRecOff depth j y) =
          addressOfIndex (b + vbgRecOff depth h2.choose.1 h2.choose.2) :=
        (recCell_eq hsh).symm.trans (h2.choose_spec.2.trans (recCell_eq hsh))
      obtain ⟨e1, e2⟩ := recOff_inj hjy h2.choose_spec.1 (addr_off_inj (by have := recOff_lt hd hjy; omega)
        (by have := recOff_lt hd h2.choose_spec.1; omega) h2')
      exact congrArg₂ (fun a c => some (gkRecS S xs (depth % 2) a c)) e1.symm e2.symm
    · exact absurd ⟨(j, y), hjy, rfl⟩ h2

end
end LeanVM.Guest.B1.Tables
