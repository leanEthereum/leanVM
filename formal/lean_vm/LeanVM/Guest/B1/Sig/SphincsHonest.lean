/-
  LeanVM.Guest.B1.Sig.SphincsHonest

  An addressed hash's command holds at honest slots: the rows of `verify_lean_sphincs`'s FORS
  trees and paths.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsHonestVerify
import Mathlib.Tactic.IntervalCases

/-!
# The hashes' rows, honestly

A hash `Th(P, ADRS, x)` of the check is one row (`thValue`, `thNode`, `ThRow.lean`). It holds when
its prefix cells spell `P ‖ ADRS` (`thPre`), its address cell is below `2^80`, its slots are
canonical (`slotCell`, `bytesCells_slot`) and its output cells hold the step's value. Over honest
slots each of the three is a statement about the values' bytes:

* `valueSlots_sat`: a leaf, one value and a written slot (a chain step, a FORS leaf);
* `nodeSlots_sat`: a node over two slots, written to a slot;
* `nodePlaced_sat`: a node whose output cells hold its value at byte `p` (a root into the FORS key's
  stream, the top root into the digest's input).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref LeanVM.Guest.Value
  LeanVM.Guest.Value.Keccak

@[expose] public section

variable {X : Type} {rd : Reader} {ρ : X → E}

/-- A number below `2^80` is an address cell: its high limb is below `2^16`. -/
theorem limb1_shr16 {N : ℕ} (h : N < 2 ^ 80) : ((eOfNat192 N).limb 1).lane >>> 16 = 0 := by
  have e : (eOfNat192 N).limb 1 = K.ofBits (N / 2 ^ 64) := rfl
  rw [e]
  show UInt64.ofNat (N / 2 ^ 64) >>> 16 = 0
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_shiftRight, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega),
    show (16 : UInt64).toNat % 64 = 16 from rfl, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by omega)]
  rfl

theorem eOfNat192_limb2' {N : ℕ} (h : N < 2 ^ 80) : (eOfNat192 N).limb 2 = 0 :=
  eOfNat192_limb2 (by omega)

/-- **The slot of a 20-byte value**: its two cells, canonical, holding it. -/
theorem slot_facts {v : List UInt8} (hv : v.length = 20) :
    slotValue (slotCell v 0) (slotCell v 1) = v ∧ SlotTail (slotCell v 1) ∧
      (slotCell v 0).limb 2 = 0 ∧ (slotCell v 1).limb 2 = 0 :=
  ⟨(bytesCells_slot hv).1, (bytesCells_slot hv).2, slotCell_limb2 _ _, slotCell_limb2 _ _⟩

theorem placedCells_zero : placedCells (placeAt 0) = 2 := by decide

theorem length_slotCell_placed (v : List UInt8) (hv : v.length = 20) :
    placedBytes (placeAt 0) [slotCell v 0, slotCell v 1] = v := (slot_facts hv).1

/-- **A leaf's row holds** over a canonical slot, its output slot the step's value. -/
theorem valueSlots_sat {c0 t a x0 x1 o0 o1 : Tm X} {Na : ℕ} {pre V : List UInt8} {W : List UInt8}
    (hpre : thPre (c0.eval ρ) (t.eval ρ) (a.eval ρ) = pre) (ha : a.eval ρ = eOfNat192 Na) (hNa : Na < 2 ^ 80)
    (hc0 : (c0.eval ρ).limb 2 = 0) (ht : (t.eval ρ).limb 2 = 0) (hW : W.length = 20)
    (hx0 : x0.eval ρ = slotCell W 0) (hx1 : x1.eval ρ = slotCell W 1)
    (hV : V = kstep pre W) (ho0 : o0.eval ρ = slotCell V 0) (ho1 : o1.eval ρ = slotCell V 1) :
    (thValue c0 t a [x0, x1] [o0, o1] 0).Sat rd ρ := by
  have hVl : V.length = 20 := by rw [hV]; exact sph_length_kstep _ _
  have sW := slot_facts hW
  have sV := slot_facts hVl
  have hao : (a.eval ρ).limb 2 = 0 := by rw [ha]; exact eOfNat192_limb2' hNa
  refine thValue_sat_of (by rw [ha]; exact limb1_shr16 hNa) (by rw [hx1]; exact sW.2.1) (by rw [placedCells_zero]; rfl) ?_ ?_ ?_
  · simp only [List.map_cons, List.map_nil, ho0, ho1]
    rw [hx0, hx1, sW.1, hpre, ← hV]
    exact sV.1
  · exact thWords_tops hc0 ht hao rfl rfl rfl (by rw [hx0]; exact sW.2.2.1) (by rw [hx1]; exact sW.2.2.2) rfl rfl
  · intro x hx
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · rw [ho0]; exact sV.2.2.1
    · rw [ho1]; exact sV.2.2.2

/-- **A node's row holds** over canonical slots: its two children and its output slot. -/
theorem nodeSlots_sat {c0 t a x0 x1 y0 y1 o0 o1 : Tm X} {Na : ℕ} {pre V : List UInt8} {W Y : List UInt8}
    (hpre : thPre (c0.eval ρ) (t.eval ρ) (a.eval ρ) = pre) (ha : a.eval ρ = eOfNat192 Na) (hNa : Na < 2 ^ 80)
    (hc0 : (c0.eval ρ).limb 2 = 0) (ht : (t.eval ρ).limb 2 = 0) (hW : W.length = 20) (hY : Y.length = 20)
    (hx0 : x0.eval ρ = slotCell W 0) (hx1 : x1.eval ρ = slotCell W 1)
    (hy0 : y0.eval ρ = slotCell Y 0) (hy1 : y1.eval ρ = slotCell Y 1)
    (hV : V = kstep pre (W ++ Y)) (ho0 : o0.eval ρ = slotCell V 0) (ho1 : o1.eval ρ = slotCell V 1) :
    (thNode c0 t a [x0, x1] [y0, y1] [o0, o1] 0).Sat rd ρ := by
  have hVl : V.length = 20 := by rw [hV]; exact sph_length_kstep _ _
  have sW := slot_facts hW
  have sY := slot_facts hY
  have sV := slot_facts hVl
  have hao : (a.eval ρ).limb 2 = 0 := by rw [ha]; exact eOfNat192_limb2' hNa
  refine thNode_sat_of (by rw [ha]; exact limb1_shr16 hNa) (by rw [hx1]; exact sW.2.1)
    (by rw [hy1]; exact sY.2.1) (by rw [placedCells_zero]; rfl) ?_ ?_ ?_
  · simp only [List.map_cons, List.map_nil, ho0, ho1]
    rw [hx0, hx1, hy0, hy1, sW.1, sY.1, hpre, ← hV]
    exact sV.1
  · exact thWords_tops hc0 ht hao rfl rfl rfl (by rw [hx0]; exact sW.2.2.1) (by rw [hx1]; exact sW.2.2.2)
      (by rw [hy0]; exact sY.2.2.1) (by rw [hy1]; exact sY.2.2.2)
  · intro x hx
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · rw [ho0]; exact sV.2.2.1
    · rw [ho1]; exact sV.2.2.2

/-- **A node's row holds** over canonical slots when its output cells hold the step's value at byte
`p`, wherever they are. -/
theorem nodePlaced_sat {c0 t a x0 x1 y0 y1 : Tm X} {outs : List (Tm X)} {p Na : ℕ} {pre W Y : List UInt8}
    (hpre : thPre (c0.eval ρ) (t.eval ρ) (a.eval ρ) = pre) (ha : a.eval ρ = eOfNat192 Na) (hNa : Na < 2 ^ 80)
    (hc0 : (c0.eval ρ).limb 2 = 0) (ht : (t.eval ρ).limb 2 = 0) (hW : W.length = 20) (hY : Y.length = 20)
    (hx0 : x0.eval ρ = slotCell W 0) (hx1 : x1.eval ρ = slotCell W 1)
    (hy0 : y0.eval ρ = slotCell Y 0) (hy1 : y1.eval ρ = slotCell Y 1)
    (hlen : outs.length = placedCells (placeAt p))
    (hp : placedBytes (placeAt p) (outs.map (Tm.eval ρ)) = kstep pre (W ++ Y))
    (ho : ∀ x ∈ outs.map (Tm.eval ρ), x.limb 2 = 0) :
    (thNode c0 t a [x0, x1] [y0, y1] outs p).Sat rd ρ := by
  have sW := slot_facts hW
  have sY := slot_facts hY
  have hao : (a.eval ρ).limb 2 = 0 := by rw [ha]; exact eOfNat192_limb2' hNa
  refine thNode_sat_of (by rw [ha]; exact limb1_shr16 hNa) (by rw [hx1]; exact sW.2.1)
    (by rw [hy1]; exact sY.2.1) hlen ?_ ?_ ho
  · rw [hx0, hx1, hy0, hy1, sW.1, sY.1, hpre]
    exact hp
  · exact thWords_tops hc0 ht hao rfl rfl rfl (by rw [hx0]; exact sW.2.2.1) (by rw [hx1]; exact sW.2.2.2)
      (by rw [hy0]; exact sY.2.2.1) (by rw [hy1]; exact sY.2.2.2)

end
end LeanVM.Guest.B1.Sig
