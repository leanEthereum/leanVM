module

public import X86.Pilot.LayoutOfTurnS101
public import X86.Pilot.LayoutOfTurnWalks2

/-!
# `cpu::layout::layout_of`: the pull loop's first entry

At the pull loop's head at entry 0 of a flush: its tag is a `C`'s (not `None`), its `at` below 16, its `C` stored in
slot `at` (`stepT107a`, to `PL i 1`). The tag and `at` facts from the flush's decoding (`tagN_false`, `at_bytes`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfTurnWalks
open X86.Code.F.Layout_layout_of (code)

@[expose] public section

/-- A 4-byte load of a tag below 5. -/
theorem load4_tag [Labels] {E : Env} {r o t : Nat} (ht : t < 5)
    (hb : ∀ i < 4, E.mem0.get? (E.base r + BitVec.ofNat 64 (o + i)) = some (byteOf (BitVec.ofNat 64 t) i)) :
    E.load r o 4 = BitVec.ofNat 64 t := by
  unfold Env.load
  have e : (List.range 4).map (fun i => (E.mem0.get? (E.base r + BitVec.ofNat 64 (o + i))).getD 0) =
      (List.range 4).map (fun i => byteOf (BitVec.ofNat 64 t) i) :=
    List.map_congr_left fun i hi => by rw [hb i (List.mem_range.mp hi)]; rfl
  rw [e]
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide

/-- A `C`'s tag is not `None`'s. -/
theorem tagN_false [Labels] {E : Env} {j t : Nat} (ht : t < 5) (h : E.load 0 (184 + 32 * j) 4 = BitVec.ofNat 64 t) :
    (tagN j).eval E = false := by
  show CmpOp.apply .eq .W32 (E.load 0 (184 + 32 * j) 4) (BitVec.ofNat 64 18446744073709551615) = false
  rw [h]
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide

theorem C.tag_lt5 (c : C) : c.tag < 5 := by cases c <;> simp [C.tag]

/-- A condition of a leaf's list holds. -/
theorem cond_of [Labels] {E : Env} {cs : List (SBool × Bool)} (h : CondsOk E cs) {c : SBool} {b : Bool}
    (hm : cs.contains (c, b) = true) : c.eval E = b :=
  mem_of_allOf h (List.contains_iff_mem.mp hm)

variable [XHost] [AllocModel]

/-- The flush's decoding at the entry: its pull entry `e`'s `at` word and `C`. -/
theorem pull_at {m : MachineData} (hpre : Pre m) {t i : Nat} (ht : t < 6) (hi : i < nFl t) {e : Nat} (he : e < 2) :
    ∃ h : e < (flOf m t i).pull.length, word m.dmem (flA t i + BitVec.ofNat 64 (384 + 32 * e)) =
      BitVec.ofNat 64 ((flOf m t i).pull[e]).1 ∧ ((flOf m t i).pull[e]).1 < 16 ∧
      CAt m.dmem (Zr m) (flA t i + BitVec.ofNat 64 (392 + 32 * e)) ((flOf m t i).pull[e]).2 := by
  obtain ⟨-, -, -, -, hl, hp⟩ := hpre.fl t ht i hi
  have he' : e < (flOf m t i).pull.length := by rw [hl]; exact he
  exact ⟨he', hp e he'⟩

end

end X86.Pilot.LayoutOf
