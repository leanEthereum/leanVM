module

public import X86.Pilot.LayoutOfEntBnd3

/-!
# `cpu::layout::layout_of`: the bytecode block and `boundary_blocks`' result

The bytecode block at `G 28 + 160` (`blk2`); the result `Vec<Block>` at `out` holding the model's `boundary`
blocks (`bblocks`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit X86.Cfg

@[expose] public section

/-- The bytecode block's coordinates. -/
def codeCs (b : Bool) : List Coord :=
  [.const sepBytecode, .index, if b then .col 3 else .const 1] ++
    (List.range (busWidth - 3)).map fun i => Coord.pub (BitVec.ofNat 64 (i + 3))

theorem codeCs_len (b : Bool) : (codeCs b).length = 16 := by simp [codeCs, busWidth]

theorem codeCs_pub (b : Bool) {j : Nat} (h3 : 3 ≤ j) (hj : j < (codeCs b).length) :
    (codeCs b)[j] = .pub (BitVec.ofNat 64 (3 + (j - 3))) := by
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem hj]
  unfold codeCs
  rw [List.getElem?_append_right (by simp; omega)]
  simp only [List.length_cons, List.length_nil, List.getElem?_map, List.getElem?_range (show j - 3 < busWidth - 3 by
    have := codeCs_len b; unfold busWidth; omega), Option.map_some]
  congr 3; omega

variable [XHostV]

section
variable {m2 : MachineData} {G : Nat → BitVec 64}

/-- **The bytecode block.** -/
theorem blk2 (hw : BW G m2) {b : Bool} (hfb : FB G b) (b5 : (Boundary.cX.env G m2 0).base 5 = G 28)
    (b4 : (Boundary.cX.env G m2 0).base 4 = G 26) (m26 : Mapped m2.dmem (G 26) 512) :
    BlockAt m2.dmem (YB G) (G 28 + BitVec.ofNat 64 160) (full (G 3) (codeCs b)) := by
  have w5 : ∀ {o : Nat} {v : Sym}, (⟨5, o, 8, v⟩ : Write) ∈ Boundary.cX.words →
      word m2.dmem (G 28 + BitVec.ofNat 64 o) = v.eval (Boundary.cX.env G m2 0) := fun h => by
    rw [← b5]; exact bw_word hw h
  have w4 : ∀ {o : Nat} {v : Sym}, (⟨4, o, 8, v⟩ : Write) ∈ Boundary.cX.words →
      word m2.dmem (G 26 + BitVec.ofNat 64 o) = v.eval (Boundary.cX.env G m2 0) := fun h => by
    rw [← b4]; exact bw_word hw h
  have t4 : ∀ {o t : Nat}, (⟨4, o, 4, .lit t⟩ : Write) ∈ Boundary.cX.words →
      TagAt m2.dmem (G 26 + BitVec.ofNat 64 o) t := fun h => by rw [← b4]; exact bw_tag hw h
  have tf : ∀ {t : Nat}, t < 2 → G 21 = BitVec.ofNat 64 t → TagAt m2.dmem (G 26 + BitVec.ofNat 64 64) t :=
    fun ht hg => by rw [← b4]; exact tagF hw (by decide +kernel) ht hg
  have hl := codeCs_len b
  refine blockAt_full (q := G 26) ((w5 (v := .lit 0) (by decide +kernel)))
    (by rw [off2]; exact (w5 (v := .ptr 4 0) (by decide +kernel)).trans (by
      show (Boundary.cX.env G m2 0).base 4 + BitVec.ofInt 64 0 = G 26
      rw [b4]; exact BitVec.add_zero _))
    (by rw [off2, hl]; exact w5 (v := .lit 16) (by decide +kernel)) (by rw [hl]; decide) (fun j hj => ?_)
    (fun j hj => .inl (inRange_self (by rw [hl] at hj; exact hj) (by decide)))
    (by rw [off2]; exact w5 (v := .lit 0) (by decide +kernel))
    (by rw [off2]; exact w5 (v := .var 3) (by decide +kernel))
    (by rw [off2]; exact (w5 (v := .bin .shl .W64 (.lit 1) (.var 3)) (by decide +kernel)).trans (Mso.shl_one _))
  have hj16 : j < 16 := by rw [hl] at hj; exact hj
  rcases Nat.lt_or_ge j 3 with h3 | h3
  · rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · exact cst (t4 (by decide +kernel)) (m26.shift (by omega)) (w4 (v := .lit 4) (by decide +kernel))
    · exact .index (t4 (by decide +kernel)) (m26.shift (by omega))
    · cases b with
      | true =>
        obtain ⟨g21, g22, -⟩ := hfb.1 rfl
        exact colCB (tf (t := 1) (by omega) g21) (m26.shift (by omega))
          ((w4 (v := .var 22) (by decide +kernel)).trans g22)
      | false =>
        obtain ⟨g21, g22, -⟩ := hfb.2 rfl
        exact cst (tf (t := 0) (by omega) g21) (m26.shift (by omega))
          ((w4 (v := .var 22) (by decide +kernel)).trans g22)
  · rw [codeCs_pub b h3 hj, show 32 * j = 96 + 32 * (j - 3) by omega]
    have hm : ∀ w ∈ (List.range 13).flatMap (fun j => [(⟨4, 96 + 32 * j, 4, .lit 5⟩ : Write),
        ⟨4, 104 + 32 * j, 8, .lit (3 + j)⟩]), w ∈ Boundary.cX.words := fun w hw' => by
      rw [cw_eq]; exact List.mem_append_left _ (List.mem_append_right _ hw')
    have hr : j - 3 ∈ List.range 13 := List.mem_range.mpr (by omega)
    refine pubC (t4 (hm _ (List.mem_flatMap.mpr ⟨j - 3, hr, by simp⟩))) (m26.shift (by omega)) ?_
    rw [show 96 + 32 * (j - 3) + 8 = 104 + 32 * (j - 3) by omega]
    exact w4 (v := .lit (3 + (j - 3))) (hm _ (List.mem_flatMap.mpr ⟨j - 3, hr, by simp⟩))

end

end

end X86.Pilot.LayoutOf
