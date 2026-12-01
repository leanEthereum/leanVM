module

public import X86.Pilot.LayoutOfEntBnd2

/-!
# `cpu::layout::layout_of`: `boundary_blocks`' three blocks, one by one

The state block at `G 28` (`blk0`), the memory block at `G 28 + 80` (`blk1`), the bytecode block at `G 28 + 160`
(`blk2`), from the result's words (`BW`); the pull flag's coordinates by `b`'s ghosts (`FB`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit X86.Cfg

@[expose] public section

/-- The ghosts of the pull flag `b`: the flag (21), the bytecode's count (22), the memory's (23). -/
def FB (G : Nat → BitVec 64) (b : Bool) : Prop :=
  (b = true → G 21 = 1 ∧ G 22 = 3 ∧ G 23 = 2) ∧ (b = false → G 21 = 0 ∧ G 22 = 1 ∧ G 23 = 1)

theorem cw_eq : Boundary.cX.words = Boundary.outW ++ Boundary.cw4 ++ Boundary.loopW ++ Boundary.cw6 := rfl

variable [XHostV]

section
variable {m2 : MachineData} {G : Nat → BitVec 64}

/-- **The state block.** -/
theorem blk0 (hw : BW G m2) (b5 : (Boundary.cX.env G m2 0).base 5 = G 28)
    (b6 : (Boundary.cX.env G m2 0).base 6 = G 29) (m29 : Mapped m2.dmem (G 29) 96) :
    BlockAt m2.dmem (YB G) (G 28) (full 0 [.const sepState, .const (G 24), .const 1]) := by
  have w5 : ∀ {o : Nat} {v : Sym}, (⟨5, o, 8, v⟩ : Write) ∈ Boundary.cX.words →
      word m2.dmem (G 28 + BitVec.ofNat 64 o) = v.eval (Boundary.cX.env G m2 0) := fun h => by
    rw [← b5]; exact bw_word hw h
  have w6 : ∀ {o : Nat} {v : Sym}, (⟨6, o, 8, v⟩ : Write) ∈ Boundary.cX.words →
      word m2.dmem (G 29 + BitVec.ofNat 64 o) = v.eval (Boundary.cX.env G m2 0) := fun h => by
    rw [← b6]; exact bw_word hw h
  have t6 : ∀ {o t : Nat}, (⟨6, o, 4, .lit t⟩ : Write) ∈ Boundary.cX.words →
      TagAt m2.dmem (G 29 + BitVec.ofNat 64 o) t := fun h => by rw [← b6]; exact bw_tag hw h
  have z6 : ∀ {o : Nat}, (⟨6, o, 8, .lit 0⟩ : Write) ∈ Boundary.cX.words →
      TagAt m2.dmem (G 29 + BitVec.ofNat 64 o) 0 := fun h => by rw [← b6]; exact bw_tag0 hw h
  have h0 : word m2.dmem (G 28) = 0 := by
    have := w5 (o := 0) (v := .lit 0) (by decide +kernel); rwa [BitVec.add_zero] at this
  refine blockAt_full (q := G 29) h0 ((w5 (v := .ptr 6 0) (by decide +kernel)).trans ?_)
    (w5 (v := .lit 3) (by decide +kernel)) (by simp) (fun j hj => ?_)
    (fun j hj => .inr (.inl (inRange_self hj (by decide)))) (w5 (v := .lit 0) (by decide +kernel))
    (w5 (v := .lit 0) (by decide +kernel))
    ((w5 (v := .lit 1) (by decide +kernel)).trans (by show BitVec.ofNat 64 1 = Mso.pow2 0; decide))
  · show (Boundary.cX.env G m2 0).base 6 + BitVec.ofInt 64 0 = G 29
    rw [b6]; exact BitVec.add_zero _
  · have hj3 : j < 3 := hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · exact cst (t6 (by decide +kernel)) (m29.shift (by omega)) (w6 (v := .lit 1) (by decide +kernel))
    · exact cst (t6 (by decide +kernel)) (m29.shift (by omega)) (w6 (v := .var 24) (by decide +kernel))
    · exact cst (z6 (by decide +kernel)) (m29.shift (by omega)) (w6 (v := .lit 1) (by decide +kernel))

/-- **The memory block.** -/
theorem blk1 (hw : BW G m2) {b : Bool} (hfb : FB G b) (b5 : (Boundary.cX.env G m2 0).base 5 = G 28)
    (b7 : (Boundary.cX.env G m2 0).base 7 = G 30) (m30 : Mapped m2.dmem (G 30) 160) :
    BlockAt m2.dmem (YB G) (G 28 + BitVec.ofNat 64 80)
      (full (G 2) [.const sepMem, .index, if b then .col 2 else .const 1, .col 0, .col 1]) := by
  have w5 : ∀ {o : Nat} {v : Sym}, (⟨5, o, 8, v⟩ : Write) ∈ Boundary.cX.words →
      word m2.dmem (G 28 + BitVec.ofNat 64 o) = v.eval (Boundary.cX.env G m2 0) := fun h => by
    rw [← b5]; exact bw_word hw h
  have w7 : ∀ {o : Nat} {v : Sym}, (⟨7, o, 8, v⟩ : Write) ∈ Boundary.cX.words →
      word m2.dmem (G 30 + BitVec.ofNat 64 o) = v.eval (Boundary.cX.env G m2 0) := fun h => by
    rw [← b7]; exact bw_word hw h
  have t7 : ∀ {o t : Nat}, (⟨7, o, 4, .lit t⟩ : Write) ∈ Boundary.cX.words →
      TagAt m2.dmem (G 30 + BitVec.ofNat 64 o) t := fun h => by rw [← b7]; exact bw_tag hw h
  have tf : ∀ {t : Nat}, t < 2 → G 21 = BitVec.ofNat 64 t → TagAt m2.dmem (G 30 + BitVec.ofNat 64 64) t :=
    fun ht hg => by rw [← b7]; exact tagF hw (by decide +kernel) ht hg
  refine blockAt_full (q := G 30) ((w5 (v := .lit 0) (by decide +kernel)))
    (by rw [off2]; exact (w5 (v := .ptr 7 0) (by decide +kernel)).trans (by
      show (Boundary.cX.env G m2 0).base 7 + BitVec.ofInt 64 0 = G 30
      rw [b7]; exact BitVec.add_zero _))
    (by rw [off2]; exact w5 (v := .lit 5) (by decide +kernel)) (by simp) (fun j hj => ?_)
    (fun j hj => .inr (.inr (inRange_self hj (by decide))))
    (by rw [off2]; exact w5 (v := .lit 0) (by decide +kernel))
    (by rw [off2]; exact w5 (v := .var 2) (by decide +kernel))
    (by rw [off2]; exact (w5 (v := .bin .shl .W64 (.lit 1) (.var 2)) (by decide +kernel)).trans (Mso.shl_one _))
  have hj5 : j < 5 := hj
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with rfl | rfl | rfl | rfl | rfl
  · exact cst (t7 (by decide +kernel)) (m30.shift (by omega)) (w7 (v := .lit 2) (by decide +kernel))
  · exact .index (t7 (by decide +kernel)) (m30.shift (by omega))
  · cases b with
    | true =>
      obtain ⟨g21, -, g23⟩ := hfb.1 rfl
      exact colCB (tf (t := 1) (by omega) g21) (m30.shift (by omega))
        ((w7 (v := .var 23) (by decide +kernel)).trans g23)
    | false =>
      obtain ⟨g21, -, g23⟩ := hfb.2 rfl
      exact cst (tf (t := 0) (by omega) g21) (m30.shift (by omega))
        ((w7 (v := .var 23) (by decide +kernel)).trans g23)
  · exact colCB (t7 (by decide +kernel)) (m30.shift (by omega)) (w7 (v := .lit 0) (by decide +kernel))
  · exact colCB (t7 (by decide +kernel)) (m30.shift (by omega)) (w7 (v := .lit 1) (by decide +kernel))

end

end

end X86.Pilot.LayoutOf
