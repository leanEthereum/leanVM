module

public import X86.Pilot.LayoutOfEntBnd4

/-!
# `cpu::layout::layout_of`: `boundary_blocks`' result

The result `Vec<Block>` at `out` holds the model's `boundary` blocks (`bblocks`), its coordinates in `YB`; its
header: capacity 3, the blocks at `G 28` (`bhdr`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit X86.Cfg

@[expose] public section

variable [AllocModel] [XHostV]

/-- **The result's header**: capacity 3, the blocks at `G 28`, length 3. -/
theorem bhdr {m1 m2 : MachineData} {G : Nat → BitVec 64} (hG : Boundary.PostG m1 m2 G) :
    capAt m2.dmem (reg m1 .rdi) = 3 ∧ PushKit.ptrAt m2.dmem (reg m1 .rdi) = G 28 ∧
      lenAt m2.dmem (reg m1 .rdi) = 3 := by
  obtain ⟨hreg, -, -, -, -, -, -, hw, -⟩ := hG
  have b1 : (Boundary.cX.env G m2 0).base 1 = G 5 := bw_base rfl
  have b5 : (Boundary.cX.env G m2 0).base 5 = G 28 := bw_base rfl
  have hout : G 5 = reg m1 .rdi := hreg .rdi
  have w1 : ∀ {o : Nat} {v : Sym}, (⟨1, o, 8, v⟩ : Write) ∈ Boundary.cX.words →
      word m2.dmem (reg m1 .rdi + BitVec.ofNat 64 o) = v.eval (Boundary.cX.env G m2 0) := fun h => by
    rw [← hout, ← b1]; exact bw_word hw h
  refine ⟨?_, ?_, ?_⟩
  · unfold capAt
    have := w1 (o := 0) (v := .lit 3) (by decide +kernel)
    rw [BitVec.add_zero] at this
    rw [this]; rfl
  · unfold PushKit.ptrAt
    rw [w1 (v := .ptr 5 0) (by decide +kernel)]
    show (Boundary.cX.env G m2 0).base 5 + BitVec.ofInt 64 0 = G 28
    rw [b5]; exact BitVec.add_zero _
  · unfold lenAt
    rw [w1 (v := .lit 3) (by decide +kernel)]; rfl

/-- **`boundary_blocks`' result**: the model's blocks, `state` the ghost 24. -/
theorem bblocks {m1 m2 : MachineData} {G : Nat → BitVec 64} (hG : Boundary.PostG m1 m2 G) {b : Bool}
    (hfb : FB G b) {fpc : BitVec 64} (hst : (if b then Coord.const fpc else Coord.const 1) = Coord.const (G 24)) :
    BlocksAt m2.dmem (YB G) (reg m1 .rdi) (boundary b (G 3) (G 2) fpc) := by
  obtain ⟨-, hp, hl⟩ := bhdr hG
  obtain ⟨hreg, -, -, -, -, -, hbl, hw, -⟩ := hG
  have b4 : (Boundary.cX.env G m2 0).base 4 = G 26 := bw_base rfl
  have b5 : (Boundary.cX.env G m2 0).base 5 = G 28 := bw_base rfl
  have b6 : (Boundary.cX.env G m2 0).base 6 = G 29 := bw_base rfl
  have b7 : (Boundary.cX.env G m2 0).base 7 = G 30 := bw_base rfl
  have m26 := (hbl (26, 512) (by simp [Boundary.blocks])).2.1
  have m29 := (hbl (29, 96) (by simp [Boundary.blocks])).2.1
  have m30 := (hbl (30, 160) (by simp [Boundary.blocks])).2.1
  refine ⟨by rw [hl]; rfl, fun i hi => ?_⟩
  rw [hp]
  have hi3 : i < 3 := hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · show BlockAt m2.dmem (YB G) (G 28 + BitVec.ofNat 64 0) (full 0 [.const sepState,
      if b then Coord.const fpc else Coord.const 1, .const 1])
    rw [hst, BitVec.add_zero]
    exact blk0 hw b5 b6 m29
  · exact blk1 hw hfb b5 b7 m30
  · exact blk2 hw hfb b5 b4 m26

end

end X86.Pilot.LayoutOf
