module

public import X86.Pilot.LayoutOfKappaKit
public import X86.Cfg.SimBoundaryApSteps

/-!
# `cpu::layout::layout_of`: `boundary_blocks`' result as the model's blocks

`boundary_blocks`' postcondition lists its result's words over ghosts `G` (`Boundary.cX`); these are the model's
`boundary` blocks (`bblocks`): the `Vec<Block>` at `out` (capacity 3, the blocks at `G 28`), the state block's
coordinates at `G 29`, the memory block's at `G 30`, the bytecode block's at `G 26`. A word from its bytes
(`word_of_byteOf`), a `Block::full` from its words (`blockAt_full`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit X86.Cfg

@[expose] public section

theorem word_of_byteOf {d : DataMem} {a v : BitVec 64}
    (h : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (byteOf v i)) : word d a = v := by
  unfold word
  rw [loadInt_of_get? _ _ 8 (byteOf v) h, Option.getD_some]
  have e := ofBytes_byteOf v 0 8
  simp only [Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.div_one] at e
  rw [show (List.range 8).map (byteOf v) = (List.range 8).map fun i => byteOf v i from rfl, e,
    Nat.mod_eq_of_lt v.isLt, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **A `Block::full`** from its words: no owner, the coordinates' header, no padding, `kappa`, every row. -/
theorem blockAt_full {d : DataMem} {Y : BitVec 64 → Prop} {p q kappa : BitVec 64} {cs : List Coord}
    (h0 : word d p = 0) (hptr : word d (p + BitVec.ofNat 64 24) = q)
    (hlen : word d (p + BitVec.ofNat 64 32) = BitVec.ofNat 64 cs.length) (hcl : cs.length < 2 ^ 64)
    (hcs : ∀ j (h : j < cs.length), CoordAt d Y (q + BitVec.ofNat 64 (32 * j)) cs[j])
    (hY : ∀ j < 32 * cs.length, Y (q + BitVec.ofNat 64 j)) (hpl : word d (p + BitVec.ofNat 64 56) = 0)
    (hk : word d (p + BitVec.ofNat 64 64) = kappa) (hr : word d (p + BitVec.ofNat 64 72) = Mso.pow2 kappa) :
    BlockAt d Y p (full kappa cs) := by
  have hp : PushKit.ptrAt d (p + 16#64) = q := by unfold PushKit.ptrAt; rw [off2]; exact hptr
  refine ⟨h0, fun o ho => absurd ho nofun, ?_, fun j hj => by rw [hp]; exact hcs j hj,
    fun j hj => by rw [hp]; exact hY j hj, ?_, fun j hj => absurd hj (by simp [full]),
    fun j hj => absurd hj (by simp [full]), hk, hr⟩
  · unfold lenAt; rw [off2]; simp only [full]; rw [hlen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcl]
  · unfold lenAt; rw [off2]; simp only [full]; rw [hpl]; rfl

variable [XHostV]

/-- `boundary_blocks`' result words, from its postcondition. -/
abbrev BW (G : Nat → BitVec 64) (m' : MachineData) : Prop :=
  ∀ w ∈ Boundary.cX.words, ∀ i < w.n, m'.dmem.get? ((Boundary.cX.env G m' 0).base w.r + BitVec.ofNat 64 (w.off + i)) =
    some (byteOf (w.v.eval (Boundary.cX.env G m' 0)) i)

theorem bw_word {G : Nat → BitVec 64} {m' : MachineData} (hw : BW G m') {r off : Nat} {v : Sym}
    (hm : (⟨r, off, 8, v⟩ : Write) ∈ Boundary.cX.words) :
    word m'.dmem ((Boundary.cX.env G m' 0).base r + BitVec.ofNat 64 off) = v.eval (Boundary.cX.env G m' 0) :=
  word_of_byteOf fun i hi => by rw [off2]; exact hw _ hm i hi

theorem bw_tag {G : Nat → BitVec 64} {m' : MachineData} (hw : BW G m') {r off t : Nat}
    (hm : (⟨r, off, 4, .lit t⟩ : Write) ∈ Boundary.cX.words) :
    TagAt m'.dmem ((Boundary.cX.env G m' 0).base r + BitVec.ofNat 64 off) t :=
  fun i hi => by rw [off2]; exact hw _ hm i hi

theorem bw_tag0 {G : Nat → BitVec 64} {m' : MachineData} (hw : BW G m') {r off : Nat}
    (hm : (⟨r, off, 8, .lit 0⟩ : Write) ∈ Boundary.cX.words) :
    TagAt m'.dmem ((Boundary.cX.env G m' 0).base r + BitVec.ofNat 64 off) 0 :=
  fun i hi => by rw [off2]; exact hw _ hm i (show i < 8 by omega)

omit [XHostV] in
theorem bw_base {G : Nat → BitVec 64} {m' : MachineData} {r j n : Nat} (h : Boundary.cX.rs[r]? = some (j, n)) :
    (Boundary.cX.env G m' 0).base r = G j :=
  Env.base_eq (Boundary.base_of h G)

end

end X86.Pilot.LayoutOf
