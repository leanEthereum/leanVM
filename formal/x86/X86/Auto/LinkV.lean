module

public import X86.Auto.ViewMem

/-!
# `Mem::link`'s contract as views

`PreV`/`PostV`: the `Mem` at `RDI` as `MemV` (its 144-byte header and the callees' window an owned cell each, its
blocks cells that move, `ViewMem.lean`), then the pure facts. `specV` takes `Link.Pre`/`Link.Post`'s `Spec` to it:
the views give `LinkAt` (the cells are separated, mapped and apart from the registry), and `MemV.call` crosses the
`MemEff` of `Link.Post`.
-/

namespace X86.Auto.Link

open X86 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec
open X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Auto.V

@[expose] public section

variable [AllocModel] {m m' : MachineData}

/-- The owned cells: the window with the return slot, the `Mem`'s header. -/
def ownV (m : MachineData) : List Rng := [(W lStk m, stack + lStk + 8), (reg m .rdi, 144)]

/-- **The precondition as views.** -/
structure PreV (m : MachineData) : Prop where
  mem : MemV m.dmem (ownV m) [] (reg m .rdi) (mwOf m)
  sp : stack + lStk ≤ (rspOf m).toNat
  df : m.df = false
  al : (rspOf m).toNat % 16 = 8
  ok1 : (mwOf m).link1Ok (aOf m)
  ok2 : ((mwOf m).link1 (aOf m) (bOf m)).link1Ok (bOf m)

/-- **The postcondition as views**: the `Mem` as `MemW.link` says, the callee-saved registers. -/
def PostV (m m' : MachineData) : Prop :=
  MemV m'.dmem (ownV m) [] (reg m .rdi) ((mwOf m).link (aOf m) (bOf m)) ∧ Regs m m'

theorem PreV.pre (h : PreV m) : Pre m := by
  have hS := h.mem.sep
  have hp := List.pairwise_append.mp hS.pw
  have hw : (W lStk m, stack + lStk + 8) ∈ ownV m ++ memCells m.dmem (reg m .rdi) ++ [] := by simp [ownV]
  have hh : (reg m .rdi, 144) ∈ ownV m ++ memCells m.dmem (reg m .rdi) ++ [] := by simp [ownV]
  have hwh : Ap (W lStk m, stack + lStk + 8) (reg m .rdi, 144) :=
    (List.pairwise_cons.mp hp.1).1 (reg m .rdi, 144) (by simp)
  have hbw : ∀ b ∈ memBlocks m.dmem (reg m .rdi), b.2 ≠ 0 →
      Apart b.1 b.2 (W lStk m) (stack + lStk + 8) := fun b hb hb0 =>
    (Ap.apart (hp.2.2 (W lStk m, stack + lStk + 8) (by simp [ownV]) b (mem_memCells.mpr ⟨hb, hb0⟩))
      (by show 0 < stack + lStk + 8; omega) (Nat.pos_of_ne_zero hb0)).symm
  have hbh : ∀ b ∈ memBlocks m.dmem (reg m .rdi), b.2 ≠ 0 → Apart b.1 b.2 (reg m .rdi) 144 := fun b hb hb0 =>
    (Ap.apart (hp.2.2 (reg m .rdi, 144) (by simp [ownV]) b (mem_memCells.mpr ⟨hb, hb0⟩))
      (by show 0 < 144; omega) (Nat.pos_of_ne_zero hb0)).symm
  exact ⟨⟨⟨h.sp, hS.map _ hw, hS.nw _ hw, hS.reg _ hw, h.df⟩, h.mem.inv, hS.map _ hh, hS.nw _ hh,
    (Ap.apart hwh (by show 0 < stack + lStk + 8; omega) (by show 0 < 144; omega)).symm, hS.reg _ hh, hbw, hbh,
    h.al⟩, h.ok1, h.ok2⟩

theorem PostV.of (hv : PreV m) (h : Post m m') : PostV m m' := by
  refine ⟨(hv.mem.call (F := [(W lStk m, stack + lStk + 8)]) (I := [1, 0]) h.1
    (fun q hq => ⟨_, List.mem_singleton_self _, hq⟩)
    (.cons ⟨_, rfl, wi_refl _⟩ (.cons ⟨_, rfl, wi_refl _⟩ .nil))).1, h.2⟩

/-- **`Mem::link`'s contract as views.** -/
theorem specV [XHostV] {e : Int64} (h : Spec e Pre Post) : Spec e PreV PostV := fun _ hv =>
  (h _ hv.pre).mono fun _ ⟨h1, h2, h3⟩ => ⟨h1, h2, PostV.of hv h3⟩

end

end X86.Auto.Link
