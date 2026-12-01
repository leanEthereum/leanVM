module

public import X86.Pilot.ExecScalarsMemSpec
public import X86.Pilot.ReadOwnD2Defs

/-!
# `cpu::execute::execute_scalars`: `Mem::read`'s contract in the model's terms, its precondition

`ReadPre`/`ReadPost`/`ReadSpec` in `ExecScalarsMemSpec`'s form: at a call from the loop (`MemCallAt`), the cell a
`u32` and the reads' growth within the layout bound; the result the model's `MemW.read`, the effect `MemEff` with the
window. `pre_of`: `ReadPre` gives `ReadOwn.Pre`, the proved contract's precondition.
-/

namespace X86.Pilot.ExecScalarsRead

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsMemCall
open X86.Pilot.ExecScalarsMemSpec

@[expose] public section

/-- `Mem::read`. -/
def readL : Label := "_RNvMs6_NtNtCs6aX68PUoJQI_19stable_lean_vm_core3cpu7executeNtB5_3Mem4read"

variable [AllocModel]

/-- `Mem::read(&mut self = RDI, cell = ESI)`: at a call from the loop, the cell a `u32`, the reads' growth when full
within `grow_one`'s layout bound. -/
def ReadPre (m : MachineData) : Prop :=
  MemCallAt m (reg m .rdi) ∧ (reg m .rsi).toNat < 2 ^ 32 ∧
    (lenAt m.dmem (at' (reg m .rdi) 104) = capAt m.dmem (at' (reg m .rdi) 104) →
      ncap 4 (capAt m.dmem (at' (reg m .rdi) 104)) * 4 ≤ 2 ^ 63 - 4)

/-- The model's read: its word in RAX:RDX, its `Mem` the effect's. -/
def ReadPost (m m' : MachineData) : Prop :=
  let r := (memOf m.dmem (reg m .rdi)).read (reg m .rsi).toNat
  reg m' .rax = r.1.1 ∧ reg m' .rdx = r.1.2 ∧ MemEff m.dmem m'.dmem (reg m .rdi) (Win m) r.2 ∧ Regs m m'

/-- **`Mem::read`'s contract** in the model's terms. -/
def ReadSpec [XHostV] : Prop := Spec (Labels.label readL) ReadPre ReadPost

/-- A smaller frame's stack. -/
theorem stk_le {fr fr' : Nat} {m : MachineData} (h : Stk fr m) (hle : fr' ≤ fr) : Stk fr' m := by
  obtain ⟨hW, -⟩ := h.nat
  have hs := h.sp
  have w0 := h.wNw
  have g := h.wG
  unfold NoWrap at w0
  unfold Apart at g
  have hW' : (W fr' m).toNat = (rspOf m).toNat - (stack + fr') := toNat_below (by omega)
  obtain ⟨hM, hN⟩ := part_ok h.wMap h.wNw (Kept.refl _) (b := W fr' m) (n := stack + fr' + 8) (by omega)
    (by omega)
  exact ⟨by omega, hM, hN, by unfold Apart; omega, h.df⟩

/-- A range apart from the loop's callee window is apart from `Mem::read`'s stack range. -/
theorem apart_w {m : MachineData} (hs : Stk (cStk - 8) m) {b : BitVec 64} {n : Nat}
    (h : Apart b n (W (cStk - 8) m) (stack + cStk)) : Apart b n (W 376 m) (stack + 384) := by
  have hc : cStk = 4096 := rfl
  obtain ⟨hW, -⟩ := hs.nat
  have hsp := hs.sp
  have hW' : (W 376 m).toNat = (rspOf m).toNat - (stack + 376) := toNat_below (by omega_only [hsp, hc])
  unfold Apart at h ⊢
  omega_only [h, hW, hW', hsp, hc]

/-- **The proved contract's precondition** from `ReadPre`. -/
theorem pre_of {m : MachineData} (h : ReadPre m) : ReadOwn.Pre m := by
  obtain ⟨hc, -, hfit⟩ := h
  have hi := hc.inv
  have hmb : ∀ b ∈ memBlocks m.dmem (reg m .rdi), b.2 ≠ 0 →
      Apart b.1 b.2 (W 376 m) (stack + 384) := fun b hb h0 => apart_w hc.stk (hc.win b hb h0)
  have hpg : ∀ j < lenAt m.dmem (reg m .rdi), (pptr m.dmem (reg m .rdi) j, 1572864) ∈ memBlocks m.dmem (reg m .rdi) :=
    fun j hj => List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
  have hrd : vblk m.dmem (at' (reg m .rdi) 104) 4 ∈ memBlocks m.dmem (reg m .rdi) :=
    List.mem_append_right _ (by simp)
  have harr : vblk m.dmem (reg m .rdi) 24 ∈ memBlocks m.dmem (reg m .rdi) := List.mem_append_right _ (by simp)
  have hap := List.pairwise_append.mp hi.apart
  have hblkR : ∀ {c : Nat}, c ≠ 0 → blkAt m.dmem (at' (reg m .rdi) 104) 4 = c * 4 →
      (vblk m.dmem (at' (reg m .rdi) 104) 4).2 ≠ 0 := fun hc0 he => by
    show blkAt _ _ _ ≠ 0
    rw [he]
    omega
  have eR : ∀ (hc0 : capAt m.dmem (at' (reg m .rdi) 104) ≠ 0),
      blkAt m.dmem (at' (reg m .rdi) 104) 4 = capAt m.dmem (at' (reg m .rdi) 104) * 4 := fun hc0 => by
    unfold blkAt
    simp [hc0]
  have eA : ∀ (hc0 : capAt m.dmem (reg m .rdi) ≠ 0),
      blkAt m.dmem (reg m .rdi) 24 = capAt m.dmem (reg m .rdi) * 24 := fun hc0 => by
    unfold blkAt
    simp [hc0]
  refine ⟨stk_le hc.stk (by decide), hc.al, hc.hMap, hc.hNw, hc.hG, apart_w hc.stk hc.hW, hi.pages, hi.used,
    fun hc0 => ?_, fun j hj => hmb _ (hpg j hj) (by show (1572864 : Nat) ≠ 0; decide), hi.unread, fun hc0 => ?_,
    fun hc0 => ?_,
    fun hc0 hcA => ?_, fun hc0 j hj => ?_, hfit⟩
  · have hc0' : capAt m.dmem (reg m .rdi) ≠ 0 := hc0
    have := hmb _ harr (by show blkAt _ _ _ ≠ 0; rw [eA hc0]; omega)
    unfold vblk at this
    rwa [eA hc0] at this
  · have := hc.hdr _ hrd (hblkR hc0 (eR hc0))
    unfold vblk at this
    rwa [eR hc0] at this
  · have := hmb _ hrd (hblkR hc0 (eR hc0))
    unfold vblk at this
    rwa [eR hc0] at this
  · have hcA' : capAt m.dmem (reg m .rdi) ≠ 0 := hcA
    have h5 := hap.2.1
    have := (List.pairwise_cons.mp h5).1 _ (by simp) (by show blkAt _ _ _ ≠ 0; rw [eA hcA]; omega)
      (hblkR hc0 (eR hc0))
    unfold vblk at this
    rw [eA hcA, eR hc0] at this
    exact Or.symm this
  · have := hap.2.2 _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩) _ (by simp)
      (by show (1572864 : Nat) ≠ 0; decide) (hblkR hc0 (eR hc0))
    unfold vblk at this
    rw [eR hc0] at this
    exact Or.symm this

end

end X86.Pilot.ExecScalarsRead
