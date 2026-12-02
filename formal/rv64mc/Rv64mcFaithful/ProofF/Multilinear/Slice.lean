/-
  Rv64mcFaithful.ProofF.Multilinear.Slice

  **An `&[E]` argument under a stack-only callee** (`ESliceH`, `Shared/Contracts/Multilinear.lean`): element `j`'s
  limbs, at `ptr + 16 j` and `ptr + 16 j + 8`, are in a window, 8-aligned, and read back through any frame that
  writes only the callee's stack (`FrameW (StackW env top …)`), since the slice lies outside it.

  ## Main results

  * `ESliceH.toNat_elem`, `ESliceH.win0`, `ESliceH.win8`, `ESliceH.al0`, `ESliceH.al8`, `ESliceH.load`
-/

import Rv64mcFaithful.ProofF.Shared.Contracts.Multilinear

namespace Rv64mc.ProofF.Shared.Contracts.ESliceH

open RiscvZkvm.Rv64 Lprog LeanVM.Parameters

variable {env : EnvH} {top ptr len : Word} {xs : List E} {m M : MachineState} {j : Nat}

theorem toNat_elem (h : ESliceH env top ptr len xs m) (hj : j < xs.length) (o : Nat) (ho : o ≤ 8) :
    (ptr + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 o).toNat = ptr.toNat + 16 * j + o := by
  have hb := h.1.2.1
  simp only [List.length_map, Layouts.E.byteSize] at hb
  rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]

theorem win (h : ESliceH env top ptr len xs m) (hj : j < xs.length) (o : Nat) (ho : o ≤ 8) :
    inWindow (ptr + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 o) 8 = true := by
  rcases h.2.2 with h0 | ⟨hw, -⟩
  · subst h0; simp at hj
  rw [inWindow_iff, h.toNat_elem hj o ho]
  have := inWindow_iff.1 hw
  omega

theorem al (h : ESliceH env top ptr len xs m) (hj : j < xs.length) (o : Nat) (ho : o = 0 ∨ o = 8) :
    (ptr + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 o).toNat % 8 = 0 := by
  rw [h.toNat_elem hj o (by omega)]
  have := h.2.1
  omega

/-- **Element `j`'s limbs, read through a stack-only frame.** -/
theorem load (h : ESliceH env top ptr len xs m) (hF : FrameW (fun a => StackW env top (fun _ => False) a) m M)
    (hj : j < xs.length) :
    M.getMem (ptr + BitVec.ofNat 64 (16 * j)) = (Model.limbs xs[j]).1 ∧
      M.getMem (ptr + BitVec.ofNat 64 (16 * j) + 8#64) = (Model.limbs xs[j]).2 := by
  have hout : ∀ o, o ≤ 8 →
      ¬ StackW env top (fun _ => False) (ptr + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 o) := by
    intro o ho hw
    rcases h.2.2 with h0 | ⟨-, hs⟩
    · subst h0; simp at hj
    rcases hw with ⟨h1, h2⟩ | hf
    · rw [h.toNat_elem hj o ho] at h1 h2
      omega
    · exact hf
  have hk := (h.1.2.2 j (by simpa using hj))
  simp only [EAt, Layouts.E.c0, Layouts.E.c1, List.getElem_map] at hk
  have e0 := hF _ (by simpa using hout 0 (by omega))
  have e8 := hF _ (hout 8 le_rfl)
  simp only [BitVec.add_zero] at hk e0
  exact ⟨e0.trans hk.1, e8.trans hk.2⟩

end Rv64mc.ProofF.Shared.Contracts.ESliceH
