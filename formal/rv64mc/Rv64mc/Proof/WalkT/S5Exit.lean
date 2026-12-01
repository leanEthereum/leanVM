/-
  Rv64mc.Proof.WalkT.S5Exit

  `S5`'s error exits (template labels 408 to 411, 412 to 415, 489 to 493): an error's three words stored into the
  result, then the bus forms' drop at label 192 (`X192`). `x192_st` keeps `X192`'s memory facts across a store into
  the result; `x192_of` gives them from `St5` and `H5`.

  ## Main results

  * `x192_st`, `x192_of`, `x192_err`
-/

import Rv64mc.Proof.WalkT.S5Defs

namespace Rv64mc.Proof.WalkT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **`X192` across a store into the result**, at offset `o` of its 80 bytes. -/
theorem x192_st {R : Reg → Word} {o : Nat} {v : Word} (h : X192 env ret top regs m R M) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (ho : o + 8 ≤ 80) :
    X192 env ret top regs m R (M.setMem (regs .x10 + BitVec.ofNat 64 o) v) := by
  have hl := env.layout
  have hw := hC.wS
  have hS := hC.hS
  have htl := top.isLt
  have hwl : (regs .x10).toNat + 80 ≤ 2 ^ 64 := by
    rcases hw with ⟨-, h2⟩ | ⟨-, h2⟩ <;> simp only [Layouts.ResultSummary.byteSize] at h2 <;> omega
  have ea : (regs .x10 + BitVec.ofNat 64 o).toNat = (regs .x10).toNat + o := toNat_add_ofNat (by
    rcases hw with ⟨-, h2⟩ | ⟨-, h2⟩ <;> simp only [Layouts.ResultSummary.byteSize] at h2 <;> omega)
  obtain ⟨⟨⟨h2, ⟨hf, hc, hs, hsv⟩⟩, ⟨lm, hL⟩⟩, hb⟩ := h
  have hnM := hf.2.1
  have ne : ∀ b : Word, b.toNat < top.toNat → (M.setMem (regs .x10 + BitVec.ofNat 64 o) v).getMem b = M.getMem b :=
    fun b hb => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [ea]; omega))
  have hn : env.next (M.setMem (regs .x10 + BitVec.ofNat 64 o) v) = env.next M := ne _ (by omega)
  refine ⟨⟨⟨h2, Tactic.frame_out hf ?_ (Tactic.ne_of_toNat (by rw [ea]; omega)),
    by rw [MachineState.code_setMem]; exact hc, Tactic.static_store hs (.inr (by rw [ea]; omega)),
    Runtime.SavedT.Saved.keep (K := 104) (by omega) (fun b _ b2 => ne b b2) slots hsv⟩,
    ⟨lm, hL.keep (by rw [hn]) (fun b hb' => ne b (by omega)) (fun b _ b2 => ne b ?_) ?_⟩⟩, ?_⟩
  · unfold Out InRange; simp only [Layouts.ResultSummary.byteSize]; rw [ea]; omega
  · have : (top + 18446744073709550864#64).toNat = top.toNat - 752 := by tn
    omega
  · tn
  · rw [ne _ (by tn), ne _ (by tn)]; exact hb.mono (by rw [hn])

/-- **`X192`'s memory facts from `St5`** and the separation. -/
theorem x192_of {Ms : MachineState} {c0 q0 c q l : Word} {R : Reg → Word}
    (h : St5 env ret top regs m Ms c0 q0 M c q l) (hH : H5 env top regs m Ms c0 q0) (h2 : R .x2 = sp top) :
    X192 env ret top regs m R M := by
  obtain ⟨hL, h3, -⟩ := hH.get h.rel
  exact ⟨⟨⟨h2, h.base.1⟩, hL.1⟩, h3.2.2.2.2⟩

/-- **An error exit**: three words stored into the result from `St5`, then `X192`. -/
theorem x192_err {Ms : MachineState} {c0 q0 c q l : Word} {R : Reg → Word} {v0 v1 v2 : Word}
    (h : St5 env ret top regs m Ms c0 q0 M c q l) (hH : H5 env top regs m Ms c0 q0) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (h2 : R .x2 = sp top) :
    X192 env ret top regs m R (((M.setMem (regs .x10) v0).setMem (regs .x10 + 8#64) v1).setMem
      (regs .x10 + 16#64) v2) := by
  have h0 := x192_st (o := 0) (v := v0) (x192_of h hH h2) hC hlim (by omega)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
  exact x192_st (o := 16) (x192_st (o := 8) h0 hC hlim (by omega)) hC hlim (by omega)

end Rv64mc.Proof.WalkT
