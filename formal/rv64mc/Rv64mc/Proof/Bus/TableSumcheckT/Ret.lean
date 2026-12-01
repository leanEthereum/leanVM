/-
  Rv64mc.Proof.Bus.TableSumcheckT.Ret

  `table_sumcheck`'s return: `BaseM` across a store into `sret` (`base_out`), and the epilogue (instructions 76 to
  90, `ret_ok`), which every path reaches after writing its result into `sret`.

  ## Main definitions

  * `PostK`

  ## Main results

  * `base_out`, `ret_ok`
-/

import Rv64mc.Proof.Bus.TableSumcheckT.Base

namespace Rv64mc.Proof.Bus.TableSumcheckT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Gen.Verifier.Bus.TableSumcheck (Link tmpl)

/-- What the run gives, from which `PostT` follows with the frame: the transcript `TranscriptAtT`, its proof's
    address, and unless `sret` holds `Err`, `RowsT`. -/
def PostK (env : Env) (regs : Reg → Word) (m : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  TranscriptAtT env m' (tr m (regs .x2)) ∧
    m'.getMem (tr m (regs .x2) + 328#64) = m.getMem (tr m (regs .x2) + 328#64) ∧
    (m'.getMem (regs .x10) ≠ 18446744073709551615#64 → RowsT env m m' (regs .x10))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-- **`BaseM` across a store into `sret`.** -/
theorem base_out {a v : Word} (hC : Ctx env top regs m) (hB : BaseM env ret top regs m M)
    (hlim : env.stackLimit.toNat + 336 ≤ top.toNat) (ha : InRange (regs .x10) 24 a) :
    BaseM env ret top regs m (M.setMem a v) ∧ env.next (M.setMem a v) = env.next M := by
  have hl := env.layout
  have hlt := hC.lts (by omega)
  have hS := hC.hS
  have hT := hC.hT
  have hAT := hC.apST
  have hAP := hC.apSP
  obtain ⟨_, hP2⟩ := hC.tO.2
  unfold Apart at hAT hAP
  unfold InRange at ha
  simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at hAT hAP hP2
  have hne : a ≠ env.nextAddr := Tactic.ne_of_toNat (by omega)
  have hn : env.next (M.setMem a v) = env.next M := Tactic.next_setMem hne
  obtain ⟨⟨hF, hc, hs, hsv⟩, hTr, hP⟩ := hB
  have e320 : (tr m top + 320#64).toNat = (tr m top).toNat + 320 := toNat_add_ofNat (by omega)
  have e328 : (tr m top + 328#64).toNat = (tr m top).toNat + 328 := toNat_add_ofNat (by omega)
  have rd328 : (M.setMem a v).getMem (tr m top + 328#64) = M.getMem (tr m top + 328#64) :=
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))
  have e8 : (M.getMem (tr m top + 328#64) + 8#64).toNat = (m.getMem (tr m top + 328#64)).toNat + 8 := by
    rw [hP]; exact toNat_add_ofNat (by omega)
  have e16 : (M.getMem (tr m top + 328#64) + 16#64).toNat = (m.getMem (tr m top + 328#64)).toNat + 16 := by
    rw [hP]; exact toNat_add_ofNat (by omega)
  refine ⟨⟨⟨Tactic.frame_out hF (Or.inl ha) hne, by rw [MachineState.code_setMem]; exact hc,
    Tactic.static_store hs (by omega), hsv.keep (K := 104) (by omega) (fun x h1 h2 =>
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))) slots⟩,
    hTr.of_get (MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)))
      (MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))) rd328
      (MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)))
      (MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))), rd328.trans hP⟩, hn⟩

set_option rv_sym.heap true in
/-- **The epilogue** (instruction 76): from `BaseM` and `sret`'s rows unless `Err`, the return with `PostK`. -/
theorem ret_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostK env) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 336 ≤ need) (h16 : top.toNat % 16 = 0)
    (hW : Windows env top m)
    (hx2 : regs .x2 = top) :
    ∀ R M, R .x2 = top + 18446744073709551280#64 ∧ BaseM env ret top regs m M ∧
      (M.getMem (regs .x10) ≠ 18446744073709551615#64 → RowsT env m M (regs .x10)) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 152, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB, hRows⟩
  have hM := hB.1
  have hT := hB.2.1
  have hP := hB.2.2
  have hc0 := hM.2.1
  have hn0 := hM.1.1
  rv_introT hR
  rv_introT hM
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  rv_symT hp with [hlim]
  refine ⟨?_, hM_1, hM_3, by rw [hx2]; exact hT, by rw [hx2]; exact hP, hRows⟩
  rv_closeT

end Rv64mc.Proof.Bus.TableSumcheckT
