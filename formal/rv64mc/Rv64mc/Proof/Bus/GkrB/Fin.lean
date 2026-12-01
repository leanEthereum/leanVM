/-
  Rv64mc.Proof.Bus.GkrB.Fin

  The epilogue and the result's stores of `verify_gkr_grand_products` with no abort: `GkrT.Fin`'s parts with
  `PostX` carried (`FInvB`). An error's stores make `PostX` vacuous (`err_okB`); the `Ok`'s stores keep the tag and
  store the point's length (`okr_okB`).

  ## Main results

  * `fin_okB`, `err_okB`, `okr_okB`
-/

import Rv64mc.Proof.Bus.GkrB.Defs

namespace Rv64mc.Proof.Bus.GkrB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Bus.GkrT (Ctx BaseM Out PostT FInv XInv OInv Ok8 err3 ok8)
open Rv64mc.Gen.Verifier.Bus.VerifyGkrGrandProducts (Link tmpl)

/-- **The epilogue and the return**, `PostX` carried. -/
theorem fin_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostB env) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 416 ≤ need) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) (h2 : regs .x2 = top) :
    ∀ R M, FInvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  obtain ⟨⟨hR, ⟨hM, hT, hO, hP⟩, hRes⟩, hx⟩ := hI
  have hk' : ∀ r' m', HoldsT.post env (PostT env) Out ret top regs m r' m' → PostX regs m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩ := fun r' m' ⟨hQ, hc⟩ hx' =>
    hk r' m' ⟨⟨hQ.1, hQ.2.1, hQ.2.2.1, ⟨hQ.2.2.2, hx'⟩⟩, hc⟩
  clear hk
  obtain ⟨hF, hcd, hst, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, -⟩ := hM
  rv_introT hR
  rv_symT hp with [hlim]
  refine hk' _ _ ⟨⟨?_, hF, hst, hT, h2 ▸ hO, hP, hRes⟩, hcd⟩ hx
  simp only [AbiRegs, Tactic.rf]
  exact ⟨trivial, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-- The words of the result read through the three stores of an `Err`. -/
theorem err3_x (hC : Ctx env top regs m) (a b : Word) :
    PostX regs (((M.setMem (regs .x10) 18446744073709551615#64).setMem (regs .x10 + 8#64) a).setMem
      (regs .x10 + 16#64) b) := by
  have hl := hC.wS.lt
  intro h
  refine absurd ?_ h
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [toNat_add_ofNat (by omega)]; omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [toNat_add_ofNat (by omega)]; omega)),
    MachineState.getMem_setMem_eq]

set_option rv_sym.heap true in
/-- **An error's three stores into the result, to the epilogue**, `PostX` vacuous. -/
theorem err_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 416 ≤ need)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩) (pc : Nat)
    (hpc : pc = 70 ∨ pc = 840 ∨ pc = 850 ∨ pc = 856 ∨ pc = 860 ∨ pc = 870 ∨ pc = 872 ∨ pc = 882) :
    ∀ R M, XInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h8, hB⟩
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  have hR : R .x2 = top + 18446744073709551200#64 ∧ R .x8 = regs .x10 := ⟨h2, h8⟩
  have hc0 := hB.1.2.1
  have hX := PLift.up hB
  clear hB h2 h8
  have hwS := hC.wS
  have haS := hC.aS
  rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · rv_introT hR
    rv_symT hp with [hlim]
    exact hfin _ _ ⟨⟨rfl, err3 hX.down hC hlim _ _⟩, err3_x hC _ _⟩

set_option rv_sym.heap true in
/-- **`Ok((count, point, values))` into the result, to the epilogue**: the tag kept, the point's length stored. -/
theorem okr_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 416 ≤ need)
    (hW : Windows env top m) (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, OInvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 814, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, hB, hP, hV⟩, htag, hlen⟩
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  have hR : R .x2 = top + 18446744073709551200#64 ∧ R .x8 = regs .x10 := ⟨h2, h8⟩
  have hc0 := hB.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hP (And.intro hV (And.intro htag hlen))))
  clear hB h2 h8 hP hV htag hlen
  have hwS := hC.wS
  have haS := hC.aS
  rv_introT hR
  rv_symT hp with [hlim]
  obtain ⟨hB, hP, hV, htag, hlen⟩ := hX.down
  refine hfin _ _ ⟨⟨rfl, ok8 hB hC hlim hP hV⟩, fun _ => ⟨?_, ?_⟩⟩
  · have hl := hC.wS.lt
    have hST := hC.apST
    unfold Apart at hST
    simp only [Layouts.Transcript.byteSize] at hST
    show MachineState.getMem _ _ = 0#64
    repeat rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
      (try simp only [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))]
    exact htag
  · have hl := hC.wS.lt
    repeat first
      | rw [MachineState.getMem_setMem_eq]
      | rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
    exact hlen

end Rv64mc.Proof.Bus.GkrB
