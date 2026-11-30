/-
  Rv64mc.Proof.Bus.BusBalW.Pro

  `verify_bus_balance`'s prologue and epilogue with values, and `FnTB` from its groups. The prologue (instructions 0
  to 14, `pro_okF`) writes only its frame, so the transcript is still at the entry's state (`E14F`); the epilogue
  (instruction 69, `fin_okF`) only loads, so the spec's `Post` at `FInvF`'s memory is the returned one's. `total`
  chains the prologue, the head (`HeadFB`), the middle (`MidH`), the side loop (`SideH`), the result's stores
  (`TailF`), the epilogue and the error paths (`ErrF`), over `Joins`' joins.

  ## Main definitions

  * `PreAS`

  ## Main results

  * `pro_okF`, `fin_okF`, `fnTB_of`, `total`
-/

import Rv64mc.Proof.Bus.BusBalW.Joins

namespace Rv64mc.Proof.Bus.BusBalW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
  Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT (Ctx Out FInv)
open Rv64mc.Spec.Bus
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

/-- `PreA` sealed, so that the executor keeps it whole. -/
@[irreducible] def PreAS (env : Env) (a : Arg) (regs : Reg → Word) (m : MachineState) : Prop := PreA env a regs m

theorem preAS_iff {env : Env} {a : Arg} {regs : Reg → Word} {m : MachineState} :
    PreAS env a regs m ↔ PreA env a regs m := by
  unfold PreAS; rfl

set_option rv_sym.heap true in
/-- **The prologue with values**, then the run from instruction 14 (`hhead`). -/
theorem pro_okF (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 1152 ≤ need)
    (hhead : ∀ {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
      {m : MachineState},
      (∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩) →
      (∀ r' m', HoldsT.post env (PostF env a.l a.bc a.t) Out ret top regs m r' m' →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩) →
      env.stackLimit.toNat + need ≤ top.toNat → top.toNat % 16 = 0 → Windows env top m →
      Ctx env top regs m → PreA env a regs m → regs .x2 = top →
      ∀ R M, E14F env a ret top regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 28, ret, top⟩ :: rest, R, M⟩) :
    HoldsT env p i need (fun regs m => BusBalT.PreT env regs m ∧ PreAS env a regs m) (PostF env a.l a.bc a.t) Out
      (Stop := AbortStop) := by
  rv_autoT hp stop [28] with [(by omega : env.stackLimit.toNat + 1152 ≤ top.toNat)]
  have hC : Ctx env top regs m := hpre_2 ▸ hpre_6
  have hA : PreA env a regs m := preAS_iff.1 hpre_7
  have hmax := hhead hstop hk hpre_3 hpre_8 hpre_9 hC hA hpre_2
  obtain ⟨⟨⟨-, -, hT, hTf, -⟩, hPS, -⟩, -⟩ := hA
  clear hpre_6 hpre_7 hhead
  rw [hpre_2] at hTf hPS
  refine hmax _ _ ⟨⟨rfl, rfl, rfl, rfl, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_, rfl⟩
  iterate 3 · rv_closeT
  · simp only [Runtime.SavedT.Saved]
    simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq, and_true]
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).1
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.1
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.2
  · exact hT.frameF (by rv_closeT) hpre_5 (by omega) hTf hPS

set_option rv_sym.heap true in
/-- **The epilogue with values** (instruction 69): `BusBalT.fin_ok` with the spec's `Post` at the memory the
    epilogue starts from (it only loads). -/
theorem fin_okF (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostF env a.l a.bc a.t) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1152 ≤ need) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) (h2 : regs .x2 = top) :
    ∀ R M, FInvF env a ret top regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 138, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hI, hPo⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  obtain ⟨hR, ⟨hM, hT, hO, hP⟩, hRes, -⟩ := hI
  have hPo' := PLift.up hPo
  clear hPo
  rv_introT hR
  rv_symT hp with [hlim]
  · obtain ⟨hF, -, hst, -, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, -⟩ := hM
    refine ⟨?_, hF, hst, ⟨hT, h2 ▸ hO, hP, hRes⟩, hPo'.down⟩
    simp only [AbiRegs, Tactic.rf]
    exact ⟨trivial, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩
  · exact hM.2.1

/-- **`FnTB` from the run at each argument.** -/
theorem fnTB_of {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat}
    (h : ∀ a : Arg, HoldsT env p i need (fun regs m => BusBalT.PreT env regs m ∧ PreAS env a regs m)
      (PostF env a.l a.bc a.t) Out (Stop := AbortStop)) :
    FnTB env p i need := fun l bc t =>
  Isa.TContract.mono (h ⟨l, bc, t⟩)
    (fun _ _ _ _ ⟨⟨he, hs, hst, hn, ⟨hP, hR, hB⟩, hal⟩, hw⟩ => ⟨⟨he, hs, hst, hn, ⟨hP, preAS_iff.2 ⟨hR, hB⟩⟩, hal⟩, hw⟩)
    (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h

/-- **`verify_bus_balance`'s corrected functional total contract** from its groups' statements. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 1152 ≤ need) (hh : HeadFB env p i need) (hm : MidH env p i need)
    (hs : SideH env p i need) (ht : TailF env p i need) (he : ErrF env p i need) :
    FnTB env p i need :=
  fnTB_of fun a => pro_okF env a p i L hp hn fun hstop hk hstk h16 hW hC hA h2 =>
    have hfin := fin_okF env a p i L hp hk hstk hn h16 hW h2
    have hc : Common env a p i need _ _ _ _ _ _ := ⟨hstop, hstk, h16, hW, hC, hA, h2, hfin, he a hstk h16 hW hC hfin⟩
    hh a hc (hm a hc (hs a hc (ht a hc)))

end Rv64mc.Proof.Bus.BusBalW

/-- info: 'Rv64mc.Proof.Bus.BusBalW.pro_okF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.pro_okF

/-- info: 'Rv64mc.Proof.Bus.BusBalW.fin_okF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.fin_okF

/-- info: 'Rv64mc.Proof.Bus.BusBalW.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.total
