/-
  Rv64mc.Proof.Bus.TableSumcheckW.Pro

  `table_sumcheck`'s prologue with values (instructions 0 to 29, `pro_okF`): from the entry to `E29F`, the transcript
  still at the entry's state (the prologue writes only its frame), then the parts from there (`hhead`), to the
  run's `PostKF`.

  ## Main results

  * `PreAS`, `pro_okF`, `fnTB_of`, `out_spec`, `specWB.spec`
-/

import Rv64mc.Proof.Bus.TableSumcheckW.FDefs

namespace Rv64mc.Proof.Bus.TableSumcheckW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
  Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.TableSumcheckT (PreT Out tr Ctx E29)
open Rv64mc.Spec.Bus
open Rv64mc.Gen.Verifier.Bus.TableSumcheck (Link tmpl)

/-- `PreA` sealed, so that the executor keeps it whole. -/
@[irreducible] def PreAS (env : Env) (a : Arg) (regs : Reg → Word) (m : MachineState) : Prop := PreA env a regs m

theorem preAS_iff {env : Env} {a : Arg} {regs : Reg → Word} {m : MachineState} :
    PreAS env a regs m ↔ PreA env a regs m := by
  unfold PreAS; rfl

set_option rv_sym.heap true in
/-- **The prologue with values**, then the parts from instruction 29 (`hhead`). -/
theorem pro_okF (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 336 ≤ need)
    (hhead : ∀ {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
      {m : MachineState},
      (∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩) →
      (∀ r' m', HoldsT.post env (PostKF env a) Out ret top regs m r' m' →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩) →
      env.stackLimit.toNat + need ≤ top.toNat → top.toNat % 16 = 0 → Windows env top m →
      Ctx env top regs m → PreA env a regs m → regs .x2 = top →
      ∀ R M, E29F env a ret top regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 58, ret, top⟩ :: rest, R, M⟩) :
    HoldsT env p i need (fun regs m => PreT env regs m ∧ PreAS env a regs m) (PostKF env a) Out
      (Stop := AbortStop) := by
  rv_autoT hp stop [2] with [(by omega : env.stackLimit.toNat + 336 ≤ top.toNat)]
  have hC : Ctx env top regs m := hpre_2 ▸ hpre_6
  have hA : PreA env a regs m := preAS_iff.1 hpre_7
  have hmax := hhead hstop hk hpre_3 hpre_8 hpre_9 hC hA hpre_2
  obtain ⟨⟨⟨-, -, -, -, -, -, -, -, -, -, -, hT, hTf, -⟩, hPS, -⟩, -⟩ := hA
  clear hpre_6 hpre_7 hhead
  have e : TableSumcheck.transcript regs m = tr m top := by
    simp only [TableSumcheck.transcript, TableSumcheck.arg, hpre_2]
  rw [e, hpre_2] at hTf
  rw [e] at hT
  rw [e, hpre_2] at hPS
  clear e
  obtain ⟨-, -, hlt⟩ := hC.lts (by omega)
  rv_symT hp stop [58] with [hwith_1]
  refine hmax _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by rw [Tactic.rf_get_x8],
    by rw [Tactic.rf_get_x18], by rw [Tactic.rf_get_x20], rfl, rfl, rfl, ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_⟩,
    ?_, rfl⟩
  iterate 3 · rv_closeT
  · simp only [Runtime.SavedT.Saved]
    simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq, and_true]
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).1
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.2
  iterate 3 simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
  exact hT.frameF (by rv_closeT) hpre_5 (by omega) hTf hPS

/-- **`FnTB` from the run at each argument**: the transcript owned again by `OwnedT.of_next`, as
    `TableSumcheckT.total`. -/
theorem fnTB_of {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat}
    (h : ∀ a : Arg, HoldsT env p i need (fun regs m => PreT env regs m ∧ PreAS env a regs m) (PostKF env a) Out
      (Stop := AbortStop)) :
    FnTB env p i need := fun tables heights forms cps fps eqp target t =>
  Isa.TContract.mono (h ⟨tables, heights, forms, cps, fps, eqp, target, t⟩)
    (fun _ _ _ _ ⟨⟨he, hs, hst, hn, ⟨⟨hP, hR⟩, hB⟩, hal⟩, hw⟩ =>
      ⟨⟨he, hs, hst, hn, ⟨hP, preAS_iff.2 ⟨hR, hB⟩⟩, hal⟩, hw⟩)
    (fun _ _ _ _ _ _ ⟨⟨_, _, _, _, ⟨⟨hC, _⟩, _⟩, _⟩, _⟩ ⟨⟨ha, hf, hs, ⟨hT, hP, hR⟩, hPo⟩, hc⟩ =>
      ⟨⟨ha, hf, hs, ⟨hT, hC.tO.of_next hf.1 hP, hP, hR⟩, hPo⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

/-- `TableSumcheckT.Out` lies in the spec's footprint (`sret`'s 24 bytes, the transcript's 360). -/
theorem out_spec {regs : Reg → Word} {m : MachineState} {b : Word}
    (hF : InFrame (regs .x2) (TableSumcheck.transcript regs m) Layouts.Transcript.byteSize) (h : Out regs m b) :
    TableSumcheck.Out regs m b := by
  have e : TableSumcheck.transcript regs m = tr m (regs .x2) := rfl
  rw [e] at hF
  obtain ⟨-, hF⟩ := hF
  unfold Out at h
  unfold TableSumcheck.Out
  rw [e]
  simp only [InRange, Layouts.ResultTableEvaluations.byteSize, Layouts.Transcript.byteSize,
    Layouts.Sponge.byteSize] at h hF ⊢
  rcases h with h | h | h
  · exact .inl h
  · exact .inr ⟨h.1, by omega⟩
  · subst h
    rw [toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)]
    simp only [Layouts.Transcript.stream_offset]
    exact .inr ⟨by omega, by omega⟩

/-- **The windowed contract with the spec's footprint** `TableSumcheck.Out`: the form a caller of `specR` reads. -/
theorem specWB.spec {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : specWB env p i need)
    (tables : List Model.TableRust) (heights : List Nat) (forms : List (List Form)) (cps fps eqp : List E)
    (target : E) (t : Model.TState) :
    HoldsW env p i need (PreB env tables heights forms cps fps eqp target t)
      (PostF env tables heights forms cps fps eqp target t) TableSumcheck.Out :=
  (h tables heights forms cps fps eqp target t).mono (fun _ _ h => h) (fun _ _ _ _ _ h => h)
    fun _ _ _ hP hO => out_spec hP.1.1.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1 hO

end Rv64mc.Proof.Bus.TableSumcheckW

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckW.pro_okF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckW.pro_okF

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckW.fnTB_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckW.fnTB_of

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckW.specWB.spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckW.specWB.spec
