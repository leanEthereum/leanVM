/-
  Rv64mc.Proof.Bus.TableSumcheckBL

  **`table_sumcheck` (index 54) never aborts and returns rows of the tables' shape** (`totalL`): a third contract
  beside `TableSumcheckB.specB`, under the same `PreB` and budget, whose postcondition adds `RowsLen`: unless `Err`,
  the rows are `min(tables.len(), table_log_heights.len())` (six at `walk`'s call) and row `j`'s values are
  `TABLE_WIDTHS[opcode]` `E`s of the `j`-th table, their buffer `Placed`. `walk` reads them right after the call:
  `evaluations[OP_KECCAK]` and the Keccak row's `values[40..65]`.

  The proof is `TableSumcheckB.totalB`'s, whose rows' loop and terminal loop already carry the rows' values
  (`RowsX`): the parts from the terminal check on are restated over `SFL` and `PostKL`
  (`TableSumcheckBL.Ret`, `TableSumcheckBL.Loop`), every other part reused as it is.

  ## Main definitions

  * `PostL`, `specL`

  ## Main results

  * `tail_okL`, `keptL`, `totalL`, `withinL`
-/

import Rv64mc.Proof.Bus.TableSumcheckBL.Loop

namespace Rv64mc.Proof.Bus.TableSumcheckB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Bus.TableSumcheckT (Ctx Out BaseM KRegs E473)
open Rv64mc.Gen.Verifier.Bus.TableSumcheck (Link tmpl d_c48_a47cc263_words)

/-- **The postcondition with the rows' shape**: `PostB` and `RowsLen`. -/
def PostL (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostB env regs m r' m' ∧ RowsLen env regs m m'

/-- **`table_sumcheck` with no abort and the rows' shape**: `PreB` to `PostL`, writing at most
    `TableSumcheckT.Out`. -/
def specL (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostL env) Out

/-- **From `sumcheck`'s `Ok` to the return with the rows' shape** (instruction 65 on): `tail_okB` over the `L`
    parts. -/
theorem tail_okL (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hdata : DataRef.InData env [(L.d_c48_a47cc263, d_c48_a47cc263_words)])
    {need needA needR needE needM needC needN needK needT needD needF : Nat}
    (hnA : 336 + needA ≤ need) (hnR : 336 + needR ≤ need) (hnE : 336 + needE ≤ need) (hnM : 336 + needM ≤ need)
    (hnC : 336 + needC ≤ need) (hnN : 336 + needN ≤ need) (hnK : 336 + needK ≤ need) (hnT : 336 + needT ≤ need)
    (hnD : 336 + needD ≤ need) (hnF : 336 + needF ≤ need)
    (hal : AlW env p L.alloc.idx needA) (hres : RsW env p L.reserve.idx needR)
    (hfe : FeW env p L.e_AsSpecFromElem_FromElemGlobal.idx needE) (hmul : MuW env p L.mul.idx needM)
    (hcp : CpW env p L.memcpy.idx needC) (hns : NsW env p L.nextScalars.idx needN)
    (hnc : NcW env p L.nConstraints.idx needK) (hcs : CsW env p L.constraints.idx needT)
    (hdot : DtW env p L.dot.idx needD) (hev : FvW env p L.evaluate.idx needF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostKL env) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (hx2 : regs .x2 = top) :
    ∀ R M, S65B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩ := by
  have hn : 336 ≤ need := by omega
  have hmid : ∀ W RP n t, MidOk env p i Q ret top rest regs m W RP n (zN regs) t := fun W RP n t hnext R M h =>
    mid_okB env p i L hp hL hnT hnD hnA hnR hnF hcs hdot hal hres hev hstk h16 hW hC hCB hx2 t hnext R M
      ⟨h, h.2.2.2.2.2.2.2⟩
  have herr : ∀ R M, E473 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 946, ret, top⟩ :: rest, R, M⟩ :=
    err473_okL env p i L hp hk hstk hn h16 hW hC hx2
  have h203 : ∀ P N W R M, S203B env ret top regs m P N W R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 406, ret, top⟩ :: rest, R, M⟩ := fun P N W =>
    rows_okB env p i L hp hL hdata hnA hnC hnN hal hcp hns hstk h16 hW hC hCB hx2
      (fun RP n => z481_okL env p i L hp hL hnK hnD hnM hnc hdot hmul hstk h16 hW hC hCB hx2 hk (hmid W RP n))
      (fun RP => z312_okL env p i L hp hL hnK hnD hnM hnc hdot hmul hstk h16 hW hC hCB hx2 hk (hmid W RP 0)) herr
  exact pt_okB env p i L hp hL hnA hnR hal hres hstk h16 hW hC hCB hx2 fun P N =>
    w_okB env p i L hp hL hnE hnM hfe hmul hstk h16 hW hC hCB hx2 (h203 P N)

set_option rv_sym.heap true in
/-- **`table_sumcheck` returns `PostKL`**: `keptB`'s prologue, then the parts. -/
theorem keptL (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hdata : DataRef.InData env [(L.d_c48_a47cc263, d_c48_a47cc263_words)])
    {need needO needQ needA needR needE needM needC needN needK needT needD needF : Nat}
    (hnO : 336 + needO ≤ need) (hnQ : 336 + needQ ≤ need)
    (hnA : 336 + needA ≤ need) (hnR : 336 + needR ≤ need) (hnE : 336 + needE ≤ need) (hnM : 336 + needM ≤ need)
    (hnC : 336 + needC ≤ need) (hnN : 336 + needN ≤ need) (hnK : 336 + needK ≤ need) (hnT : 336 + needT ≤ need)
    (hnD : 336 + needD ≤ need) (hnF : 336 + needF ≤ need)
    (hfo : FoW env p L.optionE_AsSpecFromElem_FromElemGlobal.idx needO) (hsc : ScW env p L.sumcheck.idx needQ)
    (hal : AlW env p L.alloc.idx needA) (hres : RsW env p L.reserve.idx needR)
    (hfe : FeW env p L.e_AsSpecFromElem_FromElemGlobal.idx needE) (hmul : MuW env p L.mul.idx needM)
    (hcp : CpW env p L.memcpy.idx needC) (hns : NsW env p L.nextScalars.idx needN)
    (hnc : NcW env p L.nConstraints.idx needK) (hcs : CsW env p L.constraints.idx needT)
    (hdot : DtW env p L.dot.idx needD) (hev : FvW env p L.evaluate.idx needF) :
    HoldsT env p i need (PreB env) (PostKL env) Out := by
  rv_autoT hp stop [2] with [hL, (by omega : env.stackLimit.toNat + 336 ≤ top.toNat)]
  have hC : Ctx env top regs m := hpre_2 ▸ hpre_6
  have hCB : CtxB env top regs m := ⟨hpre_7, hpre_2 ▸ hpre_8, hpre_2 ▸ hpre_9, by
    have h := hpre_10; unfold tsBudget eqN at h; rw [hpre_2] at h; exact h⟩
  have hn : 336 ≤ need := by omega
  have hmax := ent_okB env p i L hp hL hnO hnQ hfo hsc hpre_3 hpre_11 hpre_12 hC hCB hpre_2
    (err_okL env p i L hp hk hpre_3 hn hpre_11 hpre_12 hC hpre_2)
    (tail_okL env p i L hp hL hdata hnA hnR hnE hnM hnC hnN hnK hnT hnD hnF hal hres hfe hmul hcp hns hnc hcs
      hdot hev hk hpre_3 hpre_11 hpre_12 hC hCB hpre_2)
  have hT := hC.hT
  clear hpre_6 hpre_7 hpre_9 hpre_10 hCB
  obtain ⟨-, -, hlt⟩ := hC.lts (by omega)
  rv_symT hp stop [58] with [hL, hwith_1]
  refine hmax _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by rw [Tactic.rf_get_x8],
    by rw [Tactic.rf_get_x18], by rw [Tactic.rf_get_x20], rfl, rfl, rfl, ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_⟩,
    ?_, ?_⟩
  iterate 3 · rv_closeT
  · simp only [Runtime.SavedT.Saved]
    simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq, and_true]
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).1
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.2
  iterate 3 simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
  · unfold Transcript.TranscriptOkB.Ground
    repeat rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
    rw [← hpre_2]; exact hpre_8
  · have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
    repeat rw [TableSumcheckT.next_slot hlim (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
    exact Nat.le_refl _

/-- **`table_sumcheck` never aborts and returns rows of the tables' shape**: `specL`, from `keptL`, the transcript
    owned again by `OwnedT.of_next`. -/
theorem totalL (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hdata : DataRef.InData env [(L.d_c48_a47cc263, d_c48_a47cc263_words)])
    {need needO needQ needA needR needE needM needC needN needK needT needD needF : Nat}
    (hnO : 336 + needO ≤ need) (hnQ : 336 + needQ ≤ need)
    (hnA : 336 + needA ≤ need) (hnR : 336 + needR ≤ need) (hnE : 336 + needE ≤ need) (hnM : 336 + needM ≤ need)
    (hnC : 336 + needC ≤ need) (hnN : 336 + needN ≤ need) (hnK : 336 + needK ≤ need) (hnT : 336 + needT ≤ need)
    (hnD : 336 + needD ≤ need) (hnF : 336 + needF ≤ need)
    (hfo : FoW env p L.optionE_AsSpecFromElem_FromElemGlobal.idx needO) (hsc : ScW env p L.sumcheck.idx needQ)
    (hal : AlW env p L.alloc.idx needA) (hres : RsW env p L.reserve.idx needR)
    (hfe : FeW env p L.e_AsSpecFromElem_FromElemGlobal.idx needE) (hmul : MuW env p L.mul.idx needM)
    (hcp : CpW env p L.memcpy.idx needC) (hns : NsW env p L.nextScalars.idx needN)
    (hnc : NcW env p L.nConstraints.idx needK) (hcs : CsW env p L.constraints.idx needT)
    (hdot : DtW env p L.dot.idx needD) (hev : FvW env p L.evaluate.idx needF) :
    specL env p i need :=
  Isa.TContract.mono (keptL env p i L hp hL hdata hnO hnQ hnA hnR hnE hnM hnC hnN hnK hnT hnD hnF hfo hsc hal hres
      hfe hmul hcp hns hnc hcs hdot hev) (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ _ ⟨⟨_, _, _, _, ⟨hC, _⟩, _⟩, _⟩ ⟨⟨ha, hf, hs, ⟨⟨⟨hT, hP, hR⟩, hX⟩, hRL⟩⟩, hc⟩ =>
      ⟨⟨ha, hf, hs, ⟨⟨⟨hT, hC.tO.of_next hf.1 hP, hP, hR⟩, hX⟩, hRL⟩⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

/-- **Its heap use**: `NEXT` at most `tsBudget` bytes higher (`HoldsT.within`). -/
theorem withinL {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : specL env p i need)
    (hl : ∀ hE, specL (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreB env)
      (fun regs m r' m' => PostL env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + tsBudget regs m) Out :=
  HoldsT.within (Pre := PreB) h hl fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Bus.TableSumcheckB

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckB.totalL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckB.totalL

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckB.withinL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckB.withinL
