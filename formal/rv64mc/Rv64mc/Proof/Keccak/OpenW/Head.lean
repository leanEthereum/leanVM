/-
  Rv64mc.Proof.Keccak.OpenW.Head

  The first parts of `keccak::open`'s functional proof (`Proof/Keccak/OpenW`): `OpenT.Head`'s parts re-run with
  values. `Err` of the slot's `sumcheck` (`e360W`) where the run fails; `vec![None; slot_bits]` (`p90W`, through
  `from_elem`'s functional contract), its buffer `slot_bits` copies of `None`, allocated (`slot_bits` is not `0` for a
  depth at most `24`); the slot's `sumcheck` (`p98W`, through its functional contract), its `Ok` the slot's
  challenges, the final claim and the transcript after it.

  ## Main definitions

  * `S98W`, `S126W`

  ## Main results

  * `a_sb_pos`, `e360W`, `p90W`, `p98W`
-/

import Rv64mc.Proof.Keccak.OpenW.Defs
import Rv64mc.Proof.Transcript.SumcheckW
import Rv64mc.Proof.Runtime.FromElemOptW

namespace Rv64mc.Proof.Keccak.OpenW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Spec.Keccak.VerifyLayer (ClaimAt)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.SumcheckRoundPolyT (HdrV)
open Rv64mc.Proof.Keccak.OpenT
open Rv64mc.Proof.Keccak.VerifyLayerW (MuW muW_keep)
open Rv64mc.Gen.Verifier.Keccak.Open (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- A register of the executor's register file read. -/
local macro "rg" : tactic => `(tactic| simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])

/-- **`slot_bits` is not `0`** at a depth at most `24`. -/
theorem a_sb_pos {regs : Reg → Word} (hd : (regs .x13).toNat ≤ 24) : 0 < sbOf regs ∧ sbOf regs ≤ 10 := by
  have h : ∀ d < 25, 0 < slotBitsT.getD d 0 ∧ slotBitsT.getD d 0 ≤ 10 := by decide
  rw [sbOf, Spec.Keccak.Open.shapeOf, slotBits_table _ _ hd]
  exact h _ (by omega)

/-- `from_elem`'s first contract's precondition at `None`, sealed. -/
@[irreducible] def a_FeS (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  FromElemOpt.Pre env none regs m
/-- `from_elem`'s first contract's postcondition at `None`, sealed. -/
@[irreducible] def a_FeQ (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  FromElemOpt.Post none regs m r' m'

theorem a_feS {env : Env} {regs : Reg → Word} {m : MachineState} :
    a_FeS env regs m ↔ FromElemOpt.Pre env none regs m := by unfold a_FeS; rfl
theorem a_feQ {regs : Reg → Word} {m : MachineState} {r' : Reg → Word} {m' : MachineState} :
    a_FeQ regs m r' m' ↔ FromElemOpt.Post none regs m r' m' := by unfold a_FeQ; rfl

theorem a_feW {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : Runtime.FromElemOptW.FnT env p i need) :
    HoldsT env p i need (fun regs m => Runtime.FromElemOptT.FromElemOptPreT env regs m ∧ a_FeS env regs m)
      (fun regs m r' m' => Runtime.CloneT.ClonePostT env 24 regs m r' m' ∧ a_FeQ regs m r' m')
      SretVecOut (Stop := AbortStop) := by
  unfold a_FeS a_FeQ; exact h none

set_option rv_sym.heap true in
/-- **`Err` of `sumcheck` with values** (instruction 180): the run fails, and the result holds `Err`. -/
theorem e360W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim} {v : E}
    (hlim : env.stackLimit.toNat + 1296 ≤ top.toNat) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hret : ∀ R M, RetW env ret top regs m t c v R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 366, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, ((R .x2 = top + 18446744073709550320#64 ∧ R .x9 = regs .x10 ∧ R .x10 = 18446744073709551615#64) ∧
      BaseM env ret top regs m M) ∧ (VO regs c v).run t = none →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 360, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB⟩, hnone⟩
  have hwS := hC.wS
  have haS := hC.aS
  have hlS := hwS.lt
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  rv_introT hR
  rv_symT hp stop [366] with [hlim]
  refine hret _ _ ⟨⟨rfl, base_out3 hB hC hlim, fun h => absurd ?_ h⟩, ?_⟩
  on_goal 2 => simp only [Spec.Keccak.Open.Post, hnone, Layouts.ResultLayerOut.tagOffset, BitVec.add_zero]
  all_goals rw [tag_keep (k := 16) (tag_keep (k := 8) MachineState.getMem_setMem_eq (by omega) (by omega)
    (by omega)) (by omega) (by omega) (by omega)]

/-- `S90W` with the element `None` stored at `sp + 0x90` (instruction 24): what `from_elem` copies. -/
def S90A (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  S90W env ret top regs m t R M ∧ M.getMem (top + 18446744073709550464#64) = 0#64

/-- After `vec![None; slot_bits]` (instruction 49): `S98`, the transcript at `t`, `first` at `sp + 0x60`, the
    vector at `sp + 0x78` holding `slot_bits` copies of `None`, allocated. -/
def S98W (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  S98 env ret top regs m R M ∧ TranscriptAt env M (regs .x11) t ∧ FstW top regs M ∧
    SliceArgs Sumcheck.OptionsAt M (M.getMem (top + 18446744073709550448#64))
      (M.getMem (top + 18446744073709550456#64)) (List.replicate (sbOf regs) none) ∧
    env.Live M (M.getMem (top + 18446744073709550448#64)) (Layouts.OptionE.byteSize * sbOf regs)

set_option rv_sym.heap true in
/-- **`vec![None; slot_bits]` with values** into `sp + 0x78` (instructions 45 to 48), the element at `sp + 0x90`. -/
theorem p90W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needE : Nat} (hnE : 1296 + needE ≤ need)
    (hfe : Runtime.FromElemOptW.FnT env p L.fromElemGlobal.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hT : top.toNat ≤ (regs .x11).toNat) (hd : (regs .x13).toNat ≤ 24)
    (hok : ∀ R M, S98W env ret top regs m t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 98, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S90A env ret top regs m t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 90, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨hR, hB, hK⟩, hTt, hF, h12⟩, h0⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 1296 ≤ top.toNat := by omega
  have hsb := a_sb_pos hd
  have hR' := And.intro hR h12
  rv_introT hR'
  have hX := PLift.up (And.intro hB (And.intro hK (And.intro hTt hF)))
  clear hB hK hTt hF
  rv_symT hp stop [98] with [hL, hlim] using [a_feW hfe]
  · rw [a_feS]
    have e464 : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
    have e2 : (top + 18446744073709550320#64).toNat = top.toNat - 1296 := by tn
    have := hW.top_le
    simp only [FromElemOpt.Pre, OptionEAt, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
      Layouts.OptionE.tagOffset, Layouts.OptionE.None.tag, BitVec.add_zero, Layouts.OptionE.byteSize]
    refine ⟨h0, .inr (by rw [e464, e2]; omega), by rw [e464]; omega⟩
  obtain ⟨hB, hK, hTt, hF⟩ := hX.down
  have hsl : ∀ a, SretVecOut (updReg (Tactic.rf (R .x0) L.s0.hi (top + 18446744073709550320#64) (R .x3) (R .x4)
      (R .x5) (R .x6) (R .x7) (regs .x14) (regs .x10) (top + 18446744073709550440#64) (top + 18446744073709550464#64)
      (BitVec.ofNat 64 (sbOf regs)) (R .x13) (R .x14) (R .x15) (R .x16) (R .x17) (R .x18) (regs .x28) (regs .x17)
      (R .x21) (regs .x12) (regs .x11) (R .x24) (R .x25) (R .x26) (R .x27) (R .x28) (R .x29) (R .x30) (R .x31))
      .x1 (L.base + 196#64)) M a → (top.toNat - 1176 ≤ a.toNat ∧ a.toNat < top.toNat - 1176 + 24) ∧
        (top.toNat - 1296 ≤ a.toNat ∧ a.toNat + 104 < top.toNat) := fun a ha =>
    slot_in (k := 1176) (c := 18446744073709550440#64) (n := 24) (by decide) (by decide) (by decide) (by omega)
      (by simpa only [SretVecOut, Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
        Layouts.Vec.byteSize] using ha)
  obtain ⟨hB1, rd⟩ := base_call hB hC hlim hret1_14 hret1_25 hret1_15 (fun a ha => .inl (hsl a ha).2)
    keep1_1 (sponge_keep hB hC hlim (fun a h1 h2 => keep1_2 a h1 h2) fun a ha => .inl (hsl a ha).2)
  have hk := keep_hi hret1_14 hnM (by tn) hlim fun a ha => ⟨by have := hsl a ha; omega, by have := hsl a ha; omega⟩
  have hT1 : TranscriptAt env m1 (regs .x11) t :=
    tr_hi hTt hC.tO.1.2 hT (VerifyLayerW.proofSafe_of_owned hB.2.2.1) hret1_14.1 hk
  have hsb0 : (BitVec.ofNat 64 (sbOf regs)).toNat = sbOf regs := by
    rw [BitVec.toNat_ofNat]; omega
  have hfq := a_feQ.1 hret1_24
  simp only [FromElemOpt.Post, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, hsb0] at hfq
  have hfr := hret1_23.resolve_left (by rw [hsb0]; omega)
  rw [hsb0] at hfr
  refine hok _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hB1, Eq.trans (by keptS rd) hK,
    ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩⟩, hT1, Eq.trans (by keptS rd) hF, ⟨?_, ?_⟩, ?_⟩
  · rw [List.length_replicate, ← hret1_22, Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc]; rfl
  · rw [show top + 18446744073709550448#64 = top + 18446744073709550440#64 + 8#64 by
      rw [BitVec.add_assoc]; rfl]
    exact hfq
  · rw [show top + 18446744073709550448#64 = top + 18446744073709550440#64 + 8#64 by
      rw [BitVec.add_assoc]; rfl, Layouts.OptionE.byteSize, Nat.mul_comm]
    exact hfr.2

/-- `sumcheck`'s precondition `Sumcheck.PreS`, sealed. -/
@[irreducible] def a_ScS (env : Env) (t : Model.TState) (claim : E) (eqs : List (Option E)) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  Sumcheck.PreS env t claim eqs regs m
/-- `sumcheck`'s postcondition `Sumcheck.Post`, sealed. -/
@[irreducible] def a_ScQ (env : Env) (t : Model.TState) (claim : E) (eqs : List (Option E)) (regs : Reg → Word)
    (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  Sumcheck.Post env t claim eqs regs m r' m'

theorem a_scS {env : Env} {t : Model.TState} {claim : E} {eqs : List (Option E)} {regs : Reg → Word}
    {m : MachineState} : a_ScS env t claim eqs regs m ↔ Sumcheck.PreS env t claim eqs regs m := by unfold a_ScS; rfl
theorem a_scQ {env : Env} {t : Model.TState} {claim : E} {eqs : List (Option E)} {regs : Reg → Word}
    {m : MachineState} {r' : Reg → Word} {m' : MachineState} :
    a_ScQ env t claim eqs regs m r' m' ↔ Sumcheck.Post env t claim eqs regs m r' m' := by unfold a_ScQ; rfl

theorem a_scW {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : Transcript.SumcheckW.FnT env p i need)
    (t : Model.TState) (claim : E) (eqs : List (Option E)) :
    HoldsT env p i need (fun regs m => Transcript.SumcheckT.PreT env regs m ∧ a_ScS env t claim eqs regs m)
      (fun regs m r' m' => Transcript.SumcheckT.PostT env regs m r' m' ∧ a_ScQ env t claim eqs regs m r' m')
      Transcript.SumcheckT.Out (Stop := AbortStop) := by
  unfold a_ScS a_ScQ; exact h t claim eqs

/-- **The slot's `sumcheck`'s slot** (`sp + 0xa8`, `40` bytes) and the transcript as `SlotArgs` places them. -/
theorem a_slot_sc {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} (r : Reg → Word)
    (hB : BaseM env ret top regs m M) (hlim : env.stackLimit.toNat + 1296 ≤ top.toNat)
    (hT : top.toNat ≤ (regs .x11).toNat) (r2 : r .x2 = top + 18446744073709550320#64)
    (r10 : r .x10 = top + 18446744073709550488#64) (r11 : r .x11 = regs .x11) :
    NextScalar.SlotArgs env Layouts.ResultVecEE.byteSize r M := by
  have hlay := env.layout
  have hnx := hB.1.1.2.1
  have hO := hB.2.2.1
  have hq := VerifyLayerW.proofSafe_of_owned hO
  have h1 := hO.1.2
  have e2 : (top + 18446744073709550320#64).toNat = top.toNat - 1296 := by tn
  have e10 : (top + 18446744073709550488#64).toNat = top.toNat - 1128 := by tn
  unfold NextScalar.SlotArgs InFrame Apart
  rw [r2, r10, r11]
  simp only [Layouts.ResultVecEE.byteSize, Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at h1 ⊢
  refine ⟨⟨by omega, h1⟩, ⟨by omega, by omega⟩, hq.imp_right fun h' => le_trans (by omega) h', .inl (by omega), ?_⟩
  unfold ProofSafe at hq
  rcases hq with hq | hq
  · unfold Env.Live at hq; simp only [Layouts.Proof.byteSize] at hq; exact .inr (by omega)
  · exact .inl (by omega)

/-- After the slot's `sumcheck` (instruction 63): `S126`, the transcript at `t'`, `first` at `sp + 0x60`, the slot's
    challenges `slot` (`slot_bits` of them) a vector at `sp + 0xa8` (`top - 1128`), the final claim `v'` at
    `sp + 0xc0`, the registers holding its header read from there. -/
def S126W (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (slot : List E) (v' : E)
    (t' : Model.TState) (R : Reg → Word) (M : MachineState) : Prop :=
  S126 env ret top regs m R M ∧ TranscriptAt env M (regs .x11) t' ∧ FstW top regs M ∧
    MuW env M (top + 18446744073709550488#64) slot ∧ EAt M (top + 18446744073709550512#64) (Model.limbs v') ∧
    slot.length = sbOf regs ∧ R .x12 = M.getMem (top + 18446744073709550488#64) ∧
    R .x19 = M.getMem (top + 18446744073709550496#64) ∧ R .x18 = M.getMem (top + 18446744073709550504#64)

set_option rv_sym.heap true in
/-- **The slot's `sumcheck` with values** into `sp + 0xa8` (instructions 49 to 57) through `SumcheckW.FnT`, then the
    branch on its tag: `Err` (180) where the run fails (`run_none`), or the slot's challenges in registers and the
    final claim and the transcript after it (63). -/
theorem p98W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC : Nat} (hnC : 1296 + needC ≤ need)
    (hsc : Transcript.SumcheckW.FnT env p L.sumcheck.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim} {v : E}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hT : top.toNat ≤ (regs .x11).toNat) (hd : (regs .x13).toNat ≤ 24)
    (hv1 : regs .x17 = (Model.limbs v).1) (hv2 : regs .x28 = (Model.limbs v).2)
    (herr : ∀ R M, ((R .x2 = top + 18446744073709550320#64 ∧ R .x9 = regs .x10 ∧ R .x10 = 18446744073709551615#64) ∧
      BaseM env ret top regs m M) ∧ (VO regs c v).run t = none →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 360, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ slot v' t', (Model.TM.sumcheck v 3 (List.replicate (sbOf regs) none)).run t = some ((slot, v'), t') →
      ∀ R M, S126W env ret top regs m slot v' t' R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 126, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S98W env ret top regs m t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 98, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB, hK, hV⟩, hTt, hF, hsa, hlv⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 1296 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hc0 hn0
  have hef := eq_vec24 hV hWM hnM
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hef
  have hsS := fun (r : Reg → Word) (r2 : r .x2 = top + 18446744073709550320#64)
      (r10 : r .x10 = top + 18446744073709550488#64) (r11 : r .x11 = regs .x11)
      (r12 : r .x12 = (Model.limbs v).1) (r13 : r .x13 = (Model.limbs v).2)
      (r15 : r .x15 = M.getMem (top + 18446744073709550448#64))
      (r16 : r .x16 = M.getMem (top + 18446744073709550456#64)) =>
    (a_scS (env := env) (t := t) (claim := v) (eqs := List.replicate (sbOf regs) none) (regs := r)
      (m := M)).2 ⟨r11 ▸ hTt, a_slot_sc r hB hlim hT r2 r10 r11, r12, r13, by rw [r15, r16]; exact hsa,
        .inl (by rw [r15, List.length_replicate]; exact hlv)⟩
  rv_introT hR
  have hX := PLift.up (And.intro hK (And.intro hTt hF))
  clear hV hK hTt hF hsa hlv
  rv_symT hp stop [360, 126] with [hL, hlim] using [a_scW hsc t v (List.replicate (sbOf regs) none)]
  · exact hB.2.1.1.2.2.2
  · exact hsS _ (by rg) (by rg) (by rg) (by rg; exact hv1) (by rg; exact hv2) (by rg) (by rg)
  all_goals
    obtain ⟨hK, hTt, hF⟩ := hX.down
    have hT1 : TranscriptAtT env m1 (regs .x11) :=
      ⟨⟨hret1_16, hret1_17, hret1_18, hret1_19⟩, hret1_20, hret1_21, hret1_22, hret1_23, hret1_24⟩
    have hso : ∀ r a, Transcript.SumcheckT.Out r M a → r .x10 = top + 18446744073709550488#64 →
        r .x11 = regs .x11 → ((top.toNat - 1128 ≤ a.toNat ∧ a.toNat < top.toNat - 1128 + 40) ∧
          (top.toNat - 1296 ≤ a.toNat ∧ a.toNat + 104 < top.toNat)) ∨
          InRange (regs .x11) Layouts.Sponge.byteSize a ∨
            a = regs .x11 + BitVec.ofNat 64 Layouts.Transcript.stream_offset := fun r a ha h10 h11 => by
      unfold Transcript.SumcheckT.Out NextScalar.Out at ha
      rw [h10, h11] at ha
      rcases ha with h | h | h
      · exact .inl (slot_in (k := 1128) (c := 18446744073709550488#64) (n := 40) (by decide) (by decide)
          (by decide) (by omega) h)
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    obtain ⟨hB1, rd⟩ := base_call hB hC hlim hret1_14 hret1_32 hret1_15 (fun a ha => by
      rcases hso _ a ha (by rg) (by rg) with h | h | h
      · exact .inl h.2
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))) keep1_1 hT1.1
    have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
    have hfw : ∀ k : Nat, ∀ c : Word, c.toNat + k = 18446744073709551616 → 1128 < k → k ≤ 1296 →
        m1.getMem (top + c) = M.getMem (top + c) := fun k c hck hk1 hk2 =>
      rd _ (by rw [fr (k := k) hck (by omega)]; omega) fun h => by
        rcases hso _ _ h (by rg) (by rg) with h | h | h
        · rw [fr (k := k) hck (by omega)] at h; omega
        · exact frame_not_tr hC.tO hlim hnx (by rw [fr (k := k) hck (by omega)]; omega)
            (by rw [fr (k := k) hck (by omega)]; omega) (.inl h)
        · exact frame_not_tr hC.tO hlim hnx (by rw [fr (k := k) hck (by omega)]; omega)
            (by rw [fr (k := k) hck (by omega)]; omega) (.inr h)
    have hK1 : CntW top regs m1 := (hfw 1192 _ (by decide) (by decide) (by decide)).trans hK
    have hF1 : FstW top regs m1 := (hfw 1200 _ (by decide) (by decide) (by decide)).trans hF
    have hq := hret1_31
    rw [a_scQ] at hq
    simp only [Sumcheck.Post, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, BitVec.toNat_ofNat,
      Layouts.VecEE.f0, Layouts.VecEE.f1, Layouts.ResultVecEE.tagOffset, Layouts.ResultVecEE.Err.tag] at hq
  all_goals
    rcases hr : (Model.TM.sumcheck v 3 (List.replicate (sbOf regs) none)).run t with _ | ⟨⟨sl, v'⟩, t'⟩ <;>
      rw [hr] at hq
  · exact herr _ _ ⟨⟨⟨rfl, rfl, rfl⟩, hB1⟩, run_none hr⟩
  · obtain ⟨⟨ptr, cap, hv, -⟩, -, -⟩ := hq
    have h1 := hv.cap_eq
    have h2 := hv.cap_lt
    rw [Runtime.VecHdrT.vecCap_eq] at h1
    simp only [BitVec.add_zero] at h1
    rw [h1] at hc
    have := congrArg BitVec.toNat hc
    simp only [BitVec.toNat_ofNat] at this
    omega
  · exact absurd (by simpa only [BitVec.add_zero] using hq) hc
  · obtain ⟨⟨ptr, cap, hv, hfr⟩, hval, hT4⟩ := hq
    have hsl : sl.length = sbOf regs := by
      have := VerifyLayerW.sumcheck_length v 3 (List.replicate (sbOf regs) none) t (sl, v') t' hr
      simpa only [List.length_replicate] using this
    have hsb := a_sb_pos hd
    have hlive : env.Live m1 ptr (Layouts.E.byteSize * (sl.map Model.limbs).length) := by
      have hle := hv.len_le
      simp only [List.length_map] at hle ⊢
      rcases hfr with h0 | hf
      · omega
      · have := hf.2; unfold Env.Live at this ⊢; simp only [Layouts.E.byteSize] at this ⊢; omega
    have hv' := Transcript.SumcheckT.hdrV_at 18446744073709550488#64 (hret1_30 hc).1
    simp only [BitVec.reduceAdd] at hv'
    refine hok sl v' t' hr _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl⟩, hv', hB1, hK1⟩, hT4, hF1, ⟨ptr, cap, ?_, hlive⟩, ?_, hsl,
      rfl, rfl, rfl⟩
    · simpa only [BitVec.add_zero] using hv
    · simpa only [BitVec.add_assoc, BitVec.reduceAdd] using hval

end Rv64mc.Proof.Keccak.OpenW

/-- info: 'Rv64mc.Proof.Keccak.OpenW.a_sb_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.a_sb_pos

/-- info: 'Rv64mc.Proof.Keccak.OpenW.a_feW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.a_feW

/-- info: 'Rv64mc.Proof.Keccak.OpenW.a_scW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.a_scW

/-- info: 'Rv64mc.Proof.Keccak.OpenW.a_slot_sc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.a_slot_sc

/-- info: 'Rv64mc.Proof.Keccak.OpenW.e360W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.e360W

/-- info: 'Rv64mc.Proof.Keccak.OpenW.p90W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.p90W

/-- info: 'Rv64mc.Proof.Keccak.OpenW.p98W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.p98W

/-- info: 'Rv64mc.Proof.Keccak.OpenW.a_feS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.a_feS

/-- info: 'Rv64mc.Proof.Keccak.OpenW.a_feQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.a_feQ

/-- info: 'Rv64mc.Proof.Keccak.OpenW.a_scS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.a_scS

/-- info: 'Rv64mc.Proof.Keccak.OpenW.a_scQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.a_scQ
