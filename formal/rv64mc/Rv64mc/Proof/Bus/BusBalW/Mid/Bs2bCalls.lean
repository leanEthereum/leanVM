/-
  Rv64mc.Proof.Bus.BusBalW.Mid.Bs2bCalls

  The bytecode's check's calls (instructions 318 to 364) of `verify_bus_balance` with values: `eq_kernel`
  (`ekF_sealed`, its functional total contract `EqKernelW.FnT` at the challenges), `dot` (`dtF_sealed`,
  `DotLenT.specT` at the kernel and the weights) and `Bytecode::evaluate` (`evX_sealed`, `EvaluateW.FnT`), each
  `BusBalT`'s sealed pre and post (`EkPre`, `DtPre`, `EvPre`, ...) with the values beside them.

  `Bytecode::evaluate`'s `EvalData` asks the bytecode's whole header (`BytecodeAt`, 64 bytes) at the call, but the
  entry gives only its first 32 bytes owned (`BusBalT.LayoutT`), so its digest (`fiat_shamir_iv`, which `evaluate`
  never reads) may have been overwritten: `evX_sealed` takes any bytecode `bc'` with the call's memory's digest and
  `evaluateRust bc' pt` the value wanted (a ghost, `HoldsT.exists_ghost`).

  ## Main definitions

  * `EkPreF`, `EkPostF`, `DtPreF`, `DtPostF`, `EvPreG`, `EvPostG`, `EvPreX`, `EvPostX`

  ## Main results

  * `ekF_sealed`, `dtF_sealed`, `evG_sealed`, `evX_sealed`
-/

import Rv64mc.Proof.Bus.BusBalW.Mid.AvRun
import Rv64mc.Proof.Bus.BusBalT.Bs2b
import Rv64mc.Proof.Multilinear.EqKernelW
import Rv64mc.Proof.Multilinear.DotLenT
import Rv64mc.Proof.Bytecode.EvaluateW.Base
import Rv64mc.Core.HoldsTComb

namespace Rv64mc.Proof.Bus.BusBalW.Mid

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
  Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT (Ctx BaseM FSlot SlOk EkPre EkPost DtPre DtPost EvPre EvPost BcApart frs slot_post
  ekSlice_of slOk_own dtPost_of keep_bc keep_low keep_high out_ge)
open Rv64mc.Proof.Transcript.TranscriptReprT (OwnedT)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- `eq_kernel`'s arguments at the point `pt`, sealed: `EkPre`, the point's elements at `(a1, a2)`, live. -/
@[irreducible] def EkPreF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (pt : List E)
    (r : Reg → Word) (M' : MachineState) : Prop :=
  EkPre env ret top regs m r M' ∧ SliceArgs EListAt M' (r .x11) (r .x12) (pt.map Model.limbs) ∧
    env.Live M' (r .x11) (16 * pt.length)

/-- After `eq_kernel` at `pt`, sealed: `EkPost` and the kernel a fresh vector at the slot. -/
@[irreducible] def EkPostF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (pt : List E)
    (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  EkPost env ret top regs m r M' r' m' ∧ Spec.Multilinear.FreshVecE env M' m' (r .x10) (Model.eqKernelRust pt)

/-- **`eq_kernel`'s functional contract at its call**, from `EkPreF` to `EkPostF`. -/
theorem ekF_sealed {p : Lprog (Op Reg) Reg} {j needK : Nat} (hek : Multilinear.EqKernelW.FnT env p j needK)
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (pt : List E) :
    HoldsT env p j needK (EkPreF env ret top regs m pt) (EkPostF env ret top regs m pt)
      (Spec.Whir.SretOut Layouts.Vec.byteSize) (Stop := AbortStop) := by
  refine Isa.TContract.mono (hek pt) (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold EkPreF EkPre at hcp
    obtain ⟨⟨e2, ⟨l1, l2, al⟩, hs, hB⟩, hsl, hlv⟩ := hcp
    obtain ⟨hwS, hoS, -, -⟩ := frs hO hB hlim htop (a := r .x10) (n := 24) l1 (by omega)
    have hsp : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
    refine ⟨?_, ⟨?_, hsl, by simpa only [Layouts.E.byteSize] using hlv⟩, ?_⟩
    · unfold Multilinear.EqKernelT.PreT
      rw [e2]
      exact ⟨hwS, al, hoS, ekSlice_of hs hB.1.1.2.1⟩
    · rw [e2]; exact hoS
    · rw [e2]; unfold InFrame; rw [hsp]
      exact ⟨by omega, by have := top.isLt; simp only [Layouts.Vec.byteSize]; omega⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold EkPreF EkPre at hcp
    obtain ⟨⟨e2, hS, -, hB⟩, -⟩ := hcp
    have e2' : top' = top + 18446744073709550464#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold EkPostF EkPost
    obtain ⟨b, k1, k2⟩ := slot_post (S := r .x10) (kS := (r .x10).toNat - (top.toNat - 1152)) (n := 24) hO hB hlim
      hf hc hst (by have := hS.1; omega) (by have := hS.2.1; omega) fun a h => by
        unfold Spec.Whir.SretOut at h; simpa only [Layouts.Vec.byteSize] using h
    exact ⟨⟨b, k1, k2, hP.1.1, hP.1.2.1⟩, hP.2⟩

/-- `dot`'s arguments at `xs`, `ys`, sealed: `DtPre` and the two slices' elements, sixteen each. -/
@[irreducible] def DtPreF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (xs ys : List E)
    (r : Reg → Word) (M' : MachineState) : Prop :=
  DtPre env ret top regs m r M' ∧ SliceArgs EListAt M' (r .x10) (r .x11) (xs.map Model.limbs) ∧
    SliceArgs EListAt M' (r .x12) (r .x13) (ys.map Model.limbs) ∧ xs.length = 16 ∧ ys.length = 16

/-- After `dot` at `xs`, `ys`, sealed: `DtPost` and `DotLenT.PostL`. -/
@[irreducible] def DtPostF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (xs ys : List E)
    (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  DtPost env ret top regs m r M' r' m' ∧ Multilinear.DotLenT.PostL xs ys r M' r' m'

/-- **`dot`'s functional contract at its call**, from `DtPreF` to `DtPostF`. -/
theorem dtF_sealed {p : Lprog (Op Reg) Reg} {j needD : Nat} (hdt : Multilinear.DotLenT.specT env p j needD)
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (xs ys : List E) :
    HoldsT env p j needD (DtPreF env ret top regs m xs ys) (DtPostF env ret top regs m xs ys)
      (Stop := AbortStop) := by
  refine Isa.TContract.mono (hdt xs ys)
    (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ => ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩)
    (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_) (fun _ _ _ _ _ _ _ h => h)
  · unfold DtPreF DtPre at hcp
    obtain ⟨⟨e2, e11, e13, h1, h2, hB⟩, s1, s2, lx, ly⟩ := hcp
    rw [e13] at h2
    rw [e11] at h1
    have hnx := hB.1.1.2.1
    obtain ⟨o1, w1, a1⟩ := slOk_own (sp := r .x2) h1 (by decide) hnx
    obtain ⟨o2, w2, a2⟩ := slOk_own (sp := r .x2) h2 (by decide) hnx
    unfold Multilinear.DotOwnT.PreT
    simp only [lx, ly, Layouts.E.byteSize, BitVec.toNat_ofNat] at o1 o2 w1 w2 ⊢
    exact ⟨s1, s2, o1, o2, .inr ⟨w1, a1⟩, .inr ⟨w2, a2⟩⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold DtPreF DtPre at hcp
    obtain ⟨⟨e2, -, -, -, -, hB⟩, -⟩ := hcp
    have e2' : top' = top + 18446744073709550464#64 := he.2.symm.trans e2
    subst e2'
    have hsp : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold DtPostF
    exact ⟨dtPost_of hO hB hlim hf hc hst fun a h => hf.getMem_above (by omega) (BitVec.le_def.1 h) id, hP⟩

/-- `Bytecode::evaluate`'s arguments at the bytecode `bc` and the point `pt`, sealed: `EvPre`, the point's elements
    at `(a2, a3)`, live, the bytecode `bc` at `a1`, owned, its length below `2^64`. -/
@[irreducible] def EvPreG (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState)
    (bc : Model.BytecodeRust) (pt : List E) (r : Reg → Word) (M' : MachineState) : Prop :=
  EvPre env ret top regs m r M' ∧ SliceArgs EListAt M' (r .x12) (r .x13) (pt.map Model.limbs) ∧
    env.Live M' (r .x12) (16 * pt.length) ∧ Spec.Walk.BytecodeAt env M' (r .x11) bc ∧
    env.Owned M' (r .x2) (r .x11) Layouts.Bytecode.byteSize ∧ bc.len < 2 ^ 64

/-- After `Bytecode::evaluate` at `bc`, `pt`, sealed: `EvPost` and the mirror's result at the slot. -/
@[irreducible] def EvPostG (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState)
    (bc : Model.BytecodeRust) (pt : List E) (r : Reg → Word) (M' : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  EvPost env ret top regs m r M' r' m' ∧ ResultEAt m' (r .x10) (Model.evaluateRust bc pt)

/-- **`Bytecode::evaluate`'s functional contract at its call**, from `EvPreG` to `EvPostG`. -/
theorem evG_sealed {p : Lprog (Op Reg) Reg} {j needE : Nat} (hev : Bytecode.EvaluateW.FnT env p j needE)
    (hC : Ctx env top regs m) (hbc : BcApart regs m) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (bc : Model.BytecodeRust) (pt : List E) :
    HoldsT env p j needE (EvPreG env ret top regs m bc pt) (EvPostG env ret top regs m bc pt)
      (Spec.Whir.SretOut 24) (Stop := AbortStop) := by
  have hO := hC.tO
  refine Isa.TContract.mono (hev bc pt) (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold EvPreG EvPre at hcp
    obtain ⟨⟨e2, ⟨l1, l2, al⟩, e11, hs, hB⟩, hsl, hlv, hbcA, hob, hlen⟩ := hcp
    obtain ⟨hwS, hoS, -, -⟩ := frs hO hB hlim htop (a := r .x10) (n := 24) l1 (by omega)
    have hsp : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
    have hnx := hB.1.1.2.1
    have hn0 := hB.1.1.1
    have hnm : (env.next m).toNat ≤ env.heapEnd.toNat := by omega
    obtain ⟨wb, ab, ob, vb, bb⟩ := hC.lay.2.2.2.2.2.2.2
    have hk : ∀ x : Word, (m.getMem (regs .x11 + 144#64)).toNat ≤ x.toNat →
        x.toNat < (m.getMem (regs .x11 + 144#64)).toNat + 24 → M'.getMem x = m.getMem x := fun x h1 h2 =>
      keep_bc hC hbc (by omega) hB h1 (by omega)
    have vb' := Layout.FormReprT.vecT_keep vb hn0 hk
    have hlt := Layout.FormReprT.vecT_lt vb
    have eP : vecPtr M' (m.getMem (regs .x11 + 144#64)) = vecPtr m (m.getMem (regs .x11 + 144#64)) := by
      rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecPtr_eq]
      exact hk _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
    have eL : vecLen M' (m.getMem (regs .x11 + 144#64)) = vecLen m (m.getMem (regs .x11 + 144#64)) := by
      rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecLen_eq]
      exact hk _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
    refine ⟨?_, ⟨⟨?_, ?_, hbcA, hsl, by simpa only [Layouts.E.byteSize] using hlv⟩, hlen⟩⟩
    · unfold Bytecode.EvaluateT.PreT
      rw [e2, e11, eP, eL]
      refine ⟨hwS, al, hoS, wb, ab, ⟨ob.1.imp (fun h => by omega) (fun h => by omega), ob.2⟩, vb', ?_,
        ekSlice_of hs hnx⟩
      rcases Nat.eq_zero_or_pos (vecLen m (m.getMem (regs .x11 + 144#64))).toNat with h0 | h0
      · rw [h0]; exact Bytecode.EvaluateT.blocksW_zero
      · have hbf := Layout.FormReprT.vecT_buf vb
        have hlc := vb.2.2
        rcases hbf.1 with hz | ⟨-, hL, -⟩
        · omega
        · unfold Env.Live at hL
          refine Bytecode.EvaluateT.blocksW_keep (top := 0xc0000000#64)
            (Bytecode.BlocksReprT.blocksW_of bb hnm) ⟨.inl (by omega), by omega⟩ (fun x hx => ?_) hn0
            (by simp only [BitVec.toNat_ofNat]; omega)
          rcases hx with hx | hx
          · exact keep_low hC (by omega) hB (by omega)
          · exact keep_high (by omega) hB (by simp only [BitVec.toNat_ofNat] at hx; omega) fun ho => by
              have := out_ge hC (by omega) ho; simp only [BitVec.toNat_ofNat] at hx; omega
    · rw [e2]; unfold InFrame; rw [hsp]
      exact ⟨by omega, by have := top.isLt; simp only [Layouts.ResultE.byteSize]; omega⟩
    · exact hob
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold EvPreG EvPre at hcp
    obtain ⟨⟨e2, hS, -, -, hB⟩, -⟩ := hcp
    have e2' : top' = top + 18446744073709550464#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold EvPostG EvPost
    exact ⟨slot_post (S := r .x10) (kS := (r .x10).toNat - (top.toNat - 1152)) (n := 24) hO hB hlim
      hf hc hst (by have := hS.1; omega) (by have := hS.2.1; omega) fun a h => h, hP⟩

/-- `Bytecode::evaluate`'s arguments with some bytecode of value `ev` at `pt`, sealed. -/
@[irreducible] def EvPreX (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (ev : Option E)
    (pt : List E) (r : Reg → Word) (M' : MachineState) : Prop :=
  ∃ bc : Model.BytecodeRust, EvPreG env ret top regs m bc pt r M' ∧ Model.evaluateRust bc pt = ev

/-- After `Bytecode::evaluate` with the value `ev`, sealed: `EvPost` and `ev` at the slot. -/
@[irreducible] def EvPostX (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (ev : Option E)
    (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  EvPost env ret top regs m r M' r' m' ∧ ResultEAt m' (r .x10) ev

/-- **`Bytecode::evaluate`'s functional contract at its call, the bytecode a ghost** of value `ev`. -/
theorem evX_sealed {p : Lprog (Op Reg) Reg} {j needE : Nat} (hev : Bytecode.EvaluateW.FnT env p j needE)
    (hC : Ctx env top regs m) (hbc : BcApart regs m) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (ev : Option E) (pt : List E) :
    HoldsT env p j needE (EvPreX env ret top regs m ev pt) (EvPostX env ret top regs m ev)
      (Spec.Whir.SretOut 24) (Stop := AbortStop) := by
  have h := HoldsT.exists_ghost (P := fun bc r M' => EvPreG env ret top regs m bc pt r M' ∧
      Model.evaluateRust bc pt = ev) (R := fun bc => EvPostG env ret top regs m bc pt) (Out := Spec.Whir.SretOut 24)
    fun bc => Isa.TContract.mono (evG_sealed (ret := ret) hev hC hbc hlim htop bc pt)
      (fun _ _ _ _ ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ => ⟨⟨he, h2', h3', h4', hcp.1, h6'⟩, hW'⟩)
      (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
  refine Isa.TContract.mono h (fun _ _ _ _ ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', by unfold EvPreX at hcp; exact hcp, h6'⟩, hW'⟩)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hst, ⟨bc, ⟨_, hv⟩, hP⟩⟩, hc⟩ => ⟨⟨ha, hf, hst, ?_⟩, hc⟩)
    (fun _ _ _ _ _ _ _ h => h)
  unfold EvPostG at hP
  unfold EvPostX
  rw [← hv]
  exact hP

end Rv64mc.Proof.Bus.BusBalW.Mid
