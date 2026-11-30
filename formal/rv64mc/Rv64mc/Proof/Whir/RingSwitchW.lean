/-
  Rv64mc.Proof.Whir.RingSwitchW

  `ring_switch(point, s, transcript)` computes the mirror's `Model.ringSwitchRust` (`FnT`): from `RingSwitchT.PreT`
  and `RingSwitch.SwitchPreR` (the transcript at `t`, the slot, the point's vector and `s`, the proof safe), it ends
  with `RingSwitchT.PostT` and `RingSwitch.SwitchPost` (where the mirror returns the target, the weight and `t'`, `Ok`
  of them in the slot and the transcript at `t'`; where it fails, `Err`), or the run ends with `a0 = 2`; and so its
  windowed partial contract (`specW`, by `holds_abort_code`).

  `RingSwitchT`'s cuts are kept, each invariant its first conjunct: the prologue (`kept`, here), `grind_check`
  (`RingSwitchW.Parts.mid_okW`, `err_okW`), `samples` (`sam_okW`, `len_okW`), `ring_coefficients` and `ring_target`
  (`RingSwitchW.Ends.rc_okW`, `rt_okW`), the stores (`fin_okW`, `out_okW`). The callees' functional contracts are
  `grind_check`'s and `samples`' total and partial contracts combined, `ring_coefficients`' and `ring_target`'s
  functional total contracts (`RingCoefficientsW.FnT`, `RingTargetW.FnT`).

  ## Main definitions

  * `PreF`, `PostW`, `FnT`, `specW`, `PreSS`

  ## Main results

  * `kept`, `total`, `ofT`
-/

import Rv64mc.Proof.Whir.RingSwitchW.Ends

namespace Rv64mc.Proof.Whir.RingSwitchW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime LeanVM.Parameters
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.SumcheckRoundPolyW (GcF)
open Rv64mc.Proof.Transcript (getMem_setMem_off)
open Rv64mc.Spec.Whir.RingSwitch (SwitchPreR SwitchPost)
open Rv64mc.Proof.Whir.RingSwitchT (Out Ctx PreT PostT out_miss)
open Rv64mc.Gen.Verifier.RingSwitch.RingSwitch (Link tmpl)

/-- The precondition: `RingSwitchT.PreT` and `RingSwitch.SwitchPreR`. -/
def PreF (env : Env) (t : Model.TState) (point s : List E) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ SwitchPreR env t point s regs m

/-- The postcondition: `RingSwitchT.PostT` and `RingSwitch.SwitchPost`. -/
def PostW (env : Env) (t : Model.TState) (point s : List E) (regs : Reg → Word) (m : MachineState)
    (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ SwitchPost env t point s regs m r' m'

/-- **`ring_switch`'s functional total contract.** -/
def FnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t point s, HoldsT env p i need (PreF env t point s) (PostW env t point s) Out (Stop := AbortStop)

/-- **`ring_switch`'s windowed partial contract**: the windowed form of `FnT`. -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t point s, HoldsW env p i need (PreF env t point s) (PostW env t point s) Out

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnT env p i need) : specW env p i need :=
  fun t point s => (h t point s).holds_abort_code

/-- `RingSwitch.SwitchPreR`, sealed for the executor. -/
@[irreducible] def PreSS (env : Env) (t : Model.TState) (point s : List E) (regs : Reg → Word) (m : MachineState) :
    Prop :=
  SwitchPreR env t point s regs m

theorem preSS {env : Env} {t : Model.TState} {point s : List E} {regs : Reg → Word} {m : MachineState} :
    PreSS env t point s regs m ↔ SwitchPreR env t point s regs m := by unfold PreSS; rfl

set_option rv_sym.heap true in
/-- **`ring_switch` returns `PostKW`**: the prologue, then the parts. -/
theorem kept (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needG needS needC needT : Nat} (hnG : 144 + needG ≤ need) (hnS : 144 + needS ≤ need)
    (hnC : 144 + needC ≤ need) (hnT : 144 + needT ≤ need) (hgc : GcF env p L.grindCheck.idx needG)
    (hsa : SsF env p L.samples.idx needS) (hrc : RingCoefficientsW.FnT env p L.ringCoefficients.idx needC)
    (hrt : RingTargetW.FnT env p L.ringTarget.idx needT) (t : Model.TState) (point s : List E) :
    HoldsT env p i need (fun regs m => PreT env regs m ∧ PreSS env t point s regs m) (PostKW env t point s) Out
      (Stop := AbortStop) := by
  rv_autoT hp stop [2] with [hL, (by omega : env.stackLimit.toNat + 144 ≤ top.toNat)]
  have hC : Ctx env top regs m := hpre_2 ▸ ⟨⟨⟨hpre_6, hpre_7, hpre_8, hpre_9⟩, hpre_10, hpre_11, hpre_12, hpre_13,
    hpre_14⟩, ⟨⟨hpre_15, hpre_16⟩, ⟨hpre_17, hpre_18⟩⟩, hpre_19, hpre_20, ⟨hpre_21, hpre_22⟩, hpre_23, hpre_24,
    ⟨hpre_25, ⟨hpre_26, hpre_27, hpre_28, hpre_29⟩, hpre_30⟩, ⟨hpre_31, hpre_32⟩, hpre_33, hpre_34, hpre_35⟩
  clear hpre_6 hpre_7 hpre_8 hpre_9 hpre_10 hpre_11 hpre_12 hpre_13 hpre_14 hpre_15 hpre_16 hpre_17 hpre_18 hpre_19
    hpre_20 hpre_21 hpre_22 hpre_23 hpre_24 hpre_25 hpre_26 hpre_27 hpre_28 hpre_29 hpre_30 hpre_31 hpre_32 hpre_33
    hpre_34 hpre_35
  rw [preSS] at hpre_36
  have hS := hpre_36
  have hn : 144 ≤ need := by omega
  have hrest := sam_okW env p i L hp hL hnS hsa hstop hpre_3 hpre_37 hpre_38 hS hpre_2
    (len_okW env p i L hp hpre_3 hn hpre_37 hpre_38
      (rc_okW env p i L hp hL hnC hrc hstop hpre_3 hpre_37 hpre_38 hS hpre_2
        (rt_okW env p i L hp hL hnT hrt hstop hpre_3 hpre_37 hpre_38 hC hS hpre_2
          (fin_okW env p i L hp hpre_3 hn hpre_37 hpre_38 hC hS hpre_2
            (out_okW env p i L hp hk hpre_3 hn hpre_37 hpre_38 hC hS hpre_2)))))
  have herr := err_okW env p i L hp hk hpre_3 hn hpre_37 hpre_38 hC
  have hmid := mid_okW env p i L hp hL hnG hgc hstop hpre_3 hpre_37 hpre_38 hC hS hpre_2 herr hrest
  have hX : True → _ := fun _ => And.intro hS.1.1 (And.intro hS.1.2.1 hS.2.1)
  clear hrest herr hS hpre_36
  rv_symT hp stop [32] with [hL, (by omega : env.stackLimit.toNat + 144 ≤ top.toNat)]
  refine hmid _ _ ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  iterate 16 · rv_closeT
  · simp only [Runtime.SavedT.Saved]
    simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq, and_true]
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).1
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.1
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.2
  · obtain ⟨hT, hTf, hq⟩ := hX trivial
    rw [hpre_2] at hTf hq
    exact TranscriptAt.frameF hT (by rv_closeT) hpre_5 (by omega) hTf hq

/-- **`ring_switch` computes the mirror's ring switch**, from `kept` and `Out`'s frame, as `RingSwitchT.total`
    does. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needG needS needC needT : Nat} (hnG : 144 + needG ≤ need) (hnS : 144 + needS ≤ need)
    (hnC : 144 + needC ≤ need) (hnT : 144 + needT ≤ need) (hgc : GcF env p L.grindCheck.idx needG)
    (hsa : SsF env p L.samples.idx needS) (hrc : RingCoefficientsW.FnT env p L.ringCoefficients.idx needC)
    (hrt : RingTargetW.FnT env p L.ringTarget.idx needT) : FnT env p i need := fun t point s =>
  Isa.TContract.mono (kept env p i L hp hL hnG hnS hnC hnT hgc hsa hrc hrt t point s)
    (fun _ _ _ _ ⟨⟨he, hs, hst, hn, ⟨hP, hP'⟩, hal⟩, hW⟩ => ⟨⟨he, hs, hst, hn, ⟨hP, preSS.2 hP'⟩, hal⟩, hW⟩)
    (fun _ top regs m _ _ ⟨⟨he, hs, _, hn, ⟨hP, _⟩, _⟩, _⟩ ⟨⟨ha, hf, hst', ⟨hK, hV⟩, hPS⟩, hc⟩ => by
      have hT := hP.1.frameS hK (he.2 ▸ hP.2.1) hf hn (by omega) (out_miss hP).1 (out_miss hP).2
      exact ⟨⟨ha, hf, hst', ⟨hT.1, he.2 ▸ hT.2.1, hT.2.2, hV⟩, postS.1 hPS⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.Whir.RingSwitchW

/-- info: 'Rv64mc.Proof.Whir.RingSwitchW.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.RingSwitchW.total
