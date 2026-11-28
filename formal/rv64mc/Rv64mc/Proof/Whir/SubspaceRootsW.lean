/-
  Rv64mc.Proof.Whir.SubspaceRootsW

  `verifier::whir::subspace_roots(log_n)` computes `Model.subspaceRootsRust` (`FnT`): from `SubspaceRootsT.PreT`
  and `Subspace.RootsPre`, it ends with `SubspaceRootsT.PostT`, `Subspace.RootsPost` (the slot a fresh vector of the
  model's roots) and the model's answer existing (`PostW`), writing at most the slot, or the run ends with `a0 = 2`;
  and so its windowed partial contract (`specW`, by `holds_abort_code`). `SubspaceRootsT`'s seven parts re-run with
  values (`SubspaceRootsW/`): `roots` and the layer carried through every part, apart from each other, with the
  rest of `Model.subspaceRootsLoop` from them the whole loop.

  ## Main definitions

  * `PreF`, `FnT`, `specW`

  ## Main results

  * `rts_one`, `total_raw`, `total`, `ofT`
-/

import Rv64mc.Proof.Whir.SubspaceRootsW.Fin
import Rv64mc.Proof.Whir.SubspaceRootsW.Rem
import Rv64mc.Proof.Whir.SubspaceRootsW.Loop
import Rv64mc.Proof.Whir.SubspaceRootsW.Mid
import Rv64mc.Core.HoldsOfHoldsTStop

namespace Rv64mc.Proof.Whir.SubspaceRootsW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Whir LeanVM.Parameters
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.GrowOneT (GrowOneSpecT)
open Rv64mc.Proof.Runtime.MemmoveT (MemmoveSpecT)
open Rv64mc.Proof.Whir.SubspaceRootsT
open Rv64mc.Proof.Whir.VecWordT (shl3 ovf)
open Rv64mc.Proof.Transcript (getMem_setMem_off)
open Rv64mc.Gen.Verifier.Whir.SubspaceRoots (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- `roots = [1]`: the word `1` at its pointer `q`. -/
theorem one_at {M : MachineState} {q : Word} (hq : M.getMem q = 1#64) (hb : q.toNat + 8 < 2 ^ 64) :
    WordsAt M q (kWords [1]) := by
  refine ⟨by simpa [kWords] using hb, fun k hk => ?_⟩
  simp only [kWords, List.length_map, List.length_singleton, Nat.lt_one_iff] at hk
  subst hk
  simpa [kWords] using hq

/-- `roots`' word `1` at `q`, across its header's three stores. -/
theorem chain_one {env : Env} {m1 : MachineState} {top q : Word} (hlim : env.stackLimit.toNat + 192 ≤ top.toNat)
    (hq : q.toNat + 8 ≤ env.heapEnd.toNat) :
    ((((m1.setMem q 1#64).setMem (top + 18446744073709551464#64) 1#64).setMem (top + 18446744073709551472#64)
      q).setMem (top + 18446744073709551480#64) 1#64).getMem q = 1#64 := by
  have hlay := env.layout
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn)), MachineState.getMem_setMem_eq]

set_option rv_sym.heap true in
/-- The steps, over `PreT`. -/
theorem total_raw (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needR needA needH needB needS needD needM needG needP : Nat} (hnR : 192 + needR ≤ need)
    (hnA : 192 + needA ≤ need) (hnH : 192 + needH ≤ need) (hnB : 192 + needB ≤ need) (hnS : 192 + needS ≤ need)
    (hnD : 192 + needD ≤ need) (hnM : 192 + needM ≤ need) (hnG : 192 + needG ≤ need) (hnP : 192 + needP ≤ need)
    (hres : Runtime.ReserveT.ReserveSpecT env 8 8 p L.reserve.idx needR)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hhe : Aborts env p L.handleError.idx needH) (hbm : Field.BaseMulT.specT env p L.baseMul.idx needB)
    (hsp : Field.SpreadT.specT env p L.spread.idx needS) (hrd : Field.ReduceT.specT env p L.reduce.idx needD)
    (hmm : MemmoveSpecT env p L.memmove.idx needM) (hgo : GrowOneSpecT env 8 8 p L.growOne.idx needG)
    (hpn : Aborts env p L.panicNounwindFmt.idx needP) :
    HoldsT env p i need (PreT env) (PostW env) (SretOut Layouts.Vec.byteSize) (Stop := AbortStop) := by
  have hac : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  rv_autoT hp stop [2] with [hL, (by omega : env.stackLimit.toNat + 192 ≤ top.toNat)]
  have hfin := finW env p i L hp (by omega) hk hpre_3 hpre_10 hpre_11 hpre_6 hpre_7 (hpre_2 ▸ ⟨hpre_8, hpre_9⟩)
  have hout := fun lp => outerW env p i L hp (by omega) hpre_3 hpre_10 hpre_11 (lp := lp) fun k hl =>
    innerW env p i L hp hL hnB hnS hnD hbm hsp hrd hpre_3 hpre_10 hpre_11
      (remW env p i L hp hL hnM hnG hmm hgo hstop hpre_3 hpre_10 hpre_11
        (pushW env p i L hp (by omega) hpre_3 hpre_10 hpre_11 hfin hl))
  have hmid := midW env p i L hp hL hnR hres hstop hpre_3 hpre_10 hpre_11 hfin
    (fun lp => fillW env p i L hp (by omega) hpre_3 hpre_10 hpre_11 (hout lp _)) fun lp => hout lp _
  clear hout
  clear hfin
  rv_symT hp stop [108] with [hL, (by omega : env.stackLimit.toNat + 192 ≤ top.toNat)] using [hac, hhe, hpn]
  all_goals
    have hlim : env.stackLimit.toNat + 192 ≤ top.toNat := by omega
    have hov := ovf hc_2
    have e8 := shl3 (x := regs .x11) (by omega)
    have hn1 := hret1_14.1
    have hn1' := hret1_14.2.1
    have hge := hpre_11.next_ge
    have hlay := env.layout
  -- `log_n = 0`
  · have h0 : (regs .x11).toNat = 0 := by have := congrArg BitVec.toNat hc; rw [e8] at this; simpa using this
    refine hmid _ _ ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, .inl h0, ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, .inl h0⟩
    all_goals try rv_closeT
    · simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq, next_stk hlim]
      have h18 := hret1_18
      simp only [BitVec.toNat_ofNat] at h18
      rw [Tactic.next_setMem (Tactic.ne_of_toNat (by omega))]
      simp only [BitVec.toNat_ofNat]; omega
    · have h18 := hret1_18
      simp only [BitVec.toNat_ofNat] at h18
      refine one_at ?_ (by omega)
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn))]
      exact chain_one hlim (by omega)
  · rw [e8]; omega
  -- `log_n > 0`: the layer allocated
  · have hn3 := hret3_14.1
    have hn3' := hret3_14.2.1
    have hs3 := hret3_18
    rw [e8] at hs3
    refine hmid _ _ ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, .inr ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, .inr ?_⟩
    all_goals try rv_closeT
    · have le : ∀ c : Word, 2 ^ 64 - 192 ≤ c.toNat → top + 18446744073709551424#64 ≤ top + c := fun c hc =>
        Tactic.le_of_toNat (by rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]; have := c.isLt; omega)
      simp (disch := decide) only [getMem_setMem_off, next_stk hlim]
      rw [keep3_1 (top + 18446744073709551472#64) (le _ (by decide)),
        keep3_1 (top + 18446744073709551464#64) (le _ (by decide))]
      simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq]
      have h18 := hret1_18
      simp only [BitVec.toNat_ofNat] at h18 ⊢
      omega
    · have h18 := hret1_18
      simp only [BitVec.toNat_ofNat] at h18
      have hc1 := chain_one (m1 := m1) (q := r1 .x10) hlim (by omega)
      have hn : env.next ((((MachineState.setMem m1 (r1 .x10) 1#64).setMem (top + 18446744073709551464#64)
          1#64).setMem (top + 18446744073709551472#64) (r1 .x10)).setMem (top + 18446744073709551480#64) 1#64) =
          env.next m1 := by
        rw [next_stk hlim (by decide), next_stk hlim (by decide), next_stk hlim (by decide),
          Tactic.next_setMem (Tactic.ne_of_toNat (by omega))]
      refine one_at ?_ (by omega)
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn)),
        hret3_14.getMem_below_next (by rw [hn]; omega) (by rw [hn]; omega) (fun h => h)]
      exact hc1

/-- The precondition: `SubspaceRootsT.PreT` and `Subspace.RootsPre`. -/
def PreF (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Spec.Whir.Subspace.RootsPre env regs m

/-- **`subspace_roots`' functional total contract.** -/
def FnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreF env) (PostW env) (SretOut Layouts.Vec.byteSize) (Stop := AbortStop)

/-- **`subspace_roots`' windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsW env p i need (PreF env) (PostW env) (SretOut Layouts.Vec.byteSize)

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnT env p i need) : specW env p i need :=
  h.holds_abort_code

/-- **`subspace_roots` computes `Model.subspaceRootsRust`** into a fresh vector, or ends the run with `a0 = 2`. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needR needA needH needB needS needD needM needG needP : Nat} (hnR : 192 + needR ≤ need)
    (hnA : 192 + needA ≤ need) (hnH : 192 + needH ≤ need) (hnB : 192 + needB ≤ need) (hnS : 192 + needS ≤ need)
    (hnD : 192 + needD ≤ need) (hnM : 192 + needM ≤ need) (hnG : 192 + needG ≤ need) (hnP : 192 + needP ≤ need)
    (hres : Runtime.ReserveT.ReserveSpecT env 8 8 p L.reserve.idx needR)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hhe : Aborts env p L.handleError.idx needH) (hbm : Field.BaseMulT.specT env p L.baseMul.idx needB)
    (hsp : Field.SpreadT.specT env p L.spread.idx needS) (hrd : Field.ReduceT.specT env p L.reduce.idx needD)
    (hmm : MemmoveSpecT env p L.memmove.idx needM) (hgo : GrowOneSpecT env 8 8 p L.growOne.idx needG)
    (hpn : Aborts env p L.panicNounwindFmt.idx needP) : FnT env p i need :=
  Isa.TContract.mono
    (total_raw env p i L hp hL hnR hnA hnH hnB hnS hnD hnM hnG hnP hres hal hhe hbm hsp hrd hmm hgo hpn)
    (fun _ _ _ _ ⟨⟨h1, h2, h3, h4, hP, h5⟩, hw⟩ => ⟨⟨h1, h2, h3, h4, hP.1, h5⟩, hw⟩)
    (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.Whir.SubspaceRootsW

/-- info: 'Rv64mc.Proof.Whir.SubspaceRootsW.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.SubspaceRootsW.total
