/-
  Rv64mc.Proof.Whir.RingTargetW

  `verifier::ring_switch::ring_target(s, f, g)` computes `Model.ringTargetRust` (`FnT`): from `RingTargetT.PreT`
  and `RingSwitch.TargetPreR` (P4's corrected precondition: `s` in `a0`, `a1`, `f`'s eight elements in `a2`, `g` in
  `a3`, `a4`, each in the heap), it returns `RingSwitch.TargetPost` (the target's limbs in `a0`, `a1`), or the run ends
  with `a0 = 2`; and so its windowed partial contract (`specW`, by `holds_abort_code`). `RingTargetT.total`'s steps,
  the images' loop and the passes taken with values (`psiW`, `fstartW`, `fpassW`); `s`, `f` and `g` are read through
  the entry's frame (`elist_entry`: allocated before the entry, nothing of the caller's is written).

  ## Main definitions

  * `PreF`, `FnT`, `specW`, `ExtraS`

  ## Main results

  * `elist_entry`, `total_raw`, `total`, `ofT`
-/

import Rv64mc.Proof.Whir.RingTargetW.Psi
import Rv64mc.Core.HoldsOfHoldsTStop

namespace Rv64mc.Proof.Whir.RingTargetW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Whir LeanVM.Parameters
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Whir.RingTargetT (PreT Mem hdr hdr_stores res_ok)
open Rv64mc.Proof.Whir.RingCoefficientsT (shl4)
open Rv64mc.Spec.Whir.RingSwitch (TargetPreR TargetPost FAt)
open Rv64mc.Spec.Whir.RingWeight (ESlice)
open Rv64mc.Gen.Verifier.RingSwitch.RingTarget (Link tmpl)

/-- The precondition: `RingTargetT.PreT` and `RingSwitch.TargetPreR`. -/
def PreF (env : Env) (s f g : List E) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ TargetPreR env s f g regs m

/-- **`ring_target`'s functional total contract.** -/
def FnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ s f g, HoldsT env p i need (PreF env s f g) (TargetPost s f g) (Stop := AbortStop)

/-- **`ring_target`'s windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ s f g, HoldsW env p i need (PreF env s f g) (TargetPost s f g)

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnT env p i need) : specW env p i need :=
  fun s f g => (h s f g).holds_abort_code

/-- **A buffer allocated before the entry, read at a cut**: the entry's frame writes nothing of the caller's. -/
theorem elist_entry {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {a : Word}
    {es : List (Word × Word)} (hM : Mem env ret top regs m M) (h : EListAt m a es)
    (hl : a.toNat + 16 * es.length ≤ (env.next m).toNat) : EListAt M a es :=
  h.keep (hM.1.keeps_live (Nat.le_trans hM.next_le hM.1.2.1)
    (by unfold Env.Live; simpa [Layouts.E.byteSize] using hl) fun _ _ h => h)

/-- `TargetPreR`, sealed so that the executor keeps it as one hypothesis. -/
@[irreducible] def ExtraS (env : Env) (s f g : List E) (regs : Reg → Word) (m : MachineState) : Prop :=
  TargetPreR env s f g regs m

theorem extraS {env : Env} {s f g : List E} {regs : Reg → Word} {m : MachineState} :
    ExtraS env s f g regs m ↔ TargetPreR env s f g regs m := by
  unfold ExtraS; rfl

/-- A slice's length from its `SliceArgs`. -/
theorem len_of {m : MachineState} {a n : Word} {xs : List E} (h : SliceArgs EListAt m a n (xs.map Model.limbs)) :
    xs.length = n.toNat := by
  obtain ⟨hn, he⟩ := h
  have := he.1
  simp only [List.length_map, Layouts.E.byteSize] at hn this
  rw [hn, BitVec.toNat_ofNat]; omega

set_option rv_sym.heap true in
/-- The steps, over `PreT` and `ExtraS`. -/
theorem total_raw (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needH needR needS needF needP needU : Nat} (hnA : 128 + needA ≤ need)
    (hnH : 128 + needH ≤ need) (hnR : 128 + needR ≤ need) (hnS : 128 + needS ≤ need) (hnF : 128 + needF ≤ need)
    (hnP : 128 + needP ≤ need) (hnU : 128 + needU ≤ need)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA) (hhe : Aborts env p L.handleError.idx needH)
    (hres : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    (hrp : Whir.RingPsiOwnT.specT env p L.ringPsi.idx needS) (hfr : Frobenius8T.specT env p L.frobenius8.idx needF)
    (hpe : Multilinear.PolyEvalOwnT.specT env p L.polyEval.idx needP)
    (hmul : Field.EMulT.specT env p L.mul.idx needU) (s f g : List E) :
    HoldsT env p i need (fun regs m => PreT env regs m ∧ ExtraS env s f g regs m) (TargetPost s f g)
      (Stop := AbortStop) := by
  have hac : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  rv_autoT hp stop [2] with [hL, (by omega : env.stackLimit.toNat + 128 ≤ top.toNat)]
  obtain ⟨⟨hsA, hsLv⟩, ⟨hfl, hfE, hfLv⟩, ⟨hgA, hgLv⟩⟩ := extraS.mp hpre_11
  have hsl := len_of hsA
  have hgn := len_of hgA
  have hsE := hsA.2
  have hgE := hgA.2
  unfold Env.Live at hsLv hfLv hgLv
  simp only [Layouts.E.byteSize] at hsLv hfLv hgLv
  rw [hsl] at hsLv
  rw [hgn] at hgLv
  have hX : True → _ := fun _ => And.intro hsE (And.intro hfE hgE)
  clear hsE hfE hgE hsA hgA hpre_11
  have hn16 : 16 * (regs .x11).toNat < 2 ^ 32 := by
    rcases hpre_6 with h | ⟨h, -⟩
    · omega
    · unfold InWin at h; have := hpre_13.heapEnd_le; omega
  have hs4 : (regs .x11 <<< 4).toNat = 16 * (regs .x11).toNat := shl4 (by omega)
  have hts := fun q => fstartW env p i L hp (q := q) (s := s) (g := g) hpre_7 hfl hsl (by omega)
    (fpassW env p i L hp hL hnF hnP hnU hfr hpe hmul hk hpre_3 hpre_12 hpre_13 hpre_7 hpre_8 _)
  rv_symT hp stop [92, 114] with [hL, (by omega : env.stackLimit.toNat + 128 ≤ top.toNat)] using [hac, hhe, hres]
  all_goals
    have hlim : env.stackLimit.toNat + 128 ≤ top.toNat := by omega
    have hlay := env.layout
    have hge := hpre_13.next_ge
    have bc := (hdr top m).1
    have bp := (hdr top m).2.1
  -- `s` empty: `reserve(0)`'s precondition
  · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    rw [bc, (hdr_stores hlim).1]; exact .inl (by rw [hc]; rfl)
  · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    rw [bc, (hdr_stores hlim).1, hc]; decide
  · refine .inl ?_
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    rw [bc, (hdr_stores hlim).1, hc]; rfl
  · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    rw [bc, (hdr_stores hlim).1, hc]; decide
  -- `s` empty: after the loop
  · have hn0 : (regs .x11).toNat = 0 := by rw [hc]; rfl
    obtain ⟨hM1, hn1, g504, g512⟩ := res_ok (n := (regs .x11).toNat) (m := m) (regs := regs) (ret := ret) hlim
      (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> rv_closeT) hret1_14
      (fun a ha => by
        simp only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, bc, bp] at ha
        exact ha) keep1_1 hret1_25 hret1_15 hret1_16 hret1_17
      (by rw [(hdr_stores hlim).1, (hdr_stores hlim).2.2.1]; omega)
    obtain ⟨hsE, hfE, hgE⟩ := hX trivial
    refine hts 8#64 _ _ ⟨⟨rfl, ?_, ?_, rfl, rfl, hM1, ?_, .inl hn0⟩, elist_entry hM1 hfE (by simpa [hfl]),
      ?_⟩
    all_goals try simp only [Tactic.rf]
    · rw [g504, (hdr_stores hlim).2.1]
    · rw [g512, (hdr_stores hlim).2.2.1, hn0]; rfl
    · have := hM1.next_le
      simp only [BitVec.toNat_ofNat]; omega
    · have : ims s g = [] := List.eq_nil_of_length_eq_zero (by rw [ims, List.length_map, hsl, hn0])
      rw [this]; exact Runtime.EBufW.nil (BitVec.isLt _)
  -- `s` empty: never the images' loop
  · exact absurd hc_1 hc
  all_goals
    have hn0 : (regs .x11).toNat ≠ 0 := fun h => hc_1 (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
    have h18 := hret2_18
    rw [hs4] at h18
    have hn2 := hret2_14.2.1
    have hq := hret2_16
    have hq8 := hret2_17
  -- `s` not empty: `reserve(s.len)`'s precondition
  · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    rw [bc, bp, (hdr_stores hlim).1, (hdr_stores hlim).2.1]
    exact .inr (by unfold Env.Live; rw [(hdr_stores hlim).2.2.2]; omega)
  · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    rw [bc, (hdr_stores hlim).1]; omega
  · refine .inr ?_
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    rw [bc, bp, (hdr_stores hlim).1, (hdr_stores hlim).2.1]
    exact ⟨by omega, by unfold Env.Live; rw [(hdr_stores hlim).2.2.2]; omega, hq8⟩
  · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    rw [bc, (hdr_stores hlim).1]; omega
  -- `s` not empty: never straight after the loop
  · exact absurd hc hc_1
  -- the images' loop
  · obtain ⟨hws, has⟩ := hpre_6.resolve_left hn0
    have hwl := hws.lt
    obtain ⟨hM3, hn3, g504, g512⟩ := res_ok (n := (regs .x11).toNat) (m := m) (regs := regs) (ret := ret) hlim
      (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> rv_closeT) hret3_14
      (fun a ha => by
        simp only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, bc, bp] at ha
        exact ha) keep3_1 hret3_25 hret3_15 hret3_16 hret3_17
      (by rw [(hdr_stores hlim).1, (hdr_stores hlim).2.2.1]; simp)
    have hp0 : m3.getMem (top + 18446744073709551504#64) = r2 .x10 := by rw [g504, (hdr_stores hlim).2.1]
    have hl0 : m3.getMem (top + 18446744073709551512#64) = 0#64 := by rw [g512, (hdr_stores hlim).2.2.1]
    have hnx : (env.next m2).toNat ≤ (env.next m3).toNat := by
      have := hret3_14.1; rw [(hdr_stores hlim).2.2.2] at this; exact this
    obtain ⟨hsE, hfE, hgE⟩ := hX trivial
    refine psiW env p i L hp hL hnS hrp hpre_3 hpre_12 hpre_13 hws has hpre_9 hpre_10 hsl hgn hsLv (by omega) hfl
      (hts _) (regs .x11).toNat _ _
      ⟨⟨⟨rfl, hp0, ?_, rfl, rfl, hM3, ?_, .inr ⟨?_, ?_, hq8⟩⟩, rfl, rfl, rfl, by omega, Nat.le_refl _, ?_, ?_, ?_⟩,
        elist_entry hM3 hsE (by simpa [hsl]), elist_entry hM3 hfE (by simpa [hfl]),
        elist_entry hM3 hgE (by simpa [hgn]), ?_⟩
    all_goals try simp only [Tactic.rf]
    · rw [hl0, BitVec.zero_add]
    · omega
    · have := hret2_14.1; omega
    · omega
    · rw [toNat_add_ofNat (by omega)]
    · have := hws; unfold InWin at this
      rw [BitVec.toNat_add, toNat_add_ofNat (by omega), hs4]; omega
    · rw [hl0, BitVec.zero_shiftLeft, BitVec.zero_add, hp0, toNat_add_ofNat (by omega)]
    · rw [Nat.sub_self, List.take_zero, List.map_nil]; exact Runtime.EBufW.nil (BitVec.isLt _)

/-- **`ring_target` computes `Model.ringTargetRust`**, or ends the run with `a0 = 2`. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needH needR needS needF needP needU : Nat} (hnA : 128 + needA ≤ need) (hnH : 128 + needH ≤ need)
    (hnR : 128 + needR ≤ need) (hnS : 128 + needS ≤ need) (hnF : 128 + needF ≤ need) (hnP : 128 + needP ≤ need)
    (hnU : 128 + needU ≤ need)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA) (hhe : Aborts env p L.handleError.idx needH)
    (hres : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    (hrp : Whir.RingPsiOwnT.specT env p L.ringPsi.idx needS) (hfr : Frobenius8T.specT env p L.frobenius8.idx needF)
    (hpe : Multilinear.PolyEvalOwnT.specT env p L.polyEval.idx needP) (hmul : Field.EMulT.specT env p L.mul.idx needU) :
    FnT env p i need := fun s f g =>
  Isa.TContract.mono (total_raw env p i L hp hL hnA hnH hnR hnS hnF hnP hnU hal hhe hres hrp hfr hpe hmul s f g)
    (fun _ _ _ _ ⟨⟨h1, h2, h3, h4, hP, h5⟩, hw⟩ => ⟨⟨h1, h2, h3, h4, ⟨hP.1, extraS.mpr hP.2⟩, h5⟩, hw⟩)
    (fun _ _ _ _ _ _ _ h => h)
    fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.Whir.RingTargetW

/-- info: 'Rv64mc.Proof.Whir.RingTargetW.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.RingTargetW.total
