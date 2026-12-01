/-
  Rv64mc.Proof.Whir.RingCoefficientsW

  `verifier::ring_switch::ring_coefficients(f, g)` computes `Model.ringCoefficientsRust` (`FnT`): from
  `RingCoefficientsT.PreT` and `RingSwitch.CoefficientsPreAl` (P4's `CoefficientsPreR`, `g` aligned unless empty:
  `Spec/Whir/RingSwitchAl.lean` says why), it ends with `RingCoefficientsT.PostT` and `RingSwitch.CoefficientsPost` (a
  fresh `Vec<E>` of the coefficients), writing at most the slot, or the run ends with `a0 = 2`; and so its windowed
  partial contract (`specW`, by `holds_abort_code`). `RingCoefficientsT.total`'s steps with values: the coefficients
  start empty, the powers a `memcpy` of `g` (`EBufW.of_copy`), allocated after the coefficients' block (`Sep`); then
  the passes (`outerW`, `prodsW`, `frobsW`) and the exit (`fin_okW`).

  ## Main definitions

  * `PreF`, `PostW`, `FnT`, `specW`, `ExtraS`

  ## Main results

  * `ins_kept`, `total_raw`, `total`, `ofT`
-/

import Rv64mc.Proof.Whir.RingCoefficientsW.Outer
import Rv64mc.Proof.Whir.RingCoefficientsW.Fin
import Rv64mc.Proof.Whir.InducedWeightW.Inv
import Rv64mc.Spec.Whir.RingSwitchAl
import Rv64mc.Proof.Whir.RingTargetW

namespace Rv64mc.Proof.Whir.RingCoefficientsW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Whir LeanVM.Parameters
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Whir.RingCoefficientsT (PreT PostT hdr hdr_stores shl4)
open Rv64mc.Spec.Whir.RingSwitch (CoefficientsPreAl CoefficientsPost FAt)
open Rv64mc.Spec.Whir.RingWeight (ESlice)
open Rv64mc.Spec.Transcript (HeapKept)
open Rv64mc.Gen.Verifier.RingSwitch.RingCoefficients (Link tmpl)

/-- The precondition: `RingCoefficientsT.PreT` and `RingSwitch.CoefficientsPreAl`. -/
def PreF (env : Env) (f g : List E) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ CoefficientsPreAl env f g regs m

/-- The postcondition: `RingCoefficientsT.PostT` and `RingSwitch.CoefficientsPost`. -/
def PostW (env : Env) (f g : List E) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ CoefficientsPost env f g regs m r' m'

/-- **`ring_coefficients`' functional total contract.** -/
def FnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ f g, HoldsT env p i need (PreF env f g) (PostW env f g) (SretOut Layouts.Vec.byteSize) (Stop := AbortStop)

/-- **`ring_coefficients`' windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ f g, HoldsW env p i need (PreF env f g) (PostW env f g) (SretOut Layouts.Vec.byteSize)

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnT env p i need) : specW env p i need :=
  fun f g => (h f g).holds_abort_code

/-- **`Ins` read through what keeps the heap below the entry's `NEXT`.** -/
theorem ins_kept {env : Env} {regs : Reg → Word} {f g : List E} {m M : MachineState} (h : Ins regs f g m)
    (hk : HeapKept env m M) (hfl : f.length = 8) (hgn : g.length = (regs .x13).toNat)
    (hfm : (regs .x11).toNat + 128 ≤ (env.next m).toNat)
    (hgm : (regs .x12).toNat + 16 * (regs .x13).toNat ≤ (env.next m).toNat) : Ins regs f g M :=
  ⟨h.1.keep (hk.keeps (by unfold Env.Live; simp only [Layouts.E.byteSize, List.length_map, hfl]; omega)),
    h.2.keep (hk.keeps (by unfold Env.Live; simp only [Layouts.E.byteSize, List.length_map, hgn]; omega))⟩

/-- **`HeapKept` across a callee writing nothing below the entry's `NEXT`.** -/
theorem heapKept_frame {env : Env} {m M M' : MachineState} {t : Word} {out : Word → Prop} (hk : HeapKept env m M)
    (hf : env.Frame t out M M') (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hout : ∀ b, out b → (env.next m).toNat ≤ b.toNat) : HeapKept env m M' :=
  ⟨Nat.le_trans hk.1 hf.1, fun b hb => (hf.getMem_below_next hnx (by have := hk.1; omega)
    fun ho => absurd (hout b ho) (by omega)).trans (hk.2 b hb)⟩

/-- `CoefficientsPreAl`, sealed so that the executor keeps it as one hypothesis. -/
@[irreducible] def ExtraS (env : Env) (f g : List E) (regs : Reg → Word) (m : MachineState) : Prop :=
  CoefficientsPreAl env f g regs m

theorem extraS {env : Env} {f g : List E} {regs : Reg → Word} {m : MachineState} :
    ExtraS env f g regs m ↔ CoefficientsPreAl env f g regs m := by
  unfold ExtraS; rfl

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

-- Raised: `RingCoefficientsT.total`'s run with the values' bookkeeping added exceeds the default budget.
set_option maxHeartbeats 400000 in
set_option rv_sym.heap true in
/-- The steps, over `PreT` and `ExtraS`. -/
theorem total_raw (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needR needA needH needU needF needM : Nat} (hnR : 144 + needR ≤ need)
    (hnA : 144 + needA ≤ need) (hnH : 144 + needH ≤ need) (hnU : 144 + needU ≤ need) (hnF : 144 + needF ≤ need)
    (hnM : 144 + needM ≤ need)
    (hres : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hhe : Aborts env p L.handleError.idx needH) (hmul : Field.EMulT.specT env p L.mul.idx needU)
    (hfr : Frobenius8T.specT env p L.frobenius8.idx needF)
    (hcp : Runtime.MemcpyT.MemcpySpecT env p L.memcpy.idx needM) (f g : List E) :
    HoldsT env p i need (fun regs m => PreT env regs m ∧ ExtraS env f g regs m) (PostW env f g)
      (SretOut Layouts.Vec.byteSize) (Stop := AbortStop) := by
  have hac : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  rv_autoT hp stop [2] with [hL, (by omega : env.stackLimit.toNat + 144 ≤ top.toNat)]
  obtain ⟨⟨-, ⟨hfl, hfE, hfLv⟩, ⟨hgA, hgLv⟩⟩, hga⟩ := extraS.mp hpre_13
  have hgn := RingTargetW.len_of hgA
  have hgE := hgA.2
  unfold Env.Live at hfLv hgLv
  simp only [Layouts.E.byteSize] at hfLv hgLv
  rw [hgn] at hgLv
  have hIn0 : Ins regs f g m := ⟨hfE, hgE⟩
  have hX : True → _ := fun _ => hIn0
  clear hfE hgE hIn0 hpre_13
  have hn16 : 16 * (regs .x13).toNat < 2 ^ 32 := by
    rcases hpre_12 with h | ⟨h, -⟩
    · omega
    · unfold InWin at h; have := hpre_15.heapEnd_le; omega
  have hfin := fin_okW env p i L hp (by omega) hk hpre_3 hpre_14 hpre_15 hpre_6 hpre_7 (hpre_2 ▸ ⟨hpre_8, hpre_9⟩)
    hfl hgn
  have hout := fun q => outerW env p i L hp hL hnR hres hstop hpre_3 hpre_14 hpre_15 (q := q) hn16 hpre_10 hpre_11
    hfl hgn (by omega) hgLv hfin
    fun k hl => prodsW env p i L hp hL hnU hmul hpre_3 hpre_14 hpre_15 hn16 hfl hgn (by omega) hgLv
      (frobsW env p i L hp hL hnF hfr hpre_3 hpre_14 hpre_15 hn16 hfl hgn (by omega) hgLv hfin hl)
  clear hfin
  rv_symT hp stop [96] with [hL, (by omega : env.stackLimit.toNat + 144 ≤ top.toNat)] using [hac, hhe, hcp]
  all_goals
    have hlim : env.stackLimit.toNat + 144 ≤ top.toNat := by omega
    have hs4 : (regs .x13 <<< 4).toNat = 16 * (regs .x13).toNat := shl4 (by omega)
    have hlay := env.layout
    have hn1 := hret1_14.1
    have hn1' := hret1_14.2.1
    have hge := hpre_15.next_ge
  -- `g` empty: `powers` dangling
  · have h0 : (regs .x13).toNat = 0 := by have := congrArg BitVec.toNat hc; simpa using this
    refine hout 8#64 8 _ _ ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, .inl h0,
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_,
      .inl h0, ?_, ?_⟩
    all_goals try rv_closeT
    · obtain ⟨r488, r496, rn⟩ := hdr_stores (c := 64#64) (q := r1 .x10) (s := regs .x10) (X := m1) hlim
      rw [r488, r496, rn]
      have := hret1_18
      simp only [BitVec.toNat_ofNat] at this ⊢
      omega
    · have hIn0 := hX trivial
      repeat (first
        | refine RingTargetW.elist_store ?_ (by rw [List.length_map, hfl]; tn)
        | refine RingTargetW.elist_call ?_ hret1_14 ?_ ?_)
      all_goals first
        | exact hIn0.1
        | (simp (disch := tn) only [Env.next_setMem_stack, List.length_map, hfl]; omega)
    · exact Runtime.EBufW.nil (BitVec.isLt _)
    · rw [show (cacc f g (8 - 8)).2 = [] from List.eq_nil_of_length_eq_zero (by rw [length_cacc2]; omega)]
      exact Runtime.EBufW.nil (BitVec.isLt _)
  all_goals
    have hn0 : (regs .x13).toNat ≠ 0 := fun h => ‹¬ regs .x13 = 0#64› (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
    obtain ⟨hg, hgo, hgl⟩ := hpre_12.resolve_left hn0
    have hgw := hg.lt
    rw [hpre_2] at hgo
  -- `alloc`'s and `memcpy`'s preconditions
  · rw [hs4]; omega
  · intro _ b h1 h2
    unfold InRange at h1 h2
    rw [hs4] at h1 h2
    have h3 := hret3_14.2.1
    have h16 := hret3_16
    have h18 := hret3_18
    rw [hs4] at h18
    omega
  · have h3 := hret3_14.2.1
    have h16 := hret3_16
    have h18 := hret3_18
    rw [hs4] at h18 ⊢
    refine .inr ⟨.inl ⟨by omega, by omega⟩, .inl (by omega), hg.inWindow hpre_15, ?_⟩
    rcases hgo with h | h
    · exact .inl (by omega)
    · have e472 : (top + 18446744073709551472#64).toNat = top.toNat - 144 := by tn
      exact .inr (by omega)
  -- `powers` copied from `g`
  · have e472 : (top + 18446744073709551472#64).toNat = top.toNat - 144 := by tn
    have h3 := hret3_14.2.1
    have h18 := hret3_18
    rw [hs4] at h18
    have rd5 : ∀ c : Word, top.toNat - 144 ≤ (top + c).toNat → m5.getMem (top + c) = m3.getMem (top + c) :=
      fun c h => keep5_1 _ (Tactic.le_of_toNat (by omega)) fun ho => by
        simp only [CopyOut, DwordsOf, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at ho
        rw [toNat_alignToDword, hs4] at ho
        omega
    -- the heap below the entry's `NEXT` kept to `memcpy`'s call and after it
    have hnm1 : (env.next m).toNat ≤ (env.next m1).toNat := by
      have := hret1_14.1; simp (disch := tn) only [Env.next_setMem_stack] at this; exact this
    have hk3 : HeapKept env m m3 := by
      repeat (first
        | exact Proof.Transcript.heapKept_refl
        | refine InducedWeightW.heapKept_stores ?_ (by tn) hpre_5
        | refine heapKept_frame ?_ hret3_14 ?_ fun _ h => h.elim
        | refine heapKept_frame ?_ hret1_14 ?_ fun _ h => h.elim)
      all_goals simp (disch := tn) only [Env.next_setMem_stack]; omega
    have hk5 : HeapKept env m m5 := heapKept_frame hk3 hret5_14 hret3_14.2.1 fun b ho => by
      simp only [CopyOut, DwordsOf, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at ho
      rw [toNat_alignToDword, hs4] at ho
      have := hret3_16; have := hret3_17
      omega
    have hIn0 := hX trivial
    have hga' : (regs .x12).toNat % 8 = 0 := hga.resolve_left (by omega)
    have kh : ∀ c : Word, top.toNat - 144 ≤ (top + c).toNat → m3.getMem (top + c) =
        ((((m1.setMem (top + 18446744073709551488#64) 64#64).setMem (top + 18446744073709551496#64)
          (r1 .x10)).setMem (top + 18446744073709551504#64) 0#64).setMem (top + 18446744073709551480#64)
          (regs .x10)).getMem (top + c) := fun c h => keep3_1 _ (Tactic.le_of_toNat (by omega))
    obtain ⟨r488, r496, -⟩ := hdr_stores (c := 64#64) (q := r1 .x10) (s := regs .x10) (X := m1) hlim
    have F1 : Ins regs f g m5 := ins_kept hIn0 hk5 hfl hgn (by omega) hgLv
    have F2 : (cptr top m5).toNat + 16 * (m5.getMem (top + 18446744073709551488#64)).toNat ≤ (r3 .x10).toNat := by
      unfold cptr
      rw [rd5 _ (by tn), rd5 _ (by tn), kh _ (by tn), kh _ (by tn), r488, r496]
      have := hret1_18; simp only [BitVec.toNat_ofNat] at this ⊢
      omega
    have F4 : EListAt m5 (r3 .x10) ((cacc f g (8 - 8)).2.map Model.limbs) := by
      have hgE3 := (ins_kept hIn0 hk3 hfl hgn (by omega) hgLv).2
      have hcl : (List.map Model.limbs g).length = (regs .x13).toNat := by rw [List.length_map, hgn]
      change EListAt m5 (r3 .x10) (g.map Model.limbs)
      refine Runtime.EBufW.of_copy hgE3 hret3_17 hga' (by rw [hcl]; have := hret3_14.2.1; omega) fun k hk => ?_
      rw [hcl] at hk
      exact hret5_17 k (by rw [hs4]; omega)
    have hY : True → _ := fun _ => And.intro F1 (And.intro F2 F4)
    clear F1 F2 F4 kh hk3 hk5 hIn0 r488 r496
    refine hout (r3 .x10) 8 _ _ ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, .inr ⟨?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_,
      ?_⟩
    all_goals try simp (disch := (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)) only [rd5]
    all_goals try rv_closeT
    all_goals try simp only [Tactic.rf]
    · rw [BitVec.toNat_add, hs4]; omega
    · rw [BitVec.toNat_add, BitVec.toNat_add, hs4, BitVec.toNat_ofNat]; omega
    · exact (hY trivial).1
    · exact .inr (.inl (hY trivial).2.1)
    · exact Runtime.EBufW.nil (BitVec.isLt _)
    · exact (hY trivial).2.2

/-- **`ring_coefficients` computes `Model.ringCoefficientsRust`** into a fresh vector, or ends the run with
    `a0 = 2`. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needR needA needH needU needF needM : Nat} (hnR : 144 + needR ≤ need) (hnA : 144 + needA ≤ need)
    (hnH : 144 + needH ≤ need) (hnU : 144 + needU ≤ need) (hnF : 144 + needF ≤ need) (hnM : 144 + needM ≤ need)
    (hres : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hhe : Aborts env p L.handleError.idx needH) (hmul : Field.EMulT.specT env p L.mul.idx needU)
    (hfr : Frobenius8T.specT env p L.frobenius8.idx needF)
    (hcp : Runtime.MemcpyT.MemcpySpecT env p L.memcpy.idx needM) : FnT env p i need := fun f g =>
  Isa.TContract.mono (total_raw env p i L hp hL hnR hnA hnH hnU hnF hnM hres hal hhe hmul hfr hcp f g)
    (fun _ _ _ _ ⟨⟨h1, h2, h3, h4, hP, h5⟩, hw⟩ => ⟨⟨h1, h2, h3, h4, ⟨hP.1, extraS.mpr hP.2⟩, h5⟩, hw⟩)
    (fun _ _ _ _ _ _ _ h => h)
    fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.Whir.RingCoefficientsW

/-- info: 'Rv64mc.Proof.Whir.RingCoefficientsW.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.RingCoefficientsW.total
