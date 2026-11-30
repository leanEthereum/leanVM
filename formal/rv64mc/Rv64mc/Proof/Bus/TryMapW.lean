/-
  Rv64mc.Proof.Bus.TryMapW

  `<[usize; 2]>::try_map` with `verify_bus_balance`'s closure `|j| ColumnClaim { point: point.to_vec(), column: j,
  value: values[j] }` builds the two claims `⟨0, pt, vs[0]⟩` and `⟨1, pt, vs[1]⟩` (`FnT`): from `TryMapT.PreT`,
  the point's elements `pt` and the values' `vs`, it ends with `TryMapT.PostT` and `Spec.Transcript.ArrayAt` of
  `Spec.Bus.ColumnClaimAt` of the claims at the result, or the run ends with `a0 = 2`; and so its windowed partial
  contract (`specW`, by `holds_abort_code`). The claims are `claimsOf pt vs`, with `List.getD` as
  `Model.verifyBusBalanceRust` writes them; a return checked `2 ≤ vs.length`.

  The steps are `TryMapT.total`'s, to `PostR` (`TryMapW/Fin`, `TryMapW/Mid`): the entry's part here
  (`total_raw`), the first clone's bytes and the first value's words read through the prologue's saves.
  `post_of` turns `PostR` into the claims (`claim_at`, `EBufW.of_copy`, `EBufW.get0`, `get1`).

  ## Main definitions

  * `claimsOf`, `PreF`, `PostF`, `FnT`, `specW`

  ## Main results

  * `total_raw`, `claim_at`, `post_of`, `total`, `ofT`
-/

import Rv64mc.Proof.Bus.TryMapW.Mid
import Rv64mc.Proof.Runtime.EBufW
import Rv64mc.Spec.Bus.Repr
import Rv64mc.Core.HoldsOfHoldsTStop

namespace Rv64mc.Proof.Bus.TryMapW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Runtime Rv64mc.Proof.Runtime
open Rv64mc.Spec.Transcript (ArrayAt)
open Rv64mc.Spec.Bus (ColumnClaimAt)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT VecT)
open Rv64mc.Proof.Runtime.AllocT (AllocSpecT)
open Rv64mc.Proof.Runtime.MemcpyT (MemcpySpecT)
open Rv64mc.Proof.Bus.TryMapT
open Rv64mc.Gen.Core.Array.ArrUsizeN2.TryMapNeverShortCircuitCH2be087e3 (Link tmpl)

/-- The values' first element is below `NEXT`, past the check that there is one. -/
theorem val0_live {env : Env} {m : MachineState} {C P Lw : Word} (hb : BufT env m C P 16)
    (hl : Lw.toNat ≤ C.toNat) (hi : ¬ Lw = 0#64) : P.toNat + 16 ≤ (env.next m).toNat := by
  have hi' : 1 ≤ Lw.toNat := Nat.pos_of_ne_zero fun h => hi (BitVec.eq_of_toNat_eq (by simpa using h))
  rcases hb with h0 | ⟨-, hlive, -⟩
  · omega
  · unfold Env.Live at hlive; omega

set_option rv_sym.heap true in
/-- The steps, `TryMapT.total`'s, to `PostR`. -/
theorem total_raw (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needM needH needP : Nat} (hnA : 112 + needA ≤ need) (hnM : 112 + needM ≤ need)
    (hnH : 112 + needH ≤ need) (hnP : 112 + needP ≤ need)
    (hal : AllocSpecT env p L.alloc.idx needA) (hcp : MemcpySpecT env p L.memcpy.idx needM)
    (hhe : Aborts env p L.handleError.idx needH) (hpb : Aborts env p L.panicBoundsCheck.idx needP) :
    HoldsT env p i need (PreT env) (PostR env) (fun regs _ => InRange (regs .x10) (2 * Layouts.ColumnClaim.byteSize))
      AbortStop := by
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  rv_autoT hp stop [86, 96] with [hL] using [hal', hcp, hhe, hpb]
  all_goals
    first
    | have hov := Multilinear.SelectorPoint.ovf hc_2
    | have hov := Multilinear.SelectorPoint.ovf hc
    have hlay := env.layout
    have hlim : env.stackLimit.toNat + 112 ≤ top.toNat := by omega
    have hVb : BufT env m (m.getMem (m.getMem (regs .x11 + 24#64)))
        (m.getMem (m.getMem (regs .x11 + 24#64) + 8#64)) 16 := by
      simp only [rvCapAt, rvPtrAt, Layouts.RawVecInner.cap, Layouts.RawVecInner.ptr, BitVec.add_zero] at hpre_18
      exact hpre_18
    have hVl : (m.getMem (m.getMem (regs .x11 + 24#64) + 16#64)).toNat ≤
        (m.getMem (m.getMem (regs .x11 + 24#64))).toNat := by
      rwa [ReserveT.vecLen_eq, ReserveT.vecCap_eq] at hpre_20
    have hVo : (m.getMem (regs .x11 + 24#64)).toNat + 24 ≤ (env.next m).toNat ∨
        top.toNat ≤ (m.getMem (regs .x11 + 24#64)).toNat := by rw [← hpre_2]; exact hpre_21
    have hsv := saved_ok (ret := ret) (regs := regs) hlim hpre_5 hpre_4
    have hown : env.Owned m top (regs .x10) 96 := ⟨by rw [← hpre_2]; exact hpre_6, hpre_7⟩
  -- the first value's words
  · exact (val0_ok hpre_24 hVb hpre_5 hVl hc_1).1.1
  · exact (val0_ok hpre_24 hVb hpre_5 hVl hc_1).1.2
  · exact (val0_ok hpre_24 hVb hpre_5 hVl hc_1).2.1
  · exact (val0_ok hpre_24 hVb hpre_5 hVl hc_1).2.2
  -- no bytes but a point: not reached
  · exfalso; apply hc; apply BitVec.eq_of_toNat_eq
    have := hov.1; rw [hc_3] at this; simp only [BitVec.toNat_ofNat] at this ⊢; omega
  -- no point: the first clone empty
  · refine mid (c1 := 0#64) (q1 := 8#64) (P := m.getMem (m.getMem (regs .x11 + 24#64) + 8#64)) hp hL (by omega)
      hnA hnM hnH hnP hal' hcp hhe hpb hk hstop hpre_3 hpre_5
      hown hpre_8 hpre_9 hpre_24 hpre_23 hov.2 rfl hov.1 hpre_15 hpre_17 hVo hVb hVl hpre_14 ?_ _ _
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun _ _ => rfl) hsv.1 hsv.2.1 hsv.2.2 ?_
    · have hPl := val0_live hVb hVl (by assumption)
      intro _
      simp only [Tactic.rf_get_x22, Tactic.rf_get_x23]
      refine ⟨by trivial, by trivial, by trivial, ?_, ?_⟩
      · rw [show ∀ x : Word, x + BitVec.ofNat 64 (16 * 0) = x from fun x => by simp]
        exact hsv.1.getMem_below_next hpre_5 (by omega) id
      · exact hsv.1.getMem_below_next hpre_5 (by rw [toNat_add_ofNat (by omega)]; omega) id
    · have := hpre_24.next_ge
      intro _
      have h0 : (m.getMem (regs .x11 + 16#64)).toNat = 0 := by rw [hc]; rfl
      exact ⟨Or.inl ⟨h0, rfl⟩, fun _ => by simp only [BitVec.toNat_ofNat]; omega, fun k hk => by omega⟩
  · rw [hov.1]; exact hov.2
  -- bytes but no point: not reached
  · exfalso; apply hc_3; apply BitVec.eq_of_toNat_eq
    rw [hov.1, hc]; rfl
  -- the first clone's copy
  · have hn0 : (m.getMem (regs .x11 + 16#64)).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq (by simpa using h))
    obtain ⟨hS1, hS2, -⟩ := hpre_14.resolve_left hn0
    unfold Env.Live at hS2
    have hE := hpre_24.heapEnd_le
    have hq2 := hret2_16
    have hn2 := hret2_14.2.1
    have hB16 := hov.1
    rv_symT hp stop [96] with [hL] using [hcp]
    · refine Or.inr ⟨Or.inl ⟨by have := hpre_24.next_ge; omega, by omega⟩, Or.inl (by omega),
        inWindow_iff.2 (Or.inl ⟨by omega, by omega⟩), Or.inl (by omega)⟩
    · have hnx1 := hret1_14.1
      have hHS : env.heapEnd.toNat ≤ env.stackLimit.toNat := by omega
      have hD : (r2 .x10).toNat = (r2 .x10).toNat + 16 * 0 := rfl
      have t112 : (top + 18446744073709551504#64).toNat = top.toNat - 112 :=
        CloneT.toNat_add_neg (k := 112) rfl (by omega)
      refine mid (c1 := m.getMem (regs .x11 + 16#64)) (q1 := r2 .x10)
        (P := m.getMem (m.getMem (regs .x11 + 24#64) + 8#64)) hp hL (by omega) hnA hnM hnH hnP hal' hcp hhe
        hpb hk hstop hpre_3 hpre_5 hown hpre_8 hpre_9 hpre_24 hpre_23 hov.2 rfl hov.1 hpre_15 hpre_17 hVo hVb hVl
        hpre_14 ?_ _ m1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_ ?_ hret1_15
        (hret1_19.trans (hret2_19.trans hsv.2.2)) ?_
      · have hPl := val0_live hVb hVl (by assumption)
        intro _
        simp only [Tactic.rf_get_x22, Tactic.rf_get_x23]
        refine ⟨by trivial, by trivial, by trivial, ?_, ?_⟩
        · rw [show ∀ x : Word, x + BitVec.ofNat 64 (16 * 0) = x from fun x => by simp]
          exact hsv.1.getMem_below_next hpre_5 (by omega) id
        · exact hsv.1.getMem_below_next hpre_5 (by rw [toNat_add_ofNat (by omega)]; omega) id
      · intro a ha
        have hlo : env.stackLimit.toNat ≤ a.toNat := by rw [BitVec.le_def, t112] at ha; omega
        rw [keep1_1 a ha fun hb => SpecExtendT.not_slot
          (SpecExtendT.dwords_in (n := (m.getMem (regs .x11 + 16#64) <<< 4).toNat) hret2_17 hD hb) (by omega) hHS hlo,
          keep2_1 a ha]
        rfl
      · refine (Tactic.frame_call hsv.1 hret2_14 (by omega)).trans hret1_14 (by omega) fun b hb => ?_
        obtain ⟨hb1, hb2⟩ :=
          SpecExtendT.dwords_in (n := (m.getMem (regs .x11 + 16#64) <<< 4).toNat) hret2_17 hD hb
        rw [Nat.mul_zero, Nat.add_zero] at hb1 hb2
        rw [hret2_18] at hb2
        exact Or.inr (Or.inl ⟨Nat.le_trans hq2 hb1, Nat.lt_of_lt_of_le hb2 hnx1⟩)
      · have := hpre_24.next_ge
        have hsv' := hsv
        simp only [saved] at hsv'
        have hsn := hsv'.1.1
        intro _
        refine ⟨.inr ⟨rfl, by omega, ⟨hq2, ?_⟩, hret2_17⟩, fun h => absurd h hn0, fun k hk => ?_⟩
        · rw [hB16] at hret2_18
          omega
        · have hs : (m.getMem (regs .x11 + 8#64) + BitVec.ofNat 64 k).toNat = (m.getMem (regs .x11 + 8#64)).toNat + k :=
            toNat_add_ofNat (by omega)
          rw [hret1_17 k (by omega), getByte_below hret2_14 hsv'.1.2.1 (by omega) (fun _ h => h),
            getByte_below hsv'.1 hpre_5 (by omega) (fun _ h => h)]

/-- The two claims `try_map` builds from the point `pt` and the values `vs`, as `verifyBusBalanceRust` does. -/
def claimsOf (pt vs : List E) : List ColumnClaim := [⟨0, pt, vs.getD 0 0⟩, ⟨1, pt, vs.getD 1 0⟩]

/-- The precondition: `PreT`, the point's elements (`f + 8`, `f + 16`) and the values' (the slice of the `Vec<E>`
    at `f + 24`). -/
def PreF (env : Env) (pt vs : List E) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧
    SliceArgs EListAt m (m.getMem (regs .x11 + 8#64)) (m.getMem (regs .x11 + 16#64)) (pt.map Model.limbs) ∧
    SliceArgs EListAt m (m.getMem (m.getMem (regs .x11 + 24#64) + 8#64))
      (m.getMem (m.getMem (regs .x11 + 24#64) + 16#64)) (vs.map Model.limbs)

/-- The postcondition: `PostT` and the two claims at the result. -/
def PostF (env : Env) (pt vs : List E) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ ArrayAt Layouts.ColumnClaim.byteSize (ColumnClaimAt env) m' (regs .x10) (claimsOf pt vs)

/-- **`try_map`'s functional total contract.** -/
def FnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ pt vs, HoldsT env p i need (PreF env pt vs) (PostF env pt vs)
    (fun regs _ => InRange (regs .x10) (2 * Layouts.ColumnClaim.byteSize)) AbortStop

/-- **`try_map`'s windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ pt vs, HoldsW env p i need (PreF env pt vs) (PostF env pt vs)
    (fun regs _ => InRange (regs .x10) (2 * Layouts.ColumnClaim.byteSize))

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnT env p i need) : specW env p i need :=
  fun pt vs => (h pt vs).holds_abort_code

/-- **One claim at `a`**, from `ClaimT`, `ClaimR` and the point's and values' elements. -/
theorem claim_at {env : Env} {m m' : MachineState} {f a : Word} {j : Nat} {pt vs : List E} (hj : j < 2)
    (hbuf : BufT env m (m.getMem (f + 16#64)) (m.getMem (f + 8#64)) 16)
    (hpt : SliceArgs EListAt m (m.getMem (f + 8#64)) (m.getMem (f + 16#64)) (pt.map Model.limbs))
    (hvs : SliceArgs EListAt m (m.getMem (m.getMem (f + 24#64) + 8#64)) (m.getMem (m.getMem (f + 24#64) + 16#64))
      (vs.map Model.limbs))
    (hT : ClaimT env m m' a (m.getMem (f + 16#64)) j) (hR : ClaimR env m m' f a j) :
    ColumnClaimAt env m' a ⟨j, pt, vs.getD j 0⟩ := by
  unfold ClaimR at hR
  obtain ⟨hjl, h0, hb, hv0, hv1⟩ := hR
  obtain ⟨hV, hlen, hfr, hcol⟩ := hT
  obtain ⟨hn, he⟩ := hpt
  obtain ⟨hvn, hve⟩ := hvs
  have hel := he.1
  simp only [List.length_map, Layouts.E.byteSize] at hel
  have hpl : (m.getMem (f + 16#64)).toNat = pt.length := by
    rw [hn, List.length_map, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hvel := hve.1
  simp only [List.length_map, Layouts.E.byteSize] at hvel
  have hvl : (m.getMem (m.getMem (f + 24#64) + 16#64)).toNat = vs.length := by
    rw [hvn, List.length_map, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨-, ⟨-, -, hB, hc63⟩, hle⟩ := hV
  have e0 : a + BitVec.ofNat 64 Layouts.ColumnClaim.point = a := by
    simp only [Layouts.ColumnClaim.point, BitVec.add_zero]
  have hcap : vecCap m' a = m'.getMem (rvCapAt a) := by
    simp only [vecCap, rvCapAt, Layouts.Vec.cap, Layouts.RawVecInner.cap]
  have hptr : vecPtr m' a = m'.getMem (rvPtrAt a) := by
    simp only [vecPtr, rvPtrAt, Layouts.Vec.ptr, Layouts.RawVecInner.ptr]
  have hptr8 : vecPtr m' a = m'.getMem (a + 8#64) := by
    simp only [vecPtr, Layouts.Vec.ptr]
  rw [← hcap, ← hptr] at hB
  rw [← hcap] at hc63
  rw [hlen, hpl] at hle
  rw [← hptr8] at h0 hb
  have hjv : j < vs.length := by omega
  refine ⟨by rw [hcol], by show j < 2 ^ 64; omega, ⟨(vecCap m' a).toNat, ?_⟩, ?_, ?_⟩
  · rw [e0]
    refine ⟨rfl, by simp, by rw [hlen, hn], by simp; omega, by omega, ?_⟩
    rcases Nat.eq_zero_or_pos pt.length with hz | hz
    · rw [List.eq_nil_of_length_eq_zero hz]
      exact EBufW.nil (BitVec.isLt _)
    · rcases hB with hB | ⟨-, hlv, hal⟩
      · omega
      · unfold Env.Live at hlv
        have hs8 := (hbuf.resolve_left (by omega)).2.2
        refine EBufW.of_copy he hal hs8 (by simp only [List.length_map]; omega) fun k hk => hb k ?_
        simp only [List.length_map] at hk
        omega
  · rw [e0]
    unfold Env.Live
    rcases Nat.eq_zero_or_pos pt.length with hz | hz
    · simp only [hz, Nat.mul_zero, Nat.add_zero]
      exact h0 (by omega)
    · rcases hfr with hf | ⟨-, hf⟩
      · omega
      · simp only [Layouts.E.byteSize]; rw [← hpl]; omega
  · have hgd : vs.getD j 0 = vs[j] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjv]
    have hk : j < (vs.map Model.limbs).length := by simpa using hjv
    have g0 := EBufW.get0 hve hk (b := m.getMem (m.getMem (f + 24#64) + 8#64) + BitVec.ofNat 64 (16 * j))
      (toNat_add_ofNat (by omega))
    have g1 := EBufW.get1 hve hk (b := m.getMem (m.getMem (f + 24#64) + 8#64) + BitVec.ofNat 64 (16 * j + 8))
      (by rw [toNat_add_ofNat (by omega)]; omega)
    simp only [List.getElem_map] at g0 g1
    rw [hgd]
    refine ⟨?_, ?_⟩
    · simpa only [Layouts.E.c0, Layouts.ColumnClaim.value, BitVec.ofNat_eq_ofNat, BitVec.add_zero, hv0] using g0
    · rw [BitVec.add_assoc]
      simpa only [Layouts.E.c1, Layouts.ColumnClaim.value, Nat.reduceAdd, BitVec.ofNat_eq_ofNat,
        BitVec.reduceAdd, hv1] using g1

/-- **The two claims at the result**, from what the steps give. -/
theorem post_of {env : Env} {regs r' : Reg → Word} {m m' : MachineState} {pt vs : List E}
    (hpre : PreF env pt vs regs m) (h : PostR env regs m r' m') :
    ArrayAt Layouts.ColumnClaim.byteSize (ColumnClaimAt env) m' (regs .x10) (claimsOf pt vs) := by
  obtain ⟨⟨-, -, -, ⟨-, -, -, hbuf, -⟩⟩, hpt, hvs⟩ := hpre
  obtain ⟨⟨hT0, hT1⟩, hR0, hR1⟩ := h
  intro k hk
  simp only [claimsOf, List.length_cons, List.length_nil] at hk
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · simpa [claimsOf] using claim_at (by decide) hbuf hpt hvs hT0 hR0
  · exact claim_at (by decide) hbuf hpt hvs hT1 hR1

/-- **`try_map` builds the two claims**, from `total_raw` and `post_of`. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needM needH needP : Nat} (hnA : 112 + needA ≤ need) (hnM : 112 + needM ≤ need)
    (hnH : 112 + needH ≤ need) (hnP : 112 + needP ≤ need)
    (hal : AllocSpecT env p L.alloc.idx needA) (hcp : MemcpySpecT env p L.memcpy.idx needM)
    (hhe : Aborts env p L.handleError.idx needH) (hpb : Aborts env p L.panicBoundsCheck.idx needP) :
    FnT env p i need := fun _ _ =>
  Isa.TContract.mono (total_raw env p i L hp hL hnA hnM hnH hnP hal hcp hhe hpb)
    (fun _ _ _ _ ⟨⟨h1, h2, h3, h4, h5, h6⟩, hw⟩ => ⟨⟨h1, h2, h3, h4, h5.1, h6⟩, hw⟩)
    (fun _ _ _ _ _ _ ⟨⟨_, _, _, _, hP, _⟩, _⟩ ⟨⟨ha, hf, hs, hq⟩, hc⟩ =>
      ⟨⟨ha, hf, hs, ⟨hq.1, post_of hP hq⟩⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.Bus.TryMapW

/-- info: 'Rv64mc.Proof.Bus.TryMapW.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TryMapW.total
