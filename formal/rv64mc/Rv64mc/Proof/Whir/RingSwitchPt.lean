/-
  Rv64mc.Proof.Whir.RingSwitchPt

  `ring_switch(point, s, transcript)` moves its point into the weight (`pt`): from `RingSwitchT.PreT`, unless the
  slot's word at `16` is the niche `-1` (`Err`), the weight's point's length (the slot's word at `32`) is the
  argument point's (`a1 + 16`) at the entry (`PtW`), or the run ends with `a0 = 2`. The run is `RingSwitchT`'s, cut
  at the same instructions; only its two ends change: the error (`err_okP`, the fact vacuous) and the stores into the
  slot (`out_okP`, the point's length stored at `32` is the entry's, which `GRegs` holds in `a4`).

  ## Main definitions

  * `PtW`, `PostKP`

  ## Main results

  * `err_okP`, `out_okP`, `keptP`, `pt`
-/

import Rv64mc.Proof.Whir.RingSwitchT

namespace Rv64mc.Proof.Whir.RingSwitchPt

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Transcript
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Whir.RingSwitchT
open Rv64mc.Gen.Verifier.RingSwitch.RingSwitch (Link tmpl)

/-- **The weight's point is the argument's**: unless the slot holds `Err`, the slot's word at `32` (the weight's
    point's length) is the argument point's length (`a1 + 16`) at the entry. -/
def PtW (regs : Reg → Word) (m m' : MachineState) : Prop :=
  m'.getMem (regs .x10 + 16#64) ≠ 18446744073709551615#64 →
    m'.getMem (regs .x10 + 32#64) = m.getMem (regs .x11 + 16#64)

/-- `PtW` as a structure, which the run's side-goal closer leaves whole. -/
structure PtS (regs : Reg → Word) (m m' : MachineState) : Prop where
  get : PtW regs m m'

/-- What the run gives: `PostK` and `PtW`. -/
def PostKP (env : Env) (regs : Reg → Word) (m : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  SpongeT env m' (regs .x14) ∧ OkW env regs m' ∧ PtS regs m m'

set_option rv_sym.heap true in
/-- On `grind_check`'s error (instruction 20): `err_ok`, `PtW` vacuous (`-1` at `16`). -/
theorem err_okP (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostKP env) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 144 ≤ need)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) :
    ∀ R M, BRegs top regs R ∧ R .x12 = 18446744073709551615#64 ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 40, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, h12, hB⟩
  have hM := hB.1
  have hsT := hB.2.1.1
  have hc0 := hM.2.1
  have hn0 := hM.1.1
  rv_introT hR
  rv_introT hM
  have hwS := hC.wS
  have haS := hC.aS
  have hoS := hC.oS
  have hlim : env.stackLimit.toNat + 144 ≤ top.toNat := by omega
  rv_symT hp with [hlim]
  all_goals try exact fun h => absurd h12 h
  all_goals try exact ⟨fun h => absurd (by rw [MachineState.getMem_setMem_eq]; exact h12) h⟩
  all_goals
    have hlS := hwS.lt
    have hw24 : InWin env (regs .x10) 24 := hwS.sub (Nat.le_refl _) (by omega)
    have hap24 : Apart (regs .x10) 24 (regs .x14) Layouts.Transcript.byteSize := by
      have := hC.apST; unfold Apart at this ⊢; omega
    have o : ∀ k : Nat, k < 64 → Out regs m (regs .x10 + BitVec.ofNat 64 k) := fun k hk =>
      Or.inl ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩
    have n : ∀ k : Nat, k < 64 → regs .x10 + BitVec.ofNat 64 k ≠ env.nextAddr := fun k hk => hwS.ne_next_add hk
    have o0 : Out regs m (regs .x10) := Or.inl ⟨Nat.le_refl _, by omega⟩
    have n0 : regs .x10 ≠ env.nextAddr := hwS.ne_next (Nat.le_refl _) (by omega)
  · exact Tactic.frame_out (Tactic.frame_out (Tactic.frame_out hM_1 o0 n0) (o 8 (by omega)) (n 8 (by omega)))
      (o 16 (by omega)) (n 16 (by omega))
  · exact (NextScalarsT.sret_spongeT hw24 hsT hap24 hC.tT.2.1.lt).2.2.1
  · exact (NextScalarsT.sret_spongeT hw24 hsT hap24 hC.tT.2.1.lt).2.2.2

set_option rv_sym.heap true in
/-- The target and the two headers into the slot, the return (instruction 114): `out_ok`, and the point's length
    stored at `32` the entry's (`GRegs`' `a4`). -/
theorem out_okP (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostKP env) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 144 ≤ need)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) :
    ∀ R M, GRegs top regs m M R ∧ BaseM env ret top regs m M ∧ VecT env M (top + 18446744073709551528#64) 16 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 114, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB, hV⟩
  have hM := hB.1
  rv_introT hR
  rv_introT hM
  have hwS := hC.wS
  have haS := hC.aS
  have hoS := hC.oS
  have hlim : env.stackLimit.toNat + 144 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hC (And.intro hB hV))
  clear hC hB hV
  rv_symT hp with [hlim]
  all_goals
    obtain ⟨hC, hB, hV⟩ := hX.down
    have hlS := hwS.lt
    have hlT := hC.tT.2.1.lt
    have e : ∀ k : Nat, k < 64 → (regs .x10 + BitVec.ofNat 64 k).toNat = (regs .x10).toNat + k := fun k hk =>
      toNat_add_ofNat (by omega)
    have o : ∀ k : Nat, k < 64 → Out regs m (regs .x10 + BitVec.ofNat 64 k) := fun k hk =>
      Or.inl ⟨by rw [e k hk]; omega, by rw [e k hk]; omega⟩
    have n : ∀ k : Nat, k < 64 → regs .x10 + BitVec.ofNat 64 k ≠ env.nextAddr := fun k hk => hwS.ne_next_add hk
    have o0 : Out regs m (regs .x10) := Or.inl ⟨Nat.le_refl _, by omega⟩
    have n0 : regs .x10 ≠ env.nextAddr := hwS.ne_next (Nat.le_refl _) (by omega)
    have hso := stores_ok (M := M) (T := regs .x14) (v0 := R .x10) (v1 := R .x11) (v2 := m.getMem (regs .x11))
      (v3 := m.getMem (regs .x11 + 8#64)) (v4 := m.getMem (regs .x11 + 16#64))
      (v5 := M.getMem (top + 18446744073709551528#64)) (v6 := M.getMem (top + 18446744073709551536#64))
      (v7 := M.getMem (top + 18446744073709551544#64)) hwS
    have hsT := hso.1 hB.2.1.1 hC.apST hlT
  · exact Tactic.frame_out (Tactic.frame_out (Tactic.frame_out (Tactic.frame_out (Tactic.frame_out (Tactic.frame_out
      (Tactic.frame_out (Tactic.frame_out hM_1 o0 n0) (o 8 (by omega)) (n 8 (by omega))) (o 16 (by omega))
      (n 16 (by omega))) (o 24 (by omega)) (n 24 (by omega))) (o 32 (by omega)) (n 32 (by omega)))
      (o 40 (by omega)) (n 40 (by omega))) (o 48 (by omega)) (n 48 (by omega))) (o 56 (by omega)) (n 56 (by omega))
  · exact hsT.1
  · exact hsT.2.1
  · exact hsT.2.2.1
  · exact hsT.2.2.2
  · intro _
    have hnS := hso.2.1
    refine ⟨vecT_copy hC.vP (hwS.sub (by have := e 16 (by omega); omega) (by have := e 16 (by omega); omega))
      (by have := e 16 (by omega); omega) hso.2.2.1 hso.2.2.2.1 hso.2.2.2.2.1 (by rw [hnS]; exact hM_1.1),
      vecT_copy hV (hwS.sub (by have := e 40 (by omega); omega) (by have := e 40 (by omega); omega))
      (by have := e 40 (by omega); omega) hso.2.2.2.2.2.1 ?_ ?_ (by rw [hnS])⟩
    · rw [hso.2.2.2.2.2.2.1]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    · rw [hso.2.2.2.2.2.2.2]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  · refine ⟨fun _ => ?_⟩
    have h32 := hso.2.2.2.2.1
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h32
    exact h32

set_option rv_sym.heap true in
/-- **`ring_switch` returns `PostKP`**: `RingSwitchT.kept`'s run with `err_okP` and `out_okP` at its ends. -/
theorem keptP (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needG needS needC needT : Nat} (hnG : 144 + needG ≤ need) (hnS : 144 + needS ≤ need)
    (hnC : 144 + needC ≤ need) (hnT : 144 + needT ≤ need) (hgc : GrindCheckT.specT env p L.grindCheck.idx needG)
    (hsa : SamplesT.specT env p L.samples.idx needS)
    (hrc : RingCoefficientsT.specT env p L.ringCoefficients.idx needC)
    (hrt : RingTargetT.specT env p L.ringTarget.idx needT) :
    HoldsT env p i need (PreT env) (PostKP env) Out (Stop := AbortStop) := by
  rv_autoT hp stop [2] with [hL, (by omega : env.stackLimit.toNat + 144 ≤ top.toNat)]
  have hC : Ctx env top regs m := hpre_2 ▸ ⟨⟨⟨hpre_6, hpre_7, hpre_8, hpre_9⟩, hpre_10, hpre_11, hpre_12, hpre_13,
    hpre_14⟩, ⟨⟨hpre_15, hpre_16⟩, ⟨hpre_17, hpre_18⟩⟩, hpre_19, hpre_20, ⟨hpre_21, hpre_22⟩, hpre_23, hpre_24,
    ⟨hpre_25, ⟨hpre_26, hpre_27, hpre_28, hpre_29⟩, hpre_30⟩, ⟨hpre_31, hpre_32⟩, hpre_33, hpre_34, hpre_35⟩
  clear hpre_6 hpre_7 hpre_8 hpre_9 hpre_10 hpre_11 hpre_12 hpre_13 hpre_14 hpre_15 hpre_16 hpre_17 hpre_18 hpre_19
    hpre_20 hpre_21 hpre_22 hpre_23 hpre_24 hpre_25 hpre_26 hpre_27 hpre_28 hpre_29 hpre_30 hpre_31 hpre_32 hpre_33
    hpre_34 hpre_35
  have hn : 144 ≤ need := by omega
  have hrest := sam_ok env p i L hp hL hnS hsa hstop hpre_3 hpre_36 hpre_37
    (len_ok env p i L hp hpre_3 hn hpre_36 hpre_37
      (rc_ok env p i L hp hL hnC hrc hstop hpre_3 hpre_36 hpre_37
        (rt_ok env p i L hp hL hnT hrt hstop hpre_3 hpre_36 hpre_37 hC
          (fin_ok env p i L hp hpre_3 hn hpre_36 hpre_37 hC (out_okP env p i L hp hk hpre_3 hn hpre_36 hpre_37 hC)))))
  have herr := err_okP env p i L hp hk hpre_3 hn hpre_36 hpre_37 hC
  rv_symT hp stop [32] with [hL, (by omega : env.stackLimit.toNat + 144 ≤ top.toNat)]
  refine mid_ok env p i L hp hL hnG hgc hstop hpre_3 hpre_36 hpre_37 hC herr hrest _ _
    ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  iterate 16 · rv_closeT
  · simp only [Runtime.SavedT.Saved]
    simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq, and_true]
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).1
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.1
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.2

/-- **`ring_switch` moves its point into the weight**: from `PreT`, `PtW`, writing at most `Out`, or the run ends
    with `a0 = 2`; the callees' total contracts as in `RingSwitchT.total`. -/
theorem pt (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needG needS needC needT : Nat} (hnG : 144 + needG ≤ need) (hnS : 144 + needS ≤ need)
    (hnC : 144 + needC ≤ need) (hnT : 144 + needT ≤ need) (hgc : GrindCheckT.specT env p L.grindCheck.idx needG)
    (hsa : SamplesT.specT env p L.samples.idx needS)
    (hrc : RingCoefficientsT.specT env p L.ringCoefficients.idx needC)
    (hrt : RingTargetT.specT env p L.ringTarget.idx needT) :
    HoldsT env p i need (PreT env) (fun regs m _ m' => PtW regs m m') Out (Stop := AbortStop) :=
  Isa.TContract.mono (keptP env p i L hp hL hnG hnS hnC hnT hgc hsa hrc hrt) (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hst', hK⟩, hc⟩ => ⟨⟨ha, hf, hst', hK.2.2.get⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.Whir.RingSwitchPt

/-- info: 'Rv64mc.Proof.Whir.RingSwitchPt.pt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.RingSwitchPt.pt
