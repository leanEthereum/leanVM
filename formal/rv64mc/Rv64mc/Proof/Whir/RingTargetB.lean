/-
  Rv64mc.Proof.Whir.RingTargetB

  `verifier::ring_switch::ring_target(s, f, g)` never aborts where the heap at entry holds `rtBudget` (`specB`):
  `RingTargetT`'s contract with no stopping set under `PreB`. `images` takes `16 s.len + 7` and its `reserve(s.len)`
  (the room is there) at most its stated `48 s.len + 135`; `alloc` under `Fits` never returns null. Only the entry is
  restated: the images' loop and the passes (`psi`, `fstart`, `fpass`) allocate nothing and are `RingTargetT`'s.

  ## Main definitions

  * `rtBudget`, `PreB`, `specB`

  ## Main results

  * `total`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Whir.RingTargetT
import Rv64mc.Proof.Runtime.AllocB
import Rv64mc.Proof.Runtime.ReserveB
import Rv64mc.Proof.Runtime.WinB

namespace Rv64mc.Proof.Whir.RingTargetB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Whir
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.SavedT (SlotsIn slots_le)
open Rv64mc.Proof.Runtime.AllocB (allocBudget)
open Rv64mc.Proof.Runtime.ReserveB (reserveBudget ReserveSpecBW)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Whir.RingCoefficientsT (shl4)
open Rv64mc.Proof.Whir.RingTargetT
open Rv64mc.Gen.Verifier.RingSwitch.RingTarget (Link tmpl)

/-- `ring_target`'s heap: `images`, `s.len` (`a1`) `E`s, and its `reserve`. -/
def rtBudget (regs : Reg → Word) (_m : MachineState) : Nat := 64 * (regs .x11).toNat + 142

/-- The precondition with no abort: `PreT`, `Fits`, `s` unless empty and `f` `Placed`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Fits env rtBudget regs m ∧
    ((regs .x11).toNat = 0 ∨ Placed env m (regs .x10) (16 * (regs .x11).toNat)) ∧ Placed env m (regs .x12) 128

/-- **`ring_target` with no abort.** -/
def specB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (fun _ _ _ _ => True)

set_option rv_sym.heap true in
/-- **`ring_target` never aborts where the heap holds `rtBudget`**: `images` under `Fits`, `reserve` with its
    heap use, then the images' loop and the passes. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needH needR needS needF needP needU : Nat} (hnA : 128 + needA ≤ need) (hnH : 128 + needH ≤ need)
    (hnR : 128 + needR ≤ need) (hnS : 128 + needS ≤ need) (hnF : 128 + needF ≤ need) (hnP : 128 + needP ≤ need)
    (hnU : 128 + needU ≤ need)
    (hal : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hhe : Aborts env p L.handleError.idx needH) (hres : ReserveSpecBW env 8 16 p L.reserve.idx needR)
    (hrp : Whir.RingPsiT.specT env p L.ringPsi.idx needS) (hfr : Frobenius8T.specT env p L.frobenius8.idx needF)
    (hpe : Multilinear.PolyEvalT.specT env p L.polyEval.idx needP) (hmul : Field.EMulT.specT env p L.mul.idx needU) :
    specB env p i need := by
  rv_autoT hp stop [2] with [hL, (by omega : env.stackLimit.toNat + 128 ≤ top.toNat)]
  have hn16 : 16 * (regs .x11).toNat < 2 ^ 32 := by
    rcases hpre_6 with h | ⟨h, -⟩
    · omega
    · unfold InWin at h; have := hpre_15.heapEnd_le; omega
  have hs4 : (regs .x11 <<< 4).toNat = 16 * (regs .x11).toNat := shl4 (by omega)
  have hts := fun q => fstart env p i L hp (q := q) hpre_7
    (fpass env p i L hp hL hnF hnP hnU hfr hpe hmul hk hpre_3 hpre_14 hpre_15 hpre_7 hpre_8 _)
  rv_symT hp stop [92, 114] with [hL, (by omega : env.stackLimit.toNat + 128 ≤ top.toNat)] using [hal, hhe, hres]
  all_goals
    have hlim : env.stackLimit.toNat + 128 ≤ top.toNat := by omega
    have hlay := env.layout
    have hge := hpre_15.next_ge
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
  · have hf : (env.next m).toNat + rtBudget regs m ≤ env.heapEnd.toNat := hpre_11
    unfold rtBudget at hf
    unfold reserveBudget
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    rw [(hdr top _).2.2.1, (hdr top _).2.2.2.2, (hdr_stores hlim).1, (hdr_stores hlim).2.2.1]
    simp only [BitVec.toNat_ofNat]
    rw [hc]; simp only [BitVec.toNat_ofNat]; omega
  -- `s` empty: after the loop
  · have hn0 : (regs .x11).toNat = 0 := by rw [hc]; rfl
    obtain ⟨hM1, hn1, g504, g512⟩ := res_ok (n := (regs .x11).toNat) (m := m) (regs := regs) (ret := ret) hlim
      (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> rv_closeT) hret1_14
      (fun a ha => by
        simp only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, bc, bp] at ha
        exact ha) keep1_1 hret1_27 hret1_15 hret1_16 hret1_17
      (by rw [(hdr_stores hlim).1, (hdr_stores hlim).2.2.1]; omega)
    refine hts 8#64 _ _ ⟨rfl, ?_, ?_, rfl, rfl, hM1, ?_, .inl hn0⟩
    all_goals try simp only [Tactic.rf]
    · rw [g504, (hdr_stores hlim).2.1]
    · rw [g512, (hdr_stores hlim).2.2.1, hn0]; rfl
    · have := hM1.next_le
      simp only [BitVec.toNat_ofNat]; omega
  -- `s` empty: never the images' loop
  · exact absurd hc_1 hc
  -- `images`' block fits
  · have hf : (env.next m).toNat + rtBudget regs m ≤ env.heapEnd.toNat := hpre_11
    unfold rtBudget at hf
    unfold allocBudget
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, hs4]
    omega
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
  · have hf : (env.next m).toNat + rtBudget regs m ≤ env.heapEnd.toNat := hpre_11
    unfold rtBudget at hf
    unfold reserveBudget
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    rw [(hdr top _).2.2.1, (hdr top _).2.2.2.2, (hdr_stores hlim).1, (hdr_stores hlim).2.2.1]
    simp only [BitVec.toNat_ofNat]
    have h19 := hret2_19
    unfold allocBudget at h19
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, hs4] at h19
    omega
  -- `s` not empty: never straight after the loop
  · exact absurd hc hc_1
  -- the images' loop
  · obtain ⟨hws, has⟩ := hpre_6.resolve_left hn0
    have hwl := hws.lt
    obtain ⟨hM3, hn3, g504, g512⟩ := res_ok (n := (regs .x11).toNat) (m := m) (regs := regs) (ret := ret) hlim
      (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> rv_closeT) hret3_14
      (fun a ha => by
        simp only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, bc, bp] at ha
        exact ha) keep3_1 hret3_27 hret3_15 hret3_16 hret3_17
      (by rw [(hdr_stores hlim).1, (hdr_stores hlim).2.2.1]; simp)
    have hp0 : m3.getMem (top + 18446744073709551504#64) = r2 .x10 := by rw [g504, (hdr_stores hlim).2.1]
    have hl0 : m3.getMem (top + 18446744073709551512#64) = 0#64 := by rw [g512, (hdr_stores hlim).2.2.1]
    have hnx : (env.next m2).toNat ≤ (env.next m3).toNat := by
      have := hret3_14.1; rw [(hdr_stores hlim).2.2.2] at this; exact this
    refine psi env p i L hp hL hnS hrp hpre_3 hpre_14 hpre_15 hws has hpre_9 hpre_10 (hts _) (regs .x11).toNat _ _
      ⟨⟨rfl, hp0, ?_, rfl, rfl, hM3, ?_, .inr ⟨?_, ?_, hq8⟩⟩, rfl, rfl, rfl, by omega, Nat.le_refl _, ?_, ?_, ?_⟩
    all_goals try simp only [Tactic.rf]
    · rw [hl0, BitVec.zero_add]
    · omega
    · have := hret2_14.1; omega
    · omega
    · rw [toNat_add_ofNat (by omega)]
    · have := hws; unfold InWin at this
      rw [BitVec.toNat_add, toNat_add_ofNat (by omega), hs4]; omega
    · rw [hl0, BitVec.zero_shiftLeft, BitVec.zero_add, hp0, toNat_add_ofNat (by omega)]

variable {env : Env}

/-- `PreB` at the heap end `hE = NEXT + rtBudget`: `s` and `f` `Placed`, `g` live. -/
theorem preB_lower {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m) (hle : (env.next m).toNat + rtBudget regs m = hE.toNat) :
    PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨-, hs, -, hn, ⟨⟨hsl, hfw, hfa, hgl, hg⟩, hf, hps, hpf⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  refine ⟨⟨?_, Runtime.WinB.InWin.lower hfw hpf hn hge, hfa, hgl, ?_⟩, ?_, hps, hpf⟩
  · rcases hsl with h0 | ⟨hw, ha⟩
    · exact .inl h0
    rcases hps with h0 | hp'
    · exact .inl h0
    · exact .inr ⟨Runtime.WinB.InWin.lower hw hp' hn hge, ha⟩
  · rcases hg with h0 | ⟨hw, ha⟩
    · exact .inl h0
    · exact .inr ⟨Runtime.WinB.InWin.lower hw (.inl (by unfold Env.Live at hgl; omega)) hn hge, ha⟩
  · unfold Fits
    rw [Env.lowerHeap_heapEnd hhE]
    exact Nat.le_of_eq hle

/-- **`ring_target`'s heap use**: `NEXT` at most `rtBudget` higher (`HoldsT.within`). -/
theorem within {p : Lprog (Op Reg) Reg} {i need : Nat} (h : specB env p i need)
    (hl : ∀ hE, specB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreB env)
      (fun regs m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + rtBudget regs m) :=
  HoldsT.within (Pre := PreB) (B := rtBudget) h hl fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Whir.RingTargetB

/-- info: 'Rv64mc.Proof.Whir.RingTargetB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.RingTargetB.total
