/-
  Rv64mc.Proof.Whir.GluedWeightEvaluateB

  `GluedWeight::evaluate(x)` never aborts (`specB`) where an `Ood` weight's point is as long as `x` (`eq_eval`'s
  `assert_eq!`) and, for a `Queries` weight, the heap at entry holds `induced_weight`'s budget at the weight's
  `message_log` and `queries.len()` (`gwBudget`) and the slices are `Placed`: `GluedWeightEvaluateT`'s contract with
  no stopping set, over `induced_weight`'s and `eq_eval`'s no-abort contracts.

  ## Main definitions

  * `iwN`, `gwBudget`, `PreB`, `specB`, `EqW`

  ## Main results

  * `iwBudget_eq`, `total`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Whir.GluedWeightEvaluateT
import Rv64mc.Proof.Whir.InducedWeightB

namespace Rv64mc.Proof.Whir.GluedWeightEvaluateB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Whir
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Proof.Whir.InducedWeightT (SliceN)
open Rv64mc.Proof.Whir.InducedWeightB (iwBudget PlacedS)
open Rv64mc.Proof.Whir.GluedWeightEvaluateT
open Rv64mc.Gen.Verifier.Whir.GluedWeight.Evaluate (Link tmpl)

/-- `induced_weight`'s budget at `message_log = l` and `queries.len() = q`. -/
def iwN (l q : Nat) : Nat :=
  32 * l + 101 + 100 * ((l + 1) * (l + 1)) + 32 * (l + 1) + 78 + q * (8 * (l + 1) + 7)

theorem iwBudget_eq (R : Reg → Word) (M : MachineState) : iwBudget R M = iwN (R .x11).toNat (R .x13).toNat := rfl

/-- `GluedWeight::evaluate`'s heap: none for an `Ood` weight (the niche tag `-1` at `a1`), `induced_weight`'s at the
    weight's `message_log` (`a1 + 48`) and `queries.len()` (`a1 + 16`) for a `Queries` one. -/
def gwBudget (regs : Reg → Word) (m : MachineState) : Nat :=
  if m.getMem (regs .x11) = 18446744073709551615#64 then 0
  else iwN (m.getMem (regs .x11 + 48#64)).toNat (m.getMem (regs .x11 + 16#64)).toNat

/-- The precondition with no abort: `PreT`; an `Ood` weight's point as long as `x`; a `Queries` weight's slices
    `PlacedS`; `Fits`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧
    (m.getMem (regs .x11) = 18446744073709551615#64 → m.getMem (regs .x11 + 24#64) = regs .x13) ∧
    (m.getMem (regs .x11) ≠ 18446744073709551615#64 →
      PlacedS env m (m.getMem (regs .x11 + 8#64)) (m.getMem (regs .x11 + 16#64)) 8 ∧
        PlacedS env m (m.getMem (regs .x11 + 32#64)) (m.getMem (regs .x11 + 40#64)) 16) ∧
    Fits env gwBudget regs m

/-- **`GluedWeight::evaluate` with no abort.** -/
def specB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (fun _ _ _ _ => True) (SretOut Layouts.ResultE.byteSize)

/-- `eq_eval` with no abort on slices of one length (`EqEvalB.safeB`). -/
def EqW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (fun regs m => OwnSlice env m (regs .x2) (regs .x10) (regs .x11).toNat ∧
    OwnSlice env m (regs .x2) (regs .x12) (regs .x13).toNat ∧ regs .x13 = regs .x11) (fun _ _ _ _ => True)

set_option rv_sym.heap true in
/-- **`GluedWeight::evaluate` never aborts**: `eq_eval` on the `Ood` point and `x`, or `induced_weight` under
    `Fits`. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needI needE : Nat} (hnI : needI ≤ need) (hnE : 16 + needE ≤ need)
    (hiw : InducedWeightB.specB env p L.inducedWeight.idx needI) (heq : EqW env p L.eqEval.idx needE) :
    specB env p i need := by
  rv_autoT hp with [hL] using [hiw, heq]
  · have hlay := env.layout
    have h16 : (top + 18446744073709551600#64).toNat = top.toNat - 16 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have h8 : (top + 18446744073709551608#64).toNat = top.toNat - 8 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rcases hpre_15 hc with h0 | ⟨⟨ho1, ho2⟩, hw, ha⟩
    · exact .inl h0
    · refine .inr ⟨⟨?_, ho2⟩, hw, ha⟩
      rw [Tactic.next_setMem (Tactic.ne_of_toNat (by rw [h16]; omega)),
        Tactic.next_setMem (Tactic.ne_of_toNat (by rw [h8]; omega))]
      rw [hpre_2] at ho1
      omega
  · exact (hpre_17 hc).symm
  · exact (hpre_16 hc).1
  · exact (hpre_16 hc).2
  · rw [iwBudget_eq]
    simp only [Tactic.rf]
    have h := hpre_19
    unfold gwBudget at h
    simp only [hc, ↓reduceIte] at h
    exact h
  · exact (hpre_18 hc).1
  · exact (hpre_18 hc).2

variable {env : Env}

/-- `PreB` at the heap end `hE = NEXT + gwBudget`: the slot, the weight and `x` `Owned`, the slices `PlacedS`. -/
theorem preB_lower {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m) (hle : (env.next m).toNat + gwBudget regs m = hE.toNat) :
    PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨hws, has, hos, hww, haw, how, hx, hood, hq⟩, hl, hpl, hf⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  have hpo : ∀ {a : Word} {n : Nat}, env.Owned m (regs .x2) a n → Placed env m a n := fun ho =>
    ho.1.imp id fun h => by rw [ht] at h; omega
  have hown : ∀ {a : Word} {n : Nat}, OwnSlice env m (regs .x2) a n → OwnSlice (env.lowerHeap hE) m (regs .x2) a n :=
    fun ho => ho.imp id fun ⟨h1, h2, h3⟩ => ⟨h1, Runtime.WinB.InWin.lower h2 (hpo h1) hn hge, h3⟩
  have hsl : ∀ {a n : Word} {w : Nat}, SliceN env a n w → PlacedS env m a n w → SliceN (env.lowerHeap hE) a n w :=
    fun hs hp => by
      rcases hs with h0 | ⟨hw, ha⟩
      · exact .inl h0
      rcases hp with h0 | hp
      · exact .inl h0
      · exact .inr ⟨Runtime.WinB.InWin.lower hw hp hn hge, ha⟩
  refine ⟨⟨Runtime.WinB.InWin.lower hws (hpo hos) hn hge, has, hos, Runtime.WinB.InWin.lower hww (hpo how) hn hge,
    haw, how, hown hx, fun h => hown (hood h), fun h => ⟨hsl (hq h).1 (hpl h).1, hsl (hq h).2 (hpl h).2⟩⟩, hl, hpl,
    ?_⟩
  unfold Fits
  rw [Env.lowerHeap_heapEnd hhE]
  exact Nat.le_of_eq hle

/-- **`GluedWeight::evaluate`'s heap use**: `NEXT` at most `gwBudget` higher (`HoldsT.within`). -/
theorem within {p : Lprog (Op Reg) Reg} {i need : Nat} (h : specB env p i need)
    (hl : ∀ hE, specB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreB env)
      (fun regs m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + gwBudget regs m)
      (SretOut Layouts.ResultE.byteSize) :=
  HoldsT.within (Pre := PreB) (B := gwBudget) h hl fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Whir.GluedWeightEvaluateB

/-- info: 'Rv64mc.Proof.Whir.GluedWeightEvaluateB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.GluedWeightEvaluateB.total
