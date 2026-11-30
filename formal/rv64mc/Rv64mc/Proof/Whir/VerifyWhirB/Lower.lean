/-
  Rv64mc.Proof.Whir.VerifyWhirB.Lower

  `verify_whir::<verify_stacked_opening::{closure#1}>`'s no-abort precondition at the heap end `NEXT + vwBudget`
  (`preB_lower`, for `HoldsT.within`): every object it names is allocated before the entry or on the stack, so its
  windows hold at the lower heap end; the transcript and its stream, the proof's openings, the root (in a caller's
  frame), the captures, their claims' weights and the scales.

  ## Main definitions

  * `specB`

  ## Main results

  * `capT_lower`, `preB_lower`, `vwBudget_lt`
-/

import Rv64mc.Proof.Whir.VerifyWhirB.Fit
import Rv64mc.Proof.Transcript.MerkleB

namespace Rv64mc.Proof.Whir.VerifyWhirB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.WinB (Placed)

/-- **`verify_whir::<verify_stacked_opening::{closure#1}>` with no abort**: `PreB` to the total postcondition,
    writing at most the transcript and the root besides its stack and its allocations. -/
def specB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (VerifyWhirT.PostT env) VerifyWhirT.Out

variable {env : Env}

/-- **The captures at a heap end no lower than `NEXT`**: their words, the claims' weights and the scales are owned. -/
theorem capT_lower {m : MachineState} {top e hE : Word} (h : VerifyWhirT.CapT env m top e)
    (hlim : env.stackLimit.toNat ≤ top.toNat) (hn : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hge : (env.next m).toNat ≤ hE.toNat) : VerifyWhirT.CapT (env.lowerHeap hE) m top e := by
  obtain ⟨hew, hea, heo, hcl, hsw, hsa, hso, hsl, hss⟩ := h
  exact ⟨Runtime.WinB.InWin.lower hew (Multilinear.OwnSliceB.placed_of_owned heo hlim) hn hge, hea, heo,
    fun j hj => EvaluateBasisB.weightT_lower (hcl j hj) hlim hn hge,
    Runtime.WinB.InWin.lower hsw (Multilinear.OwnSliceB.placed_of_owned hso hlim) hn hge, hsa, hso, hsl,
    Multilinear.OwnSliceB.lower hss hlim hn hge⟩

/-- **`PreB` at the heap end `hE = NEXT + vwBudget`.** -/
theorem preB_lower {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m) (hle : (env.next m).toNat + vwBudget regs m = hE.toNat) :
    PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨hT, hO, htr, hOp, hrw, hra, hro, hA1, hA2, hC, hx, hy⟩, hCB⟩, -⟩, -⟩ := h
  have hf := hCB.fit
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  refine ⟨⟨Transcript.TranscriptOkB.TranscriptAtT.lower hT hO hCB.sp hlim hn hge, hO, htr,
    Transcript.MerkleB.OpeningsT.lower hOp hn hge, Runtime.WinB.InWin.lower hrw (.inr (by omega)) hn hge, hra, hro,
    hA1, hA2, capT_lower hC hlim hn hge, hx, hy⟩, ⟨hCB.sp, hCB.gr, hCB.sc, ?_⟩⟩
  unfold Fits
  rw [Env.lowerHeap_heapEnd hhE]
  exact Nat.le_of_eq hle

/-- **The entry's budget is below `2^23`** with at most `512` stacked claims (`MAX_STACKED_CLAIMS`, which
    `verify_stacked_opening` checks before the call): `vwN_lt` where `whir_queries` answers, else `derive_config`'s
    alone. -/
theorem vwBudget_lt {regs : Reg → Word} {m : MachineState} (hn : nOf regs m ≤ 512) : vwBudget regs m < 2 ^ 23 := by
  unfold vwBudget
  cases hq : Model.whirQueriesRust (LOf regs) (regs .x12).toNat with
  | none =>
    have e : qsOf (LOf regs) (regs .x12).toNat = [] := by simp [qsOf, hq]
    rw [e]
    unfold vwN
    have e2 : ∀ fs : List Nat, levelsN (LOf regs) (nOf regs m) 0 0 fs [] = 0 := fun fs => by
      rcases fs with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp [levelsN]
    rw [e2]
    simp [DeriveConfigB.dcBudget]
  | some qs =>
    obtain ⟨-, -, h1, h2, h3, h4⟩ := DeriveConfigW.of_queries hq
    exact vwN_lt ⟨h1, h2⟩ ⟨h3, h4⟩ hn

end Rv64mc.Proof.Whir.VerifyWhirB
