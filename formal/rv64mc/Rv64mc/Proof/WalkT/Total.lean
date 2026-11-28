/-
  Rv64mc.Proof.WalkT.Total

  **`walk` is total given its parts** (`total`): the prologue (the frame and the thirteen saved registers), then the
  parts of `Cuts.lean` in program order, each handing its end cuts to the next, and the epilogue (`ret_ok`). The parts
  are hypotheses here; each is proved in its own module against the cut invariants, and the pieces around
  `build_layout` (`P45`), `verify_bus_balance` (`P48`) and `verify_stacked_opening` (`P66`) wait for those
  functions' contracts.

  ## Main results

  * `goes1`, `goes2`, `total`
-/

import Rv64mc.Proof.WalkT.Exit

namespace Rv64mc.Proof.WalkT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {regs : Reg → Word} {m : MachineState}

/-- One end cut. -/
theorem goes1 {pa : Nat} {Ia : Inv} (ha : Goes env p i Q ret top rest regs m pa Ia) :
    ∀ o ∈ [(pa, Ia)], Goes env p i Q ret top rest regs m o.1 o.2 := by
  simpa using ha

/-- Two end cuts. -/
theorem goes2 {pa pb : Nat} {Ia Ib : Inv} (ha : Goes env p i Q ret top rest regs m pa Ia)
    (hb : Goes env p i Q ret top rest regs m pb Ib) :
    ∀ o ∈ [(pa, Ia), (pb, Ib)], Goes env p i Q ret top rest regs m o.1 o.2 := by
  simpa using ⟨ha, hb⟩

/-- **`walk` is total**, given its parts. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 1264 ≤ need)
    (h0 : S0 env p i need) (h1 : S1 env p i need) (h45 : P45 env p i need) (h2 : S2 env p i need)
    (h48 : P48 env p i need) (h3 : S3 env p i need) (h4 : S4 env p i need) (h5 : S5 env p i need)
    (h6 : S6 env p i need) (h7 : S7 env p i need) (h8 : S8 env p i need) (h9 : S9 env p i need)
    (h66 : P66 env p i need) (h10 : S10 env p i need) (e712 : E712 env p i need) (e192 : E192 env p i need)
    (e236 : E236 env p i need) :
    specT env p i need := by
  rv_autoT hp stop [28] with [(by omega : env.stackLimit.toNat + 1264 ≤ top.toNat)]
  have hC : Ctx env top regs m := hpre_2 ▸ hpre_6
  have g201 := ret_ok env p i L hp hk hpre_3 hn hpre_7 hpre_8
  have g236 := e236 hstop hpre_3 hpre_7 hpre_8 hpre_2 hC (goes1 g201)
  have g192 := e192 hstop hpre_3 hpre_7 hpre_8 hpre_2 hC (goes1 g236)
  have g712 := e712 hstop hpre_3 hpre_7 hpre_8 hpre_2 hC (goes1 g192)
  have g702 := h10 hstop hpre_3 hpre_7 hpre_8 hpre_2 hC (goes1 g712)
  have g691 := h66 hstop hpre_3 hpre_7 hpre_8 hpre_2 hC (goes2 g702 g712)
  have g665 := h9 hstop hpre_3 hpre_7 hpre_8 hpre_2 hC (goes2 g691 g192)
  have g661 := h8 hstop hpre_3 hpre_7 hpre_8 hpre_2 hC (goes2 g665 g192)
  have g541 := h7 hstop hpre_3 hpre_7 hpre_8 hpre_2 hC (goes2 g661 g192)
  have g524 := h6 hstop hpre_3 hpre_7 hpre_8 hpre_2 hC (goes2 g541 g192)
  have g285 := h5 hstop hpre_3 hpre_7 hpre_8 hpre_2 hC (goes2 g524 g192)
  have g252 := h4 hstop hpre_3 hpre_7 hpre_8 hpre_2 hC (goes2 g285 g192)
  have g138 := h3 hstop hpre_3 hpre_7 hpre_8 hpre_2 hC (goes2 g252 g192)
  have g129 := h48 hstop hpre_3 hpre_7 hpre_8 hpre_2 hC (goes2 g138 g236)
  have g85 := h2 hstop hpre_3 hpre_7 hpre_8 hpre_2 hC (goes2 g129 g236)
  have g73 := h45 hstop hpre_3 hpre_7 hpre_8 hpre_2 hC (goes2 g85 g201)
  have g23 := h1 hstop hpre_3 hpre_7 hpre_8 hpre_2 hC (goes2 g73 g201)
  have g14 := h0 hstop hpre_3 hpre_7 hpre_8 hpre_2 hC (goes1 g23)
  refine g14 _ _ ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  clear g14 g23 g73 g85 g129 g138 g252 g285 g524 g541 g661 g665 g691 g702 g712 g192 g236 g201 h0 h1 h45 h2 h48 h3
    h4 h5 h6 h7 h8 h9 h66 h10 e712 e192 e236 hk hstop
  iterate 3 · rv_closeT
  · simp only [Runtime.SavedT.Saved]
    simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq, and_true]

end Rv64mc.Proof.WalkT

/-- info: 'Rv64mc.Proof.WalkT.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkT.total
