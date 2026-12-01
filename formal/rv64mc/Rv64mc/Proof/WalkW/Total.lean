/-
  Rv64mc.Proof.WalkW.Total

  **`walk` meets its functional contract given its functional parts** (`totalF`): `WalkT.total`'s assembly with the
  parts of `Defs.lean` (`S0W` to `S10W`, `P45W`, `P48W`, `P66W`, `E712W`, `E192W`, `E236W`) as hypotheses, each handed
  the entry's `PreAl` and `CtxF`, and the epilogue `ret_okW`.

  ## Main results

  * `goesW1`, `goesW2`, `totalF`
-/

import Rv64mc.Proof.WalkW.Exit
import Rv64mc.Proof.WalkT.Total

namespace Rv64mc.Proof.WalkW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open LeanVM.Protocol.Compile Rv64mc.Proof.WalkT
open Rv64mc.Spec.Walk (Execution.PreAl)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {regs : Reg → Word} {m : MachineState} {bc : Model.BytecodeRust} {pi : List (BitVec 8)}
  {pf : Proof}

/-- One end cut. -/
theorem goesW1 {pa : Nat} {Ia : InvW} (ha : Goes env p i Q ret top rest regs m pa (Ia bc pi pf)) :
    ∀ o ∈ [(pa, Ia)], Goes env p i Q ret top rest regs m o.1 (o.2 bc pi pf) := by
  simpa using ha

/-- Two end cuts. -/
theorem goesW2 {pa pb : Nat} {Ia Ib : InvW} (ha : Goes env p i Q ret top rest regs m pa (Ia bc pi pf))
    (hb : Goes env p i Q ret top rest regs m pb (Ib bc pi pf)) :
    ∀ o ∈ [(pa, Ia), (pb, Ib)], Goes env p i Q ret top rest regs m o.1 (o.2 bc pi pf) := by
  simpa using ⟨ha, hb⟩

/-- **`walk` meets its functional contract**, given its functional parts. -/
theorem totalF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 1264 ≤ need)
    (h0 : S0W env p i need) (h1 : S1W env p i need) (h45 : P45W env p i need) (h2 : S2W env p i need)
    (h48 : P48W env p i need) (h3 : S3W env p i need) (h4 : S4W env p i need) (h5 : S5W env p i need)
    (h6 : S6W env p i need) (h7 : S7W env p i need) (h8 : S8W env p i need) (h9 : S9W env p i need)
    (h66 : P66W env p i need) (h10 : S10W env p i need) (e712 : E712W env p i need) (e192 : E192W env p i need)
    (e236 : E236W env p i need) :
    FnT env p i need := by
  intro bc pi pf
  rv_autoT hp stop [28] with [(by omega : env.stackLimit.toNat + 1264 ≤ top.toNat)]
  have hC : Ctx env top regs m := hpre_2 ▸ hpre_6
  have hAl : Execution.PreAl env bc pi pf regs m :=
    ⟨⟨⟨hpre_7, hpre_8⟩, hpre_9, ⟨hpre_10, hpre_11⟩, hpre_12, ⟨hpre_13, hpre_14⟩, hpre_15, ⟨hpre_16, hpre_17⟩,
      hpre_18, hpre_19, hpre_20, hpre_21⟩, hpre_22⟩
  have g201 := ret_okW env p i L hp hk hpre_3 hn hpre_24 hpre_25
  have g236 := e236 bc pi pf hstop hpre_3 hpre_24 hpre_25 hpre_2 hC hAl hpre_23 (goesW1 g201)
  have g192 := e192 bc pi pf hstop hpre_3 hpre_24 hpre_25 hpre_2 hC hAl hpre_23 (goesW1 g236)
  have g712 := e712 bc pi pf hstop hpre_3 hpre_24 hpre_25 hpre_2 hC hAl hpre_23 (goesW1 g192)
  have g702 := h10 bc pi pf hstop hpre_3 hpre_24 hpre_25 hpre_2 hC hAl hpre_23 (goesW1 g712)
  have g691 := h66 bc pi pf hstop hpre_3 hpre_24 hpre_25 hpre_2 hC hAl hpre_23 (goesW2 g702 g712)
  have g665 := h9 bc pi pf hstop hpre_3 hpre_24 hpre_25 hpre_2 hC hAl hpre_23 (goesW2 g691 g192)
  have g661 := h8 bc pi pf hstop hpre_3 hpre_24 hpre_25 hpre_2 hC hAl hpre_23 (goesW2 g665 g192)
  have g541 := h7 bc pi pf hstop hpre_3 hpre_24 hpre_25 hpre_2 hC hAl hpre_23 (goesW2 g661 g192)
  have g524 := h6 bc pi pf hstop hpre_3 hpre_24 hpre_25 hpre_2 hC hAl hpre_23 (goesW2 g541 g192)
  have g285 := h5 bc pi pf hstop hpre_3 hpre_24 hpre_25 hpre_2 hC hAl hpre_23 (goesW2 g524 g192)
  have g252 := h4 bc pi pf hstop hpre_3 hpre_24 hpre_25 hpre_2 hC hAl hpre_23 (goesW2 g285 g192)
  have g138 := h3 bc pi pf hstop hpre_3 hpre_24 hpre_25 hpre_2 hC hAl hpre_23 (goesW2 g252 g192)
  have g129 := h48 bc pi pf hstop hpre_3 hpre_24 hpre_25 hpre_2 hC hAl hpre_23 (goesW2 g138 g236)
  have g85 := h2 bc pi pf hstop hpre_3 hpre_24 hpre_25 hpre_2 hC hAl hpre_23 (goesW2 g129 g236)
  have g73 := h45 bc pi pf hstop hpre_3 hpre_24 hpre_25 hpre_2 hC hAl hpre_23 (goesW2 g85 g201)
  have g23 := h1 bc pi pf hstop hpre_3 hpre_24 hpre_25 hpre_2 hC hAl hpre_23 (goesW2 g73 g201)
  have g14 := h0 bc pi pf hstop hpre_3 hpre_24 hpre_25 hpre_2 hC hAl hpre_23 (goesW1 g23)
  refine g14 _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩, ?_⟩
  clear g14 g23 g73 g85 g129 g138 g252 g285 g524 g541 g661 g665 g691 g702 g712 g192 g236 g201 h0 h1 h45 h2 h48 h3
    h4 h5 h6 h7 h8 h9 h66 h10 e712 e192 e236 hk hstop hAl
  iterate 3 · rv_closeT
  · simp only [Runtime.SavedT.Saved]
    simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq, and_true]
  · intro b hb
    have ht : 1264 ≤ top.toNat := by omega
    simp (disch := first | exact ht | exact hb | decide) only [getMem_setMem_top]

end Rv64mc.Proof.WalkW

/-- info: 'Rv64mc.Proof.WalkW.totalF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkW.totalF
