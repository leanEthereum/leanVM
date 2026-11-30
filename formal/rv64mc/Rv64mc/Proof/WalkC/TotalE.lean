/-
  Rv64mc.Proof.WalkC.TotalE

  **`walk` meets its combined contract given its combined parts** (`totalE`): the prologue to `I14aB` (as
  `WalkB.totalP`'s, `i14aB_entry`), the parts in program order, each handed the entry's `CtxB`, `PreAl` and `CtxF`
  (`P48` to `S4` through `I138D`, `I252D`; `S5` to `I524E`, the column claims' buffer's separation; `S6`, `S7` from
  `I524E` to `I661E`, the iterator's count and the points apart from the stack claims' vector; `S8`, `S9` through
  `I665E`), the exits and the epilogue (`WalkW.ret_okW`, whose postcondition is `FnC`'s).

  ## Main results

  * `totalE`
-/

import Rv64mc.Proof.WalkC.Total
import Rv64mc.Proof.WalkC.S524Defs
import Rv64mc.Proof.WalkC.S8Defs

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Rv64mc.Spec.Runtime Rv64mc.Proof.WalkT
open Rv64mc.Proof.WalkB (CtxB i14aB_entry)
open Rv64mc.Proof.WalkW (InvW ret_okW)
open Rv64mc.Spec.Walk (Execution.PreAl)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

/-- **`walk` meets its combined contract**, given its combined parts over the batch 2 joins (`I524E`, `I661E`). -/
theorem totalE (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 1264 ≤ need)
    (h0 : S0C env p i need) (h1 : S1C env p i need) (h45 : P45C env p i need) (h2 : S2C env p i need)
    (h48 : P48S4C env p i need)
    (h5 : PartC env p i need 570 I285C [(1048, I524E), (384, X192C)])
    (h67 : PartC env p i need 1048 I524E [(1322, I661E), (384, X192C)])
    (h8 : PartC env p i need 1322 I661E [(1330, I665E), (384, X192C)])
    (h9 : PartC env p i need 1330 I665E [(1382, I691C), (384, X192C)])
    (h66 : P66C env p i need) (h10 : S10C env p i need) (e712 : E712C env p i need) (e192 : E192C env p i need)
    (e236 : E236C env p i need) :
    FnC env p i need := by
  intro bc pi pf
  rv_autoT hp stop [28] with [(by omega : env.stackLimit.toNat + 1264 ≤ top.toNat)]
  have hC : Ctx env top regs m := hpre_2 ▸ hpre_6
  have hCB : CtxB env top regs m := hpre_2 ▸ hpre_7
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  have hAl : Execution.PreAl env bc pi pf regs m :=
    ⟨⟨⟨hpre_8, hpre_9⟩, hpre_10, ⟨hpre_11, hpre_12⟩, hpre_13, ⟨hpre_14, hpre_15⟩, hpre_16, ⟨hpre_17, hpre_18⟩,
      hpre_19, hpre_20, hpre_21, hpre_22⟩, hpre_23⟩
  have g201 := ret_okW env p i L hp hk hpre_3 hn hpre_25 hpre_26
  have g236 := e236 bc pi pf hpre_3 hpre_25 hpre_26 hpre_2 hC hCB hAl hpre_24 (goesC1 g201)
  have g192 := e192 bc pi pf hpre_3 hpre_25 hpre_26 hpre_2 hC hCB hAl hpre_24 (goesC1 g236)
  have g712 := e712 bc pi pf hpre_3 hpre_25 hpre_26 hpre_2 hC hCB hAl hpre_24 (goesC1 g192)
  have g702 := h10 bc pi pf hpre_3 hpre_25 hpre_26 hpre_2 hC hCB hAl hpre_24 (goesC1 g712)
  have g691 := h66 bc pi pf hpre_3 hpre_25 hpre_26 hpre_2 hC hCB hAl hpre_24 (goesC2 g702 g712)
  have g665 := h9 bc pi pf hpre_3 hpre_25 hpre_26 hpre_2 hC hCB hAl hpre_24 (goesC2 g691 g192)
  have g661 := h8 bc pi pf hpre_3 hpre_25 hpre_26 hpre_2 hC hCB hAl hpre_24 (goesC2 g665 g192)
  have g524 := h67 bc pi pf hpre_3 hpre_25 hpre_26 hpre_2 hC hCB hAl hpre_24 (goesC2 g661 g192)
  have g285 := h5 bc pi pf hpre_3 hpre_25 hpre_26 hpre_2 hC hCB hAl hpre_24 (goesC2 g524 g192)
  have g129 := h48 bc pi pf hpre_3 hpre_25 hpre_26 hpre_2 hC hCB hAl hpre_24 (goesC3 g285 g236 g192)
  have g85 := h2 bc pi pf hpre_3 hpre_25 hpre_26 hpre_2 hC hCB hAl hpre_24 (goesC2 g129 g236)
  have g73 := h45 bc pi pf hpre_3 hpre_25 hpre_26 hpre_2 hC hCB hAl hpre_24 (goesC2 g85 g201)
  have g23 := h1 bc pi pf hpre_3 hpre_25 hpre_26 hpre_2 hC hCB hAl hpre_24 (goesC2 g73 g201)
  have g14 := h0 bc pi pf hpre_3 hpre_25 hpre_26 hpre_2 hC hCB hAl hpre_24 (goesC1 g23)
  refine g14 _ _ (i14aB_entry hC hCB hlim hpre_25 ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩ ?_ ?_)
  clear g14 g23 g73 g85 g129 g285 g524 g661 g665 g691 g702 g712 g192 g236 g201 h0 h1 h45 h2 h48
    h5 h67 h8 h9 h66 h10 e712 e192 e236 hk hAl
  iterate 3 · rv_closeT
  · simp only [Runtime.SavedT.Saved]
    simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq, and_true]
  · have ht : env.stackLimit.toNat ≤ top.toNat - 1264 := by omega
    simp (disch := (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)) only [Env.next_setMem_stack]
  · intro b hb
    have ht : 1264 ≤ top.toNat := by omega
    simp (disch := first | exact ht | exact hb | decide) only [getMem_setMem_top]

end Rv64mc.Proof.WalkC

/-- info: 'Rv64mc.Proof.WalkC.totalE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.totalE
