/-
  Rv64mc.Proof.WalkC.Total

  The end cuts of `walk`'s combined parts as `PartC` hypotheses (`goesC1`, `goesC2`, `goesC3`), which the assembly
  `TotalE.totalE` composes.

  ## Main results

  * `goesC1`, `goesC2`, `goesC3`
-/

import Rv64mc.Proof.WalkC.S6Defs
import Rv64mc.Proof.WalkC.S9Defs
import Rv64mc.Proof.WalkC.P48S4
import Rv64mc.Proof.WalkB.Total
import Rv64mc.Proof.WalkW.Exit

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Rv64mc.Spec.Runtime Rv64mc.Proof.WalkT
open Rv64mc.Proof.WalkB (CtxB i14aB_entry)
open Rv64mc.Proof.WalkW (InvW ret_okW)
open Rv64mc.Spec.Walk (Execution.PreAl)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {regs : Reg → Word} {m : MachineState} {bc : Model.BytecodeRust} {pi : List (BitVec 8)}
  {pf : Proof}

/-- One end cut. -/
theorem goesC1 {pa : Nat} {Ia : InvW} (ha : Goes env p i Q ret top rest regs m pa (Ia bc pi pf)) :
    ∀ o ∈ [(pa, Ia)], Goes env p i Q ret top rest regs m o.1 (o.2 bc pi pf) := by
  simpa using ha

/-- Two end cuts. -/
theorem goesC2 {pa pb : Nat} {Ia Ib : InvW} (ha : Goes env p i Q ret top rest regs m pa (Ia bc pi pf))
    (hb : Goes env p i Q ret top rest regs m pb (Ib bc pi pf)) :
    ∀ o ∈ [(pa, Ia), (pb, Ib)], Goes env p i Q ret top rest regs m o.1 (o.2 bc pi pf) := by
  simpa using ⟨ha, hb⟩

/-- Three end cuts. -/
theorem goesC3 {pa pb pc : Nat} {Ia Ib Ic : InvW} (ha : Goes env p i Q ret top rest regs m pa (Ia bc pi pf))
    (hb : Goes env p i Q ret top rest regs m pb (Ib bc pi pf))
    (hc : Goes env p i Q ret top rest regs m pc (Ic bc pi pf)) :
    ∀ o ∈ [(pa, Ia), (pb, Ib), (pc, Ic)], Goes env p i Q ret top rest regs m o.1 (o.2 bc pi pf) := by
  simpa using ⟨ha, hb, hc⟩

end Rv64mc.Proof.WalkC
