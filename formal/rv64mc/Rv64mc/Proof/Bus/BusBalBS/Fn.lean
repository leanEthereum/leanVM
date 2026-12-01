/-
  Rv64mc.Proof.Bus.BusBalBS.Fn

  `verify_bus_balance`'s (index 48) functional contract with no abort and its claims apart from their buffer
  (`FnTS`): `specBS` and the corrected functional `BusBalW.FnTB` under both preconditions (`HoldsT.and_both`). `walk`'s
  functional part around the call (`S4`, `S5`) runs over the no-abort overlay's cuts (track P8's finding F1), so it
  has `BusBalB.PreB` at the call; the result's claims' points apart from their buffer (`PostS`) is what `S5`'s pushes
  into that buffer's spare capacity need to keep the bus claims.

  ## Main definitions

  * `FnTS`

  ## Main results

  * `fnTS`
-/

import Rv64mc.Proof.Bus.BusBalBS.Total
import Rv64mc.Proof.Bus.BusBalW.Defs

namespace Rv64mc.Proof.Bus.BusBalBS

open RiscvZkvm.Rv64 Lprog Lprog.RiscV

/-- **`verify_bus_balance`'s functional contract with no abort, its claims apart from their buffer**: under
    `BusBalB.PreB` and `BusBalW.PreB`, `PostBS` and the functional `BusBalW.PostF`. -/
def FnTS (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ l bc t, HoldsT env p i need (fun regs m => BusBalB.PreB env regs m ∧ BusBalW.PreB env l bc t regs m)
    (fun regs m r' m' => PostBS env regs m r' m' ∧ BusBalW.PostF env l bc t regs m r' m') BusBalT.Out

/-- **`FnTS` from `specBS` and `BusBalW.FnTB`.** -/
theorem fnTS {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (hB : specBS env p i need)
    (hF : BusBalW.FnTB env p i need) : FnTS env p i need :=
  fun l bc t => hB.and_both (hF l bc t)

end Rv64mc.Proof.Bus.BusBalBS

/-- info: 'Rv64mc.Proof.Bus.BusBalBS.fnTS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalBS.fnTS
