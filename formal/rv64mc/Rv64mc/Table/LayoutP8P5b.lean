/-
  Rv64mc.Table.LayoutP8P5b

  The layout's functional contracts at the image (wave 8, track P5, batch 2): each a total contract whose
  postcondition is the value `Model`'s mirror computes (`…F`), and the windowed partial contract it gives (`…W`).

  `qkeccak_slot` and `is_output_lane` need no new proof: their total contracts (`LayoutLeafT`) already carry the
  class-A partial postcondition (`QkeccakSlot.Post`, `IsOutputLane.Post`), so `HoldsT.of_holds` with the partial
  contracts would add nothing.

  ## Main results

  * `qkeccakSlotF`, `qkeccakSlotW`, `isOutputLaneF`, `isOutputLaneW`, `stackedBlocksF`, `stackedBlocksW`,
    `columnKappasF`, `columnKappasW` (given `TABLE_WIDTHS` in the static data, as `LayoutT5a.columnKappas`),
    `pairF`, `pairW`, `termF`, `termW` (`Form::term`'s total contract already carries `Term.Post`)
-/

import Rv64mc.Table.LayoutLeafT
import Rv64mc.Table.AllocT
import Rv64mc.Table.RuntimeT
import Rv64mc.Core.HoldsOfHoldsTStop
import Rv64mc.Proof.Layout.StackedBlocksW
import Rv64mc.Proof.Layout.ColumnKappasW
import Rv64mc.Table.AllocP8P1
import Rv64mc.Table.LayoutT
import Rv64mc.Table.CopyUseT
import Rv64mc.Table.FlushesT
import Rv64mc.Proof.Layout.PairW
import Rv64mc.Gen.Link.Verifier.Layout

namespace Rv64mc.Table.LayoutP8P5b

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout

variable (env : Env)

/-- `qkeccak_slot` (function 184) returns `Model.qkeccakSlotRust column`, total. -/
theorem qkeccakSlotF :
    HoldsT env (liftProg fns) Idx.Verifier.Layout.QkeccakSlot Needs.Verifier.Layout.QkeccakSlot (fun _ _ => True)
      Spec.Layout.QkeccakSlot.Post :=
  LayoutLeafT.qkeccakSlot env

/-- **Its windowed partial contract.** -/
theorem qkeccakSlotW :
    HoldsW env (liftProg fns) Idx.Verifier.Layout.QkeccakSlot Needs.Verifier.Layout.QkeccakSlot (fun _ _ => True)
      Spec.Layout.QkeccakSlot.Post :=
  (qkeccakSlotF env).holds_stop_code fun _ _ _ _ _ h => h.elim

/-- `is_output_lane` (function 185) returns `Model.isOutputLaneRust column`, total. -/
theorem isOutputLaneF :
    HoldsT env (liftProg fns) Idx.Verifier.Layout.IsOutputLane Needs.Verifier.Layout.IsOutputLane (fun _ _ => True)
      Spec.Layout.IsOutputLane.Post :=
  LayoutLeafT.isOutputLane env

/-- **Its windowed partial contract.** -/
theorem isOutputLaneW :
    HoldsW env (liftProg fns) Idx.Verifier.Layout.IsOutputLane Needs.Verifier.Layout.IsOutputLane (fun _ _ => True)
      Spec.Layout.IsOutputLane.Post :=
  (isOutputLaneF env).holds_stop_code fun _ _ _ _ _ h => h.elim

section
variable (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- `stacked_blocks` (function 186) returns `Model.stackedBlocksRust columns`, total. -/
theorem stackedBlocksF :
    StackedBlocksW.SpecF env (liftProg fns) Idx.Verifier.Layout.StackedBlocks Needs.Verifier.Layout.StackedBlocks :=
  StackedBlocksW.total env _ _ Verifier.Layout.StackedBlocks.link Verifier.Layout.StackedBlocks.tmpl_eq
    Verifier.Layout.StackedBlocks.wf (by decide) (by decide) (by decide) (by decide) (by decide)
    (Table.LayoutLeafT.qkeccakSlot env) (Table.LayoutLeafT.isOutputLane env) (Table.RuntimeT.alloc env hnext hend)
    (Table.AllocT.reserveUsize env hnext hend) (Table.RuntimeT.handleError env)

/-- **Its windowed partial contract.** -/
theorem stackedBlocksW :
    StackedBlocksW.specW env (liftProg fns) Idx.Verifier.Layout.StackedBlocks Needs.Verifier.Layout.StackedBlocks :=
  StackedBlocksW.ofT (stackedBlocksF env hnext hend)

/-- `column_kappas` (function 181) returns `Model.columnKappasRust` of the tables' opcodes, total. -/
theorem columnKappasF (hd : DataRef.InData env [(Verifier.Layout.ColumnKappas.link.d_c48_a47cc263,
      Verifier.Layout.ColumnKappas.d_c48_a47cc263_words)]) :
    ColumnKappasW.SpecF env (liftProg fns) Idx.Verifier.Layout.ColumnKappas Needs.Verifier.Layout.ColumnKappas :=
  ColumnKappasW.total env _ _ Verifier.Layout.ColumnKappas.link Verifier.Layout.ColumnKappas.tmpl_eq
    Verifier.Layout.ColumnKappas.wf hd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (Table.LayoutT.keccakShape env) (Table.RuntimeT.alloc env hnext hend)
    ((Table.AllocT.tryAllocateIn env hnext hend).of_holds (Table.AllocP8P1.tryAllocateIn env hnext hend))
    (Table.AllocT.reserveUsize env hnext hend) (Table.CopyUseT.memcpy env)
    (Table.RuntimeT.handleError env) (Table.RuntimeT.panicNounwindFmt env) (Table.RuntimeT.panicBoundsCheck env)

/-- **Its windowed partial contract.** -/
theorem columnKappasW (hd : DataRef.InData env [(Verifier.Layout.ColumnKappas.link.d_c48_a47cc263,
      Verifier.Layout.ColumnKappas.d_c48_a47cc263_words)]) :
    ColumnKappasW.specW env (liftProg fns) Idx.Verifier.Layout.ColumnKappas Needs.Verifier.Layout.ColumnKappas :=
  ColumnKappasW.ofT (columnKappasF env hnext hend hd)

/-- `Flushes::pair` (function 200) returns `Model.FlushesRust.pair`, total. -/
theorem pairF :
    PairW.SpecF env (liftProg fns) Idx.Verifier.Layout.Flushes.Pair Needs.Verifier.Layout.Flushes.Pair :=
  PairW.SpecF.of_pairT (Table.FlushesT.pair env hnext hend)

/-- **Its windowed partial contract.** -/
theorem pairW :
    PairW.specW env (liftProg fns) Idx.Verifier.Layout.Flushes.Pair Needs.Verifier.Layout.Flushes.Pair :=
  PairW.ofT (pairF env hnext hend)

/-- `Form::term` (function 167) returns the one-term `Form` (`Spec.Layout.Term.Post`), total. -/
theorem termF : Proof.Layout.TermT.specT env (liftProg fns) Idx.Verifier.Layout.Form.Term :=
  Table.LayoutT.term env hnext hend

/-- **Its windowed partial contract**, with only `env`'s facts (`Table/Layout.term` takes `alloc`'s and the panic's
    partial contracts). -/
theorem termW (ms : List Nat) (c : LeanVM.Parameters.E) (lo q : Word) (cap : Nat) :
    HoldsW env (liftProg fns) Idx.Verifier.Layout.Form.Term Spec.Layout.Term.need
      (fun regs m => Spec.Layout.Term.Pre env ms c lo q cap regs m ∧ Proof.Layout.TermT.TermWin env regs m)
      (Spec.Layout.Term.Post env ms c lo) Spec.Layout.Term.Out :=
  (termF env hnext hend ms c lo q cap).holds_abort_code

end

end Rv64mc.Table.LayoutP8P5b

/-- info: 'Rv64mc.Table.LayoutP8P5b.qkeccakSlotF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5b.qkeccakSlotF

/-- info: 'Rv64mc.Table.LayoutP8P5b.qkeccakSlotW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5b.qkeccakSlotW

/-- info: 'Rv64mc.Table.LayoutP8P5b.isOutputLaneF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5b.isOutputLaneF

/-- info: 'Rv64mc.Table.LayoutP8P5b.isOutputLaneW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5b.isOutputLaneW

/-- info: 'Rv64mc.Table.LayoutP8P5b.stackedBlocksF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5b.stackedBlocksF

/-- info: 'Rv64mc.Table.LayoutP8P5b.stackedBlocksW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5b.stackedBlocksW

/-- info: 'Rv64mc.Table.LayoutP8P5b.columnKappasF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5b.columnKappasF

/-- info: 'Rv64mc.Table.LayoutP8P5b.columnKappasW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5b.columnKappasW

/-- info: 'Rv64mc.Table.LayoutP8P5b.pairF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5b.pairF

/-- info: 'Rv64mc.Table.LayoutP8P5b.pairW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5b.pairW

/-- info: 'Rv64mc.Table.LayoutP8P5b.termF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5b.termF

/-- info: 'Rv64mc.Table.LayoutP8P5b.termW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5b.termW
