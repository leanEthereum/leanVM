/-
  Rv64mc.Table.BusT7c2

  Wave 7, track T3, batch 2's total contracts at the image (`liftProg Gen.fns`): `Table::constraints`' second contract
  (`ConstraintsOwnT.SpecT`, over `jump_constraints`' total theorem) and `bus::table_sumcheck` (`TableSumcheckT.specT`),
  each at its index with the generated link, the stack `Gen.Needs` gives and its callees' total theorems. Left as
  hypotheses, environment facts: the allocator's two (`NEXT`'s data reference and the heap's end), `keccak_f`'s
  constant tables (`HashT.KeccakTables`), the carry-less multiplication table (`FieldT.ClmulTable`), the
  `Option<E>` element `vec![None; n]` copies, the constraint counts' table that `Table::n_constraints` reads, and the
  widths' table that `table_sumcheck` reads.

  ## Main results

  * `constraintsOwn`, `tableSumcheck`
-/

import Rv64mc.Table.TranscriptT7b
import Rv64mc.Table.VecT2
import Rv64mc.Table.AllocT
import Rv64mc.Table.CopyUseT
import Rv64mc.Table.LayoutT
import Rv64mc.Table.LayoutT2
import Rv64mc.Table.DotT2
import Rv64mc.Table.FormT7c
import Rv64mc.Proof.Bus.TableSumcheckT
import Rv64mc.Gen.Link.Verifier.Bus

namespace Rv64mc.Table.BusT7c2

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- **`Table::constraints`' second contract at the image** (function 145): the empty result's pointer `8`. -/
theorem constraintsOwn (hc : FieldT.ClmulTable env) :
    Layout.ConstraintsOwnT.SpecT env (liftProg fns) Idx.Verifier.Layout.Table.Constraints
      Needs.Verifier.Layout.Table.Constraints :=
  Layout.ConstraintsOwnT.total env _ _ Verifier.Layout.Table.Constraints.link
    Verifier.Layout.Table.Constraints.tmpl_eq Verifier.Layout.Table.Constraints.wf
    ((LayoutT2.jumpConstraints env hnext hend hc).mono_need (by decide))

/-- **`bus::table_sumcheck` at the image** (function 54). -/
theorem tableSumcheck (hk : HashT.KeccakTables env) (hc : FieldT.ClmulTable env)
    (hopt : DataRef.InData env [(Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal.link.d_c8_d6dfd6bc,
      Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal.d_c8_d6dfd6bc_words)])
    (hnc : DataRef.InData env [(Verifier.Layout.Table.NConstraints.link.d_c48_401b839e,
      Verifier.Layout.Table.NConstraints.d_c48_401b839e_words)])
    (hw : DataRef.InData env [(Verifier.Bus.TableSumcheck.link.d_c48_a47cc263,
      Verifier.Bus.TableSumcheck.d_c48_a47cc263_words)]) :
    Bus.TableSumcheckT.specT env (liftProg fns) Idx.Verifier.Bus.TableSumcheck Needs.Verifier.Bus.TableSumcheck :=
  Bus.TableSumcheckT.total env _ _ _ Verifier.Bus.TableSumcheck.tmpl_eq Verifier.Bus.TableSumcheck.wf hw
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (VecT2.fromElemOptionE env hnext hend hopt) (TranscriptT7b.sumcheck env hnext hend hk hc)
    (RuntimeT.alloc env hnext hend) (AllocT.reserveE env hnext hend) (RuntimeT.handleError env)
    (VecT2.fromElemE env hnext hend) (FieldT.eMul env hc) (RuntimeT.panicBoundsCheck env) (CopyUseT.memcpy env)
    (TranscriptT4.nextScalars env hk hnext hend) (RuntimeT.sliceIndexFail env) (LayoutT.nConstraints env hnc)
    (constraintsOwn env hnext hend hc) (DotT2.dotOwn env hc) (FormT7c.formEvaluate env hc)

end Rv64mc.Table.BusT7c2

/-- info: 'Rv64mc.Table.BusT7c2.constraintsOwn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BusT7c2.constraintsOwn

/-- info: 'Rv64mc.Table.BusT7c2.tableSumcheck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BusT7c2.tableSumcheck
