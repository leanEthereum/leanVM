/-
  Rv64mc.Table.BusP8P6f

  `table_sumcheck` (function 54) at the image: the corrected functional total contract (`TableSumcheckW.FnTB`:
  `PreR` with the `usize` bounds, to the mirror's `tableSumcheckRust`, two-sided) and its windowed form, over the
  callees' functional `Table` theorems. The hypotheses are `BusT7c2.tableSumcheck`'s: the allocator's facts, the
  keccak and clmul tables, the static words of `vec![None; n]`'s element, `n_constraints`' table and the widths table.

  ## Main results

  * `tableSumcheckF`, `tableSumcheckW`
-/

import Rv64mc.Table.BusT7c2
import Rv64mc.Table.RuntimeP8P6f
import Rv64mc.Table.TranscriptP8P3m
import Rv64mc.Table.TranscriptP8P2h
import Rv64mc.Table.FieldP8P3k
import Rv64mc.Table.LayoutP8P5
import Rv64mc.Table.MultilinearP8P6f
import Rv64mc.Proof.Bus.TableSumcheckW

namespace Rv64mc.Table.BusP8P6f

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- **`table_sumcheck` at the image computes `tableSumcheckRust`**, or ends the run with `a0 = 2`. -/
theorem tableSumcheckF (hk : HashT.KeccakTables env) (hc : FieldT.ClmulTable env)
    (hopt : DataRef.InData env [(Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal.link.d_c8_d6dfd6bc,
      Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal.d_c8_d6dfd6bc_words)])
    (hnc : DataRef.InData env [(Verifier.Layout.Table.NConstraints.link.d_c48_401b839e,
      Verifier.Layout.Table.NConstraints.d_c48_401b839e_words)])
    (hw : DataRef.InData env [(Verifier.Bus.TableSumcheck.link.d_c48_a47cc263,
      Verifier.Bus.TableSumcheck.d_c48_a47cc263_words)]) :
    Bus.TableSumcheckW.FnTB env (liftProg fns) Idx.Verifier.Bus.TableSumcheck Needs.Verifier.Bus.TableSumcheck :=
  Bus.TableSumcheckW.totalF env _ _ _ Verifier.Bus.TableSumcheck.tmpl_eq Verifier.Bus.TableSumcheck.wf hw
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (RuntimeP8P6f.fromElemOptionED env hnext hend hopt) (TranscriptP8P3m.sumcheckF env hk hc hnext hend)
    (RuntimeT.alloc env hnext hend) (AllocT.reserveE env hnext hend) (RuntimeT.handleError env)
    (FieldP8P3k.fromElemEF env hnext hend) (FieldT.eMul env hc) (RuntimeT.panicBoundsCheck env)
    (CopyUseT.memcpy env) (TranscriptT4.nextScalars env hk hnext hend) (TranscriptP8P2h.nextScalars env hk hnext hend)
    (RuntimeT.sliceIndexFail env) (LayoutT.nConstraints env hnc) (LayoutP8P5.constraintsF env hnext hend hc)
    (BusT7c2.constraintsOwn env hnext hend hc) (MultilinearP8P6f.dotLen env hc) (LayoutP8P5.formEvaluateFE env hc)

/-- `table_sumcheck`'s windowed partial contract at the image. -/
theorem tableSumcheckW (hk : HashT.KeccakTables env) (hc : FieldT.ClmulTable env)
    (hopt : DataRef.InData env [(Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal.link.d_c8_d6dfd6bc,
      Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal.d_c8_d6dfd6bc_words)])
    (hnc : DataRef.InData env [(Verifier.Layout.Table.NConstraints.link.d_c48_401b839e,
      Verifier.Layout.Table.NConstraints.d_c48_401b839e_words)])
    (hw : DataRef.InData env [(Verifier.Bus.TableSumcheck.link.d_c48_a47cc263,
      Verifier.Bus.TableSumcheck.d_c48_a47cc263_words)]) :
    Bus.TableSumcheckW.specWB env (liftProg fns) Idx.Verifier.Bus.TableSumcheck Needs.Verifier.Bus.TableSumcheck :=
  Bus.TableSumcheckW.ofTB (tableSumcheckF env hnext hend hk hc hopt hnc hw)

end Rv64mc.Table.BusP8P6f

/-- info: 'Rv64mc.Table.BusP8P6f.tableSumcheckF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BusP8P6f.tableSumcheckF

/-- info: 'Rv64mc.Table.BusP8P6f.tableSumcheckW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BusP8P6f.tableSumcheckW
