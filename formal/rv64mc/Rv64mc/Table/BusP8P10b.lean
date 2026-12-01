/-
  Rv64mc.Table.BusP8P10b

  Wave 8 track P10, `table_sumcheck` (54) with its rows' inner buffers fresh at the image (`liftProg Gen.fns`), at a
  plain `env` whose heap ends at `0x78000000` (the total `alloc` and `reserve` that `next_scalars`' fresh contract
  calls ask it):

  * `nextScalarsF`: `next_scalars` (44) total with its vector fresh (`NextScalarsF.specF`);
  * `tableSumcheckBF`: `table_sumcheck` with no abort, the rows' shape and `RowsFresh` (`TableSumcheckB.BF.specF`);
  * `tableSumcheckBFW`: with its heap use, `NEXT` at most `tsBudget` higher, from `BoolB3e.tableSumcheckPW`;
  * `tableSumcheckFF`: the functional contract with `RowsFresh` (`TableSumcheckB.BF.FnTF`), with
    `BusP8P6f.tableSumcheckF`.

  The hypotheses are `BoolB3e`'s and `BusP8P6f`'s: the allocator's two facts, the keccak and clmul tables and three
  static-data words.

  ## Main results

  * the theorems above
-/

import Rv64mc.Table.BoolB3e
import Rv64mc.Table.BusP8P6f
import Rv64mc.Table.TranscriptT4
import Rv64mc.Proof.Transcript.NextScalarsF
import Rv64mc.Proof.Bus.TableSumcheckBF.Fn

namespace Rv64mc.Table.BusP8P10b

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof Rv64mc.Proof.Layout Rv64mc.Proof.Runtime

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- **`next_scalars` total with its vector fresh.** -/
theorem nextScalarsF (hk : HashT.KeccakTables env) :
    Transcript.NextScalarsF.specF env (liftProg fns) Idx.Verifier.Transcript.Transcript.NextScalars
      Needs.Verifier.Transcript.Transcript.NextScalars :=
  Transcript.NextScalarsF.totalF env _ _ _ Verifier.Transcript.Transcript.NextScalars.tmpl_eq
    Verifier.Transcript.Transcript.NextScalars.wf (by decide) (by decide) (by decide) (by decide)
    (TranscriptT4.scalarsIter env hk) (RuntimeT.alloc env hnext hend) (AllocT.reserveE env hnext hend)
    (RuntimeT.handleError env)

variable (hd : FieldT.ClmulTable env) (hk : HashT.KeccakTables env)
  (hopt : DataRef.InData env [(Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal.link.d_c8_d6dfd6bc,
    Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal.d_c8_d6dfd6bc_words)])
  (hnc : DataRef.InData env [(Verifier.Layout.Table.NConstraints.link.d_c48_401b839e,
    Verifier.Layout.Table.NConstraints.d_c48_401b839e_words)])
  (hw : DataRef.InData env [(Verifier.Bus.TableSumcheck.link.d_c48_a47cc263,
    Verifier.Bus.TableSumcheck.d_c48_a47cc263_words)])
include hd hk hopt hnc hw

/-- **`table_sumcheck` with no abort, the rows' shape and their inner buffers fresh** (function 54). -/
theorem tableSumcheckBF :
    Bus.TableSumcheckB.BF.specF env (liftProg fns) Idx.Verifier.Bus.TableSumcheck Needs.Verifier.Bus.TableSumcheck :=
  Bus.TableSumcheckB.BF.specF_of <| Bus.TableSumcheckB.BF.totalBF env _ _ _ Verifier.Bus.TableSumcheck.tmpl_eq
    Verifier.Bus.TableSumcheck.wf hw
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (BoolB1a3.fromElemOptionEW env hnext hopt) (BoolB1c4.sumcheckW env hk hnext hd) (BoolB1a.allocW env hnext)
    (BoolB1a.reserveEW env hnext) (BoolB1a3.fromElemEW env hnext) (BoolB1c4.eMulW env hd) (BoolB0.memcpyW env)
    (BoolB2b2.nextScalarsWE env hk hnext) (nextScalarsF env hnext hend hk) (BoolB1e.nConstraintsW env hnc)
    (BoolB2c4.constraintsWL env hnext hd) (BoolB1b.dotSafeW env hd) (BoolB2c2F.formEvaluateGW env hd)

/-- **Its heap use**: `NEXT` at most `tsBudget` bytes higher (`BoolB3e.tableSumcheckPW`'s). -/
theorem tableSumcheckBFW :
    HoldsT env (liftProg fns) Idx.Verifier.Bus.TableSumcheck Needs.Verifier.Bus.TableSumcheck
      (Bus.TableSumcheckB.PreB env) (fun regs m r' m' => Bus.TableSumcheckB.BF.PostF env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Bus.TableSumcheckB.tsBudget regs m)
      Bus.TableSumcheckT.Out :=
  ((BoolB3e.tableSumcheckPW env hnext hd hk hopt hnc hw).and_post
      ((tableSumcheckBF env hnext hend hd hk hopt hnc hw).mono_stop fun _ _ _ _ _ h => h.elim)).mono
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, ⟨_, hb⟩, hF⟩, hc⟩ => ⟨⟨ha, hf, hs, hF, hb⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

/-- **`table_sumcheck`'s functional contract with its rows' inner buffers fresh.** -/
theorem tableSumcheckFF :
    Bus.TableSumcheckB.BF.FnTF env (liftProg fns) Idx.Verifier.Bus.TableSumcheck Needs.Verifier.Bus.TableSumcheck :=
  Bus.TableSumcheckB.BF.fnTF_of (tableSumcheckBF env hnext hend hd hk hopt hnc hw)
    (BusP8P6f.tableSumcheckF env hnext hend hk hd hopt hnc hw)

end Rv64mc.Table.BusP8P10b

/-- info: 'Rv64mc.Table.BusP8P10b.nextScalarsF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BusP8P10b.nextScalarsF

/-- info: 'Rv64mc.Table.BusP8P10b.tableSumcheckBF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BusP8P10b.tableSumcheckBF

/-- info: 'Rv64mc.Table.BusP8P10b.tableSumcheckBFW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BusP8P10b.tableSumcheckBFW

/-- info: 'Rv64mc.Table.BusP8P10b.tableSumcheckFF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BusP8P10b.tableSumcheckFF
