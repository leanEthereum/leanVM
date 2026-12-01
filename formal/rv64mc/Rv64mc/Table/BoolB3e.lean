/-
  Rv64mc.Table.BoolB3e

  Wave 8 track B3e, `table_sumcheck`'s rows' points with no abort at the image (`liftProg Gen.fns`):

  * `tableSumcheckP`, `tableSumcheckPW`: `table_sumcheck` (54) with no abort under `TableSumcheckB.PreB` alone and
    the rows' shape with the points (`TableSumcheckB.specP`: unless `Err`, `min(tables, heights)` rows, row `j`'s
    point `heights[j]` `E`s and its values `TABLE_WIDTHS[opcode]`, both `Placed`), budget `tsBudget` as
    `BoolB2c4.tableSumcheckW`'s.
  * `tsLt`: that budget below `2^30` at the image's shape.

  ## Main results

  * the theorems above
-/

import Rv64mc.Table.BoolB3b
import Rv64mc.Proof.Bus.TableSumcheckBP

namespace Rv64mc.Table.BoolB3e

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout Rv64mc.Proof.Runtime

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hd : FieldT.ClmulTable env)
include hnext hd

/-- **`table_sumcheck` with no abort and the rows' points and values by length** (function 54). -/
theorem tableSumcheckP (hk : HashT.KeccakTables env)
    (hopt : DataRef.InData env [(Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal.link.d_c8_d6dfd6bc,
      Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal.d_c8_d6dfd6bc_words)])
    (hnc : DataRef.InData env [(Verifier.Layout.Table.NConstraints.link.d_c48_401b839e,
      Verifier.Layout.Table.NConstraints.d_c48_401b839e_words)])
    (hw : DataRef.InData env [(Verifier.Bus.TableSumcheck.link.d_c48_a47cc263,
      Verifier.Bus.TableSumcheck.d_c48_a47cc263_words)]) :
    Proof.Bus.TableSumcheckB.specP env (liftProg fns) Idx.Verifier.Bus.TableSumcheck Needs.Verifier.Bus.TableSumcheck :=
  Proof.Bus.TableSumcheckB.totalP env _ _ _ Verifier.Bus.TableSumcheck.tmpl_eq Verifier.Bus.TableSumcheck.wf hw
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (BoolB1a3.fromElemOptionEW env hnext hopt) (BoolB1c4.sumcheckW env hk hnext hd) (BoolB1a.allocW env hnext)
    (BoolB1a.reserveEW env hnext) (BoolB1a3.fromElemEW env hnext) (BoolB1c4.eMulW env hd) (BoolB0.memcpyW env)
    (BoolB2b2.nextScalarsWE env hk hnext) (BoolB1e.nConstraintsW env hnc) (BoolB2c4.constraintsWL env hnext hd)
    (BoolB1b.dotSafeW env hd) (BoolB2c2F.formEvaluateGW env hd)

/-- **Its heap use**: `NEXT` at most `tsBudget` bytes higher. -/
theorem tableSumcheckPW (hk : HashT.KeccakTables env)
    (hopt : DataRef.InData env [(Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal.link.d_c8_d6dfd6bc,
      Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal.d_c8_d6dfd6bc_words)])
    (hnc : DataRef.InData env [(Verifier.Layout.Table.NConstraints.link.d_c48_401b839e,
      Verifier.Layout.Table.NConstraints.d_c48_401b839e_words)])
    (hw : DataRef.InData env [(Verifier.Bus.TableSumcheck.link.d_c48_a47cc263,
      Verifier.Bus.TableSumcheck.d_c48_a47cc263_words)]) :
    HoldsT env (liftProg fns) Idx.Verifier.Bus.TableSumcheck Needs.Verifier.Bus.TableSumcheck
      (Proof.Bus.TableSumcheckB.PreB env) (fun regs m r' m' => Proof.Bus.TableSumcheckB.PostP env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Proof.Bus.TableSumcheckB.tsBudget regs m)
      Proof.Bus.TableSumcheckT.Out :=
  Proof.Bus.TableSumcheckB.withinP (tableSumcheckP env hnext hd hk hopt hnc hw)
    fun hE => tableSumcheckP (env.lowerHeap hE) hnext hd hk hopt hnc hw

omit hnext hd in
/-- **The budget is satisfiable**: below `2^30` at the image's shape (an equality point below `64` long, at most six
    tables, at most three form powers), a share of `walk`'s `Fits`. -/
theorem tsLt {e t f : Nat} (he : e < 64) (ht : t ≤ 6) (hf : f ≤ 3) : Proof.Bus.TableSumcheckB.ts e t f < 2 ^ 30 :=
  Proof.Bus.TableSumcheckB.ts_lt he ht hf

end Rv64mc.Table.BoolB3e

/-- info: 'Rv64mc.Table.BoolB3e.tableSumcheckP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB3e.tableSumcheckP

/-- info: 'Rv64mc.Table.BoolB3e.tableSumcheckPW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB3e.tableSumcheckPW

/-- info: 'Rv64mc.Table.BoolB3e.tsLt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB3e.tsLt
