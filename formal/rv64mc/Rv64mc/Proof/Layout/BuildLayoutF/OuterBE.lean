/-
  Rv64mc.Proof.Layout.BuildLayoutF.OuterBE

  Group B2's end theorem: table `k`'s count blocks and the outer loop's step, from `TBF2 k` at pc 514 to `OIF (k + 1)`
  at pc 424 or `MSF` at pc 630 (`b2_ok2`, `B2Stmt2`): `pcF` (`count_columns`, `reserve`), `in_loopF` (the inner
  loop), `peF` (label 208). `TBF` does not give the frame's height and row words that the count blocks' stores read
  (labels 282, 283), so `b2_ok` states `B2Stmt` given that `TBF` implies them (`SW`).

  ## Main results

  * `b2_ok2`, `b2_ok`
-/

import Rv64mc.Proof.Layout.BuildLayoutF.OuterBP
import Rv64mc.Proof.Layout.BuildLayoutF.OuterBL
import Rv64mc.Proof.Layout.BuildLayoutF.OuterBC

namespace Rv64mc.Proof.Layout.BuildLayoutF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Model
open Rv64mc.Gen.Verifier.Layout.BuildLayout (Link tmpl)

variable {env : Env}

/-- **Table `k`'s count blocks and the outer loop's step** from `TBF2`. -/
theorem b2_ok2 {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC needR needA needCo needL needD needP : Nat} (hnC : 544 + needC ≤ need) (hnR : 544 + needR ≤ need)
    (hnA : 544 + needA ≤ need) (hnCo : 544 + needCo ≤ need) (hnL : 544 + needL ≤ need) (hnD : 544 + needD ≤ need)
    (hnP : 544 + needP ≤ need)
    (hcc : CountColumnsWinT.SpecT env p L.countColumns.idx needC)
    (hres : Runtime.ReserveT.ReserveSpecT env 8 48 p L.vecBusBlock_Reserve.idx needR)
    (halloc : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop))
    (hcol : ColAlT.colSpecT env p L.col.idx needCo) (hcl : CloneFormsF.SpecF env p L.clone.idx needL)
    (hdr : Runtime.DropT.DropSpecT env p L.dropGlueVecForm.idx needD)
    (hpanic : Runtime.Aborts env p L.panicNounwindFmt.idx needP) (bc : BytecodeRust) (rows : List (BitVec 64)) :
    B2Stmt2 env p i need bc rows := by
  intro Q ret top rest regs m hc k h424 h630
  obtain ⟨hstop, hneed, hW, h16, -, -⟩ := hc
  have he := peF (rest := rest) hp hL (by omega) hW h16 h424 h630
  exact pcF hp hL hnC hnR hcc hres hstop hneed hW h16
    (fun _ => in_loopF hp hL hnA hnCo hnL hnD hnP halloc hcol hcl hdr hpanic hstop hneed hW h16 he 0) he

/-- **`B2Stmt`**, given that `TBF` gives the frame's height and row words. -/
theorem b2_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC needR needA needCo needL needD needP : Nat} (hnC : 544 + needC ≤ need) (hnR : 544 + needR ≤ need)
    (hnA : 544 + needA ≤ need) (hnCo : 544 + needCo ≤ need) (hnL : 544 + needL ≤ need) (hnD : 544 + needD ≤ need)
    (hnP : 544 + needP ≤ need)
    (hcc : CountColumnsWinT.SpecT env p L.countColumns.idx needC)
    (hres : Runtime.ReserveT.ReserveSpecT env 8 48 p L.vecBusBlock_Reserve.idx needR)
    (halloc : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop))
    (hcol : ColAlT.colSpecT env p L.col.idx needCo) (hcl : CloneFormsF.SpecF env p L.clone.idx needL)
    (hdr : Runtime.DropT.DropSpecT env p L.dropGlueVecForm.idx needD)
    (hpanic : Runtime.Aborts env p L.panicNounwindFmt.idx needP) (bc : BytecodeRust) (rows : List (BitVec 64))
    (hsw : ∀ top ret regs m k R M, TBF env top ret regs m bc rows k R M → SW top rows k M) :
    B2Stmt env p i need bc rows :=
  b2_of (b2_ok2 hp hL hnC hnR hnA hnCo hnL hnD hnP hcc hres halloc hcol hcl hdr hpanic bc rows) hsw

end Rv64mc.Proof.Layout.BuildLayoutF

/-- info: 'Rv64mc.Proof.Layout.BuildLayoutF.b2_ok2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.BuildLayoutF.b2_ok2

/-- info: 'Rv64mc.Proof.Layout.BuildLayoutF.b2_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.BuildLayoutF.b2_ok
