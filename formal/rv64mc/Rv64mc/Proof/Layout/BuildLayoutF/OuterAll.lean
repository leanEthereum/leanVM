/-
  Rv64mc.Proof.Layout.BuildLayoutF.OuterAll

  **`build_layout`'s outer loop** (`OuterF`: `OIF 0` to `MSF`), from group B1's table bodies up to pc 514
  (`b1_ok2`, `B1Stmt2`) and group B2's count blocks and loop step from there (`b2_ok2`, `B2Stmt2`), joined at
  `TBF2` (`TBF` with the frame's height and row words) by induction on the tables left (`outerF_of2`).

  ## Main results

  * `outerF_of2`, `outer_okF`
-/

import Rv64mc.Proof.Layout.BuildLayoutF.OuterA
import Rv64mc.Proof.Layout.BuildLayoutF.OuterBE

namespace Rv64mc.Proof.Layout.BuildLayoutF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Model
open Rv64mc.Gen.Verifier.Layout.BuildLayout (Link tmpl)

variable {env : Env}

/-- **The outer loop from its two halves joined at `TBF2`**, by induction on the tables left. -/
theorem outerF_of2 {p : Lprog (Op Reg) Reg} {i need : Nat} {bc : BytecodeRust} {rows : List (BitVec 64)}
    (h1 : B1Stmt2 env p i need bc rows) (h2 : B2Stmt2 env p i need bc rows) : OuterF env p i need bc rows := by
  intro Q ret top rest regs m hc h630
  have key : ∀ d k, 6 - k = d → ∀ R M, OIF env top ret regs m bc rows k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 424, ret, top⟩ :: rest, R, M⟩ := by
    intro d
    induction d with
    | zero =>
      intro k hk R M hI
      obtain ⟨_, _, _, _, hl, _, _, _, _, _, hkl, hS, _⟩ := hI
      have := hS.2.2.2.1.2.1
      omega
    | succ d ih =>
      intro k hk
      exact h1 Q ret top rest regs m hc k (h2 Q ret top rest regs m hc k (ih (k + 1) (by omega)) h630)
  exact key _ 0 rfl

/-- **`build_layout`'s outer loop**, from `extend_trusted`'s functional contract and group B2's callees. -/
theorem outer_okF {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needE needC needR needA needCo needL needD needP : Nat} (hnE : 544 + needE ≤ need)
    (hnC : 544 + needC ≤ need) (hnR : 544 + needR ≤ need) (hnA : 544 + needA ≤ need)
    (hnCo : 544 + needCo ≤ need) (hnL : 544 + needL ≤ need) (hnD : 544 + needD ≤ need) (hnP : 544 + needP ≤ need)
    (hext : ExtendTrustedF.SpecF env p L.extendTrustedMapIterVecFH61757d77.idx needE)
    (hcc : CountColumnsWinT.SpecT env p L.countColumns.idx needC)
    (hres : Runtime.ReserveT.ReserveSpecT env 8 48 p L.vecBusBlock_Reserve.idx needR)
    (halloc : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop))
    (hcol : ColAlT.colSpecT env p L.col.idx needCo) (hcl : CloneFormsF.SpecF env p L.clone.idx needL)
    (hdr : Runtime.DropT.DropSpecT env p L.dropGlueVecForm.idx needD)
    (hpanic : Runtime.Aborts env p L.panicNounwindFmt.idx needP) :
    ∀ bc rows, OuterF env p i need bc rows := fun bc rows =>
  outerF_of2 (b1_ok2 hp hL hnE hext bc rows)
    (b2_ok2 hp hL hnC hnR hnA hnCo hnL hnD hnP hcc hres halloc hcol hcl hdr hpanic bc rows)

end Rv64mc.Proof.Layout.BuildLayoutF

/-- info: 'Rv64mc.Proof.Layout.BuildLayoutF.outer_okF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.BuildLayoutF.outer_okF
