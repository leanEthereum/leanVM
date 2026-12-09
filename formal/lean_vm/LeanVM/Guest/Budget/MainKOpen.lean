/-
  LeanVM.Guest.Budget.MainKOpen

  `MainKHyp` from the exact form of `main`'s leanSPHINCS signature loop, `verify_sub`'s calls and the plain reads of the
  callees owning token cells, the other callees' proved; `main`'s completeness with its tree's open facts from them.
-/

module

public import LeanVM.Guest.Budget.ClosedPEKL5P
public import LeanVM.Guest.CoreMode.Fam.RefExists
import LeanVM.Guest.B1.Main.MainGoalsK
import LeanVM.Guest.B1.Main.ClPlain
import LeanVM.Guest.Budget.MainKOpenL3
import LeanVM.Guest.Count.Instances
import LeanVM.Guest.B2C.RunsFit
import LeanVM.Guest.Start
import LeanVM.Guest.CoreIds

/-!
# `main`'s callees' forms still open

`MainKOpen`: the fields of `MainKHyp` not yet proved: `main_loop3`'s exact `KOF` form with its segment of the honest
pushes, each child's `verify_sub` call's trees `KO` and reading in `main`'s words or off their token cells (`VsKPHyp`),
each child's claim lists' plain reads there (`ChildPlainHyp`), and `aggregate_claims`' (`PlainOn`). `mainKHyp_of`:
`MainKHyp` from them, the claim lists, `main_loop2` (`mainKOpen_l3`), `da_verify`, the children loop (`mainKHyp_l5SP`),
`aggregate_claims` and `statement_digest` by their lemmas, the claim lists' plain reads in their claims (`clPlainX`,
`clPlainS`), the signature loops', `da_verify`'s and `statement_digest`'s without token loads
(`CompleteAtDTBR.andPlain`).
`mainCompleteQ_treeOpen`: `main`'s completeness with its tree's open facts (`TreeOpen`).
-/

namespace LeanVM.Guest.Budget

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Node LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.End (bytecode bytecode_length)
open LeanVM.Guest.B1 (CompleteAtDTBR)
open LeanVM.Guest.B1.Main (hm iterK hLmain PlainOn RegionL)
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- **The fields of `MainKHyp` still open**: the leanSPHINCS signature loop's exact `KOF` form, `verify_sub`'s calls
`KO` and their plain reads, the plain reads of the child claim lists and `aggregate_claims`. -/
structure MainKOpen : Prop where
  l4 : ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ChildrenOk bytecode iv w →
    (hm B2C.fs 0 iv s w).nrs ≠ 0 →
    CompleteAtDTBR B2C.fs B2C.cert 23 fn_idx% «main_loop3» (hLmain B2C.fs 0 iv s w)
      [1, gen ^ (hm B2C.fs 0 iv s w).nrs, gen ^ ((hm B2C.fs 0 iv s w).nls + (hm B2C.fs 0 iv s w).nsd),
        (hm B2C.fs 0 iv s w).a117 * gen ^ ((hm B2C.fs 0 iv s w).nlx + (hm B2C.fs 0 iv s w).nxd),
        gen ^ (hm B2C.fs 0 iv s w).nrx, (hm B2C.fs 0 iv s w).a80, (hm B2C.fs 0 iv s w).a119] (B1.Returns [])
      (kPreds iv s w).P3
      ((hm B2C.fs 0 iv s w).nrs * iterK B2C.fs Count.wSK fn_idx% «main_loop3» + B2C.fs fn_idx% «main_loop3»)
  vs : VsKPHyp
  pcc : ChildPlainHyp
  pag : ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ChildrenOk bytecode iv w →
    (hm B2C.fs 0 iv s w).nc ≠ 0 →
    PlainOn B2C.fs B2C.cert fn_idx% «aggregate_claims» (hLmain B2C.fs 0 iv s w)
      [gen ^ (hm B2C.fs 0 iv s w).nc, (hm B2C.fs 0 iv s w).a394, (hm B2C.fs 0 iv s w).a400,
        (hm B2C.fs 0 iv s w).a406, (hm B2C.fs 0 iv s w).a417,
          (hm B2C.fs 0 iv s w).et * word 133823759239872512 0] (kPreds iv s w).Pa

/-- **`MainKHyp` from its open fields**, the claim lists, `da_verify`, the children loop, `aggregate_claims` and
`statement_digest` by their lemmas. -/
theorem mainKHyp_of (h : MainKOpen) : MainKHyp := fun iv s w hr hl hok hbs =>
  ⟨{ clx := (B1.Main.mainGoalClXK hl Count.mainStatics fun _ => rfl).andPlainOn
       (B1.Main.clPlainX hl fun _ _ h => h.1.1.1.1)
     cls := (B1.Main.mainGoalClSK hl Count.mainStatics fun _ => rfl).andPlainOn
       (B1.Main.clPlainS hl fun _ _ h => h.1.1.1.1)
     l3 := fun hn => (mainKOpen_l3 iv s w hr hl hok hn).andPlain ⟨by decide, by decide⟩ fun _ _ _ htn hv =>
       B1.Main.pl_accs (i := idx% «main_loop2») (by simp [B1.Main.plStart]) hv htn
     l4 := fun hn => (h.l4 iv s w hr hl hok hn).andPlain ⟨by decide, by decide⟩ fun _ _ _ htn hv =>
       B1.Main.pl_accs (i := idx% «main_loop3») (by simp [B1.Main.plStart]) hv htn
     dv := fun hn => (B1.Main.mainGoalsRR_dvK hr B2C.runsFit Count.mainStatics (fun _ => rfl) hn).andPlain
       ⟨by decide, by decide⟩ fun _ _ _ htn hv =>
         B1.Main.pl_accs (i := idx% «da_verify») (by simp [B1.Main.plStart]) hv htn
     l5 := fun hn => mainKHyp_l5SP h.vs h.pcc iv s w hr hl hok hbs hn
     ag := fun hn => (B1.Main.mainGoalsRR_agK bytecode_length hr hl Count.mainStatics (fun _ => rfl) hn).andPlainOn
       (h.pag iv s w hr hl hok hn) },
    (B1.Main.mainGoalStK hr bytecode_length Count.mainStatics).andPlain ⟨by decide, by decide⟩ fun _ _ _ htn hv =>
      B1.Main.pl_accs (i := idx% «statement_digest») (by simp [B1.Main.plStart]) hv htn⟩

/-- **`main`'s completeness with its tree's open facts** (`TreeOpen`: its decoration with its free entries, its
cover by owners, its plain reads in its header or its own data off its token cells), from the fields of `MainKHyp`
still open. -/
theorem mainCompleteQ_treeOpen (h : MainKOpen) : EndExec.MainCompleteQ EndExec.TreeOpen := by
  intro iv s w hr hl hok hbs
  obtain ⟨N, L, h1, h2, h3, h4, hR⟩ := mainCompletePEQ_deployed (mainKHyp_of h) iv s w hr hl hok hbs
  refine ⟨N, L, h1, h2, h3, h4, fun rd hlow hL h0 hg => ?_⟩
  obtain ⟨t, a, b, c, d, e, f, g, i, j, ⟨hk, hc⟩, hpl⟩ := hR rd hlow hL h0 hg
  exact ⟨t, a, b, c, d, e, f, g, i, j, hk, hc, hpl⟩

end
end LeanVM.Guest.Budget
