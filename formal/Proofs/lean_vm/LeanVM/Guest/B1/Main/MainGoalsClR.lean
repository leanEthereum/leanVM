/-
  LeanVM.Guest.B1.Main.MainGoalsClR

  `main`'s three claim lists' digests on its honest run: within their bounds by trees of honest shape popping the
  claim list's honest pushes (`MainGoalsRR.clx`, `.cls`, `.clp`), and their `MainSegs` facts.
-/

module

public import LeanVM.Guest.B1.Digest.ClaimPops
public import LeanVM.Guest.B1.Main.MainHonestBudgetBR
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.B1.Main.MainGoalsF
import LeanVM.Guest.Budget.BoundedR
import LeanVM.Core.Value.Bits

/-!
# `main`'s claim lists, with their pops

* `claimPops_of_reads`: entries read off a table holding `L`'s cells, `nc` cells an entry, are `L`'s entries;
* `cl_pops_honest`: a valid tree of `claim_list_digest` of honest shape on a table holding a list's cells pops `Hints.listPushes "claims"` of it, at every entry size;
* `mainGoalClXR`, `mainGoalClSR`, `mainGoalClPR`: `MainGoalsRR`'s `clx`, `cls`, `clp`, given `q.px`, `q.ps`, `q.pp` are the lists' pushes; `mainSegs_cx`, `mainSegs_cs`, `mainSegs_cp`: `MainSegs`' `cx`, `cs`, `cp`.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Guest.B1 (CompleteAtDTBR CompleteAtDTB Returns)
open LeanVM.Guest.B1.Digest (claimPop cl_valid_pops claimGroup bigsOf groupsOf ListFns listFnsAll listFns5 listFns3
  listFns5_mem listFns3_mem)

@[expose] public section

variable {rd : Reader}

/-- **Entries read off a table holding `L`'s cells**, `nc` cells an entry, are `L`'s entries. -/
theorem claimPops_of_reads {nc : ℕ} {α : Type} {f : α → List E} {L : List α} (hf : ∀ a ∈ L, (f a).length = nc)
    {e : ℕ} (hr : ReadsAt rd (gen ^ e) (L.flatMap f)) :
    (List.range L.length).map (claimPop nc rd e) = L.map fun a => ("claims", f a) := by
  refine List.ext_getElem (by simp) fun k h1 _ => ?_
  have hk : k < L.length := by simpa using h1
  rw [List.getElem_map, List.getElem_map, List.getElem_range, claimPop]
  have hr' := readsAt_flatMap_of L hf hr k hk
  rw [← pow_add] at hr'
  refine congrArg (Prod.mk "claims") (List.ext_getElem (by rw [hf _ (List.getElem_mem hk)]; simp) fun c hc _ => ?_)
  have hc' : c < nc := by simpa using hc
  obtain ⟨-, hl⟩ := hr' c (by rw [hf _ (List.getElem_mem hk)]; exact hc')
  rw [gen_pow_eq_ofK, addr_ofK] at hl
  simp only [List.getElem_map, List.getElem_range, hl, Option.getD_some]

/-- **A valid tree of `claim_list_digest` of honest shape on a table holding a list's cells** pops the list's
honest pushes, at the entry size of `W`. -/
theorem cl_pops_honest {W : ListFns} (hW : W ∈ listFnsAll) {α : Type} {f : α → List E} {L : List α}
    (hf : ∀ a ∈ L, (f a).length = W.cells)
    (hn : L.length < 2 ^ 23) {e : ℕ} (hr : ReadsAt rd (gen ^ e) (L.flatMap f)) {t : Tree} {rets : List E}
    (hv : t.Valid coreProgram rd [gen ^ e, gen ^ L.length] rets) (hH : clHonest W L.length t) :
    t.pops coreProgram rd = Hints.listPushes "claims" (L.map f) := by
  rw [cl_valid_pops hW hn hv hH, claimPops_of_reads hf hr, Hints.listPushes, List.map_map]
  congr 1
  by_cases h0 : L = []
  · subst h0; rfl
  · rw [ite_eq_right (fun h => h0 (List.eq_nil_of_length_eq_zero h)),
      ite_eq_right (fun h => h0 (List.map_eq_nil_iff.mp h)), List.length_map, Hints.listSplit]
    simp only [bigsOf, groupsOf, claimGroup, Hints.count, LeanVM.Protocol.Verifier.gpow]
    rw [show Hints.claimBig = 136 from rfl, show Hints.claimGroup = 17 from rfl,
      Nat.mod_mod_of_dvd _ (by norm_num : 17 ∣ 136)]

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {fp : ℕ} {iv : Digest256} {s : NodeStatement}
  {w : NodeWitness}

/-- **`MainGoalsRR.clx`**: `claim_list_digest` on the leanXMSS list within its bound, by a tree of honest shape popping
`q.px`, the list's honest pushes. -/
theorem mainGoalClXR (hL : GuestLimits s w) {SB SK : FnId → ℕ} {Bw Bv : ℕ → ℕ} {Pws Pvs : ℕ → Tree → Prop}
    {q : MainPops} (hS : MainStatics fs SB SK)
    (hq : ∀ rd, q.px rd = Hints.listPushes "claims" (s.claims.xmss.map xCells)) :
    CompleteAtDTBR fs cert 23 fn_idx% «claim_list_digest__L5» (hLmain fs fp iv s w)
      [(hm fs fp iv s w).a77, gen ^ (hm fs fp iv s w).nlx]
      (Returns (digestCells (hm fs fp iv s w).xd)) (mainPredsHP fs SB SK Bw Bv Pws Pvs iv s w q).Px
      (mainBsH fs SB SK Bw Bv s w).Bx := by
  refine CompleteAtDTB.withPops (mainGoalClXTB fs cert fp iv s w hL hS.cl).with_total
    fun rd _ hM t rets hv hT => ?_
  have e : (hOwn iv s w).getD 1 [] = s.claims.xmss.flatMap (·.toClaim.toList) ++ (xPlan s w).duplicates.flatMap (·.toClaim.toList) := by
    rw [← List.flatMap_append]; rfl
  have hr := mf_reads fs fp iv s w hM (i := 1) (by omega)
  rw [e] at hr
  rw [hq, xCells_toClaim]
  exact cl_pops_honest listFns5_mem (fun c _ => claimCells_length c.toClaim) (declared_lt s w hL).1
    (readsAt_append.mp hr).1 hv hT.1

/-- **`MainGoalsRR.cls`**: `claim_list_digest` on the leanSPHINCS list within its bound, by a tree of honest shape popping
`q.ps`, the list's honest pushes. -/
theorem mainGoalClSR (hL : GuestLimits s w) {SB SK : FnId → ℕ} {Bw Bv : ℕ → ℕ} {Pws Pvs : ℕ → Tree → Prop}
    {q : MainPops} (hS : MainStatics fs SB SK)
    (hq : ∀ rd, q.ps rd = Hints.listPushes "claims" (s.claims.sphincs.map sCells)) :
    CompleteAtDTBR fs cert 23 fn_idx% «claim_list_digest__L5» (hLmain fs fp iv s w)
      [(hm fs fp iv s w).a80, gen ^ (hm fs fp iv s w).nls]
      (Returns (digestCells (hm fs fp iv s w).sd)) (mainPredsHP fs SB SK Bw Bv Pws Pvs iv s w q).Ps
      (mainBsH fs SB SK Bw Bv s w).Bs := by
  refine CompleteAtDTB.withPops (mainGoalClSTB fs cert fp iv s w hL hS.cl).with_total
    fun rd _ hM t rets hv hT => ?_
  have e : (hOwn iv s w).getD 2 [] = s.claims.sphincs.flatMap (·.toClaim.toList) ++ (sPlan s w).duplicates.flatMap (·.toClaim.toList) := by
    rw [← List.flatMap_append]; rfl
  have hr := mf_reads fs fp iv s w hM (i := 2) (by omega)
  rw [e] at hr
  rw [hq, sCells_toClaim]
  exact cl_pops_honest listFns5_mem (fun c _ => claimCells_length c.toClaim) (declared_lt s w hL).2.1
    (readsAt_append.mp hr).1 hv hT.1

/-- **`MainGoalsRR.clp`**: `claim_list_digest` on the leanPCS list within its bound, by a tree of honest shape popping
`q.pp`, the list's honest pushes. -/
theorem mainGoalClPR (hL : GuestLimits s w) {SB SK : FnId → ℕ} {Bw Bv : ℕ → ℕ} {Pws Pvs : ℕ → Tree → Prop}
    {q : MainPops} (hS : MainStatics fs SB SK)
    (hq : ∀ rd, q.pp rd = Hints.listPushes "claims" (s.claims.pcs.map pCells)) :
    CompleteAtDTBR fs cert 23 fn_idx% «claim_list_digest__L3» (hLmain fs fp iv s w)
      [(hm fs fp iv s w).aPc, gen ^ (hm fs fp iv s w).npc]
      (Returns (digestCells (hm fs fp iv s w).pd)) (mainPredsHP fs SB SK Bw Bv Pws Pvs iv s w q).Pp
      (mainBsH fs SB SK Bw Bv s w).Bp := by
  refine CompleteAtDTB.withPops (mainGoalClPTB fs cert fp iv s w hL hS.cl).with_total
    fun rd _ hM t rets hv hT => ?_
  have e : (hOwn iv s w).getD 3 [] = s.claims.pcs.flatMap pCells ++ (pPlan s w).duplicates.flatMap pCells := by
    rw [← List.flatMap_append]; rfl
  have hr := mf_reads fs fp iv s w hM (i := 3) (by omega)
  rw [e] at hr
  rw [hq]
  exact cl_pops_honest listFns3_mem (fun c _ => pcsStatementCells_length c) (declared_lt s w hL).2.2
    (readsAt_append.mp hr).1 hv hT.1

/-- `MainSegs.cx` for `q.px` the leanXMSS list's pushes. -/
theorem mainSegs_cx {q : MainPops}
    (hq : ∀ rd, q.px rd = Hints.listPushes "claims" (s.claims.xmss.map xCells)) (rd : Reader) :
    SameStreams (q.px rd) (Hints.listPushes "claims" (s.claims.xmss.map xCells)) :=
  SameStreams.of_eq (hq rd)

/-- `MainSegs.cs` for `q.ps` the leanSPHINCS list's pushes. -/
theorem mainSegs_cs {q : MainPops}
    (hq : ∀ rd, q.ps rd = Hints.listPushes "claims" (s.claims.sphincs.map sCells)) (rd : Reader) :
    SameStreams (q.ps rd) (Hints.listPushes "claims" (s.claims.sphincs.map sCells)) :=
  SameStreams.of_eq (hq rd)

/-- `MainSegs.cp` for `q.pp` the leanPCS list's pushes. -/
theorem mainSegs_cp {q : MainPops}
    (hq : ∀ rd, q.pp rd = Hints.listPushes "claims" (s.claims.pcs.map pCells)) (rd : Reader) :
    SameStreams (q.pp rd) (Hints.listPushes "claims" (s.claims.pcs.map pCells)) :=
  SameStreams.of_eq (hq rd)

end
end LeanVM.Guest.B1.Main
