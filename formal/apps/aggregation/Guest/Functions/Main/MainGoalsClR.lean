/-
  Guest.Functions.Main.MainGoalsClR

  `main`'s two claim lists' digests on its honest run: within their bounds by trees of honest shape popping the
  claim list's honest pushes (`MainGoalsRR.clx`, `.cls`), and their `MainSegs` facts.
-/

module

public import Guest.Functions.Digest.ClaimPops
public import Guest.Functions.Main.MainHonestBudgetBR
public import Guest.Data.NameStrings
import Guest.Functions.Main.MainGoalsF
import Guest.CompletenessBounds.BoundedR
import Guest.Value.Bits

/-!
# `main`'s claim lists, with their pops

* `claimPops_of_reads`: claims read off a table holding `L`'s cells, `CLAIM_CELLS` a claim, are `L`'s entries;
* `cl_pops_honest`: a valid tree of `claim_list_digest` of honest shape on a table holding a list's cells pops `Hints.listPushes "claims"` of it;
* `mainGoalClXR`, `mainGoalClSR`: `MainGoalsRR`'s `clx`, `cls`, given `q.px`, `q.ps` are the lists' pushes; `mainSegs_cx`, `mainSegs_cs`: `MainSegs`' `cx`, `cs`.
-/

namespace LeanVM.Guest.Functions.Main

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node Common
  Common.KeccakHash Common.Parameters
open LeanVM.Guest.Functions (CompleteAtDTBR CompleteAtDTB Returns)
open LeanVM.Guest.Functions.Digest (claimPop cl_valid_pops claimCells claimGroup bigsOf groupsOf)

@[expose] public section

variable {rd : Reader}

/-- **Claims read off a table holding `L`'s cells**, `CLAIM_CELLS` a claim, are `L`'s entries. -/
theorem claimPops_of_reads {α : Type} {f : α → List E} {L : List α} (hf : ∀ a ∈ L, (f a).length = claimCells)
    {e : ℕ} (hr : ReadsAt rd (gen ^ e) (L.flatMap f)) :
    (List.range L.length).map (claimPop rd e) = L.map fun a => ("claims", f a) := by
  refine List.ext_getElem (by simp) fun k h1 _ => ?_
  have hk : k < L.length := by simpa using h1
  rw [List.getElem_map, List.getElem_map, List.getElem_range, claimPop]
  have hr' := readsAt_flatMap_of L hf hr k hk
  rw [← pow_add] at hr'
  refine congrArg (Prod.mk "claims") (List.ext_getElem (by rw [hf _ (List.getElem_mem hk)]; simp) fun c hc _ => ?_)
  have hc' : c < claimCells := by simpa using hc
  obtain ⟨-, hl⟩ := hr' c (by rw [hf _ (List.getElem_mem hk)]; exact hc')
  rw [gen_pow_eq_ofK, addr_ofK] at hl
  simp only [List.getElem_map, List.getElem_range, hl, Option.getD_some]

/-- **A valid tree of `claim_list_digest` of honest shape on a table holding a list's cells** pops the list's
honest pushes. -/
theorem cl_pops_honest {α : Type} {f : α → List E} {L : List α} (hf : ∀ a ∈ L, (f a).length = claimCells)
    (hn : L.length < 2 ^ 23) {e : ℕ} (hr : ReadsAt rd (gen ^ e) (L.flatMap f)) {t : Tree} {rets : List E}
    (hv : t.Valid coreProgram rd [gen ^ e, gen ^ L.length] rets) (hH : clHonest L.length t) :
    t.pops coreProgram rd = Hints.listPushes "claims" (L.map f) := by
  rw [cl_valid_pops hn hv hH, claimPops_of_reads hf hr, Hints.listPushes, List.map_map]
  congr 1
  by_cases h0 : L = []
  · subst h0; rfl
  · rw [ite_eq_right (fun h => h0 (List.eq_nil_of_length_eq_zero h)),
      ite_eq_right (fun h => h0 (List.map_eq_nil_iff.mp h)), List.length_map, Hints.listSplit]
    simp only [bigsOf, groupsOf, claimGroup, Hints.count, Iop.gpow]
    rw [show Hints.claimBig = 136 from rfl, show Hints.claimGroup = 17 from rfl,
      Nat.mod_mod_of_dvd _ (by norm_num : 17 ∣ 136)]

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {fp : ℕ} {iv : Digest256} {s : NodeStatement}
  {w : NodeWitness}

/-- **`MainGoalsRR.clx`**: `claim_list_digest` on the leanXMSS list within its bound, by a tree of honest shape popping
`q.px`, the list's honest pushes. -/
theorem mainGoalClXR (hL : GuestLimits s w) {SB SK : FnId → ℕ} {Bv : ℕ → ℕ} {Pvs : ℕ → Tree → Prop}
    {q : MainPops} (hS : MainStatics fs SB SK)
    (hq : ∀ rd, q.px rd = Hints.listPushes "claims" (s.claims.xmss.map xCells)) :
    CompleteAtDTBR fs cert 23 fn_idx% «claim_list_digest» (hLmain fs fp iv s w)
      [(hm fs fp iv s w).a77, gen ^ (hm fs fp iv s w).nlx]
      (Returns (digestCells (hm fs fp iv s w).xd)) (mainPredsHP fs SB SK Bv Pvs iv s w q).Px
      (mainBsH fs SB SK Bv s w).Bx := by
  have hn : s.claims.xmss.length < 2 ^ 23 := by
    have := hL.planSlotsBelow2Pow23
    simp only [Coverage.planSlots] at this
    omega
  refine CompleteAtDTB.withPops (mainGoalClXTB fs cert fp iv s w hL hS.cl).with_total
    fun rd _ hM t rets hv hT => ?_
  have e : (hOwn iv s w).getD 0 [] =
      s.claims.xmss.flatMap (·.toClaim.toList) ++ (xPlan s w).duplicates.flatMap (·.toClaim.toList) := by
    rw [← List.flatMap_append]; rfl
  have hr := mf_reads fs fp iv s w hM (i := 0) (by omega)
  rw [e] at hr
  rw [hq]
  rw [xCells_toClaim]
  exact cl_pops_honest (fun c _ => claimCells_length c.toClaim) hn (readsAt_append'.mp hr).1 hv hT.1

/-- **`MainGoalsRR.cls`**: `claim_list_digest` on the leanSPHINCS list within its bound, by a tree of honest shape
popping `q.ps`, the list's honest pushes. -/
theorem mainGoalClSR (hL : GuestLimits s w) {SB SK : FnId → ℕ} {Bv : ℕ → ℕ} {Pvs : ℕ → Tree → Prop}
    {q : MainPops} (hS : MainStatics fs SB SK)
    (hq : ∀ rd, q.ps rd = Hints.listPushes "claims" (s.claims.sphincs.map sCells)) :
    CompleteAtDTBR fs cert 23 fn_idx% «claim_list_digest» (hLmain fs fp iv s w)
      [(hm fs fp iv s w).a80, gen ^ (hm fs fp iv s w).nls]
      (Returns (digestCells (hm fs fp iv s w).sd)) (mainPredsHP fs SB SK Bv Pvs iv s w q).Ps
      (mainBsH fs SB SK Bv s w).Bs := by
  have hn : s.claims.sphincs.length < 2 ^ 23 := by
    have := hL.planSlotsBelow2Pow23
    simp only [Coverage.planSlots] at this
    omega
  refine CompleteAtDTB.withPops (mainGoalClSTB fs cert fp iv s w hL hS.cl).with_total
    fun rd _ hM t rets hv hT => ?_
  have e : (hOwn iv s w).getD 1 [] =
      s.claims.sphincs.flatMap (·.toClaim.toList) ++ (sPlan s w).duplicates.flatMap (·.toClaim.toList) := by
    rw [← List.flatMap_append]; rfl
  have hr := mf_reads fs fp iv s w hM (i := 1) (by omega)
  rw [e] at hr
  rw [hq]
  rw [sCells_toClaim]
  exact cl_pops_honest (fun c _ => claimCells_length c.toClaim) hn (readsAt_append'.mp hr).1 hv hT.1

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

end
end LeanVM.Guest.Functions.Main
