/-
  LeanVM.Guest.B1.Main.ChildPlain

  A child's claim lists, of honest shape and popping their slots' pushes, read, but their token loads, only `main`'s
  coverage table and claims tables or off their token cells (`PlainOn`).
-/

module

public import LeanVM.Guest.B1.Main.PlainKids
public import LeanVM.Guest.B1.Main.MainGoalsHClTBP
import LeanVM.Guest.B1.Digest.CcPlain

/-!
# The children's claim lists' plain reads

`cc_plainOn`: a child's list on `n` claims at slots `o j` of a coverage table at `g^rg` and a claims table at
`g^eP`, both in `Lin`, its trees of honest shape popping the walk's entries read in `Lin` or off their token cells.
`childPlainX`, `childPlainS`: child `c`'s two lists at `main`, popping their slots' pushes.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Guest (GuestLimits)
open LeanVM.Guest.Coverage (coveragePlan)
open LeanVM.Guest.EndExec (guestTk)
open LeanVM.Guest.B1.Digest (mStart gapPops idxPops ccPopsW)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {fp : ℕ} {iv : Digest256} {s : NodeStatement} {w : NodeWitness}

/-- **A child's claim list reads in its caller's tables**: on `n` claims at slots `o j` of a coverage table at
`g^rg` and a claims table at `g^eP`, both in `Lin`, its trees of honest shape popping their indices or gaps (the
gaps' slots increasing) read in `Lin` or off their token cells. -/
theorem cc_plainOn {Lin : Layout} {eP rg L n : ℕ} {base : E} {o : ℕ → ℕ} {mono : Bool} (hn : n < 2 ^ 23)
    (hinc : mono = true → ∀ j < n, mStart o j ≤ o j) (hRc : ∀ j < n, RegionL Lin (rg + o j))
    (hRe : ∀ j < n, ∀ c < B1.Digest.claimCells, RegionL Lin (eP + B1.Digest.claimCells * o j + c)) :
    PlainOn fs cert fn_idx% «child_claim_list_digest» Lin [gen ^ eP, gen ^ rg, base, gen ^ L, gen ^ n]
      (fun rd t => ccHonest n mono t ∧
        t.pops coreProgram rd = ccPopsW n (ccHint mono) (if mono then gapPops o 0 n else idxPops o 0 n)) :=
  fun _ _ _ _ _ hv _ hp _ hT => B1.Digest.cc_plainIn_walk hn hinc hv hT.1 hT.2 hp hRc hRe

/-- **Child `c`'s leanXMSS list reads in `main`'s words or off its token cells.** -/
theorem childPlainX (hl : GuestLimits s w) {c : ℕ} (hc : c < w.children.length) :
    PlainOn fs cert fn_idx% «child_claim_list_digest» (hLmain fs fp iv s w)
      [(hm fs fp iv s w).a77, (hm fs fp iv s w).a117, (hKid s w c).base,
        gen ^ ((hm fs fp iv s w).nlx + (hm fs fp iv s w).nxd), gen ^ (hKid s w c).ex]
      (fun rd t => ccHonest (hKid s w c).ex (hMonoX s w c) t ∧
        t.pops coreProgram rd = Hints.childSlotPushes ((xPlan s w).childSlots.getD c [])) := by
  have hcov := cover_bound hl
  have hlen := (hl.childClaimListsBelow2Pow23 _ (List.getElem_mem hc)).1
  have hT := kid_length_flatMap_const (f := digestCells)
    (s.claims.xmss ++ (xPlan s w).duplicates) fun a _ => claimCells_length _
  rw [List.length_append] at hT
  have slot := fun j (hj : j < w.children[c].statement.claims.xmss.length) =>
    plan_slot s.claims.xmss (w.xmssSignatures.map (·.1.toClaim))
      (w.children.map (·.statement.claims.xmss)) (c := c) (j := j) (by simpa using hc)
      (by simpa using hj)
  set o : ℕ → ℕ := fun j => ((xPlan s w).childSlots.getD c []).getD j 0 with ho
  set L := s.claims.xmss.length + (xPlan s w).duplicates.length with hL
  have hlt : ∀ j < (hKid s w c).ex, o j < L := fun j hj => by
    rw [hKid_ex hc] at hj
    have := (slot j hj).1; rw [List.length_append] at this; exact this
  have hlenO : ((xPlan s w).childSlots.getD c []).length = (hKid s w c).ex := by
    rw [hKid_ex hc]
    unfold xPlan
    have hcl := congrArg List.length (plan_children_lengths s.claims.xmss (w.xmssSignatures.map (·.1.toClaim))
      (w.children.map (·.statement.claims.xmss)))
    simp only [List.length_map] at hcl
    have e := congrArg (fun l => l.getD c 0) (plan_children_lengths s.claims.xmss (w.xmssSignatures.map (·.1.toClaim))
      (w.children.map (·.statement.claims.xmss)))
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map] at e
    rw [List.getElem?_eq_getElem hc, List.getElem?_eq_getElem (by rw [hcl]; exact hc)] at e
    rw [List.getD_eq_getElem _ _ (by rw [hcl]; exact hc)]
    simpa using e
  have hbnd : ∀ j < ((xPlan s w).childSlots.getD c []).length,
      ((xPlan s w).childSlots.getD c []).getD j 0 < 2 ^ 63 :=
    fun j hj => lt_of_lt_of_le (hlt j (by omega)) (by omega)
  have hR2 : ∀ j < (hKid s w c).ex, RegionL (hLmain fs fp iv s w) (hP fs fp iv s w 2 + o j) :=
    fun j hj => region_buf fs fp iv s w (i := 2) (by omega)
      (show _ < (hCover s w).length by have := hlt j hj; rw [kid_length_hCover]; omega)
  have hR3 : ∀ j < (hKid s w c).ex, ∀ i < B1.Digest.claimCells,
      RegionL (hLmain fs fp iv s w) (hP fs fp iv s w 0 + B1.Digest.claimCells * o j + i) := fun j hj i hi => by
    have := hlt j hj
    rw [Nat.add_assoc]
    exact region_buf fs fp iv s w (i := 0) (by omega)
      (show _ < ((s.claims.xmss ++ (xPlan s w).duplicates).flatMap
        digestCells).length by rw [hT]; simp only [B1.Digest.claimCells] at hi ⊢; omega)
  have hn : (hKid s w c).ex < 2 ^ 23 := by rw [hKid_ex hc]; exact hlen
  have hn63 : ((xPlan s w).childSlots.getD c []).length < 2 ^ 63 := by
    rw [hlenO]; omega
  have hinc : hMonoX s w c = true → ∀ j < (hKid s w c).ex, mStart o j ≤ o j := fun hmono => by
    have hm' : Hints.increasing ((coveragePlan s.claims.xmss (w.xmssSignatures.map (·.1.toClaim))
        (w.children.map (·.statement.claims.xmss))).childSlots.getD c []) = true := hmono
    have := plan_mono _ _ _ (c := c) (by simpa using hc) hm'
    intro j hj
    rw [hKid_ex hc] at hj
    exact this j (by simpa using hj)
  have key := cc_plainOn (fs := fs) (cert := cert) (eP := hP fs fp iv s w 0) (rg := hP fs fp iv s w 2) (L := L)
    (base := (hKid s w c).base) (mono := hMonoX s w c) hn hinc hR2 hR3
  refine fun rd t rets fp' htn hv hb hp hli hT => key rd t rets fp' htn hv hb hp hli ⟨hT.1, hT.2.trans ?_⟩
  rw [← hlenO]
  cases hmono : hMonoX s w c
  · exact (ccPops_any_eq (by rw [← hmono]; rfl) hn63 hbnd).symm
  · exact (ccPops_mono_eq (by rw [← hmono]; rfl) hn63 hbnd).symm

/-- **Child `c`'s leanSPHINCS list reads in `main`'s words or off its token cells.** -/
theorem childPlainS (hl : GuestLimits s w) {c : ℕ} (hc : c < w.children.length) :
    PlainOn fs cert fn_idx% «child_claim_list_digest» (hLmain fs fp iv s w)
      [(hm fs fp iv s w).a80,
        (hm fs fp iv s w).a117 * gen ^ ((hm fs fp iv s w).nlx + (hm fs fp iv s w).nxd),
        (hKid s w c).base * gen ^ (hKid s w c).ex,
        gen ^ ((hm fs fp iv s w).nls + (hm fs fp iv s w).nsd), gen ^ (hKid s w c).es]
      (fun rd t => ccHonest (hKid s w c).es (hMonoS s w c) t ∧
        t.pops coreProgram rd = Hints.childSlotPushes ((sPlan s w).childSlots.getD c [])) := by
  have hcov := cover_bound hl
  have hlen := (hl.childClaimListsBelow2Pow23 _ (List.getElem_mem hc)).2
  have hT := kid_length_flatMap_const (f := digestCells)
    (s.claims.sphincs ++ (sPlan s w).duplicates) fun a _ => claimCells_length _
  rw [List.length_append] at hT
  have slot := fun j (hj : j < w.children[c].statement.claims.sphincs.length) =>
    plan_slot s.claims.sphincs (w.sphincsSignatures.map (·.1.toClaim))
      (w.children.map (·.statement.claims.sphincs)) (c := c) (j := j) (by simpa using hc)
      (by simpa using hj)
  set o : ℕ → ℕ := fun j => ((sPlan s w).childSlots.getD c []).getD j 0 with ho
  set L := s.claims.sphincs.length + (sPlan s w).duplicates.length with hL
  set rg := hP fs fp iv s w 2 + (s.claims.xmss.length + (xPlan s w).duplicates.length) with hrg
  have hlt : ∀ j < (hKid s w c).es, o j < L := fun j hj => by
    rw [hKid_es hc] at hj
    have := (slot j hj).1; rw [List.length_append] at this; exact this
  have hlenO : ((sPlan s w).childSlots.getD c []).length = (hKid s w c).es := by
    rw [hKid_es hc]
    unfold sPlan
    have hcl := congrArg List.length (plan_children_lengths s.claims.sphincs (w.sphincsSignatures.map (·.1.toClaim))
      (w.children.map (·.statement.claims.sphincs)))
    simp only [List.length_map] at hcl
    have e := congrArg (fun l => l.getD c 0) (plan_children_lengths s.claims.sphincs
      (w.sphincsSignatures.map (·.1.toClaim)) (w.children.map (·.statement.claims.sphincs)))
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map] at e
    rw [List.getElem?_eq_getElem hc, List.getElem?_eq_getElem (by rw [hcl]; exact hc)] at e
    rw [List.getD_eq_getElem _ _ (by rw [hcl]; exact hc)]
    simpa using e
  have hbnd : ∀ j < ((sPlan s w).childSlots.getD c []).length,
      ((sPlan s w).childSlots.getD c []).getD j 0 < 2 ^ 63 :=
    fun j hj => lt_of_lt_of_le (hlt j (by omega)) (by omega)
  have hR2 : ∀ j < (hKid s w c).es, RegionL (hLmain fs fp iv s w) (rg + o j) := fun j hj => by
    have := hlt j hj
    rw [hrg, Nat.add_assoc]
    exact region_buf fs fp iv s w (i := 2) (by omega)
      (show _ < (hCover s w).length by rw [kid_length_hCover]; omega)
  have hR3 : ∀ j < (hKid s w c).es, ∀ i < B1.Digest.claimCells,
      RegionL (hLmain fs fp iv s w) (hP fs fp iv s w 1 + B1.Digest.claimCells * o j + i) := fun j hj i hi => by
    have := hlt j hj
    rw [Nat.add_assoc]
    exact region_buf fs fp iv s w (i := 1) (by omega)
      (show _ < ((s.claims.sphincs ++ (sPlan s w).duplicates).flatMap
        digestCells).length by rw [hT]; simp only [B1.Digest.claimCells] at hi ⊢; omega)
  have hn : (hKid s w c).es < 2 ^ 23 := by rw [hKid_es hc]; exact hlen
  have ea : (hm fs fp iv s w).a117 * gen ^ ((hm fs fp iv s w).nlx + (hm fs fp iv s w).nxd) =
      gen ^ rg := by rw [hrg, pow_add (a := gen) (hP fs fp iv s w 2)]; rfl
  rw [ea]
  have hn63 : ((sPlan s w).childSlots.getD c []).length < 2 ^ 63 := by
    rw [hlenO]; omega
  have hinc : hMonoS s w c = true → ∀ j < (hKid s w c).es, mStart o j ≤ o j := fun hmono => by
    have hm' : Hints.increasing ((coveragePlan s.claims.sphincs (w.sphincsSignatures.map (·.1.toClaim))
        (w.children.map (·.statement.claims.sphincs))).childSlots.getD c []) = true := hmono
    have := plan_mono _ _ _ (c := c) (by simpa using hc) hm'
    intro j hj
    rw [hKid_es hc] at hj
    exact this j (by simpa using hj)
  have key := cc_plainOn (fs := fs) (cert := cert) (eP := hP fs fp iv s w 1) (rg := rg) (L := L)
    (base := (hKid s w c).base * gen ^ (hKid s w c).ex) (mono := hMonoS s w c) hn hinc hR2 hR3
  refine fun rd t rets fp' htn hv hb hp hli hT => key rd t rets fp' htn hv hb hp hli ⟨hT.1, hT.2.trans ?_⟩
  rw [← hlenO]
  cases hmono : hMonoS s w c
  · exact (ccPops_any_eq (by rw [← hmono]; rfl) hn63 hbnd).symm
  · exact (ccPops_mono_eq (by rw [← hmono]; rfl) hn63 hbnd).symm

end
end LeanVM.Guest.B1.Main
