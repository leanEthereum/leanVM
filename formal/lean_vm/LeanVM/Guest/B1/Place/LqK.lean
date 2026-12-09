/-
  LeanVM.Guest.B1.Place.LqK

  `level_queries` complete placed with its pops by a tree decorated on its own at every node (`NodeK`), so by
  spec states over every heap.
-/

module

public import LeanVM.Guest.B1.Place.LqProofP
public import LeanVM.Guest.B1.Opening.LqNodeK
public import LeanVM.Guest.B1.Common.KSpecPlain
import LeanVM.Guest.B1.Opening.QueriesPlacedDPAll
import LeanVM.Guest.Lift.OsCallees
import LeanVM.Guest.B1.Place.LqWords
import LeanVM.Guest.B1.Place.LqProof

/-!
# `level_queries`, decorated

No token of `level_queries`' subtree crosses a node or the heap: `opening_queries`' leaf chains link their own
`KECCAK`s, every other hash is a fresh pair. So its tree is decorated over every heap (`Tree.KSpec.of_local`) once
each node is `NodeK`: `opening_queries`' at their honest data (`oqQ_nodeK`), `verify_merkle_cap`'s on its meaning
(`cap_every`), `level_queries`' and the plain callees' (`level_repeats`, `final_folds`, theirs) without `KECCAK`s or
token values (`lqPlainL`).

* `level_queries_completeAtEPK`: every entry of `lqTable`, by exactly its words, every node `NodeK`;
* `level_queries_completeAtBPK`, `level_queries_completeAtOPK`: within every bound of its words, at none.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Guest.EndExec LeanVM.Guest.B1.Whir
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

/-! ## `verify_merkle_cap` -/

theorem cap_not_free : ∀ p ∈ merkleCapNames, p.1 ∉ freeFns := by decide +kernel

/-- **A valid tree of `verify_merkle_cap` on its meaning is decorated on its own at its node**: its hashes are
exact on every table. -/
theorem cap_every {p : FnId × ℕ} (hp : p ∈ merkleCapNames) {rd : Reader} {args rets : List E}
    (hpre : MeaningVerifyMerkleCap p.2 rd args rets) :
    ∀ t : Tree, t.name = p.1 → t.Valid coreProgram rd args rets → t.Every (NodeK coreProgram guestTk)
  | .node f σ b ks, hn, ⟨fn, hf, hpar, es, vs, hw, hr, hes, hkv⟩ => by
    simp only [Tree.name] at hn
    subst hn
    obtain ⟨fn', hf', hps, hleaf⟩ := leafSpecOk_all merkleCap_leafSpec p hp
    rw [hf] at hf'
    cases hf'
    have hall := Lift.walk_leafOk (σ := σ) fn.body hleaf
    rw [hw] at hall
    rw [Lift.calls_nil_of_leafOk hall] at hkv
    obtain rfl : ks = [] := by
      cases ks with
      | nil => rfl
      | cons _ _ => simp [Tree.KidsValid] at hkv
    refine Tree.every_node.mpr ⟨?_, by rw [Tree.EveryKids]; trivial⟩
    obtain ⟨a, b, rfl⟩ : ∃ a b, args = [a, b] := by
      match args, hpre with
      | [a, b], _ => exact ⟨a, b, rfl⟩
    have h0 := hps (0, 2 ^ (p.2 + 2)) (by simp [merkleCapSpec])
    have h1 := hps (1, 2 ^ (p.2 + 1)) (by simp [merkleCapSpec])
    have e0 : σ (.n 0) = a := by
      have h := congrArg (·[0]?) hpar
      simp only [List.getElem?_map, h0, Option.map_some, List.getElem?_cons_zero, Option.some.injEq] at h
      exact h
    have e1 : σ (.n 1) = b := by
      have h := congrArg (·[1]?) hpar
      simp only [List.getElem?_map, h1, Option.map_some, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at h
      exact h
    refine nodeK_noTok (cap_not_free p hp) (cap_noTok p hp) fun _ ↦
      verify_merkle_cap_keccakExact hp hf hw hes ?_
    rw [e0, e1, hr]
    exact hpre
  | .phantom .., _, hv => hv.elim

/-! ## The plain callees -/

/-- `level_repeats` and the final level's `final_folds`, by index. -/
noncomputable def lqPlainRoots : List ℕ :=
  (levelRepeatsName - 1) :: (lqTable.filter fun e ↦ e.2.2.2.2.2.2.2.2.2.2 == 1).map fun e ↦
    finalFoldsName e.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.2.1 - 1

/-- The plain callees and the functions below them, by index. -/
noncomputable def lqPlainL : List ℕ := lqPlainRoots ++ reachIdx 12 lqPlainRoots 0 []

theorem lqPlain_ok : (coverIn lqPlainL && subIn lqPlainL lqPlainL && plainIn lqPlainL &&
    lqPlainRoots.all fun i ↦ Nat.blt i coreProgram.length && Nat.blt 0 (i + 1)) = true := by
  decide +kernel

theorem lqPlain_every {i : ℕ} (hi : i ∈ lqPlainRoots) {rd : Reader} {t : Tree} {args rets : List E}
    (hn : t.name = i + 1) (hv : t.Valid coreProgram rd args rets) : t.Every (NodeK coreProgram guestTk) := by
  have h := lqPlain_ok
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨hM, hLM⟩, hL⟩, hR⟩ := h
  have hlt := (hR i hi).1
  simp only [Nat.blt_eq] at hlt
  refine (every_of_everyIn (coreProgram_plainIn hM hLM hL rd) t hv
    ⟨i, List.mem_append_left _ hi, hlt, hn⟩).mono fun _ _ h ↦ NodeK.of_none h.1 h.2

theorem lq_names_plain : ∀ e ∈ lqTable, e.1 ∉ keccakFns ∧ tokBits e.1 = 0 := by decide +kernel

theorem lr_idx : levelRepeatsName - 1 + 1 = levelRepeatsName := by decide +kernel

theorem ff_idx : ∀ e ∈ lqTable, e.2.2.2.2.2.2.2.2.2.2 = 1 →
    finalFoldsName e.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.2.1 - 1 + 1 =
      finalFoldsName e.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.2.1 := by
  decide +kernel

/-! ## `level_queries` -/

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **`level_queries` is complete placed with its pops at every specialization, by exactly `lqN` words, every
node decorated on its own.** -/
theorem level_queries_completeAtEPK (fs : FnId → ℕ) (cert : FnId → V → ℕ) {κ : ℕ} (hκ : 11 ≤ κ)
    (hfit : Lift.RunsFit fs cert) (hinj : RunsInj cert) :
    ∀ e ∈ lqTable,
      LqAtEPE fs cert κ e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2.1 e.2.2.2.2.2.2.1
        e.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.2.2
        (NodeK coreProgram guestTk) := by
  refine level_queries_completeAtEPE fs cert hκ (opening_queries_completeAtEPE fs cert hfit hinj oqQ_nodeK)
    (fun e he σ ↦ nodeK_plain (lq_names_plain e he).1 (lq_names_plain e he).2)
    (fun p hp rd args rets hm t htn hv ↦ cap_every hp hm t htn hv)
    (fun rd args rets t htn hv ↦ lqPlain_every List.mem_cons_self (by rw [htn, lr_idx]) hv)
    (fun e he hfin rd args rets t htn hv ↦ lqPlain_every
      (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, by simpa using hfin⟩, rfl⟩))
      (by rw [htn, ff_idx e he hfin]) hv)

/-- **`LqAtEPE` gives `LqAtOPE` within every bound of `lqNB`**, its `opening_queries` of its base, a loop's last
call within its frame. -/
theorem lqAtOPE_of_EPE {κ : ℕ} {name : FnId} {q base folds leaf d cd mu nhs hbits fin : ℕ}
    {Qn : FnId → Val → Prop} (hE : LqAtEPE fs cert κ name q base folds leaf d cd mu nhs hbits fin Qn)
    (hbase : (lqOqS base folds leaf d cd).base = base) (htl : ∀ f, fs (tailKey f) ≤ fs f) {Bd : Option ℕ}
    (hB : ∀ B ∈ Bd, lqNB fs name q base folds leaf d cd mu nhs hbits fin ≤ B) :
    LqAtOPE fs cert κ name q base folds leaf d cd mu nhs hbits fin Bd Qn := by
  intro Lin lam ecoefs ehs equeries etabs rounds hsv eb pq mk fd D slot tie qs rows sibs other opener capW flW
    r0 r1 z zeros hrl hz hst hcaps hreg hmem
  exact (hE Lin lam ecoefs ehs equeries etabs rounds hsv eb pq mk fd D slot tie qs rows sibs other opener capW
    flW r0 r1 z zeros hrl hz hst hcaps hreg hmem).toOPE fun B h ↦
      le_trans (lqN_le htl hst.1 hst.2.1 fun hb ↦ (hz (hbase.trans hb)).1) (hB B h)

/-- **`level_queries` with its pops within every bound of its words `lqNB`, every node decorated on its own.** -/
theorem level_queries_completeAtBPK (fs : FnId → ℕ) (cert : FnId → V → ℕ) {κ : ℕ} (hκ : 11 ≤ κ)
    (hfit : Lift.RunsFit fs cert) (hinj : RunsInj cert) (htl : ∀ f, fs (tailKey f) ≤ fs f) :
    ∀ e ∈ lqTable, ∀ Bd : Option ℕ,
      (∀ B ∈ Bd, lqNB fs e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2.1 e.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.1
        e.2.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.2.2 ≤ B) →
      LqAtOPE fs cert κ e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2.1 e.2.2.2.2.2.2.1
        e.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.2.2 Bd
        (NodeK coreProgram guestTk) :=
  fun e he _ hB ↦ lqAtOPE_of_EPE (level_queries_completeAtEPK fs cert hκ hfit hinj e he)
    (lqTable_facts e he).2.1 htl hB

/-- **`level_queries` with its pops at no words bound, every node decorated on its own.** -/
theorem level_queries_completeAtOPK (fs : FnId → ℕ) (cert : FnId → V → ℕ) {κ : ℕ} (hκ : 11 ≤ κ)
    (hfit : Lift.RunsFit fs cert) (hinj : RunsInj cert) :
    ∀ e ∈ lqTable,
      LqAtOPE fs cert κ e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2.1 e.2.2.2.2.2.2.1
        e.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.2.2 none
        (NodeK coreProgram guestTk) :=
  fun e he Lin lam ecoefs ehs equeries etabs rounds hsv eb pq mk fd D slot tie qs rows sibs other opener capW flW
      r0 r1 z zeros hrl hz hst hcaps hreg hmem ↦
    (level_queries_completeAtEPK fs cert hκ hfit hinj e he Lin lam ecoefs ehs equeries etabs rounds hsv eb pq mk fd
      D slot tie qs rows sibs other opener capW flW r0 r1 z zeros hrl hz hst hcaps hreg hmem).toOPE
      fun _ h ↦ by cases h

/-- **A tree every node of which is decorated on its own is decorated over every heap**, valid. -/
theorem Tree.KSpecAll.of_nodeK {t : Tree} {rd : Reader} {args rets : List E}
    (hv : t.Valid coreProgram rd args rets) (h : t.Every (NodeK coreProgram guestTk)) :
    t.KSpecAll coreProgram guestTk :=
  Tree.KSpec.of_local t hv h

end
end LeanVM.Guest.B1
