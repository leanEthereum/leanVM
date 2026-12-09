/-
  LeanVM.Guest.B1.Opening.OqKNode

  `opening_queries`' deeper loop helpers' nodes at every re-choice of their tokens and temporaries (`KNode`).
-/

module

public import LeanVM.Guest.B1.Opening.OqKeccak
public import LeanVM.Guest.CoreMode.Fam.RefKSpecFree

/-!
# A deeper loop helper, `KNode`

Its leaf hash chains its blocks by tokens: the decoration (`oqSp`) gives the chain's token the state after its
blocks of the row's cells. Its `KECCAK`s read, besides the tokens, the hinted row, the leaf digest and its walk's
windows, nodes and siblings (`OqD`, `oqWalkVals`), data values a re-choice keeps (`OqKeep`): `oq_loop0_knode`. Each
token is named by an atom of the body's leading run (`oq_toks`). The level-0 helpers and `opening_first` have no
token value: `KNode.of_noTok` (`B1/Common/KNodeStraight.lean`) applies to them.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Guest.Value.Keccak LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash

@[expose] public section

/-- The values a walk's climb reads: its windows, its nodes' and its siblings' cells. -/
def oqWalkVals (s : Oq) (w : ℕ × ℕ × ℕ) : List V :=
  (List.range (oqNpw s)).map (fun i ↦ .n (oqW s w.1 + i)) ++
    (List.range (s.pd + 1)).flatMap (fun l ↦ [.n (oqNode w.1 w.2.1 l), .n (oqNode w.1 w.2.1 l + 1)]) ++
    (List.range s.pd).flatMap (fun l ↦ [.n (oqSib w.1 l), .n (oqSib w.1 l + 1)])

/-- **A walk's climb reads its values only.** -/
theorem oqWalkSpec_congr {s : Oq} {w : ℕ × ℕ × ℕ} {σ σ' : Val} (h : ∀ v ∈ oqWalkVals s w, σ' v = σ v)
    (hw : OqWalkSpec σ s w) : OqWalkSpec σ' s w := by
  obtain ⟨q, leaf, hwin, hnode⟩ := hw
  have hs : oqSibsOf s.pd w.1 σ' = oqSibsOf s.pd w.1 σ := by
    simp only [oqSibsOf]
    exact List.map_congr_left fun l hl => by
      rw [h _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, hl, by simp⟩)),
        h _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, hl, by simp⟩))]
  refine ⟨q, leaf, fun i hi => ?_, fun l hl => ?_⟩
  · rw [h _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)))]
    exact hwin i hi
  · have hl' : l ∈ List.range (s.pd + 1) := List.mem_range.mpr (by omega)
    have h0 := h (.n (oqNode w.1 w.2.1 l)) (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨l, hl', by simp⟩)))
    have h1 := h (.n (oqNode w.1 w.2.1 l + 1)) (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨l, hl', by simp⟩)))
    have hn := hnode l hl
    unfold NodeAt at hn ⊢
    rw [h0, h1, hs]
    exact hn

/-- A deeper helper's data: its hinted row `R`, its leaf digest `R`'s, its walk climbing. -/
def OqD (s : Oq) (R : List E) (σ : Val) : Prop :=
  oq0Cells s σ = R ∧
    (σ (.n (oqDig s oqB0)), σ (.n (oqDig s oqB0 + 1))) = digestHalves (keccak256 (cellsBytes R)) ∧
    OqWalkSpec σ s (oq0Walk s)

/-- The values its data read: the row's, the digest's, the walk's. -/
def oqKeep (s : Oq) : List V :=
  (List.range s.ncells).map (fun j ↦ .n (oqB0 + j)) ++ [.n (oqDig s oqB0), .n (oqDig s oqB0 + 1)] ++
    oqWalkVals s (oq0Walk s)

/-- **A deeper helper's decoration**: its chain's token `k + 2` past `oqK1` the state after `k + 1` blocks of
`R`. -/
noncomputable def oqSp (s : Oq) (R : List E) (v : V) : KeccakState :=
  leafState s.ncells R (v.idx - oqK1 s oqB0 - 1)

/-- Each chain token of a deeper helper is named by an atom of its body's leading run. -/
theorem oq_toks : openingQueriesLoops.all (fun p ↦ p.2.2.2.base == 1 ||
    (List.range (p.2.2.2.oq.B - 1)).all fun k ↦ (leadAtoms (oqLoop0T p.2.2.2.oq p.2.1)).any
      (fun a ↦ (atomUses a).contains (.n (oqK1 p.2.2.2.oq oqB0 + k + 2)))) = true := by
  decide +kernel

theorem oq_not_free : ∀ p ∈ openingQueriesLoops, p.2.1 ∉ freeFns ∧ p.2.2.1 ∉ freeFns := by decide +kernel

/-- **A deeper loop helper is `KNode`** on its row `R`'s chain's states, its hinted row `R`, its leaf digest `R`'s,
its walk climbing. -/
theorem oq_loop0_knode {p : FnId × FnId × FnId × OqShape} (hp : p ∈ openingQueriesLoops) (hb : p.2.2.2.base ≠ 1)
    {tk : FnId → V → Bool} {σ : Val} {R : List E}
    (hK : ∀ v ∈ oqKeep p.2.2.2.oq, tk p.2.1 v = false ∧ v ∉ coreProgram.temps p.2.1)
    (ht : ∀ k, k + 1 < p.2.2.2.oq.B → tk p.2.1 (.n (oqK1 p.2.2.2.oq oqB0 + k + 2)) = true)
    (hD : OqD p.2.2.2.oq R σ) : KNode coreProgram tk p.2.1 σ (oqSp p.2.2.2.oq R) [] := by
  obtain ⟨-, fl, -, -, -, hfl, -, htail⟩ := oqFns_all p hp
  have hbody : fl.body = oqLoop0T p.2.2.2.oq p.2.1 := by
    unfold OqTail at htail
    split at htail
    · rename_i h; exact absurd h hb
    · exact htail
  refine KNode.of_exactAt (oq_not_free p hp).1 (OqD p.2.2.2.oq R) hD (fun σ' hσ hd => ?_)
    fun σ' rdm rd fn es vs hf hw hes hd hnm => ?_
  · have hk : ∀ v ∈ oqKeep p.2.2.2.oq, σ' v = σ v := fun v hv => hσ v (hK v hv).1 (hK v hv).2
    obtain ⟨h1, h2, h3⟩ := hd
    refine ⟨?_, ?_, oqWalkSpec_congr (fun v hv => hk v (List.mem_append_right _ hv)) h3⟩
    · rw [← h1, oq0Cells, oq0Cells]
      exact List.map_congr_left fun j hj => hk _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨j, hj, rfl⟩)))
    · rw [hk _ (List.mem_append_left _ (List.mem_append_right _ (by simp))),
        hk _ (List.mem_append_left _ (List.mem_append_right _ (by simp)))]
      exact h2
  rw [hfl] at hf
  cases hf
  obtain ⟨hR, hdig, hW⟩ := hd
  refine opening_queries_loop0_keccakExact hp hb hfl hw hes (fun k hk => ?_) (by rw [hR]; exact hdig) hW
  have hl' : (List.range (p.2.2.2.oq.B - 1)).all (fun k ↦ (leadAtoms (oqLoop0T p.2.2.2.oq p.2.1)).any
      (fun a ↦ (atomUses a).contains (.n (oqK1 p.2.2.2.oq oqB0 + k + 2)))) = true := by
    have := List.all_eq_true.mp oq_toks p hp
    simpa [hb] using this
  obtain ⟨a, ha, hu⟩ := List.any_eq_true.mp (List.all_eq_true.mp hl' k (List.mem_range.mpr (by omega)))
  have hm := leadAtoms_mem (σ := σ') (ss := fl.body) (by rw [hw]; simp) a (hbody ▸ ha)
  rw [hw] at hm
  have h := hnm _ (ht k hk) (Or.inr ⟨_, hm, List.contains_iff_mem.mp hu⟩)
  have e : (V.n (oqK1 p.2.2.2.oq oqB0 + k + 2)).idx - oqK1 p.2.2.2.oq oqB0 - 1 = k + 1 := by
    show oqK1 p.2.2.2.oq oqB0 + k + 2 - oqK1 p.2.2.2.oq oqB0 - 1 = k + 1
    omega
  rwa [oqSp, e, ← hR] at h

end
end LeanVM.Guest.B1
