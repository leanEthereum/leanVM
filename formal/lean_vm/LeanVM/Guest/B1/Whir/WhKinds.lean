/-
  LeanVM.Guest.B1.Whir.WhKinds

  The guest's token values (`guestTk`) at the opening's and the WHIR transcript's functions: the kinds their `KNode`
  lemmas take.
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefKindsDefs
public import LeanVM.Guest.B1.Fs.SqueezePointKNode
public import LeanVM.Guest.B1.Fs.MessageKNode
public import LeanVM.Guest.B1.Fs.TailRoundKNode
public import LeanVM.Guest.B1.Whir.LevelPositionsKNode
public import LeanVM.Guest.B1.Opening.Level0KNode
public import LeanVM.Guest.B1.Opening.OqKNode
public import LeanVM.Guest.B1.Merkle.CapKeccak

/-!
# Kinds of the opening's functions

Each is one kernel evaluation of `guestTk` (`RefKindsDefs`) at the values a family's `KNode` lemma names.
-/

namespace LeanVM.Guest.B1

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec

@[expose] public section

/-- A function whose token bits are none has no token value. -/
theorem guestTk_none {f : FnId} (h : tokBits f = 0) (v : V) : guestTk f v = false := by
  simp [guestTk, tkOf, tb, h]

/-- `verify_merkle_cap` has no token value. -/
theorem cap_noTok : ∀ p ∈ merkleCapNames, tokBits p.1 = 0 := by decide +kernel

/-- The level-0 loop helpers and the first opening have no token value. -/
theorem oq_noTok : ∀ p ∈ openingQueriesLoops, p.2.2.2.base = 1 → tokBits p.2.1 = 0 ∧ tokBits p.2.2.1 = 0 := by
  decide +kernel

private theorem oq_kindsB : ∀ p ∈ openingQueriesLoops, p.2.2.2.base ≠ 1 →
    (∀ v ∈ oqKeep p.2.2.2.oq, guestTk p.2.1 v = false ∧ v ∉ coreProgram.temps p.2.1) ∧
    ∀ k < p.2.2.2.oq.B - 1, guestTk p.2.1 (.n (oqK1 p.2.2.2.oq oqB0 + k + 2)) = true := by
  decide +kernel

/-- The kinds `oq_loop0_knode` takes. -/
theorem oq_kinds {p : FnId × FnId × FnId × OqShape} (hp : p ∈ openingQueriesLoops) (hb : p.2.2.2.base ≠ 1) :
    (∀ v ∈ oqKeep p.2.2.2.oq, guestTk p.2.1 v = false ∧ v ∉ coreProgram.temps p.2.1) ∧
    ∀ k, k + 1 < p.2.2.2.oq.B → guestTk p.2.1 (.n (oqK1 p.2.2.2.oq oqB0 + k + 2)) = true :=
  ⟨(oq_kindsB p hp hb).1, fun k hk => (oq_kindsB p hp hb).2 k (by omega)⟩

theorem spf_kinds : ∀ n ∈ spfDeployed, SpfKinds guestTk n := by unfold SpfKinds; decide +kernel

theorem om_kinds : ∀ p ∈ omDeployed, OmKinds guestTk p := by unfold OmKinds; decide +kernel

theorem otr_kinds : OtrKinds guestTk := by unfold OtrKinds; decide +kernel

theorem lp_kinds : ∀ e ∈ Whir.lpTable, (guestTk e.2.1 (.n 10) = false ∧ guestTk e.2.1 (.n 11) = false) ∧
    guestTk e.2.1 (.n 6) = true ∧ guestTk e.2.1 (.n 12) = true := by
  decide +kernel

/-- A row's kept values neither tokens nor temporaries, as one evaluation. -/
noncomputable def l0KeepB (f : FnId) (z b kL : ℕ) : Bool :=
  (List.range (l0N z)).all (fun j ↦ !guestTk f (.n (b + j)) && !(coreProgram.temps f).contains (.n (b + j))) &&
    [l0Dig kL, l0Dig kL + 1].all fun k ↦ !guestTk f (.n k) && !(coreProgram.temps f).contains (.n k)

/-- A row's chain's tokens tokens, as one evaluation. -/
noncomputable def l0ToksB (f : FnId) (kL : ℕ) : Bool :=
  (List.range (l0Oq.B - 1)).all fun k ↦ guestTk f (.n (kL + k + 2))

private theorem l0_kindsB : (List.range 32).all (fun z ↦
    l0KeepB (level0RowFns.getD z 1) z 2 (l0K1 z 2) && l0ToksB (level0RowFns.getD z 1) (l0K1 z 2) &&
    l0KeepB (level0RowsFns.getD z 1) z 3 (l0K1 z 3) &&
    l0KeepB (level0RowsFns.getD z 1) z (l0B1 z) (l0K1 z (l0B1 z)) &&
    l0ToksB (level0RowsFns.getD z 1) (l0K1 z 3) && l0ToksB (level0RowsFns.getD z 1) (l0K1 z (l0B1 z))) = true := by
  decide +kernel

theorem l0Keep_of {f : FnId} {z b kL : ℕ} (h : l0KeepB f z b kL = true) : L0Keep guestTk f z b kL := by
  simp only [l0KeepB, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true',
    Bool.and_eq_true] at h
  rintro v (⟨j, hj, rfl⟩ | rfl | rfl)
  · exact ⟨(h.1 j hj).1, by simpa using (h.1 j hj).2⟩
  · exact ⟨(h.2 _ (by simp)).1, by simpa using (h.2 _ (by simp)).2⟩
  · exact ⟨(h.2 _ (by simp)).1, by simpa using (h.2 _ (by simp)).2⟩

theorem l0Toks_of {f : FnId} {kL : ℕ} (h : l0ToksB f kL = true) : L0Toks guestTk f kL := fun k hk => by
  simp only [l0ToksB, List.all_eq_true, List.mem_range] at h
  exact h k (by omega)

theorem l0_kinds {z : ℕ} (hz : z < 32) :
    L0Keep guestTk (level0RowFns.getD z 1) z 2 (l0K1 z 2) ∧ L0Toks guestTk (level0RowFns.getD z 1) (l0K1 z 2) ∧
    L0Keep guestTk (level0RowsFns.getD z 1) z 3 (l0K1 z 3) ∧
    L0Keep guestTk (level0RowsFns.getD z 1) z (l0B1 z) (l0K1 z (l0B1 z)) ∧
    L0Toks guestTk (level0RowsFns.getD z 1) (l0K1 z 3) ∧
    L0Toks guestTk (level0RowsFns.getD z 1) (l0K1 z (l0B1 z)) := by
  have h := List.all_eq_true.mp l0_kindsB z (List.mem_range.mpr hz)
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, g⟩ := h
  exact ⟨l0Keep_of a, l0Toks_of b, l0Keep_of c, l0Keep_of d, l0Toks_of e, l0Toks_of g⟩

end
end LeanVM.Guest.B1
