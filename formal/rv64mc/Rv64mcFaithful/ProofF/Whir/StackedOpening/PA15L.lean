import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA8d

/-
  Rv64mcFaithful.ProofF.Whir.StackedOpening.PA15L

  **The Model's lengths the final level's reads give** (A15): `sample_queries` returns `count` queries
  (`sq_len`), and `merkle` one row of `leafWords` words per query (`merkle_len`).

  ## Main results

  * `sq_len`, `merkle_len`
-/

namespace Rv64mc.ProofF.Whir.StackedOpening.A15

theorem qc_le (w : BitVec 128) (bl : BitVec 64) (d count : Nat) :
    ∀ fuel s (res : List (BitVec 64)), res.length ≤ count →
      (Model.queryChunks w bl d count fuel s res).length ≤ count
  | 0, _, _, h => h
  | fuel + 1, s, res, h => by
    simp only [Model.queryChunks]
    split_ifs with hc
    · exact qc_le w bl d count fuel _ _ (by simp only [List.length_append, List.length_singleton]; omega)
    · exact h

theorem qc_ge (w : BitVec 128) (bl : BitVec 64) (d count : Nat) :
    ∀ fuel s (res : List (BitVec 64)), res.length ≤ (Model.queryChunks w bl d count fuel s res).length
  | 0, _, _ => le_refl _
  | fuel + 1, s, res => by
    simp only [Model.queryChunks]
    split_ifs with hc
    · have := qc_ge w bl d count fuel (s + d) (res ++ [(w >>> (s % 128)).setWidth 64 &&& (bl - 1#64)])
      simp only [List.length_append, List.length_singleton] at this
      omega
    · exact le_refl _

theorem qc_step (w : BitVec 128) (bl : BitVec 64) {d count fuel : Nat} {res : List (BitVec 64)} (hd : d ≤ 128)
    (h : res.length < count) (hf : 0 < fuel) : res.length < (Model.queryChunks w bl d count fuel 0 res).length := by
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  simp only [Model.queryChunks]
  rw [ite_eq_left (show 0 + d ≤ 128 ∧ res.length < count from ⟨by omega, h⟩)]
  have := qc_ge w bl d count f (0 + d) (res ++ [(w >>> (0 % 128)).setWidth 64 &&& (bl - 1#64)])
  simp only [List.length_append, List.length_singleton] at this
  omega

theorem sql_len (bl : BitVec 64) {d count : Nat} (hd : d ≤ 128) :
    ∀ fuel (res : List (BitVec 64)) (t : Model.TState) qs t', res.length ≤ count → count - res.length ≤ fuel →
      (Model.sampleQueriesLoop bl d count fuel res).run t = some (qs, t') → qs.length = count
  | 0, res, t, qs, t', h1, h2, h => by
    simp only [Model.sampleQueriesLoop] at h
    cases h
    omega
  | fuel + 1, res, t, qs, t', h1, h2, h => by
    simp only [Model.sampleQueriesLoop] at h
    split at h
    · rename_i hlt
      have e1 := qc_le (Model.sampleWord t.sponge.sample.1) bl d count count 0 res h1
      have e2 := qc_step (Model.sampleWord t.sponge.sample.1) bl hd hlt (fuel := count) (by omega)
      exact sql_len bl hd fuel _ { t with sponge := t.sponge.sample.2 } qs t' e1 (by omega) h
    · cases h
      omega

/-- **`sample_queries` returns `count` queries.** -/
theorem sq_len {bl : BitVec 64} {count : Nat} {t t' : Model.TState} {qs : List (BitVec 64)}
    (h : (Model.sampleQueriesRust bl count).run t = some (qs, t')) : qs.length = count := by
  unfold Model.sampleQueriesRust at h
  cases hd : Model.log2StrictRust bl with
  | none =>
    simp only [hd, Model.TM.ofOption, StateT.run, bind, StateT.bind] at h
    exact absurd h (by intro h; cases h)
  | some d =>
    simp only [hd, Model.TM.ofOption, StateT.run, bind, StateT.bind] at h
    have hd' : d ≤ 128 := by
      rw [Model.log2StrictRust_eq] at hd
      unfold LeanVM.Protocol.Verifier.log2Strict at hd
      split_ifs at hd with hc
      cases hd
      unfold LeanVM.Protocol.Verifier.bitLength
      rw [ite_eq_right (show ¬ bl.toNat = 0 by omega)]
      have := (Nat.log2_lt (by omega)).2 (bl.isLt)
      omega
    exact sql_len bl hd' count [] t qs t' (by simp) (by simp) h

/-- **`merkle` returns one row per query, each of `leafWords` words.** -/
theorem merkle_len {root : List (BitVec 8)} {bl : BitVec 64} {qs : List (BitVec 64)} {lw : Nat}
    {t t' : Model.TState} {rows : List (List (BitVec 64))}
    (h : (Model.TM.merkle root bl qs lw).run t = some (rows, t')) :
    rows.length = qs.length ∧ ∀ w ∈ rows, w.length = lw := by
  change Model.TM.merkle root bl qs lw t = _ at h
  unfold Model.TM.merkle at h
  split at h
  · cases h
  split at h
  · cases h
  dsimp only at h
  split_ifs at h with h1 h2 h3
  cases h
  refine ⟨by rw [← h2]; simp, fun w hw => ?_⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hw
  have := List.all_eq_true.1 h1 p hp
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  exact this.1

end Rv64mc.ProofF.Whir.StackedOpening.A15
