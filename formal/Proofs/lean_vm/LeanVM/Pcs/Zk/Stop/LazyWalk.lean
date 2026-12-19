module

public import LeanVM.Pcs.Zk.Stop.Program
public import LeanVM.Pcs.Zk.Step.LazyWalk

/-!
# The Merkle-lazy run of a stopped script that follows the verifier's program

`lazyWalkStop`: `lazyWalk` for the script and the program stopped at the first of `n₀` challenges
after `s₀` (`stopScript`, `stopInK`), the pair that follows `R` unstopped. In every outcome of the
run: a grind found no nonce; or one of the challenges `s₀` to `s₀ + n₀ - 1` of the history is in
`K`; or the conclusion of `lazyWalk`, about the unstopped program. The stopped pair ends at a
challenge in `K`, and passes through the others: an opening ends the stop, and what follows it
is the walk of `lazyWalk`.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanPcs.Natural (absorb_natural squeeze_natural absorbNonce_natural
  findNonceBelow_natural claimSeedWith_natural oodPointWith_natural)

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.Whir.Complete (Follows Commits answerOf)
open LeanVM.Protocol.EndToEnd.Sound (Moves moves_sumcheckRoundPoly moves_sumcheck
  moves_sampleQueriesAux)
open LeanVM.Prover (Script findNonceBelow)
open LeanPcs.Prover
open OracleComp OracleSpec

/-- A challenge sampled when the history holds `s₀` to `s₀ + n₀ - 1` challenges is in the window
of `s₀` challenges skipped and `n₀` taken. -/
theorem mem_window_snoc (l : List E) (c : E) (s₀ n₀ : ℕ) (h₁ : s₀ ≤ l.length)
    (h₂ : l.length < s₀ + n₀) : c ∈ ((l ++ [c]).drop s₀).take n₀ := by
  rw [List.drop_append_of_le_length h₁, List.take_append]
  have h : 0 < n₀ - (l.drop s₀).length := by simp only [List.length_drop]; omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  rw [hm]
  simp

section Walk

variable {A B : Type} [Inhabited B] (fuel : ℕ) (fallback : History → ℕ × List ℕ)

/-- **The Merkle-lazy run of a stopped script that follows the verifier's program.** The pair of
`lazyWalk` stopped by `stopScript s n`, `stopInK s n`, after `s₀ - s` challenges of the history
(the window of `s₀` skipped and `n₀` taken), with the challenges of the window so far none in `K`
(`hI`). In every outcome of the run: a grind found no nonce; or a challenge of the window of the
final history is in `K`; or the conclusion of `lazyWalk`, with the verifier's run on the
unstopped program. -/
theorem lazyWalkStop {g : ℕ → Prop} {cP : Prop} {Qm : A → Prop} {R : Commits → B → A → Prop}
    {Qc : List E → A → Prop} (s₀ n₀ : ℕ) (T : Tree) (width₀ row₀ len : ℕ)
    (hshape : RowShaped width₀ row₀ T.word) (hlen : ∀ x, (leafBytesOf T x).length = len)
    (h80 : len ≠ 80)
    (hclash : ∀ x < 2 ^ T.height, ∀ x' < 2 ^ T.height, leafBytesOf T x = leafBytesOf T x' →
      leafDigestOf T x = leafDigestOf T x')
    (P : VerifierProgram A) :
    ∀ (S : Script B) (s n : ℕ) (sp : Sponge) (rest : List (Tree × ℕ × ℕ)) (front back : Bytes)
      (heard : History) (σ : RomSim) (c : RomCache),
      s = s₀ - (challengesOf heard).length →
      n + ((challengesOf heard).length - s₀) = n₀ →
      (challengesOf heard).length ≤ s₀ + n₀ →
      Follows R S P (cmts T width₀ rest) → Moves g cP Qm (fun _ ↦ False) P →
      Tracks (fun w ↦ 8 * w ≠ len) Qc (challengesOf heard) P →
      (sp.ground = none ∨ P.StartsSample fun _ ↦ False) →
      NodesIn c T.height T.levels → (∀ b ∈ rest, BuiltOK len c b) →
      ∀ z ∈ support (runR ((((stopScript s n S).moves id (scriptWords T rest)).interp
          (driveLazy lazyOps fuel fallback)).run
          ⟨stopInK s n P, sp, drvTrees T row₀ rest, front, back, heard, false, false, false⟩) σ c),
        z.1.1.2.failed = true ∨
          (∃ x ∈ ((challengesOf z.1.1.2.heard).drop s₀).take n₀, inK x = true) ∨
          (EdgesLe σ z.1.2 ∧
            CFrame len (leafBytesOf T) (leafDigestOf T) (2 ^ T.height) c z.2 ∧
            ∃ (F Bk : Bytes) (a : A) (st : PcsState),
              z.1.1.2.failed = false ∧ z.1.1.2.front = front ++ F ∧
              z.1.1.2.back = Bk ++ back ∧ st.proof = [] ∧ Qc (challengesOf z.1.1.2.heard) a ∧
              ∀ (H : Bytes → Id Digest320) (π : KeccakState → Id KeccakState),
                HashExt z.2 H → PermExt z.1.2 π →
                runH (M := Id) H π P ⟨sp, F ++ Bk, vRoots T width₀ row₀ rest⟩ = some (a, st)) := by
  induction P with
  | ret b =>
    intro S s n sp rest front back heard σ c hs hn hl hF hM hT hg hN hB z hz
    cases S <;> simp only [Follows] at hF
    simp only [stopInK, stopScript, Script.moves, Rpm.Free.interp_pure, StateT.run_pure, runR_pure,
      support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact Or.inr (Or.inr ⟨EdgesLe.refl _, CFrame.refl _ _ _ _ _, [], [], b,
      ⟨sp, [], vRoots T width₀ row₀ rest⟩, rfl, (List.append_nil _).symm, rfl, rfl, hT,
      fun H π _ _ ↦ rfl⟩)
  | fail =>
    intro S s n sp rest front back heard σ c hs hn hl hF
    cases S <;> simp only [Follows] at hF
  | read k ih =>
    intro S s n sp rest front back heard σ c hs hn hl hF hM hT hg hN hB z hz
    cases S <;> simp only [Follows] at hF
    rename_i x S
    have hg0 : sp.ground = none := hg.resolve_right fun h ↦ h
    simp only [stopInK, stopScript, Script.moves, Rpm.Free.interp_query, StateT.run_bind,
      driveLazy_send, bind_assoc, pure_bind] at hz
    rw [runR_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    obtain ⟨he₁, hc₁, hfz⟩ := (isHP_absorb sp x dsObserve).frozen_perm σ c y hy
    have hgr := ground_of_absorb hy
    rcases ih x S s n y.1.1 rest (front ++ x.toBytes) back
        (heard ++ [(⟨.send x, ()⟩ : (q : Move Word) × q.Answer)]) y.1.2 y.2
        (by rw [challengesOf_snoc_send]; exact hs) (by rw [challengesOf_snoc_send]; exact hn)
        (by rw [challengesOf_snoc_send]; exact hl) hF
        (hM x) (by rw [challengesOf_snoc_send]; exact hT x) (.inl (hgr.trans hg0))
        (fun l hl j hj ↦ hc₁ (hN l hl j hj)) (fun b hb ↦ (hB b hb).mono hc₁) z hz with
      hfail | hK | ⟨he, hcf, F, Bk, a, st, hnf, hfront, hback, hst, hQ, hrun⟩
    · exact Or.inl hfail
    · exact Or.inr (Or.inl hK)
    · refine Or.inr (Or.inr ⟨he₁.trans he, (CFrame.of_le hc₁).trans hcf, x.toBytes ++ F, Bk, a,
        st, hnf, by rw [hfront, List.append_assoc], hback, hst, hQ, fun H π hH hπ ↦ ?_⟩)
      have h := hrun H π hH hπ
      rw [← hfz π (hπ.mono he)] at h
      rw [List.append_assoc]
      simp only [runH, takeScalar_toBytes_append, hg0]
      exact h
  | sample k ih =>
    intro S s n sp rest front back heard σ c hs hn hl hF hM hT hg hN hB z hz
    cases S <;> simp only [Follows] at hF
    rename_i S
    cases s with
    | succ s' =>
      simp only [stopInK, stopScript, Script.moves, Rpm.Free.interp_query, StateT.run_bind,
        driveLazy_sample, bind_assoc, pure_bind] at hz
      rw [runR_bind, mem_support_bind_iff] at hz
      obtain ⟨y, hy, hz⟩ := hz
      obtain ⟨he₁, hc₁, hfz⟩ := (isHP_squeeze sp).frozen_perm σ c y hy
      have hgr := ground_of_squeeze hy
      rcases ih y.1.1.1 (S y.1.1.1) s' n y.1.1.2 rest front back
          (heard ++ [(⟨.sample, y.1.1.1⟩ : (q : Move Word) × q.Answer)]) y.1.2
          y.2 (by rw [challengesOf_snoc_sample, List.length_append]; simp only [List.length_cons,
            List.length_nil]; omega)
          (by rw [challengesOf_snoc_sample, List.length_append]; simp only [List.length_cons,
            List.length_nil]; omega)
          (by rw [challengesOf_snoc_sample, List.length_append]; simp only [List.length_cons,
            List.length_nil]; omega)
          (hF _) (hM _) (by rw [challengesOf_snoc_sample]; exact hT _) (.inl hgr)
          (fun l hl j hj ↦ hc₁ (hN l hl j hj)) (fun b hb ↦ (hB b hb).mono hc₁) z hz with
        hfail | hK | ⟨he, hcf, F, Bk, a, st, hnf, hfront, hback, hst, hQ, hrun⟩
      · exact Or.inl hfail
      · exact Or.inr (Or.inl hK)
      · refine Or.inr (Or.inr ⟨he₁.trans he, (CFrame.of_le hc₁).trans hcf, F, Bk, a, st, hnf,
          hfront, hback, hst, hQ, fun H π hH hπ ↦ ?_⟩)
        have h := hrun H π hH hπ
        rw [← hfz π (hπ.mono he)] at h
        simp only [runH]
        exact h
    | zero =>
      cases n with
      | zero =>
        simp only [stopInK, stopScript, Script.moves, Rpm.Free.interp_query, StateT.run_bind,
          driveLazy_sample, bind_assoc, pure_bind] at hz
        rw [runR_bind, mem_support_bind_iff] at hz
        obtain ⟨y, hy, hz⟩ := hz
        obtain ⟨he₁, hc₁, hfz⟩ := (isHP_squeeze sp).frozen_perm σ c y hy
        have hgr := ground_of_squeeze hy
        rcases lazyWalk fuel fallback T width₀ row₀ len hshape hlen h80 hclash (k y.1.1.1)
            (S y.1.1.1) y.1.1.2 rest front back
            (heard ++ [(⟨.sample, y.1.1.1⟩ : (q : Move Word) × q.Answer)]) y.1.2
            y.2 (hF _) (hM _) (by rw [challengesOf_snoc_sample]; exact hT _) (.inl hgr)
            (fun l hl j hj ↦ hc₁ (hN l hl j hj)) (fun b hb ↦ (hB b hb).mono hc₁) z hz with
          hfail | ⟨he, hcf, F, Bk, a, st, hnf, hfront, hback, hst, hQ, hrun⟩
        · exact Or.inl hfail
        · refine Or.inr (Or.inr ⟨he₁.trans he, (CFrame.of_le hc₁).trans hcf, F, Bk, a, st, hnf,
            hfront, hback, hst, hQ, fun H π hH hπ ↦ ?_⟩)
          have h := hrun H π hH hπ
          rw [← hfz π (hπ.mono he)] at h
          simp only [runH]
          exact h
      | succ n' =>
        simp only [stopInK, stopScript, Script.moves, Rpm.Free.interp_query, StateT.run_bind,
          driveLazy_sample, bind_assoc, pure_bind] at hz
        rw [runR_bind, mem_support_bind_iff] at hz
        obtain ⟨y, hy, hz⟩ := hz
        obtain ⟨he₁, hc₁, hfz⟩ := (isHP_squeeze sp).frozen_perm σ c y hy
        have hgr := ground_of_squeeze hy
        by_cases hK : inK y.1.1.1 = true
        · simp only [hK, ↓reduceIte, Script.moves, Rpm.Free.interp_pure, StateT.run_pure,
            runR_pure, support_pure, Set.mem_singleton_iff] at hz
          subst hz
          refine Or.inr (Or.inl ⟨y.1.1.1, ?_, hK⟩)
          show y.1.1.1 ∈ ((challengesOf (heard ++ [(⟨.sample, y.1.1.1⟩ :
            (q : Move Word) × q.Answer)])).drop s₀).take n₀
          rw [challengesOf_snoc_sample]
          exact mem_window_snoc _ _ _ _ (by omega) (by omega)
        · simp only [hK, Bool.false_eq_true, ↓reduceIte] at hz
          rcases ih y.1.1.1 (S y.1.1.1) 0 n' y.1.1.2 rest front back
              (heard ++ [(⟨.sample, y.1.1.1⟩ : (q : Move Word) × q.Answer)]) y.1.2
              y.2 (by rw [challengesOf_snoc_sample, List.length_append]; simp only
                [List.length_cons, List.length_nil]; omega)
              (by rw [challengesOf_snoc_sample, List.length_append]; simp only [List.length_cons,
                List.length_nil]; omega)
              (by rw [challengesOf_snoc_sample, List.length_append]; simp only [List.length_cons,
                List.length_nil]; omega)
              (hF _) (hM _) (by rw [challengesOf_snoc_sample]; exact hT _) (.inl hgr)
              (fun l hl j hj ↦ hc₁ (hN l hl j hj)) (fun b hb ↦ (hB b hb).mono hc₁) z hz with
            hfail | hK' | ⟨he, hcf, F, Bk, a, st, hnf, hfront, hback, hst, hQ, hrun⟩
          · exact Or.inl hfail
          · exact Or.inr (Or.inl hK')
          · refine Or.inr (Or.inr ⟨he₁.trans he, (CFrame.of_le hc₁).trans hcf, F, Bk, a, st, hnf,
              hfront, hback, hst, hQ, fun H π hH hπ ↦ ?_⟩)
            have h := hrun H π hH hπ
            rw [← hfz π (hπ.mono he)] at h
            simp only [runH]
            exact h
  | grind bits k ih =>
    intro S s n sp rest front back heard σ c hs hn hl hF hM hT hg hN hB z hz
    cases S <;> simp only [Follows] at hF
    rename_i S
    have hg0 : sp.ground = none := hg.resolve_right fun h ↦ h
    simp only [stopInK, stopScript, Script.moves, Rpm.Free.interp_query, StateT.run_bind,
      driveLazy_grind, bind_assoc] at hz
    rw [runR_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    obtain ⟨he₁, hc₁, hfz⟩ := (isHP_findNonceBelow bits sp fuel).frozen_perm σ c y hy
    rcases hn' : y.1.1 with _ | n₁
    · rw [hn'] at hz
      simp only [pure_bind] at hz
      obtain ⟨a', heard', hrun'⟩ := interp_driveLazy_stopped fuel fallback
        ((stopScript s n S).moves id (scriptWords T rest))
        (LazyDriver.hear (⟨.grind bits (stopInK s n k), sp, drvTrees T row₀ rest, front, back,
          heard, false, true, true⟩ : LazyDriver A) .grind ()) rfl
      rw [hrun', runR_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact Or.inl rfl
    · rw [hn'] at hz
      simp only [bind_assoc, pure_bind] at hz
      rw [runR_bind, mem_support_bind_iff] at hz
      obtain ⟨y', hy', hz⟩ := hz
      obtain ⟨he₂, hc₂, hfz'⟩ := (isHP_absorbNonce sp n₁).frozen_perm y.1.2 y.2 y' hy'
      have hc₁₂ : c ≤ y'.2 := hc₁.trans hc₂
      rcases ih S s n y'.1.1.2 rest (front ++ n₁.toBytes) back
          (heard ++ [(⟨.grind, ()⟩ : (q : Move Word) × q.Answer)]) y'.1.2 y'.2
          (by rw [challengesOf_snoc_grind]; exact hs) (by rw [challengesOf_snoc_grind]; exact hn)
          (by rw [challengesOf_snoc_grind]; exact hl) hF
          hM.2.2 (by rw [challengesOf_snoc_grind]; exact hT) (.inr hM.2.1)
          (fun l hl j hj ↦ hc₁₂ (hN l hl j hj)) (fun b hb ↦ (hB b hb).mono hc₁₂) z hz with
        hfail | hK | ⟨he, hcf, F, Bk, a, st, hnf, hfront, hback, hst, hQ, hrun⟩
      · exact Or.inl hfail
      · exact Or.inr (Or.inl hK)
      · refine Or.inr (Or.inr ⟨(he₁.trans he₂).trans he, (CFrame.of_le hc₁₂).trans hcf,
          n₁.toBytes ++ F, Bk, a, st, hnf, by rw [hfront, List.append_assoc], hback, hst, hQ,
          fun H π hH hπ ↦ ?_⟩)
        have hfind := hfz π (hπ.mono (he₂.trans he))
        rw [hn', findNonceBelow_id] at hfind
        have hpow := powOk_of_findNonce π hfind
        have h := hrun H π hH hπ
        rw [← hfz' π (hπ.mono he)] at h
        rw [List.append_assoc]
        simp only [runH, takeScalar_toBytes_append, hg0]
        change (if powOk bits (absorbNonce (m := Id) π sp n₁).1 = true then _ else _) = _
        simp only [powStep, Id.run] at hpow
        simp only [hpow, ↓reduceIte]
        exact h
  | commit ht w r k ih =>
    intro S s n sp rest front back heard σ c hs hn hl hF hM hT hg hN hB z hz
    cases S <;> simp only [Follows] at hF
    rename_i W S
    obtain ⟨hW, hF⟩ := hF
    have hg0 : sp.ground = none := hg.resolve_right fun h ↦ h
    simp only [stopInK, stopScript, Script.moves, Rpm.Free.interp_query, StateT.run_bind,
      driveLazy_commit, bind_assoc, pure_bind, id_eq] at hz
    rw [runR_bind, mem_support_bind_iff] at hz
    obtain ⟨y₁, hy₁, hz⟩ := hz
    obtain ⟨hs₁, hc₁, hht, hwd, hLv, hNd⟩ := mem_support_runR_buildTreeH ht W hy₁
    rw [runR_bind, mem_support_bind_iff] at hz
    obtain ⟨y₂, hy₂, hz⟩ := hz
    obtain ⟨he₂, hc₂, hfz₂⟩ := (isHP_absorb sp (rootScalars y₁.1.1.root).1 dsObserve).frozen_perm
      y₁.1.2 y₁.2 y₂ hy₂
    rw [runR_bind, mem_support_bind_iff] at hz
    obtain ⟨y₃, hy₃, hz⟩ := hz
    obtain ⟨he₃, hc₃, hfz₃⟩ := (isHP_absorb y₂.1.1 (rootScalars y₁.1.1.root).2
      dsObserve).frozen_perm y₂.1.2 y₂.2 y₃ hy₃
    rw [hs₁] at he₂
    have hgr : y₃.1.1.ground = none :=
      ((ground_of_absorb hy₃).trans (ground_of_absorb hy₂)).trans hg0
    have hc₂₃ : y₁.2 ≤ y₃.2 := hc₂.trans hc₃
    have hc₁₃ : c ≤ y₃.2 := hc₁.trans hc₂₃
    have hwords : scriptWords T (rest ++ [(y₁.1.1, w, r)]) = scriptWords T rest ++ [W] := by
      simp [scriptWords, hwd]
    have htrees : drvTrees T row₀ (rest ++ [(y₁.1.1, w, r)]) =
        drvTrees T row₀ rest ++ [(y₁.1.1, r)] := by
      simp [drvTrees, eraseTrees]
    have hcm : cmts T width₀ (rest ++ [(y₁.1.1, w, r)]) = cmts T width₀ rest ++ [(ht, w, W)] := by
      simp [cmts, hht, hwd]
    have hroots : vRoots T width₀ row₀ (rest ++ [(y₁.1.1, w, r)]) =
        vRoots T width₀ row₀ rest ++ [(y₁.1.1.root, ht, w, r)] := by
      simp [vRoots, hht]
    have hB' : ∀ b ∈ rest ++ [(y₁.1.1, w, r)], BuiltOK len y₃.2 b := by
      intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact (hB b hb).mono hc₁₃
      · obtain rfl := List.mem_singleton.mp hb
        refine ⟨?_, ?_, ?_, hT.1⟩
        · show LeavesIn y₃.2 y₁.1.1.height y₁.1.1.word y₁.1.1.levels
          rw [hht, hwd]
          exact hLv.mono hc₂₃
        · show NodesIn y₃.2 y₁.1.1.height y₁.1.1.levels
          rw [hht]
          exact fun l hl j hj ↦ hc₂₃ (hNd l hl j hj)
        · show RowShaped w r y₁.1.1.word
          rw [hwd]
          exact hW
    rcases ih S s n y₃.1.1 (rest ++ [(y₁.1.1, w, r)])
        (front ++ ((rootScalars y₁.1.1.root).1.toBytes ++ (rootScalars y₁.1.1.root).2.toBytes))
        back (heard ++ [(⟨.commit W, ()⟩ : (q : Move Word) × q.Answer)]) y₃.1.2 y₃.2
        (by rw [challengesOf_snoc_commit]; exact hs) (by rw [challengesOf_snoc_commit]; exact hn)
        (by rw [challengesOf_snoc_commit]; exact hl)
        (by rw [hcm]; exact hF) hM.2
        (by rw [challengesOf_snoc_commit]; exact hT.2) (.inl hgr)
        (fun l hl j hj ↦ hc₁₃ (hN l hl j hj)) hB' z (by rw [hwords, htrees]; exact hz) with
      hfail | hK | ⟨he, hcf, F, Bk, a, st, hnf, hfront, hback, hst, hQ, hrun⟩
    · exact Or.inl hfail
    · exact Or.inr (Or.inl hK)
    · refine Or.inr (Or.inr ⟨(he₂.trans he₃).trans he, (CFrame.of_le hc₁₃).trans hcf,
        ((rootScalars y₁.1.1.root).1.toBytes ++ (rootScalars y₁.1.1.root).2.toBytes) ++ F, Bk, a,
        st, hnf, by rw [hfront, List.append_assoc], hback, hst, hQ, fun H π hH hπ ↦ ?_⟩)
      have h := hrun H π hH hπ
      rw [hroots, ← hfz₃ π (hπ.mono he), ← hfz₂ π (hπ.mono (he₃.trans he))] at h
      rw [List.append_assoc ((rootScalars y₁.1.1.root).1.toBytes ++
        (rootScalars y₁.1.1.root).2.toBytes) F Bk]
      simp only [runH, LeanPcs.Complete.takeRoot_rootScalars, hg0]
      exact h
  | query i ps k ih =>
    intro S s n sp rest front back heard σ c hs hn hl hF hM hT hg hN hB z hz
    cases S <;> simp only [Follows] at hF
    rename_i S
    obtain ⟨rows, hans, hlt, hF⟩ := hF
    have hg0 : sp.ground = none := hg.resolve_right fun h ↦ h
    rw [answerOf] at hans
    obtain ⟨C, hC, rfl⟩ := Option.map_eq_some_iff.mp hans
    have hlt' := hlt C hC
    obtain ⟨tr, wd, rw', tl, hCeq, hdrv, hroot, hword, hth, htl, hsh, hcases⟩ :
        ∃ (tr : Tree) (wd rw' : ℕ) (tl : Tree), C = (tr.height, wd, tr.word) ∧
          (drvTrees T row₀ rest)[i]? = some (tl, rw') ∧
          (vRoots T width₀ row₀ rest)[i]? = some (tr.root, tr.height, wd, rw') ∧
          (scriptWords T rest).getD i (fun _ ↦ []) = tr.word ∧
          tl.height = tr.height ∧ tl.levels = tr.levels ∧ RowShaped wd rw' tr.word ∧
          ((i = 0 ∧ T = tr) ∨ (i ≠ 0 ∧ ∃ b ∈ rest, b.1 = tr ∧ b.2.1 = wd)) := by
      cases i with
      | zero =>
        simp only [cmts, List.getElem?_cons_zero, Option.some.injEq] at hC
        subst hC
        exact ⟨T, width₀, row₀, ⟨T.height, fun _ ↦ [], T.levels⟩, rfl, rfl, rfl, rfl, rfl, rfl,
          hshape, Or.inl ⟨rfl, rfl⟩⟩
      | succ j =>
        simp only [cmts, List.getElem?_cons_succ, List.getElem?_map] at hC
        obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hC
        exact ⟨b.1, b.2.1, b.2.2, b.1, rfl, by simp [drvTrees, eraseTrees, hb],
          by simp [vRoots, hb], by simp [scriptWords, List.getD_eq_getElem?_getD, hb], rfl, rfl,
          (hB b (List.mem_of_getElem? hb)).2.2.1,
          Or.inr ⟨Nat.succ_ne_zero j, b, List.mem_of_getElem? hb, rfl, rfl⟩⟩
    subst hCeq
    have hrows : (ps.map (· % 2 ^ tl.height)).map tr.word =
        ps.map fun q ↦ tr.word (q % 2 ^ tr.height) := by
      rw [hth, List.map_map]
      rfl
    simp only [stopInK, stopScript, Script.moves] at hz
    rw [Rpm.Free.interp_query, StateT.run_bind,
      driveLazy_query_some fuel fallback i ps k sp _ front back heard tl rw' hdrv, pure_bind] at hz
    simp only [hword] at hz
    rw [Rpm.Free.interp_query, StateT.run_bind,
      driveLazy_rows fuel fallback _ i ps k sp _ front back _ tl rw' hdrv, bind_assoc] at hz
    simp only [hword, pure_bind] at hz
    rw [runR_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    have key : y.1.2 = σ ∧ CFrame len (leafBytesOf T) (leafDigestOf T) (2 ^ T.height) c y.2 ∧
        ∀ c', CFrame len (leafBytesOf T) (leafDigestOf T) (2 ^ T.height) y.2 c' →
          (∀ q ∈ ps, c' (.inl (hKey ((tr.word q).flatMap K.toBytes))) =
            some (digest320Equiv ((tr.levels.getD 0 #[]).getD q default))) ∧
          NodesIn c' tr.height tr.levels := by
      rcases hcases with ⟨rfl, rfl⟩ | ⟨hi, b, hb, rfl, rfl⟩
      · simp only [ite_true] at hy
        rw [htl, forM_zip_map] at hy
        obtain ⟨h1, h2, h3⟩ := CFrame.of_program (n := 2 ^ T.height) hlen hclash
          (ps.map (· % 2 ^ tl.height)) (fun x hx ↦ by
            obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx
            rw [hth]
            exact Nat.mod_lt _ (Nat.two_pow_pos _)) hy
        refine ⟨h1, h2, fun c' hc' ↦ ⟨fun q hq ↦ hc'.leaf q (hlt' q hq) (h3 q ?_),
          (hN.frame h2 h80).frame hc' h80⟩⟩
        exact List.mem_map.mpr ⟨q, hq, Nat.mod_eq_of_lt (by rw [hth]; exact hlt' q hq)⟩
      · simp only [hi, ite_false] at hy
        rw [runR_pure, support_pure, Set.mem_singleton_iff] at hy
        subst hy
        have hb' := hB b hb
        refine ⟨rfl, CFrame.refl _ _ _ _ _, fun c' hc' ↦ ⟨fun q hq ↦ hc'.off _ _ ?_
          (hb'.1 q (hlt' q hq)), hb'.2.1.frame hc' h80⟩⟩
        rw [length_flatMap_toBytes, hsh.wellShaped q]
        exact hb'.2.2.2
    obtain ⟨hσ, hcf₁, hkeep⟩ := key
    have hob : Tree.openingBytes { tl with word := fun x ↦
        ((((ps.map (· % 2 ^ tl.height)).zip ((ps.map (· % 2 ^ tl.height)).map tr.word)).lookup
          x).getD []) } rw' ps = tr.openingBytes rw' ps := by
      show Tree.openingBytes ⟨tl.height, _, tl.levels⟩ rw' ps =
        Tree.openingBytes ⟨tr.height, tr.word, tr.levels⟩ rw' ps
      rw [htl]
      simp only [hth]
      refine openingBytes_congr tr.height tr.levels _ tr.word rw' ps fun q hq ↦ ?_
      rw [lookup_zip_map tr.word (ps.map (· % 2 ^ tr.height)) (q % 2 ^ tr.height)
        (List.mem_map.mpr ⟨q, hq, rfl⟩)]
      rfl
    rcases lazyWalk fuel fallback T width₀ row₀ len hshape hlen h80 hclash
        (k ((ps.map (· % 2 ^ tl.height)).map tr.word))
        (S ((ps.map (· % 2 ^ tl.height)).map tr.word)) sp rest front _ _ y.1.2 y.2
        (by rw [hrows]; exact hF) (hM _)
        (by rw [challengesOf_snoc_rows, challengesOf_snoc_query]; exact hT _) (.inl hg0)
        (hN.frame hcf₁ h80) (fun b hb ↦ (hB b hb).frame hcf₁ h80) z hz with
      hfail | ⟨he, hcf, F, Bk, a, st, hnf, hfront, hback, hst, hQ, hrun⟩
    · exact Or.inl hfail
    · rw [hσ] at he
      refine Or.inr (Or.inr ⟨he, hcf₁.trans hcf, F, Bk ++ tr.openingBytes rw' ps, a, st, hnf,
        hfront, (hback.trans (congrArg (fun t ↦ Bk ++ (t ++ back)) hob)).trans
          (List.append_assoc _ _ _).symm, hst, hQ, fun H π hH hπ ↦ ?_⟩)
      obtain ⟨hleaf, hnode⟩ := hkeep z.2 hcf
      have hopen := openH_openingBytes H tr hsh ps hlt'
        (fun q hq ↦ hH.eq_of_holds (hleaf q hq))
        (fun l hl j hj ↦ hH.eq_of_holds (hnode l hl j hj)) (F ++ Bk)
      have h := hrun H π hH hπ
      rw [hrows] at h
      simp only [runH, hroot]
      change (match openH (M := Id) H tr.root tr.height wd rw' ps
          (F ++ (Bk ++ tr.openingBytes rw' ps)) with
        | some (leaves, rem) =>
          runH (M := Id) H π (k leaves) ⟨sp, rem, vRoots T width₀ row₀ rest⟩
        | none => none) = _
      rw [← List.append_assoc, hopen]
      exact h

end Walk

end LeanPcs.Zk

end
