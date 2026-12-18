module

public import LeanVM.Pcs.Zk.Stop.FixedAnswer
public import LeanVM.Pcs.Zk.Stop.RunIdeal
public import LeanVM.Pcs.Zk.Step.LeafBad
public import LeanVM.Pcs.Zk.Step.M1Leaf
public import LeanVM.Pcs.Zk.Step.LeafEnv
public import LeanVM.Pcs.Zk.Step.LeafHiding

/-!
# The leaves, with the stopped opening

The leaf lemmas of `Step/M1Leaf.lean`, `Step/LeafHiding.lean`, `Step/LeafEnv.lean` and
`Step/LeafBad.lean` for the strategy whose opening stops at the first fold challenge of level `0`
in `K` (`gameStrategyStop`), along the bad histories `LeafBadStop`.

* `leaf_casesStop`: each leaf of each masks is hidden by a family of shifts or sent, along a
  history that is not bad. `leaf_reaches_leStop` and `leaf_follows_leStop` follow from it.
* `opened_of_leafClauseStop`, `everBad_leafBadStop` (`Stop/Tables.lean`): a history that turns bad
  has a mismatch or an opening whose challenges are in `LeafOpenStop`.
* `leafBad_le_provedStop`: in the stopped game over `plainBase`, the history turns bad for a leaf
  with probability at most `leafBadErrorStop Q`, which is `leafBadError Q` without
  `foldInKError`.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script stackWordFast stackCodes)
open OracleComp OracleSpec
open Rpm.Free (Trace)
open scoped ENNReal

/-! ## Each leaf is hidden or sent -/

/-- **A family of shifts of the masks `i` that hides the leaf `x` along a history**: at least
`2^1088` shifts, each of which keeps how the honest table's strategy is followed along the
history, and no two of which have tables of no data with one row at `x`. -/
def LeafFamilyStop {n : Nat} (logInvRate : Nat) (data : Vector K (2 ^ n)) (τ : GHistory n)
    (i x : Nat) : Prop :=
  ∃ (T : Type) (_ : Fintype T) (κ : T → Vector K (2 ^ (n + 2))),
    2 ^ 1088 ≤ Fintype.card T ∧
      (∀ t l, Same (gameStrategyStop (realPick n data) logInvRate l)
        (gameStrategyStop (realPick n data) logInvRate (l.modify i fun m ↦ addWords m (κ t))) τ) ∧
      ∀ t t', rowAt n logInvRate (Zk.table (Vector.replicate _ 0) (κ t)) x =
        rowAt n logInvRate (Zk.table (Vector.replicate _ 0) (κ t')) x → t = t'

/-- **The leaf `x` of the masks `i` is sent along a history**: where the honest table's strategy
reaches a move after the history, the history and the move send that leaf for the tree of level
`0`, and where it follows the history to its end, the history sends it. -/
def LeafSentStop {n : Nat} (logInvRate : Nat) (data : Vector K (2 ^ n)) (τ : GHistory n)
    (i x : Nat) : Prop :=
  ∀ l m, l[i]? = some m →
    (∀ q, (gameStrategyStop (realPick n data) logInvRate l).Reaches τ q →
      SentRowAt τ q (leafOf n logInvRate data m x)) ∧
    ∀ a, (gameStrategyStop (realPick n data) logInvRate l).Follows τ a →
      SentRow τ (leafOf n logInvRate data m x)

/-- **A leaf hidden by a family of shifts is hit rarely**, given an event that the shifts keep. -/
theorem leafFamilyStop_le {n logInvRate : Nat} {data : Vector K (2 ^ n)} {τ : GHistory n}
    {i x : Nat} (hfam : LeafFamilyStop logInvRate data τ i x)
    (C : List (Vector K (2 ^ (n + 2))) → Prop)
    (hC : ∀ l l', Same (gameStrategyStop (realPick n data) logInvRate l)
      (gameStrategyStop (realPick n data) logInvRate l') τ → (C l ↔ C l')) (g : Bytes) :
    Pr{let ρ ← masksLaw (n + 2)}[C ρ ∧ ∃ m, ρ[i]? = some m ∧
        leafOf n logInvRate data m x = g] ≤
      (2 ^ 1088 : ℝ≥0∞)⁻¹ * Pr{let ρ ← masksLaw (n + 2)}[C ρ] := by
  obtain ⟨T, _, κ, hcard, hsame, hinj⟩ := hfam
  have h := prEvent_shift_cond_le (masksLaw (n + 2))
    (fun (t : T) ρ ↦ ρ.modify i fun m ↦ addWords m (κ t))
    (fun t ↦ masksLaw_modify_evalDistEq i
      (Function.Involutive.bijective fun m ↦ addWords_cancel_right m (κ t)))
    C (fun ρ ↦ ∃ m, ρ[i]? = some m ∧ leafOf n logInvRate data m x = g)
    (fun t ρ ↦ (hC _ _ (hsame t ρ)).symm) (fun ρ t t' ht ht' ↦ ?_)
  · rw [← ENNReal.mul_le_iff_le_inv (by positivity) (by simp)]
    refine le_trans (mul_le_mul' ?_ le_rfl) h
    exact_mod_cast hcard
  · obtain ⟨m, hm, hg⟩ := ht
    obtain ⟨m', hm', hg'⟩ := ht'
    rw [List.getElem?_modify] at hm hm'
    cases hρ : ρ[i]? with
    | none => rw [hρ] at hm; exact absurd hm (by simp)
    | some m₀ =>
      rw [hρ] at hm hm'
      simp only [↓reduceIte, Option.map_eq_map, Option.map_some, Option.some.injEq] at hm hm'
      subst hm
      subst hm'
      exact hinj t t' (rowAt_eq_of_leafOf_eq data m₀ _ _ x (hg.trans hg'.symm))

/-- **Bytes are a leaf of one of the masks rarely, given an event that the shifts keep**, if each
leaf of each masks is hidden by a family of shifts or is never those bytes under the event. -/
theorem leaf_cond_leStop {n logInvRate : Nat} (hvalid : ZkValid n logInvRate)
    (data : Vector K (2 ^ n)) (τ : GHistory n) (C : List (Vector K (2 ^ (n + 2))) → Prop)
    (hC : ∀ l l', Same (gameStrategyStop (realPick n data) logInvRate l)
      (gameStrategyStop (realPick n data) logInvRate l') τ → (C l ↔ C l')) (g : Bytes)
    (hcases : ∀ i x, x < 2 ^ (n - 4 + logInvRate) → LeafFamilyStop logInvRate data τ i x ∨
      ∀ l m, l[i]? = some m → C l → leafOf n logInvRate data m x ≠ g) :
    Pr{let ρ ← masksLaw (n + 2)}[C ρ ∧ g ∈ allLeaves n logInvRate data ρ] ≤
      leafProb * Pr{let ρ ← masksLaw (n + 2)}[C ρ] := by
  set pairs := List.range zkAttempts ×ˢ List.range (2 ^ (n - 4 + logInvRate))
    with hpairs
  have hpair : ∀ ix ∈ pairs, Pr{let ρ ← masksLaw (n + 2)}[C ρ ∧ ∃ m, ρ[ix.1]? = some m ∧
      leafOf n logInvRate data m ix.2 = g] ≤
        (2 ^ 1088 : ℝ≥0∞)⁻¹ * Pr{let ρ ← masksLaw (n + 2)}[C ρ] := fun ix hix ↦ by
    have hx : ix.2 < 2 ^ (n - 4 + logInvRate) := by
      simpa using (List.mem_product.mp hix).2
    rcases hcases ix.1 ix.2 hx with hfam | hne
    · exact leafFamilyStop_le hfam C hC g
    · exact le_trans (le_of_eq (prEvent_eq_zero_of_forall_not _ _ fun ρ ⟨hCρ, m, hm, hg⟩ ↦
        hne ρ m hm hCρ hg)) zero_le
  refine (prEvent_mono_of_support _ _ (fun ρ ↦ ∃ ix ∈ pairs, C ρ ∧ ∃ m, ρ[ix.1]? = some m ∧
    leafOf n logInvRate data m ix.2 = g) fun ρ hρ ⟨hCρ, hg⟩ ↦ ?_).trans
      ((Common.Interactive.prEvent_exists_mem_list_le _ pairs _ hpair).trans ?_)
  · rw [← mul_assoc]
    refine mul_le_mul' ?_ le_rfl
    have hh : n - 4 + logInvRate ≤ 30 := by
      have h1 := hvalid.1.2.1
      have h2 := hvalid.1.2.2.2
      simp only [maxVariables] at h1
      dsimp only at h2
      omega
    have hlen : pairs.length ≤ 2 ^ 31 := by
      rw [hpairs, List.length_product, List.length_range, List.length_range, zkAttempts]
      calc 2 * 2 ^ (n - 4 + logInvRate) ≤ 2 * 2 ^ 30 :=
            Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) hh)
        _ = 2 ^ 31 := by norm_num
    rw [leafProb, ENNReal.div_eq_inv_mul, mul_comm]
    exact mul_le_mul' le_rfl (by exact_mod_cast hlen)
  · obtain ⟨i, hi, x, hx, m, hm, hgx⟩ := exists_of_mem_allLeaves hg
    rw [length_of_mem_support_masksLaw hρ] at hi
    exact ⟨(i, x), List.mem_product.mpr ⟨List.mem_range.mpr hi, List.mem_range.mpr hx⟩, hCρ, m,
      hm, hgx⟩

/-- A bad history stays bad with an answer to `plant` before it. -/
theorem leafBadStop_cons_plant {n logInvRate : Nat} {data : Vector K (2 ^ n)} {τ : GHistory n}
    (z : List E × List E) (h : LeafBadStop logInvRate data τ) :
    LeafBadStop logInvRate data (⟨.plant, z⟩ :: τ) := by
  rcases h with h | ⟨z₀, hz₀, hacc, hrest⟩ | ⟨o, p, v, z', hmem, hrest⟩
  · exact .inl (gBadStop_cons_plant z h)
  · exact .inr (.inl ⟨z₀, List.mem_cons_of_mem _ hz₀, hacc, hrest⟩)
  · exact .inr (.inr ⟨o, p, v, z', List.mem_cons_of_mem _ hmem, hrest⟩)

/-- The strategies on masks and on the masks with one table replaced are followed alike along the
empty history. -/
theorem same_strategyStop_nil {n : Nat} (pick : Pick n) (logInvRate : Nat)
    (g : Vector K (2 ^ (n + 2)) → Vector K (2 ^ (n + 2))) (i : Nat) :
    ∀ l, Same (gameStrategyStop pick logInvRate l) (gameStrategyStop pick logInvRate (l.modify i g)) []
  | [] => by
    simp only [List.modify_nil]
    exact same_refl _ _
  | m :: rest => by
    cases i with
    | zero =>
      simp only [List.modify_zero_cons, gameStrategyStop]
      exact same_query_nil
    | succ j =>
      simp only [List.modify_succ_cons, gameStrategyStop]
      exact same_query_nil

/-- The strategies on masks and on the masks with one table replaced are followed alike along a
history that does not start with `plant`: neither follows it. -/
theorem same_strategyStop_of_ne {n : Nat} (pick : Pick n) (logInvRate : Nat)
    (g : Vector K (2 ^ (n + 2)) → Vector K (2 ^ (n + 2))) (i : Nat) {q : GMove n}
    (hq : q ≠ .plant) (r : q.Answer) (t : GHistory n) :
    ∀ l, Same (gameStrategyStop pick logInvRate l) (gameStrategyStop pick logInvRate (l.modify i g))
      (⟨q, r⟩ :: t)
  | [] => by
    simp only [List.modify_nil]
    exact same_refl _ _
  | m :: rest => by
    cases i with
    | zero =>
      simp only [List.modify_zero_cons, gameStrategyStop]
      exact same_query_cons_of_ne hq hq
    | succ j =>
      simp only [List.modify_succ_cons, gameStrategyStop]
      exact same_query_cons_of_ne hq hq

/-- A leaf is hidden by a family of shifts along a history that every replacement of the masks
`i` keeps. -/
theorem leafFamilyStop_of_same {n logInvRate : Nat} (hvalid : ZkValid n logInvRate)
    (data : Vector K (2 ^ n)) {τ : GHistory n} {i x : Nat} (hx : x < 2 ^ (n - 4 + logInvRate))
    (h : ∀ (g : Vector K (2 ^ (n + 2)) → Vector K (2 ^ (n + 2))) l,
      Same (gameStrategyStop (realPick n data) logInvRate l)
        (gameStrategyStop (realPick n data) logInvRate (l.modify i g)) τ) :
    LeafFamilyStop logInvRate data τ i x := by
  obtain ⟨T, inst, κ, hcard, hinj⟩ := free_family hvalid x hx
  exact ⟨T, inst, κ, hcard, fun t l ↦ h _ l, hinj⟩

/-- **One attempt: the leaf is hidden by a family of shifts or sent.** After an accepted answer
to `plant` whose out-of-domain point `z` has `n + 2` coordinates, none in `K`, and good challenges
for each leaf alone, along a rest of the history whose answer to `announce`, if any, claims the
data's value, gives the point `z` again and has, for each leaf it does not open, good challenges
with that leaf that complete the script's moves. -/
theorem attempt_casesStop {n logInvRate : Nat} (hvalid : ZkValid n logInvRate)
    (data : Vector K (2 ^ n)) (z : List E)
    (hz : ∀ leaf < 2 ^ (n - 4 + logInvRate), ∃ (p : Vector E n) (coins : Level0Coins),
      good n logInvRate p z coins ∧ coins.queries = [leaf])
    (σ : GHistory n)
    (hσ : ∀ (o : E) (p : Vector E n) (v : E) (z' : List E),
      (⟨.announce o, some (p, v, z')⟩ : (q : GMove n) × q.Answer) ∈ σ →
        v = evalWords data p.toList ∧ z' = z ∧
          ∀ leaf < 2 ^ (n - 4 + logInvRate), ¬OpenedAt (iopPart σ) leaf →
            ∃ coins : Level0Coins,
              good n logInvRate p z' { coins with queries := leaf :: coins.queries } ∧
                WithinStop coins (iopPart σ) ∧
                  ∀ q ∈ coins.queries, q < 2 ^ (n - 4 + logInvRate) ∧ q ≠ leaf)
    (x : Nat) (hx : x < 2 ^ (n - 4 + logInvRate)) :
    (∃ (T : Type) (_ : Fintype T) (κ : T → Vector K (2 ^ (n + 2))),
      2 ^ 1088 ≤ Fintype.card T ∧
        (∀ t m, Same (attemptMovesStop (realPick n data) logInvRate m z)
          (attemptMovesStop (realPick n data) logInvRate (addWords m (κ t)) z) σ) ∧
        ∀ t t', rowAt n logInvRate (Zk.table (Vector.replicate _ 0) (κ t)) x =
          rowAt n logInvRate (Zk.table (Vector.replicate _ 0) (κ t')) x → t = t') ∨
    ∀ m, (∀ q, (attemptMovesStop (realPick n data) logInvRate m z).Reaches σ q →
        SentRowAt σ q (leafOf n logInvRate data m x)) ∧
      ∀ a, (attemptMovesStop (realPick n data) logInvRate m z).Follows σ a →
        SentRow σ (leafOf n logInvRate data m x) := by
  obtain ⟨p₀, coins₀, hgood₀, hq₀⟩ := hz x hx
  obtain ⟨ε₀, αs₀, qs₀⟩ := coins₀
  obtain rfl : qs₀ = [x] := hq₀
  obtain ⟨κ₁, hinv₁, hinj₁⟩ := block_family hvalid p₀ z ⟨ε₀, αs₀, []⟩ x hgood₀ hx (by simp)
  have hshift : ∀ (κ m : Vector K (2 ^ (n + 2))),
      evalWords (Zk.table (Vector.replicate _ 0) κ) z = 0 →
      evalWords ((realPick n data).committed (addWords m κ)) z =
        evalWords ((realPick n data).committed m) z := fun κ m h ↦ by
    show evalWords (Zk.table data (addWords m κ)) z = evalWords (Zk.table data m) z
    rw [table_add_masks, evalWords_add, h, add_zero]
  have hfam₁ : (∀ (b : Fin 17 → K) m, Same (attemptMovesStop (realPick n data) logInvRate m z)
      (attemptMovesStop (realPick n data) logInvRate (addWords m (κ₁ b)) z) σ) →
      ∃ (T : Type) (_ : Fintype T) (κ : T → Vector K (2 ^ (n + 2))),
        2 ^ 1088 ≤ Fintype.card T ∧
          (∀ t m, Same (attemptMovesStop (realPick n data) logInvRate m z)
            (attemptMovesStop (realPick n data) logInvRate (addWords m (κ t)) z) σ) ∧
          ∀ t t', rowAt n logInvRate (Zk.table (Vector.replicate _ 0) (κ t)) x =
            rowAt n logInvRate (Zk.table (Vector.replicate _ 0) (κ t')) x → t = t' :=
    fun hsame ↦ ⟨Fin 17 → K, inferInstance, κ₁, card_block, hsame, hinj₁⟩
  rcases σ with _ | ⟨⟨q, r⟩, σ'⟩
  · refine .inl (hfam₁ fun b m ↦ ?_)
    unfold attemptMovesStop
    rw [hshift _ m (hinv₁ b).ood]
    exact same_query_nil
  cases q with
  | plant =>
    exact .inl (hfam₁ fun b m ↦ same_query_cons_of_ne (fun h ↦ nomatch h) (fun h ↦ nomatch h))
  | iop mv =>
    exact .inl (hfam₁ fun b m ↦ same_query_cons_of_ne (fun h ↦ nomatch h) (fun h ↦ nomatch h))
  | announce o =>
    rcases r with _ | ⟨p, v, z'⟩
    · refine .inl (hfam₁ fun b m ↦ ?_)
      unfold attemptMovesStop
      rw [hshift _ m (hinv₁ b).ood]
      by_cases ho : o = evalWords ((realPick n data).committed m) z
      · subst ho
        exact same_query_cons_self (same_refl (.pure ()) _)
      · exact same_query_cons_of_ne (fun h ↦ ho (GMove.announce.inj h))
          (fun h ↦ ho (GMove.announce.inj h))
    · obtain ⟨hv, hz', hcoins⟩ := hσ o p v z' List.mem_cons_self
      subst hz'
      obtain ⟨first, rest, hladder, hfold, -⟩ := ladder_zkValid hvalid
      have hl : zkLevels n logInvRate = first :: rest := by
        simp only [zkLevels, hladder, Option.getD_some]
      by_cases hop : OpenedAt (iopPart σ') x
      · refine .inr fun m ↦ ⟨fun q hreach ↦ ?_, fun a hfol ↦ ?_⟩
        · unfold attemptMovesStop at hreach
          by_cases ho : o = evalWords ((realPick n data).committed m) z'
          · subst ho
            rw [Rpm.Free.reaches_query_cons_self_iff] at hreach
            obtain ⟨h, mv, rfl, rfl, k, hA⟩ := (reaches_iopMoves_iff _ _ _).mp hreach
            rw [iopPart_liftHistory] at hop
            obtain ⟨ps, hmem, hxps⟩ := hop
            rcases moves_sent _ _ [] h _ hA ps x hmem hxps with hs | ⟨h₀, k', rfl, hc⟩
            · exact .inl (hs.lift.cons _)
            · obtain ⟨rfl, -⟩ := Rpm.Free.query.inj hc
              exact .inr ⟨(⟨.announce _, some (p, v, z')⟩ : (q : GMove n) × q.Answer) ::
                liftHistory h₀, ps, _, _, by rw [liftHistory, List.map_append]; rfl, rfl,
                mem_zip_rows _ hxps, rfl⟩
          · exact absurd hreach (Rpm.Free.not_reaches_query_cons_of_ne
              fun h ↦ ho (GMove.announce.inj h))
        · unfold attemptMovesStop at hfol
          by_cases ho : o = evalWords ((realPick n data).committed m) z'
          · subst ho
            rw [Rpm.Free.follows_query_cons_self_iff] at hfol
            obtain ⟨h, rfl, hA⟩ := (follows_iopMoves_iff _ _ _).mp hfol
            rw [iopPart_liftHistory] at hop
            obtain ⟨ps, hmem, hxps⟩ := hop
            rcases moves_sent _ _ [] h _ hA ps x hmem hxps with hs | ⟨h₀, k', rfl, hc⟩
            · exact hs.lift.cons _
            · exact nomatch hc
          · exact absurd hfol (Rpm.Free.not_follows_query_cons_of_ne
              fun h ↦ ho (GMove.announce.inj h))
      · obtain ⟨coins, hgood, hwithin, hrange⟩ := hcoins x hx hop
        obtain ⟨κ₂, hinv₂, hinj₂⟩ := block_family hvalid p z' coins x hgood hx hrange
        refine .inl ⟨Fin 17 → K, inferInstance, κ₂, card_block, fun b m ↦ ?_, hinj₂⟩
        unfold attemptMovesStop
        rw [hshift _ m (hinv₂ b).ood]
        by_cases ho : o = evalWords ((realPick n data).committed m) z'
        · subst ho
          refine same_query_cons_self ?_
          show Same
            (iopMoves (tableMovesStop (zkLevels n logInvRate) (n + 2) logInvRate (Zk.point p).toList z'
              (Zk.table data m)))
            (iopMoves (tableMovesStop (zkLevels n logInvRate) (n + 2) logInvRate (Zk.point p).toList z'
              (Zk.table data (addWords m (κ₂ b))))) σ'
          rw [table_add_masks, hl]
          refine same_iopMoves fun history hh ↦ ?_
          have hw : WithinStop coins history := by
            rw [iopPart_cons_announce, hh, iopPart_liftHistory] at hwithin
            exact hwithin
          exact tableMovesStop_add_invisible first rest hfold _ z' coins _ _ (hinv₂ b) history hw
        · exact same_query_cons_of_ne (fun h ↦ ho (GMove.announce.inj h))
            (fun h ↦ ho (GMove.announce.inj h))

/-- **Each leaf of each masks is hidden by a family of shifts or sent**, along a history that is
not bad. -/
theorem leaf_casesStop {n logInvRate : Nat} (hvalid : ZkValid n logInvRate)
    (data : Vector K (2 ^ n)) :
    ∀ τ : GHistory n, ¬LeafBadStop logInvRate data τ → ∀ i x : Nat, x < 2 ^ (n - 4 + logInvRate) →
      LeafFamilyStop logInvRate data τ i x ∨ LeafSentStop logInvRate data τ i x
  | [], _, i, x, hx =>
    .inl (leafFamilyStop_of_same hvalid data hx fun g l ↦ same_strategyStop_nil _ _ g i l)
  | ⟨q, r⟩ :: τ, hbad, i, x, hx => by
    cases q with
    | announce o =>
      exact .inl (leafFamilyStop_of_same hvalid data hx fun g l ↦
        same_strategyStop_of_ne _ _ g i (q := .announce o) (fun h ↦ nomatch h) r τ l)
    | iop mv =>
      exact .inl (leafFamilyStop_of_same hvalid data hx fun g l ↦
        same_strategyStop_of_ne _ _ g i (q := .iop mv) (fun h ↦ nomatch h) r τ l)
    | plant =>
      by_cases hacc : (r.2.all fun y ↦ !inK y) = true
      · cases i with
        | succ j =>
          refine .inl (leafFamilyStop_of_same hvalid data hx fun g l ↦ ?_)
          cases l with
          | nil =>
            simp only [List.modify_nil]
            exact same_refl _ _
          | cons m rest =>
            simp only [List.modify_succ_cons, gameStrategyStop]
            refine same_query_cons_self ?_
            simp only [hacc, ↓reduceIte]
            exact same_refl _ _
        | zero =>
          have hz : r.1 = r.2 ∧ r.1.length = n + 2 := by
            by_contra hne
            exact hbad (.inl (.inl ⟨r, List.mem_cons_self, by tauto⟩))
          have hclause : ∀ leaf < 2 ^ (n - 4 + logInvRate),
              ∃ (p : Vector E n) (coins : Level0Coins),
                good n logInvRate p r.1 coins ∧ coins.queries = [leaf] := fun leaf hleaf ↦ by
            by_contra hc
            exact hbad (.inr (.inl ⟨r, List.mem_cons_self, hacc, leaf, hleaf, hc⟩))
          have hσ : ∀ (o : E) (p : Vector E n) (v : E) (z' : List E),
              (⟨.announce o, some (p, v, z')⟩ : (q : GMove n) × q.Answer) ∈ τ →
                v = evalWords data p.toList ∧ z' = r.1 ∧
                  ∀ leaf < 2 ^ (n - 4 + logInvRate), ¬OpenedAt (iopPart τ) leaf →
                    ∃ coins : Level0Coins,
                      good n logInvRate p z' { coins with queries := leaf :: coins.queries } ∧
                        WithinStop coins (iopPart τ) ∧
                          ∀ q ∈ coins.queries, q < 2 ^ (n - 4 + logInvRate) ∧ q ≠ leaf := by
            intro o p v z' hmem
            refine ⟨?_, ?_, ?_⟩
            · by_contra hv
              exact hbad (.inl (.inr ⟨o, p, v, z', List.mem_cons_of_mem _ hmem, .inl hv⟩))
            · by_contra hz'
              exact hbad (.inl (.inr ⟨o, p, v, z', List.mem_cons_of_mem _ hmem,
                .inr (.inl ⟨r, List.mem_cons_self, hacc, fun h ↦ hz' h.symm⟩)⟩))
            · intro leaf hleaf hop
              by_contra hc
              exact hbad (.inr (.inr ⟨o, p, v, z', List.mem_cons_of_mem _ hmem, leaf, hleaf, hop,
                hc⟩))
          rcases attempt_casesStop hvalid data r.1 hclause τ hσ x hx with hfam | hsent
          · obtain ⟨T, inst, κ, hcard, hsame, hinj⟩ := hfam
            refine .inl ⟨T, inst, κ, hcard, fun t l ↦ ?_, hinj⟩
            cases l with
            | nil =>
              simp only [List.modify_nil]
              exact same_refl _ _
            | cons m rest =>
              simp only [List.modify_zero_cons, gameStrategyStop]
              refine same_query_cons_self ?_
              simp only [hacc, ↓reduceIte]
              exact hsame t m
          · refine .inr fun l m hm ↦ ?_
            cases l with
            | nil => exact absurd hm (by simp)
            | cons m₀ rest =>
              obtain rfl : m₀ = m := by simpa using hm
              refine ⟨fun q hreach ↦ ?_, fun a hfol ↦ ?_⟩
              · rw [gameStrategyStop, Rpm.Free.reaches_query_cons_self_iff] at hreach
                simp only [hacc, ↓reduceIte] at hreach
                exact ((hsent m₀).1 q hreach).cons _
              · rw [gameStrategyStop, Rpm.Free.follows_query_cons_self_iff] at hfol
                simp only [hacc, ↓reduceIte] at hfol
                exact ((hsent m₀).2 a hfol).cons _
      · cases i with
        | zero =>
          refine .inl (leafFamilyStop_of_same hvalid data hx fun g l ↦ ?_)
          cases l with
          | nil =>
            simp only [List.modify_nil]
            exact same_refl _ _
          | cons m rest =>
            simp only [List.modify_zero_cons, gameStrategyStop]
            refine same_query_cons_self ?_
            simp only [hacc]
            exact same_refl _ _
        | succ j =>
          rcases leaf_casesStop hvalid data τ (fun h ↦ hbad (leafBadStop_cons_plant r h)) j x hx with
            hfam | hsent
          · obtain ⟨T, inst, κ, hcard, hsame, hinj⟩ := hfam
            refine .inl ⟨T, inst, κ, hcard, fun t l ↦ ?_, hinj⟩
            cases l with
            | nil =>
              simp only [List.modify_nil]
              exact same_refl _ _
            | cons m rest =>
              simp only [List.modify_succ_cons, gameStrategyStop]
              refine same_query_cons_self ?_
              simp only [hacc]
              exact hsame t rest
          · refine .inr fun l m hm ↦ ?_
            cases l with
            | nil => exact absurd hm (by simp)
            | cons m₀ rest =>
              have hm' : rest[j]? = some m := by simpa using hm
              refine ⟨fun q hreach ↦ ?_, fun a hfol ↦ ?_⟩
              · rw [gameStrategyStop, Rpm.Free.reaches_query_cons_self_iff] at hreach
                simp only [hacc] at hreach
                exact ((hsent rest m hm').1 q hreach).cons _
              · rw [gameStrategyStop, Rpm.Free.follows_query_cons_self_iff] at hfol
                simp only [hacc] at hfol
                exact ((hsent rest m hm').2 a hfol).cons _

/-- **A guess meets a hidden leaf rarely, given that the strategy reaches a move.** After a
history that is not bad, bytes that the history and the move do not send for the tree of level
`0` are a leaf of one of the masks with probability at most `leafProb`, given that the strategy
reaches the move. -/
theorem leaf_reaches_leStop {n logInvRate : Nat} (hvalid : ZkValid n logInvRate)
    (data : Vector K (2 ^ n)) (τ : GHistory n) (hτ : ¬LeafBadStop logInvRate data τ) (q : GMove n)
    (g : Bytes) (hg : ¬SentRowAt τ q g) :
    Pr{let ρ ← masksLaw (n + 2)}[(gameStrategyStop (realPick n data) logInvRate ρ).Reaches τ q ∧
        g ∈ allLeaves n logInvRate data ρ] ≤
      leafProb * Pr{let ρ ← masksLaw (n + 2)}[
        (gameStrategyStop (realPick n data) logInvRate ρ).Reaches τ q] :=
  leaf_cond_leStop hvalid data τ _ (fun _ _ h ↦ h.2 q) g fun i x hx ↦
    (leaf_casesStop hvalid data τ hτ i x hx).imp id fun hsent l m hm hC hgx ↦
      hg (hgx ▸ (hsent l m hm).1 q hC)

/-- **A guess meets a hidden leaf rarely, given that the strategy follows a history to its end.**
For a history that is not bad, bytes that the history does not send for the tree of level `0` are
a leaf of one of the masks with probability at most `leafProb`, given that the strategy follows
the history to its end. -/
theorem leaf_follows_leStop {n logInvRate : Nat} (hvalid : ZkValid n logInvRate)
    (data : Vector K (2 ^ n)) (τ : GHistory n) (hτ : ¬LeafBadStop logInvRate data τ) (a : Unit)
    (g : Bytes) (hg : ¬SentRow τ g) :
    Pr{let ρ ← masksLaw (n + 2)}[(gameStrategyStop (realPick n data) logInvRate ρ).Follows τ a ∧
        g ∈ allLeaves n logInvRate data ρ] ≤
      leafProb * Pr{let ρ ← masksLaw (n + 2)}[
        (gameStrategyStop (realPick n data) logInvRate ρ).Follows τ a] :=
  leaf_cond_leStop hvalid data τ _ (fun _ _ h ↦ h.1 a) g fun i x hx ↦
    (leaf_casesStop hvalid data τ hτ i x hx).imp id fun hsent l m hm hC hgx ↦
      hg (hgx ▸ (hsent l m hm).2 a hC)


/-! ## The environment of a hiding choice, with the stopped opening -/

/-- The environment of a hiding choice plants as the choice's. -/
theorem gameEnvStop_hiding_plant (c : ZeroKnowledgeChoice) :
    gameEnvStop plainBase (hidingChoice c) .plant = gameEnvStop plainBase c .plant := rfl

/-- The environment of a hiding choice answers a move of the script as the choice's. -/
theorem gameEnvStop_hiding_iop (c : ZeroKnowledgeChoice) (mv : Move Word) :
    gameEnvStop plainBase (hidingChoice c) (.iop mv) = gameEnvStop plainBase c (.iop mv) := rfl

/-- The script's moves run alike in the two environments. -/
theorem runTrace_iopMoves_hidingStop (c : ZeroKnowledgeChoice) {α : Type}
    (x : Rpm.Free (Move Word) Move.Answer α) (st : GameState c.n × (RomSim × RomCache)) :
    (iopMoves x).runTrace (gameEnvStop plainBase (hidingChoice c)) st =
      (iopMoves x).runTrace (gameEnvStop plainBase c) st := by
  induction x generalizing st with
  | pure a => rfl
  | query q k ih =>
    rw [iopMoves, Rpm.Free.runTrace_query, Rpm.Free.runTrace_query, gameEnvStop_hiding_iop]
    exact bind_congr fun z ↦ by rw [ih]

/-- The moves of an opening run alike in the two environments. -/
theorem runTrace_openingMovesStop_hiding (c : ZeroKnowledgeChoice) (pick : Pick c.n)
    (m : Vector K (2 ^ (c.n + 2))) (r : Option (Vector E c.n × E × List E))
    (st : GameState c.n × (RomSim × RomCache)) :
    (openingMovesStop pick c.logInvRate m r).runTrace (gameEnvStop plainBase (hidingChoice c)) st =
      (openingMovesStop pick c.logInvRate m r).runTrace (gameEnvStop plainBase c) st := by
  rcases r with _ | ⟨p, v, z⟩
  · rfl
  · exact runTrace_iopMoves_hidingStop c _ st

/-- **The start of a stopped opening at a point**, in the game's own state. -/
def announceOpenStop (c : ZeroKnowledgeChoice) (o : E) (g : GameState c.n) (p : Vector E c.n)
    (decide : Option Proof → Rpm.Comp Bool) :
    OracleComp LSpec (Option (Vector E c.n × E × List E) × GameState c.n) :=
  openStep c.n c.logInvRate ⟨plantedRoot c.n c.logInvRate g.levels, o⟩ p
      (evalWords c.data p.toList) >>= fun w ↦
    pure (some (p, evalWords c.data p.toList, w.1),
      { g with
        commitment := ⟨plantedRoot c.n c.logInvRate g.levels, o⟩
        decide := some decide, claim := some (p, evalWords c.data p.toList)
        driver := openDriverStop c.n c.logInvRate g.levels
          ⟨plantedRoot c.n c.logInvRate g.levels, o⟩ p (evalWords c.data p.toList) w.1 w.2 })

/-- An `announce` in the stopped game: the distinguisher's point, and the start of a stopped
opening there if the point hides the data. -/
theorem gameMoveStop_announce_eq (c : ZeroKnowledgeChoice) (o : E) (g : GameState c.n) :
    (gameMoveStop c (.announce o)).run g =
      lazyOps.lift (c.choosePoint ⟨plantedRoot c.n c.logInvRate g.levels, o⟩) >>= fun pd ↦
        if Zk.hides pd.1 = true then announceOpenStop c o g pd.1 pd.2
        else pure (none,
          { g with
            commitment := ⟨plantedRoot c.n c.logInvRate g.levels, o⟩
            decide := some pd.2, claim := none }) := rfl

/-- An `announce` in the stopped game of a hiding choice: the distinguisher's point, and the
start of a stopped opening at the point read through `hidePoint`. -/
theorem gameMoveStop_announce_hiding (c : ZeroKnowledgeChoice) (hn : 7 ≤ c.n) (o : E)
    (g : GameState c.n) :
    (gameMoveStop (hidingChoice c) (.announce o)).run g =
      lazyOps.lift (c.choosePoint ⟨plantedRoot c.n c.logInvRate g.levels, o⟩) >>= fun pd ↦
        announceOpenStop c o g (hidePoint pd.1) pd.2 := by
  show lazyOps.lift (c.choosePoint _ >>= fun pd ↦ pure (hidePoint pd.1, pd.2)) >>= _ = _
  rw [lazyOps_lift_bind, bind_assoc]
  refine bind_congr fun pd ↦ ?_
  rw [lazyOps_lift_pure, pure_bind]
  simp only [hides_hidePoint hn pd.1, ↓reduceIte]
  rfl

/-- A move of the stopped environment, then a continuation, as the move in the game run in the
random-oracle model. -/
theorem gameEnvStop_run_bind (c : ZeroKnowledgeChoice) (q : GMove c.n)
    (st : GameState c.n × (RomSim × RomCache)) {β : Type}
    (F : q.Answer × (GameState c.n × (RomSim × RomCache)) → ProbComp β) :
    (gameEnvStop plainBase c q).run st >>= F =
      (inRom plainBase ((gameMoveStop c q).run st.1)).run st.2 >>= fun r ↦
        F (r.1.1, (r.1.2, r.2)) := by
  rw [gameEnvStop, inRomS_run, bind_map_left]

/-! ## The comparison with a hiding choice -/

/-- **An attempt whose commitment is accepted**, in the two stopped environments: as
`attempt_le_hiding`. -/
theorem attempt_le_hidingStop (c : ZeroKnowledgeChoice) (hn : 7 ≤ c.n) (pick : Pick c.n)
    (m : Vector K (2 ^ (c.n + 2))) (z₁ : List E) (ev : GHistory c.n → Prop)
    (hev : ∀ (o : E) (x : Vector E c.n × E × List E) (rest : GHistory c.n),
      ev [⟨.announce o, none⟩] → ev (⟨.announce o, some x⟩ :: rest))
    (st : GameState c.n × (RomSim × RomCache)) :
    prEvent ((fun y ↦ ev (Trace.transcript y.1)) <$>
        (attemptMovesStop pick c.logInvRate m z₁).runTrace (gameEnvStop plainBase c) st) ≤
      prEvent ((fun y ↦ ev (Trace.transcript y.1)) <$>
        (attemptMovesStop pick c.logInvRate m z₁).runTrace
          (gameEnvStop plainBase (hidingChoice c)) st) := by
  rw [attemptMovesStop, Rpm.Free.prEvent_runTrace_query, Rpm.Free.prEvent_runTrace_query,
    gameEnvStop_run_bind, gameEnvStop_run_bind, gameMoveStop_announce_eq,
    gameMoveStop_announce_hiding c hn, inRom_bind_run, inRom_bind_run]
  refine prEvent_bind_mono _ _ _ fun a ↦ ?_
  by_cases hh : Zk.hides a.1.1 = true
  · have hp : hidePoint a.1.1 = a.1.1 := by
      rw [hidePoint]
      simp only [hh, ↓reduceIte]
    rw [hp]
    simp only [hh, ↓reduceIte]
    refine prEvent_bind_mono _ _ _ fun r ↦ le_of_eq ?_
    rw [runTrace_openingMovesStop_hiding]
  · simp only [hh, Bool.false_eq_true, ↓reduceIte]
    rw [inRom_pure, StateT.run_pure, pure_bind]
    simp only [openingMovesStop, Rpm.Free.runTrace_pure, map_pure, Trace.transcript_nil]
    refine prEvent_pure_le_of_imp _ _ fun hP b hb ↦ ?_
    rw [announceOpenStop, inRom_bind_run] at hb
    simp only [inRom_pure, StateT.run_pure, pure_bind, support_bind, support_map, Set.mem_iUnion,
      Set.mem_image, exists_prop] at hb
    obtain ⟨w, -, y, -, rfl⟩ := hb
    exact hev _ _ _ hP

/-- **The stopped strategy's run in the two environments**: as `strategy_le_hiding`. -/
theorem strategy_le_hidingStop (c : ZeroKnowledgeChoice) (hn : 7 ≤ c.n) (pick : Pick c.n) :
    ∀ (masks : List (Vector K (2 ^ (c.n + 2)))) (ev : GHistory c.n → Prop),
      (∀ (pre : GHistory c.n) (o : E) (x : Vector E c.n × E × List E) (rest : GHistory c.n),
        ev (pre ++ [⟨.announce o, none⟩]) → ev (pre ++ ⟨.announce o, some x⟩ :: rest)) →
      ∀ st : GameState c.n × (RomSim × RomCache),
        prEvent ((fun y ↦ ev (Trace.transcript y.1)) <$>
            (gameStrategyStop pick c.logInvRate masks).runTrace (gameEnvStop plainBase c) st) ≤
          prEvent ((fun y ↦ ev (Trace.transcript y.1)) <$>
            (gameStrategyStop pick c.logInvRate masks).runTrace
              (gameEnvStop plainBase (hidingChoice c)) st)
  | [], ev, _, st => by
    rw [gameStrategyStop, Rpm.Free.runTrace_pure, Rpm.Free.runTrace_pure]
  | m :: rest, ev, hev, st => by
    rw [gameStrategyStop, Rpm.Free.prEvent_runTrace_query, Rpm.Free.prEvent_runTrace_query,
      gameEnvStop_hiding_plant]
    refine prEvent_bind_mono _ _ _ fun z ↦ ?_
    by_cases hacc : (z.1.2.all fun x ↦ !inK x) = true
    · simp only [hacc, ↓reduceIte]
      exact attempt_le_hidingStop c hn pick m z.1.1 (fun τ ↦ ev (⟨.plant, z.1⟩ :: τ))
        (fun o x rest' h ↦ hev [⟨.plant, z.1⟩] o x rest' h) z.2
    · simp only [hacc, Bool.false_eq_true, ↓reduceIte]
      exact strategy_le_hidingStop c hn pick rest (fun τ ↦ ev (⟨.plant, z.1⟩ :: τ))
        (fun pre o x rest' h ↦ hev (⟨.plant, z.1⟩ :: pre) o x rest' h) z.2

/-! ## The bad histories -/

/-- **A history that an `announce` answered by nothing ends is bad only if the history before
is.** -/
theorem leafBadStop_of_concat_none {n logInvRate : Nat} {data : Vector K (2 ^ n)}
    {pre : GHistory n} {o : E} (h : LeafBadStop logInvRate data (pre ++ [⟨.announce o, none⟩])) :
    LeafBadStop logInvRate data pre := by
  have hplant : ∀ z : List E × List E,
      (⟨.plant, z⟩ : (q : GMove n) × q.Answer) ∈ pre ++ [⟨.announce o, none⟩] →
        (⟨.plant, z⟩ : (q : GMove n) × q.Answer) ∈ pre := fun z hz ↦ by
    rcases List.mem_append.mp hz with h | h
    · exact h
    · exact nomatch (Sigma.mk.inj (List.mem_singleton.mp h)).1
  have hsome : ∀ (o' : E) (y : Vector E n × E × List E),
      (⟨.announce o', some y⟩ : (q : GMove n) × q.Answer) ∈ pre ++ [⟨.announce o, none⟩] →
        (⟨.announce o', some y⟩ : (q : GMove n) × q.Answer) ∈ pre := fun o' y hy ↦ by
    rcases List.mem_append.mp hy with h | h
    · exact h
    · obtain ⟨h1, h2⟩ := Sigma.mk.inj (List.mem_singleton.mp h)
      cases h1
      exact nomatch eq_of_heq h2
  rcases h with (⟨z, hz, h⟩ | ⟨o', p, v, z', hmem, h⟩) | ⟨z, hz, hacc, hrest⟩ |
    ⟨o', p, v, z', hmem, leaf, hleaf, hop, hno⟩
  · exact .inl (.inl ⟨z, hplant z hz, h⟩)
  · rcases h with h | ⟨z, hz, h⟩ | h
    · exact .inl (.inr ⟨o', p, v, z', hsome o' _ hmem, .inl h⟩)
    · exact .inl (.inr ⟨o', p, v, z', hsome o' _ hmem, .inr (.inl ⟨z, hplant z hz, h⟩)⟩)
    · rw [iopPart_concat_announce] at h
      exact .inl (.inr ⟨o', p, v, z', hsome o' _ hmem, .inr (.inr h)⟩)
  · exact .inr (.inl ⟨z, hplant z hz, hacc, hrest⟩)
  · rw [iopPart_concat_announce] at hop hno
    exact .inr (.inr ⟨o', p, v, z', hsome o' _ hmem, leaf, hleaf, hop, hno⟩)

/-- **A history that turns bad when an `announce` answered by nothing ends it** turns bad when
the `announce` is answered by a point, however it goes on. -/
theorem everBad_leafBadStop_none {n logInvRate : Nat} {data : Vector K (2 ^ n)}
    {pre : GHistory n} {o : E} (x : Vector E n × E × List E) (rest : GHistory n)
    (h : Rpm.Free.EverBad (LeafBadStop logInvRate data) (pre ++ [⟨.announce o, none⟩])) :
    Rpm.Free.EverBad (LeafBadStop logInvRate data) (pre ++ ⟨.announce o, some x⟩ :: rest) := by
  obtain ⟨τ', hp, hbad⟩ := h
  rcases List.prefix_concat_iff.mp hp with rfl | hp'
  · exact ⟨pre, List.prefix_append _ _, leafBadStop_of_concat_none hbad⟩
  · exact ⟨τ', hp'.trans (List.prefix_append _ _), hbad⟩

/-! ## The run of a hiding choice -/

/-- The stopped opening's first state has the planted tree first. -/
theorem treeInv_openDriverStop {n logInvRate : Nat} (h : ZkValid n logInvRate)
    (levels : Array (Array Digest320)) (commitment : Commitment) (p : Vector E n) (value : E)
    (oodPoint : List E) (seed : KeccakState) :
    TreeInv (n - 4 + logInvRate)
      (openDriverStop n logInvRate levels commitment p value oodPoint seed) :=
  fun _ ↦ ⟨_, _, rfl, zkHeight_eq h⟩

/-- **An `announce` of a hiding choice in the stopped game is answered by a point**, and starts
a run with the planted tree first. -/
theorem keeps_announce_hidingStop (c : ZeroKnowledgeChoice) (hvalid : ZkValid c.n c.logInvRate)
    (o : E) (g : GameState c.n) :
    Keeps ((gameMoveStop (hidingChoice c) (.announce o)).run g) fun y ↦
      TreeInv (c.n - 4 + c.logInvRate) y.2.driver ∧ y.1 ≠ none := by
  have hn : 7 ≤ c.n := by
    have := hvalid.2
    simp only [Zk.minVariables] at this
    omega
  show Keeps (lazyOps.lift (c.choosePoint _ >>= fun pd ↦ pure (hidePoint pd.1, pd.2)) >>= _) _
  rw [lazyOps_lift_bind, bind_assoc]
  refine Keeps.bind (hashOnly_lift _) fun pd ↦ ?_
  rw [lazyOps_lift_pure, pure_bind]
  simp only [hides_hidePoint hn pd.1, ↓reduceIte]
  exact Keeps.bind (hashOnly_openStep _ _ _ _ _) fun w ↦
    keeps_pure ⟨treeInv_openDriverStop hvalid _ _ _ _ _ _, Option.some_ne_none _⟩

/-- **A move of the stopped environment of a hiding choice keeps the planted tree first and gives
an answer with `AnswerOk`.** -/
theorem keeps_gameMoveStop_hiding (c : ZeroKnowledgeChoice) (hvalid : ZkValid c.n c.logInvRate)
    (q : GMove c.n) (g : GameState c.n) (hg : TreeInv (c.n - 4 + c.logInvRate) g.driver) :
    Keeps ((gameMoveStop (hidingChoice c) q).run g) fun y ↦
      TreeInv (c.n - 4 + c.logInvRate) y.2.driver ∧
        AnswerOk (c.n - 4 + c.logInvRate) q y.1 := by
  cases q with
  | plant => exact keeps_gameMove_hiding c hvalid .plant g hg
  | announce o => exact keeps_announce_hidingStop c hvalid o g
  | iop mv => exact keeps_gameMove_hiding c hvalid (.iop mv) g hg

/-- A move of the stopped environment over `quietBase`, its log forgotten, is the move over
`plainBase`. -/
theorem plain_gameEnvStop (choice : ZeroKnowledgeChoice) (q : GMove choice.n)
    (s : GameState choice.n × (RomSim × QState)) :
    (fun z ↦ (z.1, (z.2.1, plainState z.2.2))) <$> (gameEnvStop quietBase choice q).run s =
      (gameEnvStop plainBase choice q).run (s.1, plainState s.2) := by
  rw [gameEnvStop, gameEnvStop, inRomS_run, inRomS_run, ← plain_run, Functor.map_map,
    Functor.map_map]

/-- The support of a move of the stopped environment over `quietBase`. -/
theorem mem_support_gameEnvStop {choice : ZeroKnowledgeChoice} {q : GMove choice.n}
    {s : GameState choice.n × (RomSim × QState)}
    {z : q.Answer × GameState choice.n × (RomSim × QState)}
    (hz : z ∈ support ((gameEnvStop quietBase choice q).run s)) :
    ((z.1, z.2.1), z.2.2) ∈
      support ((inRom quietBase ((gameMoveStop choice q).run s.1)).run s.2) := by
  rw [gameEnvStop, inRomS_run, support_map] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  exact hr

/-- **A move of the stopped environment of a hiding choice over `plainBase`** keeps the planted
tree first and gives an answer with `AnswerOk`, on the support of the move. -/
theorem answerOk_stepStop (c : ZeroKnowledgeChoice) (hvalid : ZkValid c.n c.logInvRate)
    (q : GMove c.n) (st : GameState c.n × (RomSim × RomCache))
    (hst : TreeInv (c.n - 4 + c.logInvRate) st.1.driver) :
    ∀ z ∈ support ((gameEnvStop plainBase (hidingChoice c) q).run st),
      TreeInv (c.n - 4 + c.logInvRate) z.2.1.driver ∧
        AnswerOk (c.n - 4 + c.logInvRate) q z.1 := by
  intro z hz
  have hq := plain_gameEnvStop (hidingChoice c) q (st.1, (st.2.1, (st.2.2, [])))
  have hst' : (st.1, plainState (st.2.1, ((st.2.2, []) : QState))) = st := rfl
  rw [hst'] at hq
  rw [← hq, support_map] at hz
  obtain ⟨z', hz', rfl⟩ := hz
  obtain ⟨w, -, h⟩ :=
    keeps_gameMoveStop_hiding c hvalid q st.1 hst _ _ (mem_support_gameEnvStop hz')
  exact h

/-- **The histories of the stopped run of a hiding choice**, on an admitted layout, from the
game's first state: each `announce` is answered by a point, and the matrix `0` is opened at
leaves of the tree of level `0` only. -/
theorem hiding_run_okStop (c : ZeroKnowledgeChoice) (hvalid : ZkValid c.n c.logInvRate)
    {α : Type} (strategy : Rpm.Free (GMove c.n) GMove.Answer α) (s : RomSim × RomCache) :
    ∀ y ∈ support (strategy.runTrace (gameEnvStop plainBase (hidingChoice c))
        (GameState.start c.n, s)),
      Announced (Trace.transcript y.1) ∧
        RowsBelow (c.n - 4 + c.logInvRate) (Trace.transcript y.1) := by
  intro y hy
  have h := Rpm.Free.forall_mem_transcript_of_mem_support
    (gameEnvStop plainBase (hidingChoice c))
    (fun st ↦ TreeInv (c.n - 4 + c.logInvRate) st.1.driver)
    (AnswerOk (c.n - 4 + c.logInvRate))
    (fun q st hst ↦ answerOk_stepStop c hvalid q st hst) strategy _ (TreeInv.of_stopped rfl) y hy
  exact ⟨fun o r hmem ↦ h ⟨.announce o, r⟩ hmem,
    fun ps hmem ↦ h ⟨.iop .query, (0, ps)⟩ hmem ps rfl⟩

/-! ## The bound -/

/-- **Whether the history of the stopped strategy's run over `plainBase` turns bad** (`LeafBadStop`),
after the distinguisher's choice and the state it leaves. -/
noncomputable def turnsLeafBadPlainStop (c : ZeroKnowledgeChoice × (RomSim × RomCache)) :
    ProbComp Prop :=
  if ZkValid c.1.n c.1.logInvRate then
    masksLaw (c.1.n + 2) >>= fun masks ↦
      (fun y ↦ Rpm.Free.EverBad (LeafBadStop c.1.logInvRate c.1.data) y.1.transcript) <$>
        (gameStrategyStop (realPick c.1.n c.1.data) c.1.logInvRate masks).runTrace
          (gameEnvStop plainBase c.1) (GameState.start c.1.n, c.2)
  else pure False

/-- **The history of the stopped run turns bad with probability at most `ε Q`, over
`plainBase`**: `LeafBadPlainLe` for the stopped game. -/
def LeafBadPlainLeStop (ε : Nat → ℝ≥0∞) : Prop :=
  ∀ (distinguisher : ZeroKnowledgeDistinguisher) (Q : Nat), distinguisher.CallsAtMost Q →
    Pr{let b ← choiceRun plainBase distinguisher (Common.SimState.init Common.KState320.zero, ∅) >>=
        turnsLeafBadPlainStop}[b] ≤ ε Q

/-- Whether the history of the stopped run of a hiding choice turns bad. -/
theorem turnsLeafBadPlainStop_hiding (c : ZeroKnowledgeChoice × (RomSim × RomCache)) :
    turnsLeafBadPlainStop (hidingChoice c.1, c.2) =
      if ZkValid c.1.n c.1.logInvRate then
        masksLaw (c.1.n + 2) >>= fun masks ↦
          (fun y ↦ Rpm.Free.EverBad (LeafBadStop c.1.logInvRate c.1.data) y.1.transcript) <$>
            (gameStrategyStop (realPick c.1.n c.1.data) c.1.logInvRate masks).runTrace
              (gameEnvStop plainBase (hidingChoice c.1)) (GameState.start c.1.n, c.2)
      else pure False := rfl

/-- **The history of the stopped run of the hiding choice turns bad at least as often** as that
of the choice, from each state. -/
theorem turnsLeafBadPlainStop_le_hiding (c : ZeroKnowledgeChoice × (RomSim × RomCache)) :
    Pr{let b ← turnsLeafBadPlainStop c}[b] ≤
      Pr{let b ← turnsLeafBadPlainStop (hidingChoice c.1, c.2)}[b] := by
  rw [turnsLeafBadPlainStop_hiding, turnsLeafBadPlainStop]
  by_cases hvalid : ZkValid c.1.n c.1.logInvRate
  · have hn : 7 ≤ c.1.n := by
      have := hvalid.2
      simp only [Zk.minVariables] at this
      omega
    simp only [hvalid, ↓reduceIte]
    refine prEvent_bind_mono _ _ _ fun masks ↦ ?_
    exact strategy_le_hidingStop c.1 hn _ masks _
      (fun pre o x rest h ↦ everBad_leafBadStop_none x rest h) _
  · simp only [hvalid, ↓reduceIte]
    exact le_rfl

/-- **The history of the stopped run of a hiding choice that turns bad for a leaf** has a
mismatch or an opening whose challenges are in `LeafOpenStop`, from each state. -/
theorem turnsLeafBadPlainStop_hiding_le (c : ZeroKnowledgeChoice × (RomSim × RomCache)) :
    Pr{let b ← turnsLeafBadPlainStop (hidingChoice c.1, c.2)}[b] ≤
      Pr{let b ← runHasStop realPick (fun choice τ g ↦
        Mismatch choice.data τ ∨ OpenedIn (LeafOpenStop choice.n choice.logInvRate) τ ∨
          g.driver.failed = true) (hidingChoice c.1, c.2)}[b] := by
  rw [turnsLeafBadPlainStop_hiding]
  unfold runHasStop
  by_cases hvalid : ZkValid c.1.n c.1.logInvRate
  · simp only [hvalid, ↓reduceIte]
    refine prEvent_bind_mono _ _ _ fun masks ↦ ?_
    refine prEvent_mono_of_support _ _ _ fun y hy h ↦ ?_
    obtain ⟨hann, hrows⟩ := hiding_run_okStop c.1 hvalid _ c.2 y hy
    rcases everBad_leafBadStop (follows_of_mem_support_runTrace _ _ _ y hy) hann hrows h with
      h | h
    · exact .inl h
    · exact .inr (.inl h)
  · simp only [hvalid, ↓reduceIte]
    exact le_rfl

/-- **The error of the stopped leaves' step**: `leafBadError` without `foldInKError`. -/
def leafBadErrorStop (Q : Nat) : Rat :=
  ((Q : Rat) + 2 ^ 38) / 2 ^ 191 + ((Q : Rat) + 2 ^ 37) / 2 ^ 309

set_option exponentiation.threshold 400 in
/-- The terms of the bound are within `leafBadErrorStop Q`. -/
theorem leafTermsStop_le (Q : Nat) :
    goodError - foldError + noLaneError + leafError + freshError Q + grindError ≤
      ((leafBadErrorStop Q : ℚ) : ℝ) := by
  have e : ((leafBadErrorStop Q : ℚ) : ℝ) = ((Q : ℝ) + 2 ^ 38) / 2 ^ 191 +
      ((Q : ℝ) + 2 ^ 37) / 2 ^ 309 := by
    simp only [leafBadErrorStop]
    push_cast
    ring
  rw [e]
  unfold goodError foldError noLaneError leafError freshError grindError
  linarith [show (51 : ℝ) / 2 ^ 192 + 1024 / 2 ^ 256 + 18 / 2 ^ 192 + 2 ^ 36 / 2 ^ 192 +
    1 / 2 ^ 200 + 2 ^ 36 / 2 ^ 191 + 2 ^ 36 / 2 ^ 309 ≤ 2 ^ 38 / 2 ^ 191 + 2 ^ 37 / 2 ^ 309 by
    norm_num]

/-- **A leaf of a planted tree stops being hidden rarely, in the stopped game**
(`LeafBadPlainLeStop` at `leafBadErrorStop`). -/
theorem leafBad_le_provedStop :
    LeafBadPlainLeStop fun Q ↦ ENNReal.ofReal (leafBadErrorStop Q) := by
  intro distinguisher Q hD
  have hideal := run_le_idealStop (hidingDistinguisher_callsAtMost hD)
    (fun n logInvRate ↦ LeafOpenStop n logInvRate)
    (ENNReal.ofReal (goodError - foldError + noLaneError + leafError))
    fun n logInvRate hvalid choose hchoose queries hqueries ↦
      idealOpening_leafOpenStop_le hvalid choose hchoose queries hqueries
  rw [choiceRun_hiding, bind_assoc] at hideal
  simp only [pure_bind] at hideal
  refine ((prEvent_bind_mono _ _ _ fun c ↦
    (turnsLeafBadPlainStop_le_hiding c).trans (turnsLeafBadPlainStop_hiding_le c)).trans
      hideal).trans ?_
  have e : goodError - foldError + noLaneError + leafError =
      51 / 2 ^ 192 + 1024 / 2 ^ 256 + 18 / 2 ^ 192 + 2 ^ 36 / 2 ^ 192 := by
    unfold goodError foldError noLaneError leafError
    ring
  have h0 : (0 : ℝ) ≤ goodError - foldError + noLaneError + leafError := by rw [e]; positivity
  have h1 : (0 : ℝ) ≤ freshError Q := by unfold freshError; positivity
  have h2 : (0 : ℝ) ≤ grindError := by unfold grindError; positivity
  rw [← ENNReal.ofReal_add h0 h1, ← ENNReal.ofReal_add (add_nonneg h0 h1) h2]
  exact ENNReal.ofReal_le_ofReal (leafTermsStop_le Q)

end LeanPcs.Zk

end
