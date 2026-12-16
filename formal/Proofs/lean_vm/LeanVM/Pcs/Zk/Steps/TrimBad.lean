module

public import LeanVM.Pcs.Zk.Steps.TrimReplay
public import LeanVM.Pcs.Zk.Steps.TrimCalls
public import LeanVM.Pcs.Zk.Steps.TrimOpenings
public import LeanVM.Pcs.Ladder

/-!
# The bad event of the words' step is unlikely

`trimBad_le`: in the Merkle-lazy world on the distinguisher's words, the view of the opening
is bad (`TrimBad`) with probability at most `trimError Q`.

The run is read with one state and the freshness flag beside it (`TrimFlag.lean`), which a
computation of at most `N` calls of the permutation raises with probability at most
`N (2^-192 + (2 N + 2) / 2^512)` (`flag_le`); the game makes at most `Q + 2^82` calls
(`lazyGame_piCost`). A run that ends with the flag down has no bad view (`flag_of_trimBad`):

* (a) `zeroHeard_flag`: every duplex input of the prover's sponge is then a fresh point of `F` or
  one `F` answered before (`TrimGood.lean`, `TrimRun.lean`, `TrimDriver.lean`), so no challenge of
  the history is zero, and a code switch whose pad weights are all zero has heard a zero challenge
  (`mem_zero_of_zeroBeta`);
* (b) `wrongOpening_not_mem_support`: the Merkle-lazy environment answers a query with the opening
  of the verifier's program, which is `expectedOpening` (`TrimOpenings.lean`);
* (c) `inconsistent_flag`: the inputs of the simulated permutation stay distinct, so it repeats
  its answers at the out-of-domain points (`TrimReplay.lean`).
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open LeanPcs.Prover
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The flagged run -/

/-- **The Merkle-lazy world with the flag**: the bit and the view, then the last state and whether
a step violated freshness. -/
noncomputable def flagRun (distinguisher : ZeroKnowledgeDistinguisher) :
    ProbComp ((Bool × Option TrimView) × (RomState × Bool)) :=
  (simulateQ (withFlag flatImpl violation) (lazyGame true realPick distinguisher)).run
    (romInit, false)

/-- The Merkle-lazy world is the flagged one, the state forgotten. -/
theorem lazyWorld_eq_flagRun (distinguisher : ZeroKnowledgeDistinguisher) :
    lazyWorld true realPick distinguisher = Prod.fst <$> flagRun distinguisher := by
  rw [lazyWorld_eq_flat, StateT.run'_eq, flagRun,
    ← run_simulateQ_withFlag flatImpl violation _ (romInit, false), Functor.map_map]

/-! ## A run with the flag down has no bad view -/

/-- The challenges that the loop of `queryPositions` leaves are the last of those it is given. -/
theorem queryPositionsAux_suffix (depth : Nat) : ∀ (fuel remaining : Nat) (challenges : List E),
    (queryPositionsAux depth fuel remaining challenges).2 <:+ challenges
  | 0, _, _ => List.suffix_refl _
  | fuel + 1, remaining, challenges => by
    rw [queryPositionsAux]
    split
    · exact List.suffix_refl _
    · exact (queryPositionsAux_suffix depth fuel _ challenges.tail).trans (List.tail_suffix _)

/-- A code switch whose pad weights are all zero has received a zero challenge, when every level
before the last has a pad. -/
theorem mem_zero_of_zeroBeta : ∀ (levels : List Level)
    (_ : ∀ level ∈ levels.dropLast, 1 ≤ level.padLen) (challenges : List E),
    zeroBeta levels challenges = true → (0 : E) ∈ challenges
  | [], _, _, h => by simp [zeroBeta] at h
  | [_], _, _, h => by simp [zeroBeta] at h
  | level :: next :: rest, hpad, challenges, h => by
    have hsuf : (roundChallenges level challenges).rest <:+ challenges :=
      (List.drop_suffix _ _).trans (List.tail_suffix _)
    rw [zeroBeta] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hlen, hall⟩ | h
    · have hp : 1 ≤ level.padLen := hpad level (by simp)
      generalize (roundChallenges level challenges).rest = after at hsuf hlen hall
      have hle : level.padLen ≤ (after.drop level.logLaneLen).length := by
        rw [List.length_drop]; omega
      simp only [switchChallenges] at hall
      rw [List.takeD_eq_take _ hle] at hall
      obtain ⟨a, tail, hdrop⟩ : ∃ a tail, after.drop level.logLaneLen = a :: tail := by
        cases hd : after.drop level.logLaneLen with
        | nil => rw [hd] at hle; simp at hle; omega
        | cons a tail => exact ⟨a, tail, rfl⟩
      obtain ⟨p, hp'⟩ : ∃ p, level.padLen = p + 1 := ⟨level.padLen - 1, by omega⟩
      rw [hdrop, hp', List.take_succ_cons, List.all_cons, Bool.and_eq_true,
        decide_eq_true_eq] at hall
      refine hsuf.subset ((List.drop_suffix level.logLaneLen after).subset ?_)
      rw [hdrop, ← hall.1]
      exact List.mem_cons_self
    · have ih := mem_zero_of_zeroBeta (next :: rest)
        (fun l hl ↦ hpad l (by rw [List.dropLast_cons_cons]; exact List.mem_cons_of_mem _ hl)) _ h
      exact hsuf.subset ((List.drop_suffix _ _).subset
        ((queryPositionsAux_suffix _ _ _ _).subset ((List.tail_suffix _).subset ih)))

/-- The levels of a view are those of a valid shape. -/
theorem levels_of_mem_support (distinguisher : ZeroKnowledgeDistinguisher)
    {r : Bool × Option TrimView} (hr : r ∈ support (lazyWorld true realPick distinguisher))
    {view : TrimView} (hview : r.2 = some view) :
    ∃ shape : Shape, shape.Valid ∧ ladder shape.n shape.logInvRate = some view.levels := by
  rw [lazyWorld_eq_flat, StateT.run'_eq, support_map] at hr
  obtain ⟨z, hz, rfl⟩ := hr
  dsimp only at hview
  have h := mem_support_of_mem_support_simulateQ_run _ _ _ hz
  simp only [lazyGame, lazyWorldWith, mem_support_bind_iff] at h
  obtain ⟨choice, -, h⟩ := h
  split_ifs at h with hvalid
  · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
    obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, h⟩ := h
    obtain ⟨levels, hl, -⟩ := ladder_facts hvalid
    rw [h] at hview
    cases hview
    exact ⟨choice.shape, hvalid, by simp [hl]⟩
  · simp only [support_pure, Set.mem_singleton_iff] at h
    rw [h] at hview
    cases hview

/-- **(a) No zero challenge with the flag down.** In a run that ends with the flag down, no
challenge of the history of the prover's moves is zero. -/
theorem zeroHeard_flag (distinguisher : ZeroKnowledgeDistinguisher)
    {z : (Bool × Option TrimView) × (RomState × Bool)} (hz : z ∈ support (flagRun distinguisher))
    (hflag : z.2.2 = false) {view : TrimView} (hview : z.1.2 = some view) :
    (0 : E) ∉ challengesOf view.heard := by
  have hz' : Reach (lazyGame true realPick distinguisher) (romInit, false) z := hz
  unfold lazyGame lazyWorldWith at hz'
  simp only [↓reduceIte, pure_bind] at hz'
  obtain ⟨⟨choice, st1⟩, -, hz', hi1, -, -⟩ := reach_bind' hz' inv_romInit
  dsimp only at hz'
  split at hz'
  · obtain ⟨⟨firstLevels, st2⟩, -, hz', hi2, -, -⟩ := reach_bind' hz' hi1
    obtain ⟨⟨ood, st3⟩, -, hz', hi3, -, -⟩ := reach_bind' hz' hi2
    obtain ⟨⟨⟨point, decide⟩, st4⟩, -, hz', hi4, -, -⟩ := reach_bind' hz' hi3
    dsimp only at hz'
    obtain ⟨⟨⟨proof, pview⟩, st5⟩, hy5, hz', hi5, -, e5⟩ := reach_bind' hz' hi4
    dsimp only at hz' hy5 e5
    obtain ⟨⟨bit, st6⟩, -, hz'⟩ := reach_bind.mp hz'
    rw [reach_pure] at hz'
    have hview' : view.heard = pview.heard := by
      rw [hz'] at hview
      cases hview
      rfl
    rw [hview']
    exact reach_lazyProve _ _ _ _ _ hy5 hi4 (e5.flag hflag)
  · rw [reach_pure] at hz'
    rw [hz'] at hview
    cases hview

/-- **(b) Every opening is the verifier's.** In the Merkle-lazy world, no query of the history of
the prover's moves is answered by another opening than `expectedOpening`. -/
theorem wrongOpening_not_mem_support (distinguisher : ZeroKnowledgeDistinguisher)
    {r : Bool × Option TrimView} (hr : r ∈ support (lazyWorld true realPick distinguisher))
    {view : TrimView} (hview : r.2 = some view) (before : History) (opening : Nat × List Nat)
    (hprefix : before ++ [⟨.query, opening⟩] <+: view.heard) :
    opening = expectedOpening view.levels before := by
  rw [lazyWorld_eq_flat, StateT.run'_eq, support_map] at hr
  obtain ⟨z, hz, rfl⟩ := hr
  dsimp only at hview
  have h := mem_support_of_mem_support_simulateQ_run _ _ _ hz
  unfold lazyGame lazyWorldWith at h
  simp only [↓reduceIte, pure_bind] at h
  obtain ⟨choice, -, h⟩ := mem_support_bind' h
  split at h
  · next hvalid =>
    obtain ⟨firstLevels, -, h⟩ := mem_support_bind' h
    obtain ⟨ood, -, h⟩ := mem_support_bind' h
    obtain ⟨⟨point, decide⟩, -, h⟩ := mem_support_bind' h
    obtain ⟨pv, hpv, h⟩ := mem_support_bind' h
    obtain ⟨bit, -, h⟩ := mem_support_bind' h
    have h := mem_support_pure' h
    obtain ⟨levels, hl, hfacts⟩ := ladder_facts hvalid
    obtain ⟨first, rest, rfl⟩ : ∃ first rest, levels = first :: rest := by
      cases levels with
      | nil => exact absurd hfacts.three_le_length (by simp)
      | cons a l => exact ⟨a, l, rfl⟩
    rw [h] at hview
    cases hview
    have hopen := lazyProve_openings hl _ _ _ _ hpv
    change opening = expectedOpening ((ladder choice.shape.n choice.shape.logInvRate).getD [])
      before
    rw [hl]
    exact hopen before opening hprefix
  · rw [mem_support_pure' h] at hview
    cases hview

/-- **(c) Consistent with the flag down.** In a run that ends with the flag down, the recomputed
out-of-domain points are the commitment's. -/
theorem inconsistent_flag (distinguisher : ZeroKnowledgeDistinguisher)
    {z : (Bool × Option TrimView) × (RomState × Bool)} (hz : z ∈ support (flagRun distinguisher))
    (hflag : z.2.2 = false) {view : TrimView} (hview : z.1.2 = some view) :
    view.consistent = true := by
  have hz' : Reach (lazyGame true realPick distinguisher) (romInit, false) z := hz
  unfold lazyGame lazyWorldWith at hz'
  simp only [↓reduceIte, pure_bind] at hz'
  obtain ⟨⟨choice, st1⟩, -, hz', hi1, -, -⟩ := reach_bind' hz' inv_romInit
  dsimp only at hz'
  split at hz'
  · next hvalid =>
    obtain ⟨⟨firstLevels, st2⟩, -, hz', hi2, -, -⟩ := reach_bind' hz' hi1
    obtain ⟨⟨ood, st3⟩, hy3, hz', hi3, -, -⟩ := reach_bind' hz' hi2
    obtain ⟨⟨⟨point, decide⟩, st4⟩, -, hz', hi4, e34, -⟩ := reach_bind' hz' hi3
    dsimp only at hz'
    obtain ⟨⟨⟨proof, pview⟩, st5⟩, hy5, hz', -, e45, e5⟩ := reach_bind' hz' hi4
    dsimp only at hz' hy3 hy5 hi2 hi4 e34 e45 e5
    obtain ⟨⟨bit, st6⟩, -, hz'⟩ := reach_bind.mp hz'
    rw [reach_pure] at hz'
    obtain ⟨levels, hl, hfacts⟩ := ladder_facts hvalid
    obtain ⟨first, rest, rfl⟩ : ∃ first rest, levels = first :: rest := by
      cases levels with
      | nil => exact absurd hfacts.three_le_length (by simp)
      | cons a l => exact ⟨a, l, rfl⟩
    obtain ⟨y, hy, hood⟩ := reach_lazyProve_ood hl hy5
    have hrep := replays_oodPointsWith _ _ st2 (ood, st3) hy3 hi2 st4 e34 hi4
      (e45.flag (e5.flag hflag)) y hy
    rw [hrep] at hood
    rw [hz'] at hview
    cases hview
    dsimp only at hood
    simp [hood]
  · rw [reach_pure] at hz'
    rw [hz'] at hview
    cases hview

/-- **A bad view raises the flag.** -/
theorem flag_of_trimBad (distinguisher : ZeroKnowledgeDistinguisher)
    {z : (Bool × Option TrimView) × (RomState × Bool)} (hz : z ∈ support (flagRun distinguisher))
    (hbad : TrimBad z.1.2) : z.2.2 = true := by
  by_contra hflag
  rw [Bool.not_eq_true] at hflag
  have hr : z.1 ∈ support (lazyWorld true realPick distinguisher) := by
    rw [lazyWorld_eq_flagRun, support_map]
    exact ⟨z, hz, rfl⟩
  rcases hview : z.1.2 with _ | view
  · rw [hview] at hbad
    exact hbad
  · rw [hview] at hbad
    rcases hbad with hc | ⟨τ, ⟨rest, hτ⟩, hzero | ⟨before, opening, rfl, hne⟩⟩
    · rw [inconsistent_flag distinguisher hz hflag hview] at hc
      exact Bool.noConfusion hc
    · obtain ⟨shape, hvalid, hl⟩ := levels_of_mem_support distinguisher hr hview
      obtain ⟨levels, hl', hfacts⟩ := ladder_facts hvalid
      obtain rfl := Option.some.inj (hl.symm.trans hl')
      have h0 := mem_zero_of_zeroBeta view.levels (fun l hl ↦ (hfacts.before_last l hl).1) _ hzero
      refine zeroHeard_flag distinguisher hz hflag hview ?_
      rw [← hτ, challengesOf, List.filterMap_append]
      exact List.mem_append_left _ h0
    · exact hne (wrongOpening_not_mem_support distinguisher hr hview before opening ⟨rest, hτ⟩)

/-! ## The bound -/

/-- The flag's bound is at most the error of the words' step. -/
theorem flagBound_le (Q : Nat) :
    ((Q + 2 ^ 82 : ℕ) : ℝ≥0∞) *
        ((2 : ℝ≥0∞)⁻¹ ^ 192 + (2 * (Q + 2 ^ 82) + 2 : ℕ) / 2 ^ 512) ⊓ 1 ≤
      ENNReal.ofReal (trimError Q) := by
  have hreal : ((trimError Q : Rat) : ℝ) = ((Q : ℝ) + 2 ^ 82) / 2 ^ 189 := by
    simp [trimError]
  rw [hreal]
  by_cases hQ : 2 ^ 189 ≤ Q
  · refine inf_le_right.trans (ENNReal.one_le_ofReal.mpr ?_)
    rw [le_div_iff₀ (by positivity), one_mul]
    have : ((2 : ℝ) ^ 189) ≤ Q := by exact_mod_cast hQ
    linarith [show (0 : ℝ) ≤ 2 ^ 82 by positivity]
  · refine inf_le_left.trans ?_
    have hinv : (2 : ℝ≥0∞)⁻¹ ≤ 1 := by simp
    have h2 : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
    have ha : (2 : ℝ≥0∞)⁻¹ ^ 192 ≤ 2⁻¹ ^ 190 := pow_le_pow_of_le_one zero_le hinv (by norm_num)
    have hb : ((2 * (Q + 2 ^ 82) + 2 : ℕ) : ℝ≥0∞) / 2 ^ 512 ≤ 2⁻¹ ^ 190 := by
      have hN : ((2 * (Q + 2 ^ 82) + 2 : ℕ) : ℝ≥0∞) ≤ 2 ^ 192 := by
        have : 2 * (Q + 2 ^ 82) + 2 ≤ 2 ^ 192 := by omega
        exact_mod_cast this
      calc ((2 * (Q + 2 ^ 82) + 2 : ℕ) : ℝ≥0∞) / 2 ^ 512 ≤ 2 ^ 192 / 2 ^ 512 := by gcongr
        _ = 2⁻¹ ^ 320 := by
          rw [div_eq_mul_inv, ENNReal.inv_pow, show 512 = 192 + 320 from rfl, pow_add,
            ← mul_assoc, ← mul_pow, h2, one_pow, one_mul]
        _ ≤ 2⁻¹ ^ 190 := pow_le_pow_of_le_one zero_le hinv (by norm_num)
    have hsum : (2 : ℝ≥0∞)⁻¹ ^ 192 + ((2 * (Q + 2 ^ 82) + 2 : ℕ) : ℝ≥0∞) / 2 ^ 512 ≤ 2⁻¹ ^ 189 :=
      calc _ ≤ (2 : ℝ≥0∞)⁻¹ ^ 190 + 2⁻¹ ^ 190 := add_le_add ha hb
        _ = 2⁻¹ ^ 189 := by
          rw [← two_mul, show 190 = 189 + 1 from rfl, pow_succ, mul_comm _ (2 : ℝ≥0∞)⁻¹,
            ← mul_assoc, h2, one_mul]
    have hof : ENNReal.ofReal (((Q : ℝ) + 2 ^ 82) / 2 ^ 189) =
        ((Q + 2 ^ 82 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 189 := by
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_ofNat, div_eq_mul_inv, ENNReal.inv_pow,
        show ((Q : ℝ) + 2 ^ 82) = ((Q + 2 ^ 82 : ℕ) : ℝ) by push_cast; norm_num,
        ENNReal.ofReal_natCast]
    rw [hof]
    gcongr

/-- **The bad event of the words' step is unlikely** for a distinguisher of at
most `Q` calls of `π` and `π⁻¹`. -/
theorem trimBad_le (distinguisher : ZeroKnowledgeDistinguisher) (Q : Nat)
    (hD : distinguisher.CallsAtMost Q) :
    Pr{let r ← lazyWorld true realPick distinguisher}[TrimBad r.2] ≤
      ENNReal.ofReal (trimError Q) := by
  rw [lazyWorld_eq_flagRun, prEvent_map]
  have h1 : Pr{let z ← flagRun distinguisher}[TrimBad z.1.2] ≤
      Pr{let z ← flagRun distinguisher}[z.2.2 = true] :=
    prEvent_mono_of_support _ _ _ fun z hz hbad ↦ flag_of_trimBad distinguisher hz hbad
  have h2 := flag_le (lazyGame true realPick distinguisher) (Q + 2 ^ 82)
    (lazyGame_piCost distinguisher Q hD)
  exact (le_inf (h1.trans h2) (prEvent_le_one _)).trans (flagBound_le Q)

end LeanPcs.Zk

end
