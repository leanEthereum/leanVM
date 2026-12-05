module

public import LeanVM.Protocol.EndToEnd.Sound.AgreementExtractor
public import LeanVM.Protocol.EndToEnd.Sound.SkelTargets
public import LeanVM.Protocol.EndToEnd.Sound.Statements
import LeanVM.Protocol.Compile.Rom.Encoding

/-!
# An accepted proof whose seed the adversary did not compute

Where the adversary's log `ℓ₀` does not give the seed, the seed's permutation entry is past `ℓ₀`:
its hash is, and without failure the hash's entry comes before the permutation's that carries it
(`seed_fresh`). Every permutation of the verifier's replay then comes after it (`skel_chainTo`), so
every proof of work the cut verifier checks passes on a fresh answer. They are a chain of targets
(`seedTarget`): the `i`-th proof of work's nonce permutation, on the replay of the skeleton before
it, from the seed. The cut verifier's skeleton is fixed by the sizes the proof's first scalars
announce (`sizesP`), and its proofs of work have at least `122` bits at every admissible shape,
those of the opening alone (`grindSum_seedSk`, by kernel evaluation over the shapes).

* `prEvent_logged2_seedFresh_le`: an accepted proof without failure whose seed `ℓ₀` does not give,
  at most `2^-122`.
-/

namespace LeanVM.Protocol.EndToEnd.Sound

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
  LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.Whir.Sound
  LeanVM.Protocol.KeccakHash LeanVM.Protocol.Rom
open OracleComp OracleSpec
open scoped ENNReal

@[expose] public section

/- The enumerations of `Digest256` and `KState` must never be unfolded by unification. -/
attribute [local irreducible] instFintypeDigest instFintypeKState

/-! ## The proofs of work of a skeleton -/

/-- **The proofs of work of a skeleton** from index `k`: each one's index and bits, in order. -/
def grindsFrom : ℕ → List Op → List (ℕ × ℕ)
  | _, [] => []
  | k, .grind b :: sk => (k, b) :: grindsFrom (k + 1) sk
  | k, .read :: sk | k, .sample :: sk | k, .commit _ _ _ :: sk | k, .query _ _ _ :: sk =>
    grindsFrom (k + 1) sk

/-- **The bits of a skeleton's proofs of work**, each at most `64`. -/
def grindSum : List Op → ℕ
  | [] => 0
  | .grind b :: sk => min b 64 + grindSum sk
  | .read :: sk | .sample :: sk | .commit _ _ _ :: sk | .query _ _ _ :: sk => grindSum sk

theorem le_of_mem_grindsFrom : ∀ {k : ℕ} {sk : List Op} {g : ℕ × ℕ}, g ∈ grindsFrom k sk →
    k ≤ g.1
  | _, [], _, h => by simp [grindsFrom] at h
  | k, op :: sk, g, h => by
    cases op
    case grind b =>
      simp only [grindsFrom, List.mem_cons] at h
      rcases h with rfl | h
      · exact le_rfl
      · exact Nat.le_of_succ_le (le_of_mem_grindsFrom h)
    all_goals
      simp only [grindsFrom] at h
      exact Nat.le_of_succ_le (le_of_mem_grindsFrom h)

/-- A proof of work of the list is one of the skeleton's. -/
theorem grindsFrom_get : ∀ {k : ℕ} {sk : List Op} {i : ℕ} {g : ℕ × ℕ},
    (grindsFrom k sk)[i]? = some g → k ≤ g.1 ∧ sk[g.1 - k]? = some (.grind g.2)
  | _, [], _, _, h => by simp [grindsFrom] at h
  | k, op :: sk, i, g, h => by
    cases op
    case grind b =>
      simp only [grindsFrom] at h
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        subst h
        simp
      | succ i =>
        rw [List.getElem?_cons_succ] at h
        obtain ⟨hk, hg⟩ := grindsFrom_get h
        refine ⟨by omega, ?_⟩
        rw [show g.1 - k = g.1 - (k + 1) + 1 by omega, List.getElem?_cons_succ]
        exact hg
    all_goals
      simp only [grindsFrom] at h
      obtain ⟨hk, hg⟩ := grindsFrom_get h
      refine ⟨by omega, ?_⟩
      rw [show g.1 - k = g.1 - (k + 1) + 1 by omega, List.getElem?_cons_succ]
      exact hg

/-- The list's proofs of work are in the skeleton's order. -/
theorem grindsFrom_lt : ∀ {k : ℕ} {sk : List Op} {i i' : ℕ} {g g' : ℕ × ℕ},
    (grindsFrom k sk)[i]? = some g → (grindsFrom k sk)[i']? = some g' → i < i' → g.1 < g'.1
  | _, [], _, _, _, _, h, _, _ => by simp [grindsFrom] at h
  | k, op :: sk, i, i', g, g', h, h', hii' => by
    cases op
    case grind b =>
      simp only [grindsFrom] at h h'
      cases i' with
      | zero => omega
      | succ i' =>
        rw [List.getElem?_cons_succ] at h'
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h
          subst h
          exact Nat.lt_of_succ_le (le_of_mem_grindsFrom (List.mem_of_getElem? h'))
        | succ i =>
          rw [List.getElem?_cons_succ] at h
          exact grindsFrom_lt h h' (by omega)
    all_goals
      simp only [grindsFrom] at h h'
      exact grindsFrom_lt h h' hii'

theorem sum_grindsFrom : ∀ (k : ℕ) (sk : List Op),
    ((grindsFrom k sk).map fun g ↦ min g.2 64).sum = grindSum sk
  | _, [] => rfl
  | k, op :: sk => by
    have ih := sum_grindsFrom (k + 1) sk
    cases op <;> simp only [grindsFrom, grindSum, List.map_cons, List.sum_cons, ih]

theorem grindSum_append : ∀ l₁ l₂ : List Op, grindSum (l₁ ++ l₂) = grindSum l₁ + grindSum l₂
  | [], l₂ => by simp [grindSum]
  | op :: l₁, l₂ => by
    have ih := grindSum_append l₁ l₂
    cases op <;> simp only [List.cons_append, grindSum, ih, Nat.add_assoc]

theorem grindSum_replicate_read : ∀ n, grindSum (List.replicate n .read) = 0
  | 0 => rfl
  | n + 1 => by
    simp only [List.replicate_succ, grindSum]
    exact grindSum_replicate_read n

theorem grindSum_replicate_sample : ∀ n, grindSum (List.replicate n .sample) = 0
  | 0 => rfl
  | n + 1 => by
    simp only [List.replicate_succ, grindSum]
    exact grindSum_replicate_sample n

theorem grindSum_skGrind (b : ℕ) : grindSum (skGrind b) = min b 64 := by
  unfold skGrind
  split_ifs with h <;> simp [grindSum, h]

/-- A list of proofs of work summed by index. -/
theorem sum_range_getD (l : List (ℕ × ℕ)) :
    ∑ i ∈ Finset.range l.length, min ((l[i]?.map (·.2)).getD 0) 64 =
      (l.map fun g ↦ min g.2 64).sum := by
  induction l with
  | nil => simp
  | cons g l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, ← ih, add_comm]
    simp

/-! ## The opening's proofs of work -/

/-- The proofs of work of the levels' skeleton: a fold round's, then a level with a next one its
proofs of work before its next commitment's samples and its queries. -/
def levelsBits : List Whir.Level → ℕ
  | [] => 0
  | [level] => 7 * level.fold
  | level :: next :: rest => 7 * level.fold + 32 + levelsBits (next :: rest)

theorem grindSum_skFoldRound : grindSum skFoldRound = 7 := rfl

theorem grindSum_skFoldRounds : ∀ n, grindSum (skFoldRounds n) = 7 * n
  | 0 => rfl
  | n + 1 => by
    rw [skFoldRounds, grindSum_append, grindSum_skFoldRounds n, grindSum_skFoldRound]
    ring

theorem grindSum_skMidTail (logN index A : ℕ) (level next : Whir.Level) :
    grindSum (skMidTail logN index A level next) = 32 := by
  simp only [skMidTail, grindSum_append, grindSum_replicate_read, grindSum_replicate_sample,
    grindSum_skGrind]
  simp [grindSum, Whir.oodGrindingBits, Whir.queryGrindingBits]

theorem grindSum_skLevels (logN : ℕ) : ∀ (index A : ℕ) (levels : List Whir.Level),
    grindSum (skLevels logN index A levels) = levelsBits levels
  | _, _, [] => rfl
  | _, A, [level] => by
    simp only [skLevels, grindSum_append, grindSum_skFoldRounds, grindSum_replicate_read,
      levelsBits, add_zero]
  | index, A, level :: next :: rest => by
    simp only [skLevels, grindSum_append, grindSum_skFoldRounds, grindSum_skMidTail,
      grindSum_skLevels logN (index + 1) (A + level.fold) (next :: rest), levelsBits]

/-- The ladder of the shape exists, and its proofs of work have at least `122` bits. -/
def ladderBitsOk (μ R : ℕ) : Bool :=
  match Whir.ladder μ R with
  | some config => decide (122 ≤ levelsBits config)
  | none => false

/-- **The opening's proofs of work at every admissible shape.** -/
theorem ladderBitsOk_all : ∀ μ < Whir.maxLogStack + 1, ∀ R < 5, Whir.Admissible μ R →
    ladderBitsOk μ R = true := by
  decide +kernel

/-- Sizes the verifier accepts are an admissible shape. -/
theorem admissible_of_sizesOf {bc : List K} {announced : List E} {a : Verifier.Layout × ℕ}
    (h : sizesOf bc announced = some a) : Whir.Admissible a.1.stackLog a.2 := by
  unfold sizesOf at h
  dsimp only at h
  split_ifs at h with h1 h2
  obtain ⟨layout, -, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with h3
  obtain rfl := Option.some.inj h
  exact ⟨h3.1, h3.2, h2.1, h2.2⟩

/-! ## The skeleton the proof announces -/

/-- The cut verifier's skeleton at the sizes `a`. -/
def seedSk (a : Verifier.Layout × ℕ) : List Op := skSizes ++ skBody a.1 a.2

/-- **The sizes the proof's first scalars announce.** -/
def sizesP (bc : List K) (π : Proof) : Option (Verifier.Layout × ℕ) :=
  (skelBlind skSizes π []).bind fun r ↦ decSizes bc r.1

/-- The sizes the replay of the sizes' skeleton reads are those the proof announces. -/
theorem sizesP_eq {F : KeccakState → Option KeccakState} {bc : List K} {π : Proof}
    {seed : KeccakState} {hs : List Ev} {s₁ : VerifierProgramState} {a : Verifier.Layout × ℕ}
    (h₁ : skelReplay F skSizes [] (startState π seed) = some (hs, s₁))
    (ha : decSizes bc hs = some a) : sizesP bc π = some a := by
  obtain ⟨ex', hb⟩ := skelBlind_true h₁ []
  rw [List.append_nil] at hb
  change skelBlind skSizes π [] = _ at hb
  rw [sizesP, hb, Option.bind_some, ← ha]
  simp only [decSizes, mapM_readVal_map_blank]

theorem admissible_of_sizesP {bc : List K} {π : Proof} {a : Verifier.Layout × ℕ}
    (h : sizesP bc π = some a) : Whir.Admissible a.1.stackLog a.2 := by
  obtain ⟨r, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨announced, -, h⟩ := Option.bind_eq_some_iff.mp h
  exact admissible_of_sizesOf h

/-- **The cut verifier's proofs of work have at least `122` bits** at the sizes the verifier
accepts: those of the opening alone. -/
theorem grindSum_seedSk {a : Verifier.Layout × ℕ} (ha : Whir.Admissible a.1.stackLog a.2) :
    122 ≤ grindSum (seedSk a) := by
  have h := ladderBitsOk_all _ (Nat.lt_succ_of_le ha.2.1) _ (Nat.lt_succ_of_le ha.2.2.2) ha
  unfold ladderBitsOk at h
  split at h
  · rename_i config hc
    have hw : grindSum (skWhir a.1.stackLog a.2) = levelsBits config := by
      simp only [skWhir, hc]
      exact grindSum_skLevels _ _ _ _
    have h122 := of_decide_eq_true h
    simp only [seedSk, skBody, grindSum_append, hw]
    omega
  · cases h

/-- The proofs of work of the skeleton the proof announces. -/
def grindList (bc : List K) (π : Proof) : List (ℕ × ℕ) :=
  ((sizesP bc π).map fun a ↦ grindsFrom 0 (seedSk a)).getD []

/-- The bits of the `i`-th proof of work of the skeleton the proof announces. -/
def grindBits (bc : List K) (π : Proof) (i : ℕ) : ℕ := (((grindList bc π)[i]?).map (·.2)).getD 0

theorem grindBits_sum {bc : List K} {π : Proof} (h : (sizesP bc π).isSome = true) :
    122 ≤ ∑ i ∈ Finset.range (grindList bc π).length, min (grindBits bc π i) 64 := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp h
  have hl : grindList bc π = grindsFrom 0 (seedSk a) := by simp [grindList, ha]
  simp only [grindBits]
  rw [sum_range_getD, hl, sum_grindsFrom]
  exact grindSum_seedSk (admissible_of_sizesP ha)

/-! ## The targets -/

/-- **The `i`-th target**: from the seed on the log's answers, the nonce permutation input of the
`i`-th proof of work of the skeleton the proof announces, on the replay of the skeleton before
it. -/
def seedTarget (bc : List K) (pd : Digest256) (π : Proof) (ℓ : Log) (i : ℕ) :
    Option KeccakState :=
  ((leanVmSeed bc pd).run (lookH ℓ) (lookF ℓ)).bind fun seed ↦
    (sizesP bc π).bind fun a ↦ ((grindsFrom 0 (seedSk a))[i]?).bind fun g ↦
      (skelReplay (lookF ℓ) ((seedSk a).take g.1) [] (startState π seed)).bind fun r ↦
        opChalIn (lookF ℓ) (.grind g.2) r.2

/-- **A target persists on more answers.** -/
theorem seedTarget_append {bc : List K} {pd : Digest256} {π : Proof} {ℓ : Log} {i : ℕ}
    {t : KeccakState} (h : seedTarget bc pd π ℓ i = some t) (e : Entry) :
    seedTarget bc pd π (ℓ ++ [e]) i = some t := by
  unfold seedTarget at h ⊢
  obtain ⟨seed, hseed, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨g, hg, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
  have hF : ∀ x v, lookF ℓ x = some v → lookF (ℓ ++ [e]) x = some v :=
    fun x v hx ↦ lookF_append_of_some hx _
  rw [seed_run_append hseed, Option.bind_some, ha, Option.bind_some, hg, Option.bind_some,
    skelReplay_mono hF hr, Option.bind_some]
  exact opChalIn_mono hF h

/-- A replay that returns through some operations returns through fewer. -/
theorem skelReplay_take_of_le {F : KeccakState → Option KeccakState} {sk : List Op} {cs : List E}
    {s : VerifierProgramState} {r : List Ev × VerifierProgramState} {n m : ℕ}
    (h : skelReplay F (sk.take n) cs s = some r) (hmn : m ≤ n) :
    ∃ r', skelReplay F (sk.take m) cs s = some r' := by
  rw [← List.take_append_drop m (sk.take n), skelReplay_append, List.take_take,
    min_eq_left hmn] at h
  obtain ⟨r', hr', -⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨r', hr'⟩

/-- **A proof of work's step**: it reads its nonce, and its challenge's permutation is answered,
the proof of work that answer's third lane. -/
theorem grind_step {F : KeccakState → Option KeccakState} {b : ℕ} {cs : List E}
    {s : VerifierProgramState} {r : Ev × VerifierProgramState}
    (h : opStep F (.grind b) cs s = some r) :
    ∃ n rest c t u, takeScalar s.proof = some (n, rest) ∧ s.sponge.ground = none ∧
      absorbNonce (m := Option) F s.sponge n = some c ∧ opChalIn F (.grind b) s = some t ∧
      F t = some u ∧ c.1 = Keccak.lane u 2 := by
  rcases hs : takeScalar s.proof with _ | ⟨n, rest⟩ <;>
    rcases hg : s.sponge.ground with _ | g <;> simp only [opStep, hs, hg, reduceCtorEq] at h
  obtain ⟨c, hc, -⟩ := Option.map_eq_some_iff.mp h
  have hc' := hc
  simp only [absorbNonce, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hc'
  obtain ⟨sp1, hsp1, sp2, hsp2, rfl⟩ := hc'
  simp only [duplex, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hsp2
  obtain ⟨u, hu, rfl⟩ := hsp2
  refine ⟨n, rest, _, duplexInput sp1, u, rfl, rfl, hc, ?_, hu, rfl⟩
  simp only [opChalIn, hs, hg, hsp1, Option.map_some]

/-- **A defined target's predecessor is answered**: the replay to it went through the proof of
work before, whose permutation is answered. -/
theorem seedTarget_answered {bc : List K} {pd : Digest256} {π : Proof} {ℓ : Log} {i : ℕ}
    {t : KeccakState} (h : seedTarget bc pd π ℓ (i + 1) = some t) :
    TargetAnswered (seedTarget bc pd π) ℓ i := by
  unfold seedTarget at h
  obtain ⟨seed, hseed, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨g', hg', h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r', hr', -⟩ := Option.bind_eq_some_iff.mp h
  have hlt : i < (grindsFrom 0 (seedSk a)).length := by
    have := (List.getElem?_eq_some_iff.mp hg').1
    omega
  have hg : (grindsFrom 0 (seedSk a))[i]? = some (grindsFrom 0 (seedSk a))[i] :=
    List.getElem?_eq_getElem hlt
  have hgg := grindsFrom_lt hg hg' (Nat.lt_succ_self i)
  obtain ⟨-, hop⟩ := grindsFrom_get hg
  rw [Nat.sub_zero] at hop
  obtain ⟨r₁, hr₁⟩ := skelReplay_take_of_le hr' (Nat.succ_le_of_lt hgg)
  rw [List.take_add_one, hop, Option.toList_some, skelReplay_append] at hr₁
  obtain ⟨⟨h₁, s₁⟩, h₁r, hr₁⟩ := Option.bind_eq_some_iff.mp hr₁
  obtain ⟨r₂, hr₂, -⟩ := Option.map_eq_some_iff.mp hr₁
  rw [skelReplay_cons] at hr₂
  obtain ⟨r₃, hst, -⟩ := Option.bind_eq_some_iff.mp hr₂
  obtain ⟨-, -, -, t₀, u, -, -, -, ht₀, hu, -⟩ := grind_step hst
  refine ⟨t₀, ?_, ?_⟩
  · unfold seedTarget
    rw [hseed, Option.bind_some, ha, Option.bind_some, hg, Option.bind_some, h₁r, Option.bind_some]
    exact ht₀
  · obtain ⟨j, hj, hej, -⟩ := (lookF_eq_some_iff _ _ _).mp hu
    exact mem_fIns_of_getElem hj hej

/-! ## The hits -/

variable {X : Type} {σ : Seeds X}

/-- **The seed is fresh**: without failure, where the log's answers give the seed and a prefix
`ℓ₀`'s do not, the seed's permutation entry `j₀` is past `ℓ₀`, and the log's answers before every
later entry give the seed. The hash's entry is past `ℓ₀`, or the permutation's input is missing
from `ℓ₀`; the hash's entry comes before the permutation's, which carries its answer. -/
theorem seed_fresh {ℓ₀ ℓ : Log} (hf : ¬ Fail σ ℓ) (hpre : ℓ₀ <+: ℓ) {bc : List K}
    {pd : Digest256} {seed : KeccakState}
    (hseed : (leanVmSeed bc pd).run (lookH ℓ) (lookF ℓ) = some seed)
    (hs₀ : ((leanVmSeed bc pd).run (lookH ℓ₀) (lookF ℓ₀)).isSome = false) :
    ∃ j₀, ℓ₀.length ≤ j₀ ∧ OutAt ℓ j₀ seed ∧ ∀ k, j₀ < k →
      (leanVmSeed bc pd).run (lookH (ℓ.take k)) (lookF (ℓ.take k)) = some seed := by
  rw [leanVmSeed_run_option] at hseed hs₀
  obtain ⟨d, hd, hF⟩ := Option.bind_eq_some_iff.mp hseed
  obtain ⟨iH, hiH, heH, hnH⟩ := (lookH_eq_some_iff _ _ _).mp hd
  obtain ⟨j, hj, hej, hnj⟩ := (lookF_eq_some_iff _ _ _).mp hF
  have hHj : iH < j := lt_of_laneDigest hf hiH hj heH hej (laneDigest_seedInput d pd)
  refine ⟨j, ?_, ⟨hj, _, hej⟩, fun k hk ↦ ?_⟩
  · rcases hH₀ : lookH ℓ₀ (versionTag ++ bc.flatMap K.toBytes) with _ | d₀
    · -- The hash's entry is past `ℓ₀`.
      have hle : ℓ₀.length ≤ iH := by
        by_contra hlt
        have h := lookH_take_of_first hiH heH hnH (Nat.lt_of_not_le hlt)
        rw [← List.prefix_iff_eq_take.mp hpre, hH₀] at h
        cases h
      omega
    · -- The permutation's input is missing from `ℓ₀`.
      have hd₀ : d₀ = d := by
        have h := lookH_of_prefix hpre hH₀
        rw [hd] at h
        exact (Option.some.inj h).symm
      subst hd₀
      rw [hH₀, Option.bind_some] at hs₀
      rcases hF₀ : lookF ℓ₀ (seedInput d₀ pd) with _ | v
      · exact le_of_firstAt_none hpre ⟨hj, seed, hej, hnj⟩ hF₀
      · rw [hF₀] at hs₀
        cases hs₀
  · rw [leanVmSeed_run_option, lookH_take_of_first hiH heH hnH (by omega), Option.bind_some]
    exact (FirstAt.lookF_take ⟨hj, seed, hej, hnj⟩ hk).trans hF

/-- **A proof of work along a replay is answered past its start**: without failure, where the
replay of `sk` on the log's answers returns from a state holding the answer of the entry `i₀` and
every proof of work passes, the proof of work at index `m` is answered at an entry `j` past `i₀`,
where the log before `j` already replays the skeleton before it and gives its input, and the answer
passes it. -/
theorem hit_of_grind {ℓ : Log} (hf : ¬ Fail σ ℓ) {sk : List Op} {cs : List E}
    {s : VerifierProgramState} {h : List Ev} {s' : VerifierProgramState} {i₀ : ℕ}
    (hr : skelReplay (lookF ℓ) sk cs s = some (h, s')) (hs : OutAt ℓ i₀ s.sponge.state)
    (hpow : PowOk (lookF ℓ) sk cs s) {m b : ℕ} (hop : sk[m]? = some (.grind b)) :
    ∃ j t u h₁ s₁, i₀ < j ∧ ∃ hj : j < ℓ.length, ℓ[j] = .inr (t, u) ∧
      skelReplay (lookF (ℓ.take j)) (sk.take m) cs s = some (h₁, s₁) ∧
      opChalIn (lookF (ℓ.take j)) (.grind b) s₁ = some t ∧ powOk b (Keccak.lane u 2) = true := by
  have hsp := skelReplay_append (lookF ℓ) (sk.take m) (sk.drop m) cs s
  rw [List.take_append_drop, hr] at hsp
  obtain ⟨⟨h₁, s₁⟩, h₁r, hsp⟩ := Option.bind_eq_some_iff.mp hsp.symm
  obtain ⟨r₂, hr₂, -⟩ := Option.map_eq_some_iff.mp hsp
  have hd : sk.drop m = .grind b :: sk.drop (m + 1) := by
    obtain ⟨hm, he⟩ := List.getElem?_eq_some_iff.mp hop
    rw [List.drop_eq_getElem_cons hm, he]
  rw [hd, skelReplay_cons] at hr₂
  obtain ⟨r, hst, -⟩ := Option.bind_eq_some_iff.mp hr₂
  obtain ⟨n, rest, c, t, u, hsc, hg, hc, ht, hu, hcu⟩ := grind_step hst
  have hpw : powOk b c.1 = true := grindPass_of_powOk hpow h₁r hop n rest c hsc hg hc
  -- The replay's inputs: the prefix's, the nonce's absorption, the challenge's.
  obtain ⟨i', hch, -⟩ := skel_chainTo hf hr hs
  have hsplit : skelIn (lookF ℓ) sk cs s =
      (skelIn (lookF ℓ) (sk.take m) cs s ++ opPreIn (.grind b) s₁) ++
        t :: skelIn (lookF ℓ) (sk.drop (m + 1)) (ctxStep (ctxAfter cs h₁) r.1) r.2 := by
    rw [skelIn_take_drop h₁r, hd, skelIn_cons_of_step _ hst, opIn_eq_of_chalIn ht]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [hsplit] at hch
  obtain ⟨j, hij, hj, hbefore⟩ := ChainTo.before _ hch
  have hagree : ∀ y ∈ skelIn (lookF ℓ) (sk.take m) cs s ++ opPreIn (.grind b) s₁,
      lookF (ℓ.take j) y = lookF ℓ y := fun y hy ↦ by
    obtain ⟨j', hj'j, hj'⟩ := hbefore y hy
    exact hj'.lookF_take hj'j
  -- The log before the entry replays the prefix and gives the input.
  have h₁r' : skelReplay (lookF (ℓ.take j)) (sk.take m) cs s = some (h₁, s₁) := by
    rw [skelReplay_congr fun y hy ↦ hagree y (List.mem_append_left _ hy)]
    exact h₁r
  have ht' : opChalIn (lookF (ℓ.take j)) (.grind b) s₁ = some t := by
    simp only [opChalIn] at ht ⊢
    rw [hsc, hg] at ht ⊢
    dsimp only at ht ⊢
    rw [absorb_congr n dsPowNonce fun y hy ↦ hagree y (List.mem_append_right _ (by
      simpa [opPreIn] using hy))]
    exact ht
  obtain ⟨hjl, v, hej, hn⟩ := hj
  have hv : v = u := by
    have := (lookF_eq_some_iff ℓ t v).mpr ⟨j, hjl, hej, hn⟩
    rw [hu] at this
    exact (Option.some.inj this).symm
  subst hv
  refine ⟨j, t, v, h₁, s₁, hij, hjl, hej, h₁r', ht', ?_⟩
  rw [← hcu]
  exact hpw

/-- **An accepted proof whose seed `ℓ₀` does not give passes every proof of work afresh**: without
failure, the proof announces sizes, and the cut verifier's every proof of work is a hit of its
target past `ℓ₀`. -/
theorem seedFresh_chain {ℓ₀ ℓ : Log} (hf : ¬ Fail σ ℓ) (hpre : ℓ₀ <+: ℓ) {bc : List K}
    {pd : Digest256} {π : Proof}
    (hv : Rom.verify (lookH ℓ) (lookF ℓ) (leanVmSeed bc pd) (leanVmVerifierProgram bc pd) π =
      some true)
    (hs₀ : ((leanVmSeed bc pd).run (lookH ℓ₀) (lookF ℓ₀)).isSome = false) :
    (sizesP bc π).isSome = true ∧ ∀ i < (grindList bc π).length,
      ChainHit (seedTarget bc pd π) (fun _ i u ↦ powOk (grindBits bc π i) (Keccak.lane u 2) = true)
        ℓ₀.length ℓ i := by
  obtain ⟨seed, s, hseed, hx⟩ := xrun_of_verify hv
  obtain ⟨d, hxg⟩ := xrun_leanVmProgramG hx
  obtain ⟨s₁, h₁, -, hrep, -, -⟩ :=
    replayU_cut (F' := lookF ℓ) hxg ⟨rfl, fun _ h ↦ by simp at h⟩ fun _ _ ↦ rfl
  -- The sizes, the skeleton's replay and its proofs of work.
  obtain ⟨hs, s₂, hb, hr₁, ha, -, -⟩ := replayU_cut_split hrep
  have hsz : sizesP bc π = some d.1 := sizesP_eq (π := π) (seed := seed) hr₁ ha
  obtain ⟨hist, hafter, hsk⟩ := skelReplay_of_replayU (lookF ℓ) _ _ [] hrep
  have hfit := fits_leanVmProgramCut bc pd hafter
  have hsk' : skelReplay (lookF ℓ) (seedSk d.1) [] (startState π seed) = some (hist, _) :=
    hsk _ hfit
  have hpow : PowOk (lookF ℓ) (seedSk d.1) [] (startState π seed) :=
    powOk_of_replayU _ _ _ _ _ hrep hfit hsk'
  -- The seed is past `ℓ₀`.
  obtain ⟨j₀, hj₀, hout, hseedk⟩ := seed_fresh hf hpre hseed hs₀
  have hgl : grindList bc π = grindsFrom 0 (seedSk d.1) := by simp [grindList, hsz]
  refine ⟨by simp [hsz], fun i hi ↦ ?_⟩
  rw [hgl] at hi
  have hg : (grindsFrom 0 (seedSk d.1))[i]? = some (grindsFrom 0 (seedSk d.1))[i] :=
    List.getElem?_eq_getElem hi
  obtain ⟨-, hop⟩ := grindsFrom_get hg
  rw [Nat.sub_zero] at hop
  obtain ⟨j, t, u, h₁', s₁', hj, hjl, hej, hr', ht', hpw⟩ := hit_of_grind hf hsk' hout hpow hop
  refine ⟨j, by omega, hjl, t, u, hej, ?_, ?_⟩
  · unfold seedTarget
    rw [hseedk j hj, Option.bind_some, hsz, Option.bind_some, hg, Option.bind_some, hr',
      Option.bind_some]
    exact ht'
  · simp only [grindBits, hgl, hg, Option.map_some, Option.getD_some]
    exact hpw

/-! ## The bound -/

/-- **An accepted proof whose seed the adversary did not compute**, for any family of seedings:
in the logged experiment, the probability that the verifier's log does not extend the
adversary's, or that the verifier accepts without failure while the adversary's answers do not
give the seed, is at most `2^-122`. -/
theorem prEvent_logged2_seedFreshOn_le (σs : Seeds X) {α : Type} (A : OracleComp KeccakCalls α)
    (V : α → OracleComp KeccakCalls Bool) (QV : ℕ) (hV : ∀ a, IsTotalQueryBound (V a) QV)
    (bc : α → List K) (pd : α → Digest256) (π : α → Proof) :
    Pr{let w ← logged2 A V}[¬ w.1.2 <+: w.2.2 ∨
      (¬ Fail σs w.2.2 ∧
        Rom.verify (lookH w.2.2) (lookF w.2.2) (leanVmSeed (bc w.1.1) (pd w.1.1))
          (leanVmVerifierProgram (bc w.1.1) (pd w.1.1)) (π w.1.1) = some true ∧
        ((leanVmSeed (bc w.1.1) (pd w.1.1)).run (lookH w.1.2) (lookF w.1.2)).isSome = false)]
      ≤ (2 : ℝ≥0∞)⁻¹ ^ 122 := by
  -- The verifier's log extends the adversary's: no target at all.
  have h0 : Pr{let w ← logged2 A V}[¬ w.1.2 <+: w.2.2 ∨
      HitPastG (fun (_ : Log) (_ _ : KeccakState) ↦ False) w.1.2.length w.2.2] ≤ 0 :=
    prEvent_logged2_targetsOn_le A V QV hV (fun _ ↦ (∅ : Finset Unit)) (fun _ _ _ ↦ none)
      (fun _ _ _ _ _ _ h ↦ by cases h) (fun _ _ _ _ ↦ False) (fun _ _ ↦ 0)
      (fun _ _ _ _ _ ↦ by simp [ind]) 0 (fun _ ↦ by simp)
  -- The chain of the cut verifier's proofs of work.
  have h1 := prEvent_logged2_grindChain_le A V QV hV
    (fun p ↦ (sizesP (bc p.1) (π p.1)).isSome = true) (fun p ↦ (grindList (bc p.1) (π p.1)).length)
    (fun p ↦ seedTarget (bc p.1) (pd p.1) (π p.1)) (fun _ _ e _ _ _ h ↦ seedTarget_append h e)
    (fun _ _ _ _ _ h ↦ seedTarget_answered h) (fun p i ↦ grindBits (bc p.1) (π p.1) i) 122
    (fun _ hS ↦ grindBits_sum hS)
  refine (prEvent_mono _ _ (fun w ↦ (¬ w.1.2 <+: w.2.2 ∨
      HitPastG (fun (_ : Log) (_ _ : KeccakState) ↦ False) w.1.2.length w.2.2) ∨
    ((sizesP (bc w.1.1) (π w.1.1)).isSome = true ∧ ∀ i < (grindList (bc w.1.1) (π w.1.1)).length,
      ChainHit (seedTarget (bc w.1.1) (pd w.1.1) (π w.1.1))
        (fun _ i u ↦ powOk (grindBits (bc w.1.1) (π w.1.1) i) (Keccak.lane u 2) = true)
        w.1.2.length w.2.2 i)) ?_).trans
    ((prEvent_or_le _ _ _).trans ((add_le_add h0 h1).trans (le_of_eq (zero_add _))))
  rintro w (h | ⟨hf, hv, hs₀⟩)
  · exact Or.inl (Or.inl h)
  · by_cases hpre : w.1.2 <+: w.2.2
    · exact Or.inr (seedFresh_chain hf hpre hv hs₀)
    · exact Or.inl (Or.inl hpre)

/-- **An accepted proof whose seed the adversary did not compute**: in the logged experiment, the
probability that the verifier's log does not extend the adversary's, or that the verifier accepts
without failure while the adversary's answers do not give the seed, is at most `2^-122`. -/
theorem prEvent_logged2_seedFresh_le {α : Type} (A : OracleComp KeccakCalls α)
    (V : α → OracleComp KeccakCalls Bool) (QV : ℕ) (hV : ∀ a, IsTotalQueryBound (V a) QV)
    (bc : α → List K) (pd : α → Digest256) (π : α → Proof) :
    Pr{let w ← logged2 A V}[¬ w.1.2 <+: w.2.2 ∨
      (¬ Fail leanVmSeeds w.2.2 ∧
        Rom.verify (lookH w.2.2) (lookF w.2.2) (leanVmSeed (bc w.1.1) (pd w.1.1))
          (leanVmVerifierProgram (bc w.1.1) (pd w.1.1)) (π w.1.1) = some true ∧
        ((leanVmSeed (bc w.1.1) (pd w.1.1)).run (lookH w.1.2) (lookF w.1.2)).isSome = false)]
      ≤ (2 : ℝ≥0∞)⁻¹ ^ 122 :=
  prEvent_logged2_seedFreshOn_le leanVmSeeds A V QV hV bc pd π

end
end LeanVM.Protocol.EndToEnd.Sound
