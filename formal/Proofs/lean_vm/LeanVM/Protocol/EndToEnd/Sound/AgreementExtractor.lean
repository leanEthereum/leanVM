module

public import LeanVM.Protocol.EndToEnd.Sound.CutXrun
public import LeanVM.Protocol.Verifier.Cost
public import LeanVM.Protocol.EndToEnd.Sound.Extractor
import LeanVM.Protocol.Compile.Rom.Step
import LeanVM.Protocol.Extraction.Halting
import LeanVM.Protocol.Extraction.Extract
public import LeanVM.Protocol.Whir.Params.Iface
public import LeanVM.Protocol.Extraction.Merkle
public import LeanVM.Protocol.EndToEnd.Sound.Theorem
import LeanVM.Protocol.EndToEnd.Sound.Runs
public import LeanVM.Protocol.EndToEnd.Sound.ReplayUpTo
public import LeanVM.Protocol.Whir.Sound.Lift

/-!
# The lifted descent on the extractor's trace

Stuck at a permutation the adversary did not query, the extractor's trace has placeholders for the
challenges of the rounds past the first `kn` (`ReplayUpTo.lean`). `descendTraceL` with the count
`kn` reads only the first `kn` rounds' challenges, the rounds' counts and the final polynomial, so it returns the same on any trace agreeing with the true one there
(`descendTraceL_congr`).
-/

namespace LeanVM.Protocol.EndToEnd.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.Sound

@[expose] public section

/-- **The lifted descent reads the first `kn` rounds only.** -/
theorem descendTraceL_congr (D : ExactDecoder) (codes : ℕ → LevelCode)
    (cs : List (ℕ × ℕ × Word)) :
    ∀ {kn : ℕ} {t' t : WhirTrace} (i : ℕ), TraceAgree kn t' t →
      descendTraceL D codes cs kn t' i = descendTraceL D codes cs kn t i
  | kn, .final r f, .final r' f', i, ⟨hl, ht, hf⟩ => by
    simp only [descendTraceL]
    rw [ht, hl, hf]
  | kn, .mid r t, .mid r' t', i, ⟨hl, ht, hrest⟩ => by
    simp only [descendTraceL]
    rw [descendTraceL_congr D codes cs (i + 1) hrest, ht, hl]
  | _, .final _ _, .mid _ _, _, h => h.elim
  | _, .mid _ _, .final _ _, _, h => h.elim

end

end LeanVM.Protocol.EndToEnd.Sound

/-!
# The agreement-set extractor

`extractAS` and its validity (`extractAS_valid`). In order:

* the extractor's replay, up to the first permutation the adversary's answers leave open
  (`extractorReplay`);
* the roots the verifier answers afresh, rare (`prEvent_logged2_roots_le`);
* the extractor: replay, words, descent and candidate (`extractAS`, `extractAS_valid`).
-/

namespace LeanVM.Protocol.EndToEnd.Sound

@[expose] public section

/-!
## The extractor's replay

The agreement-set extractor reads the seed off the adversary's answers, then replays the cut
verifier on them up to the first permutation they do not answer, reading the rest of the proof's
absorbed items without the sponge (`replayUpToS`): `extractorReplay`. Past the stuck point the
rounds' challenges are unknown, and the extractor lifts through them (`descendTraceL`).
-/

section

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
  LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound
  LeanVM.Protocol.KeccakHash

/-- The seed of `spongeSeedWith` with answers in `Option`: the bytecode's hash, then the
permutation of the initial state. -/
theorem leanVmSeed_run_option (H : Bytes → Option Digest256) (F : KeccakState → Option KeccakState)
    (bc : List K) (pd : Digest256) :
    (leanVmSeed bc pd).run H F =
      (H (versionTag ++ bc.flatMap K.toBytes)).bind fun d ↦ F (seedInput d pd) := by
  rcases hH : H (versionTag ++ bc.flatMap K.toBytes) with _ | d <;>
    simp [Seed.run, Seed.hsRun, leanVmSeed, hH, bind, pure]

/-- The state the verifier starts from on the proof `π`, at the seed. -/
def startState (π : Proof) (seed : KeccakState) : VerifierProgramState :=
  ⟨⟨seed, [], none⟩, π, [], {}⟩

/-- **The extractor's replay** on the answers `H`, `F`: the seed, then the cut verifier's replay up
to the stuck point; where the answers do not give the seed, the proof parsed without the sponge,
no round known (`blindReplay`). -/
def extractorReplay (bc : List K) (pd : Digest256) (π : Proof) (H : Bytes → Option Digest256)
    (F : KeccakState → Option KeccakState) : Option UpTo :=
  match (leanVmSeed bc pd).run H F with
  | some seed => replayUpToS F bc (startState π seed)
  | none => blindReplay bc π

/-- The seed on a log's answers is the seed on any longer log's. -/
theorem seed_run_append {bc : List K} {pd : Digest256} {ℓ' : Log 4} {seed : KeccakState}
    (h : (leanVmSeed bc pd).run (lookH ℓ') (lookF ℓ') = some seed) (ℓ'' : Log 4) :
    (leanVmSeed bc pd).run (lookH (ℓ' ++ ℓ'')) (lookF (ℓ' ++ ℓ'')) = some seed := by
  rw [leanVmSeed_run_option] at h ⊢
  obtain ⟨d, hd, ht⟩ := Option.bind_eq_some_iff.mp h
  rw [lookH_append_of_some hd, Option.bind_some, lookF_append_of_some ht]

/-- **The extractor's replay gives the true trace but in its unknown rounds**: where the replay of
the cut verifier on the log `ℓ`'s answers returns from the seed, the extractor's replay on a prefix
`ℓ₀`'s answers gives the sizes, the roots, and a trace agreeing with the true one in its known
rounds: up to its stuck point where `ℓ₀` gives the seed (`replayUpToS_cut`), none where it does not
(`blindReplay_cut`). -/
theorem extractorReplay_cut {bc : List K} {pd : Digest256} {π : Proof} {ℓ₀ ℓ : Log 4}
    (hpre : ℓ₀ <+: ℓ) {seed : KeccakState}
    (hseed : (leanVmSeed bc pd).run (lookH ℓ) (lookF ℓ) = some seed)
    {a : Verifier.Layout × ℕ} {tr : WhirTrace} {s' : VerifierProgramState}
    (hrep : replayU (lookF ℓ) (leanVmProgramCut bc pd) (startState π seed) =
      some ((true, (a, tr)), s')) :
    ∃ u t, extractorReplay bc pd π (lookH ℓ₀) (lookF ℓ₀) = some u ∧ u.sizes = a ∧
      u.roots = s'.roots ∧ decBody a.1 a.2 u.body = some t ∧ TraceAgree u.knownRounds t tr := by
  unfold extractorReplay
  rcases hs₀ : (leanVmSeed bc pd).run (lookH ℓ₀) (lookF ℓ₀) with _ | seed₀
  · exact blindReplay_cut rfl rfl hrep
  · have hseq : seed₀ = seed := by
      obtain ⟨rest, hrest⟩ := hpre
      have := seed_run_append hs₀ rest
      rw [hrest, hseed] at this
      exact (Option.some.inj this).symm
    subst hseq
    have hF : ∀ x v, lookF ℓ₀ x = some v → lookF ℓ x = some v := fun x v hx ↦ by
      obtain ⟨rest, hrest⟩ := hpre
      rw [← hrest]
      exact lookF_append_of_some hx rest
    exact replayUpToS_cut hF hrep

end

/-!
## The roots the verifier answers afresh

The extractor inverts the roots its replay reads through the adversary's hash answers. A fresh
hash answer of the verifier equal to one of them is rare: at most `rootCap · 2^-256` a query
(`prEvent_logged2_roots_le`).
-/

section

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
  LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound
  LeanVM.Protocol.KeccakHash LeanVM.Protocol.Rom
open OracleComp OracleSpec
open scoped ENNReal

/- The enumerations of `Digest256` and `KState` must never be unfolded by unification. -/
attribute [local irreducible] instFintypeDigest instFintypeKState

/-! ### The levels' roots -/

/-- At most this many roots in a run of the verifier: every commitment costs two quarters. -/
def rootCap : ℕ := leanVmCost / 2

/-- **A run's commitments are at most half its cost.** -/
theorem commits_length_le_of_costs {α : Type} {height : ℕ} :
    ∀ {p : VerifierProgram α} {n : ℕ} {Q : α → Prop} {l : List Ev} {q : VerifierProgram α},
      VerifierProgram.Costs height p n Q → p.after l = some q → 2 * (commits l).length ≤ n
  | _, _, _, [], _, _, _ => by simp [commits]
  | .ret _, _, _, _ :: _, _, _, ha => by simp [VerifierProgram.after] at ha
  | .fail, _, _, _ :: _, _, _, ha => by simp [VerifierProgram.after] at ha
  | .read k, n, _, e :: es, _, hc, ha => by
    cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at ha
    have := commits_length_le_of_costs (hc.2 _) ha
    simp only [commits]
    omega
  | .sample k, n, _, e :: es, _, hc, ha => by
    cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at ha
    have := commits_length_le_of_costs (hc.2 _) ha
    simp only [commits]
    omega
  | .grind b k, n, _, e :: es, _, hc, ha => by
    cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at ha
    split at ha
    · have := commits_length_le_of_costs hc.2 ha
      simp only [commits]
      omega
    · simp at ha
  | .commit ht w r k, n, _, e :: es, _, hc, ha => by
    cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at ha
    split at ha
    · have := commits_length_le_of_costs hc.2.2.2 ha
      have h2 := hc.2.2.1
      simp only [commits, List.length_cons]
      omega
    · simp at ha
  | .query i ps k, n, _, e :: es, _, hc, ha => by
    cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at ha
    have := commits_length_le_of_costs (hc.2 _) ha
    simp only [commits]
    omega

/-- **The roots the extractor's replay reads** on the log `ℓ₀`'s answers, at most `rootCap`. -/
def replayRoots (bc : List K) (pd : Digest256) (π : Proof) (ℓ₀ : Log 4) : List Digest256 :=
  ((extractorReplay bc pd π (lookH ℓ₀) (lookF ℓ₀)).map fun u ↦
    (u.roots.map (·.1)).take rootCap).getD []

theorem length_replayRoots_le (bc : List K) (pd : Digest256) (π : Proof) (ℓ₀ : Log 4) :
    (replayRoots bc pd π ℓ₀).length ≤ rootCap := by
  unfold replayRoots
  rcases extractorReplay bc pd π (lookH ℓ₀) (lookF ℓ₀) with _ | u
  · simp
  · simp

/-- A hash entry past the adversary's log answers one of the replay's roots. -/
def RootsAnswered (bc : List K) (pd : Digest256) (π : Proof) (ℓ₀ ℓ : Log 4) : Prop :=
  ∃ r ∈ replayRoots bc pd π ℓ₀, ∃ x, .inl (x, r) ∈ ℓ.drop ℓ₀.length

/-- **The verifier rarely answers a root afresh**: the probability that a fresh hash answer of
the verifier, past the adversary's log, is one of the roots the cut verifier's replay reads on the
adversary's answers is at most `rootCap · 2^-256` per verifier query. -/
theorem prEvent_logged2_roots_le {α : Type} (A : OracleComp KeccakCalls α)
    (V : α → OracleComp KeccakCalls Bool) (QV : ℕ) (hV : ∀ a, IsTotalQueryBound (V a) QV)
    (bc : α → List K) (pd : α → Digest256) (π : α → Proof) :
    Pr{let w ← logged2 A V}[¬ w.1.2 <+: w.2.2 ∨
      RootsAnswered (bc w.1.1) (pd w.1.1) (π w.1.1) w.1.2 w.2.2] ≤
      QV * (rootCap * (2 ^ 256 : ℝ≥0∞)⁻¹) := by
  unfold logged2
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun p _ ↦ ?_
  rw [prEvent_map]
  set R := replayRoots (bc p.1) (pd p.1) (π p.1) p.2 with hRdef
  have hR : R.length ≤ rootCap := length_replayRoots_le _ _ _ _
  let Φ : Log 4 → ℝ≥0∞ := fun ℓ ↦ ind (∃ r ∈ R, ∃ x, .inl (x, r) ∈ ℓ.drop p.2.length)
  have hdrop : ∀ (ℓ : Log 4) (e : Entry 4), (ℓ ++ [e]).drop p.2.length ⊆ ℓ.drop p.2.length ++ [e] := by
    intro ℓ e x hx
    rw [List.drop_append] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append_left _ hx
    · exact List.mem_append_right _ (List.mem_of_mem_drop hx)
  have hsum : ∑ u : Digest256, ind (u ∈ R) ≤ rootCap := by
    calc ∑ u : Digest256, ind (u ∈ R) ≤ ∑ u : Digest256, (R.map fun r ↦ ind (u = r)).sum := by
          gcongr with u
          exact (ind_mono fun h ↦ ⟨u, h, rfl⟩).trans (ind_exists_le R fun r ↦ u = r)
      _ = (R.map fun r ↦ ∑ u : Digest256, ind (u = r)).sum := sum_list_sum_comm R fun r u ↦ ind (u = r)
      _ ≤ R.length * 1 := list_sum_le _ _ _ fun r _ ↦
          sum_ind_le_one fun a b ha hb ↦ ha.trans hb.symm
      _ ≤ rootCap := by rw [mul_one]; exact_mod_cast hR
  have hΦ : LogFreshStepBound Φ (rootCap * (2 ^ 256 : ℝ≥0∞)⁻¹) := by
    rw [logFreshStepBound_iff]
    refine ⟨fun ℓ t _ ↦ ?_, fun ℓ t _ ↦ ?_⟩
    · have hstep : ∀ u, Φ (ℓ ++ [.inl (t, u)]) ≤ ind (u ∈ R) + Φ ℓ := fun u ↦ by
        refine (ind_mono ?_).trans ((ind_or_le _ _).trans (le_of_eq (add_comm _ _)))
        rintro ⟨r, hr, x, hx⟩
        rcases List.mem_append.mp (hdrop ℓ _ hx) with hx | hx
        · exact Or.inl ⟨r, hr, x, hx⟩
        · rw [List.mem_singleton] at hx
          cases hx
          exact Or.inr hr
      calc (∑ u, Φ (ℓ ++ [.inl (t, u)])) / Fintype.card Digest256
          ≤ (∑ u, (ind (u ∈ R) + Φ ℓ)) / Fintype.card Digest256 := by
            gcongr with u
            exact hstep u
        _ = (∑ u, ind (u ∈ R)) / Fintype.card Digest256 + Φ ℓ := avg_add_const _ _
        _ ≤ rootCap * (2 ^ 256 : ℝ≥0∞)⁻¹ + Φ ℓ := by
            gcongr
            rw [card_digest, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv]
            gcongr
        _ = Φ ℓ + rootCap * (2 ^ 256 : ℝ≥0∞)⁻¹ := add_comm _ _
    · have hstep : ∀ u, Φ (ℓ ++ [.inr (t, u)]) ≤ Φ ℓ := fun u ↦ by
        refine ind_mono ?_
        rintro ⟨r, hr, x, hx⟩
        rcases List.mem_append.mp (hdrop ℓ _ hx) with hx | hx
        · exact ⟨r, hr, x, hx⟩
        · simp at hx
      exact (avg_le_of_le hstep).trans le_self_add
  dsimp only
  refine (prEvent_run_loggedRO_le_of_freshStepBound hΦ (V p.1) QV (hV p.1) p.2
    (fun _ ℓ ↦ ¬ p.2 <+: ℓ ∨ RootsAnswered (bc p.1) (pd p.1) (π p.1) p.2 ℓ) ?_).trans ?_
  · intro z hz hev
    have hpre := (simulateQ_look_of_mem_support _ p.2 z hz).1
    rcases hev with hn | hr
    · exact absurd hpre hn
    · exact (ind_of hr).ge
  · have h0 : Φ p.2 = 0 := ind_of_not fun ⟨_, _, _, hx⟩ ↦ by
      rw [List.drop_length] at hx
      exact List.not_mem_nil hx
    rw [h0, zero_add]

end

/-!
## The agreement-set extractor

`extractAS D prog input H F π`, from the adversary's answers `H`, `F` and its proof `π`:

1. the extractor's replay (`extractorReplay`): the seed on `ℓ₀`'s answers, then the cut verifier's
   replay up to the first permutation they do not answer, the rest of the proof's absorbed items
   read without the sponge; it gives the announced layout and rate, the opening's trace (with the
   challenges of the rounds past the stuck point unknown) and the roots read;
2. every root's word, inverted through `ℓ₀`'s hash answers (`Extraction.committedWord`);
3. the descent from the final polynomial (`descendTraceL`): the rounds past the first
   `u.knownRounds` lifted, each other round's tuple decoded by `D` on its agreement set;
4. the stack whose blocks are level 0's tuple's low parts (`tupleStack`), run as the list
   decoder's candidates are (`candidateExecution`).

`extractAS_valid`: without failure, on an accepted proof whose extracted history is a good run,
when `ℓ₀`'s answers give the seed, no lifted round is bad (`NoBadOK`) and no hash entry past `ℓ₀`
answers a root the replay reads (`RootsAnswered`), the extractor returns a valid execution. The
replay agrees with the extracted run's up to the stuck point (`replayUpToS_cut`), the words are the
history's (`committedWord_eq`), the descent of a good trace ends on a stack that is not bad
(`descend_good`), the lifted descent is that descent (`descendTraceL_eq`, `descendTraceL_congr`),
and the stack's execution is valid (`Halting.candidateExecution_of_extracted`).
-/

section

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Whir.Params LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Rom
open Polynomial

/-! ### Level 0's stack -/

/-- **The stack of a level-0 tuple**: block `u` is the `K`-limb of lane `u`'s low part. -/
noncomputable def tupleStack {μ : ℕ} (hμ : laneBits ≤ μ) (U : (Fin laneBits → Bool) → E[X]) :
    Column μ :=
  stackOf hμ fun u x ↦ (lowMsg (μ - laneBits) (U ((bitsEquiv laneBits).symm u)) x).limb 0

/-- A stack whose blocks are a tuple's low parts is the tuple's stack. -/
theorem tupleStack_eq {μ : ℕ} (hμ : laneBits ≤ μ) {U : (Fin laneBits → Bool) → E[X]}
    {q : Column μ} (h : ∀ u, lowMsg (μ - laneBits) (U u) = blockOf q (bitsEquiv laneBits u)) :
    tupleStack hμ U = q := by
  refine eq_of_blockOf_eq hμ fun u ↦ ?_
  rw [tupleStack, blockOf_stackOf]
  funext x
  have hx := congrFun (h ((bitsEquiv laneBits).symm u)) x
  rw [Equiv.apply_symm_apply] at hx
  rw [hx]
  simp [EndToEnd.blockOf, limb_ofK]

/-- **The descent of a good trace ends on a good stack** at the deployed parameters: the
descent returns a tuple of level 0, and its stack is not bad. -/
theorem descend_good {μ R : ℕ} (h : Whir.Admissible μ R) (D : ExactDecoder)
    (Bad : Column μ → Prop) (tr : WhirTrace) (cs : List (ℕ × ℕ × Word))
    (hg : traceGood (codesOf μ R) 0 (lvl0Pred μ Bad) tr cs) :
    ∃ m T, descendTrace D (codesOf μ R) cs tr 0 = some ⟨m, T⟩ ∧
      ∃ (hm : m = laneBits) (hμ : laneBits ≤ μ), ¬ Bad (tupleStack hμ (hm ▸ T)) := by
  obtain ⟨level, rest, F⟩ := level0Facts (shapeOK_of_admissible h)
  obtain ⟨T, hd, hT, -⟩ := descendTrace_of_traceGood D (codesOf μ R) cs
    (fun i h1 ↦ codesOf_deg_lt h i h1) tr 0 _ hg
  refine ⟨_, T, hd, ?_⟩
  simp only [lvl0Pred] at hT
  push Not at hT
  obtain ⟨hm, q, hq, hb⟩ := hT
  exact ⟨hm, F.hμ, by rwa [tupleStack_eq F.hμ hq]⟩

/-! ### The extractor -/

/-- The words of the roots `u` read, inverted through the hash answers `H`. -/
noncomputable def rootWords (H : Bytes → Option Digest256) (keys : List Bytes) (u : UpTo) :
    List (ℕ × ℕ × Word) :=
  u.roots.map fun x ↦ (x.2.1, x.2.2.1, Extraction.committedWordC H keys x.1 x.2.1 x.2.2.1)

/-- **The agreement-set extractor**, over the tuple decoder `D`: from the adversary's
Keccak-256 and Keccak-f answers `H`, `F` and the proof `π`, the extractor's replay, the roots'
words through `H`, the lifted descent of the replay's trace, and the run of level 0's stack. -/
noncomputable def extractAS (D : ExactDecoder) (prog : LeanIsaProgram) (input : PublicInput)
    (H : Bytes → Option Digest256) (keys : List Bytes) (F : KeccakState → Option KeccakState)
    (π : Proof) : Option (Execution prog) :=
  (extractorReplay (bytecodeWords prog) (publicInputDigest input) π H F).bind fun u ↦
  (decBody u.sizes.1 u.sizes.2 u.body).bind fun tr ↦
  if hμ : laneBits ≤ u.sizes.1.stackLog then
    if 2 ^ (u.sizes.1.stackLog - laneBits) ≤ (codesOf u.sizes.1.stackLog u.sizes.2 0).n then
      (descendTraceL D (codesOf u.sizes.1.stackLog u.sizes.2) (rootWords H keys u)
        u.knownRounds tr 0).bind fun T ↦
      if hm : T.1 = laneBits then
        Extraction.candidateExecution prog input u.sizes.1 (tupleStack hμ (hm ▸ T.2)).values
      else none
    else none
  else none

/-- **The extraction does not depend on which covering keys it is given.** -/
theorem extractAS_keys_congr (D : ExactDecoder) (prog : LeanIsaProgram) (input : PublicInput)
    {H : Bytes → Option Digest256} {keys keys' : List Bytes}
    (hc : Extraction.MerkleProofs.KeysCover H keys) (hc' : Extraction.MerkleProofs.KeysCover H keys')
    (F : KeccakState → Option KeccakState) (π : Proof) :
    extractAS D prog input H keys F π = extractAS D prog input H keys' F π := by
  simp only [extractAS, rootWords, Extraction.committedWordC,
    Extraction.ExtractProofs.committedLeaves_keys_congr hc hc']

/-- The candidate execution of a stack read on equal variables is the stack's. -/
theorem candidateExecution_cast {prog : LeanIsaProgram} {input : PublicInput} {L : Verifier.Layout}
    {a b : ℕ} (h : a = b) (q : Column a) :
    Extraction.candidateExecution prog input L (castColumn h q).values =
      Extraction.candidateExecution prog input L q.values := by
  subst h
  rfl

/-- **No lifted round is bad**: on the true replay of the cut verifier over the log `ℓ`, with the
extractor's replay over `ℓ₀`, the true trace's lifted rounds past the replay's known ones are not
bad (`NoBadTrace`), at the extractor's codes and words. -/
def NoBadOK (D : ExactDecoder) (bc : List K) (pd : Digest256) (π : Proof) (ℓ₀ ℓ : Log 4) : Prop :=
  ∀ u seed a tr s', extractorReplay bc pd π (lookH ℓ₀) (lookF ℓ₀) = some u →
    (leanVmSeed bc pd).run (lookH ℓ) (lookF ℓ) = some seed →
    replayU (lookF ℓ) (leanVmProgramCut bc pd) (startState π seed) = some ((true, (a, tr)), s') →
    NoBadTrace D (codesOf a.1.stackLog a.2)
      (rootWords (lookH ℓ₀) (Extraction.supportKeys (lookH ℓ₀)) u) u.knownRounds tr 0

variable {X : Type} {σs : Seeds X}

/-- **The extractor returns a valid execution**: without failure, on an accepted proof whose
extracted history is a good run, when no lifted round is bad and no hash entry past its log
answers a root the replay reads. -/
theorem extractAS_valid (D : ExactDecoder) {ℓ ℓ₀ : Log 4} {prog : LeanIsaProgram}
    {input : PublicInput} {π : Proof} (hf : ¬ Fail σs.refsOf ℓ) (hpre : ℓ₀ <+: ℓ)
    (hv : Rom.verify (lookH ℓ) (lookF ℓ)
      (leanVmSeed (bytecodeWords prog) (publicInputDigest input))
      (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) π = some true)
    (hG : stmtG openingIface prog input (extractedHistory (lookH ℓ) (lookF ℓ)
      (leanVmSeed (bytecodeWords prog) (publicInputDigest input))
      (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) π))
    (hnb : NoBadOK D (bytecodeWords prog) (publicInputDigest input) π ℓ₀ ℓ)
    (hroots : ¬ RootsAnswered (bytecodeWords prog) (publicInputDigest input) π ℓ₀ ℓ)
    {keys : List Bytes} (hkeys : Extraction.MerkleProofs.KeysCover (lookH ℓ₀) keys) :
    ∃ t, extractAS D prog input (lookH ℓ₀) keys (lookF ℓ₀) π = some t ∧
      ValidExecution prog input t := by
  set bc := bytecodeWords prog
  set pd := publicInputDigest input
  have hℓ₀ : ℓ₀ = ℓ.take ℓ₀.length := List.prefix_iff_eq_take.mp hpre
  have hinj : Extraction.MerkleProofs.AnswersInj (lookH ℓ₀) := by
    rw [hℓ₀]; exact answersInj_lookH (not_fail_take hf _)
  obtain ⟨seed, s, hseed, hx⟩ := xrun_of_verify hv
  obtain ⟨d, hxg⟩ := xrun_leanVmProgramG hx
  obtain ⟨s₁, h₁, -, hrep, hroot⟩ :=
    replayU_cut (F' := lookF ℓ) hxg ⟨rfl, fun _ h ↦ by simp at h⟩ fun _ _ ↦ rfl
  -- The extractor's replay agrees with the run's in its known rounds.
  obtain ⟨u, t, hext, hua, hur, ht, hagree⟩ := extractorReplay_cut hpre hseed hrep
  have hcomm := hroot.commits_eq
  -- The good run's data.
  obtain ⟨l, hl, hafter, -⟩ := xrun_after _ _ _ _ _ hxg
  rw [List.nil_append] at hl
  obtain ⟨hadm, hT⟩ := hG d (by rw [hl]; exact hafter)
  obtain ⟨hlay, hs, hwadm⟩ := hadm.choose_spec
  set s0 := hadm.choose
  -- At most `rootCap` roots.
  have hlen : s₁.roots.length ≤ rootCap := by
    have h2 := commits_length_le_of_costs (costLE_leanVmProgram bc pd)
      (after_extractedHistory (lookH ℓ) (lookF ℓ) hv).1
    rw [hcomm, List.length_map] at h2
    unfold rootCap
    omega
  have hRR : replayRoots bc pd π ℓ₀ = s₁.roots.map (·.1) := by
    simp only [replayRoots, hext, Option.map_some, Option.getD_some, hur]
    exact List.take_of_length_le (by rw [List.length_map]; exact hlen)
  -- The words are the history's.
  have hwords : ∀ ks, Extraction.MerkleProofs.KeysCover (lookH ℓ₀) ks →
      commits (extractedHistory (lookH ℓ) (lookF ℓ) (leanVmSeed bc pd)
        (leanVmVerifierProgram bc pd) π) = rootWords (lookH ℓ₀) ks u := by
    intro ks hks
    rw [hcomm, rootWords, hur]
    refine List.map_congr_left fun x hx ↦ ?_
    have hr : ∀ y, Sum.inl (y, x.1) ∉ ℓ.drop ℓ₀.length := fun y hy ↦
      hroots ⟨x.1, by rw [hRR]; exact List.mem_map_of_mem hx, y, hy⟩
    rw [Extraction.MerkleProofs.committedWordC_eq hinj hks, hℓ₀,
      committedWord_eq hf hr x.2.1 x.2.2.1]
  rw [hwords keys hkeys] at hT
  -- The descent of the good trace.
  have hwadm' : Whir.Admissible (μs prog s0) d.1.2 := by rw [μs, ← hlay]; exact hwadm
  have hT' : traceGood (codesOf (μs prog s0) d.1.2) 0 (lvl0Pred (μs prog s0) (badOf prog input s0))
      d.2 (rootWords (lookH ℓ₀) keys u) := hT
  obtain ⟨m, T, hdesc, hm, hμ, hnb'⟩ := descend_good hwadm' D _ d.2 _ hT'
  -- The lifted descent is that descent.
  have hNB := hnb u seed d.1 d.2 _ hext hseed hrep
  rw [← hwords _ (Extraction.ExtractProofs.keysCover_supportKeys
      (Extraction.ExtractProofs.finite_of_keysCover hkeys)), hwords keys hkeys] at hNB
  simp only [μs] at hdesc hμ hwadm' hT'
  rw [hlay] at hNB
  have hL := descendTraceL_eq D (codesOf (verifierLayout prog s0).stackLog d.1.2) _
    (fun i h1 ↦ codesOf_deg_lt hwadm' i h1) d.2 0 u.knownRounds hNB
    (startDegs_of_traceGood _ _ d.2 0 _ hT') hdesc
  rw [← descendTraceL_congr D _ _ 0 hagree] at hL
  have hM : M3Holds (leanIsaInstance prog s0) input (toI prog s0 (tupleStack hμ (hm ▸ T))) :=
    not_not.mp hnb'
  obtain ⟨t', hct, hvt⟩ := Halting.candidateExecution_of_extracted hs hM
  refine ⟨t', ?_, hvt⟩
  rw [toI, candidateExecution_cast] at hct
  have hn : 2 ^ (μs prog s0 - laneBits) ≤ (codesOf (μs prog s0) d.1.2 0).n := by
    obtain ⟨level, rest, F⟩ := level0Facts (shapeOK_of_admissible hwadm')
    rw [LevelCode.n, F.hκ₀]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)
  simp only [μs] at hn hct
  have hext' : extractorReplay (bytecodeWords prog) (publicInputDigest input) π (lookH ℓ₀)
      (lookF ℓ₀) = some u := hext
  simp only [extractAS, hext', Option.bind_some]
  rw [hua, ht, Option.bind_some, hlay, dite_eq_left hμ, ite_eq_left hn, hL, Option.bind_some,
    dite_eq_left hm]
  exact hct

end

end

end LeanVM.Protocol.EndToEnd.Sound
