/-
  Zkvm.EndToEnd.Sound.AgreementExtractor

  The agreement-set extractor: the cut verifier's replay up to the first permutation the
  adversary's answers leave open, the roots' words, the lifted descent and level 0's stack; the
  roots the verifier answers afresh; and the extractor's validity.
-/

module

public import Zkvm.EndToEnd.Sound.CutXrun
public import Zkvm.Verifier.Cost
public import Zkvm.EndToEnd.Sound.Extractor
import Zkvm.Extraction.Halting
public import Zkvm.PcsBridge.OpeningIfaceAS
public import Snark.Extraction.Merkle
import Snark.Extraction.Extract
public import Snark.Compiler.Bcs.Runs.Runs
public import Zkvm.EndToEnd.Sound.Theorem
import Zkvm.EndToEnd.Sound.Runs
public import Zkvm.EndToEnd.Sound.ReplayUpTo
public import Pcs.Whir.Sound.Lift
import Pcs.Whir.Params.DescentCheck
import Pcs.Whir.Params.Deployed
import Snark.Rom.Step

/-!
# The agreement-set extractor

`extractAS D prog input H keys F π`, from the adversary's answers `H`, `F` and its proof `π`:

1. the extractor's replay (`extractorReplay`): the seed on the answers, then the cut verifier's
   replay up to the first permutation they do not answer, the rest of the proof's absorbed items
   read without the sponge (`replayUpToS`); it gives the announced layout and rate, the opening's
   trace (with the challenges of the rounds past the stuck point unknown) and the roots read;
2. every root's word, inverted through the hash answers (`Snark.Extraction.committedWordC`);
3. the descent from the final polynomial (`descendTraceL`): the rounds past the first
   `u.knownRounds` lifted, each other round's near tuple decoded by `D` on the agreement set;
4. the stack whose blocks are level 0's tuple's low parts (`tupleStack`), run as the list
   decoder's candidates are (`candidateExecution`).

The lifted descent reads only the first `kn` rounds' challenges, so it returns the same on any
trace agreeing with the true one there (`descendTraceL_congr`). A fresh hash answer of the
verifier that is a root the replay reads is rare: at most `rootCap · 2^-256` a query
(`prEvent_logged2_roots_le`).

`extractAS_valid`: without failure, on an accepted proof whose extracted history is a good run of
`openingIfaceAS D` (`Zkvm/PcsBridge/OpeningIfaceAS.lean`), when the adversary's answers give the
seed, no lifted round is bad (`NoBadOK`) and no hash entry past the adversary's log answers a root
the replay reads (`RootsAnswered`), the extractor returns a valid execution within leanVM's limits.
The replay agrees with the extracted run's up to the stuck point (`replayUpToS_cut`), the words are
the history's (`committedWord_eq`), the good trace's descent ends on a stack that is not bad
(`traceGood_descend`), the lifted descent is that descent (`descendTraceL_eq`,
`descendTraceL_congr`), and the stack's execution is valid (`Halting.candidateExecution_of_extracted`).
-/

namespace LeanVM.Protocol.EndToEnd.Sound

open Common Common.Parameters Common.Transcript Common.KeccakHash Iop
open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol
open LeanVM.Protocol.Compile Snark.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa
open Pcs.Parameters Pcs.Verifier Pcs.Whir.Sound Pcs.Whir.Params LeanVM.Protocol.Whir.Params
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)
open _root_.Pcs (laneBits)
open Iop.VerifierProgram (after_bind_ret after_ret_eq)
open Snark (replayU)
open OracleComp OracleSpec
open scoped ENNReal

@[expose] public section

/-! ## The lifted descent -/

/-- **The lifted descent reads the first `kn` rounds only.** -/
theorem descendTraceL_congr (D : NearDecoder) (codes : ℕ → LevelCode)
    (cs : List (ℕ × ℕ × Word)) :
    ∀ {kn : ℕ} {t' t : WhirTrace} (i : ℕ), TraceAgree kn t' t →
      descendTraceL D codes cs kn t' i = descendTraceL D codes cs kn t i
  | kn, .final r f, .final r' f', i, ⟨hl, ht, hf⟩ => by
    simp only [descendTraceL]
    rw [ht, hl, hf]
  | kn, .mid r h t, .mid r' h' t', i, ⟨hl, ht, hh, hrest⟩ => by
    simp only [descendTraceL]
    rw [descendTraceL_congr D codes cs (i + 1) hrest, ht, hl, hh]
  | _, .final _ _, .mid _ _ _, _, h => h.elim
  | _, .mid _ _ _, .final _ _, _, h => h.elim


/-! ## The extractor's replay

The agreement-set extractor reads the seed off the adversary's answers, then replays the cut
verifier on them up to the first permutation they do not answer, reading the rest of the proof's
absorbed items without the sponge (`replayUpToS`): `extractorReplay`. Past the stuck point the
rounds' challenges are unknown, and the extractor lifts through them (`descendTraceL`).
-/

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
to the stuck point. -/
def extractorReplay (bc : List K) (pd : Digest256) (π : Proof) (H : Bytes → Option Digest256)
    (F : KeccakState → Option KeccakState) : Option UpTo :=
  ((leanVmSeed bc pd).run H F).bind fun seed ↦ replayUpToS F bc (startState π seed)

/-- The seed on a log's answers is the seed on any longer log's. -/
theorem seed_run_append {bc : List K} {pd : Digest256} {ℓ' : Log} {seed : KeccakState}
    (h : (leanVmSeed bc pd).run (lookH ℓ') (lookF ℓ') = some seed) (ℓ'' : Log) :
    (leanVmSeed bc pd).run (lookH (ℓ' ++ ℓ'')) (lookF (ℓ' ++ ℓ'')) = some seed := by
  rw [leanVmSeed_run_option] at h ⊢
  obtain ⟨d, hd, ht⟩ := Option.bind_eq_some_iff.mp h
  rw [lookH_append_of_some hd, Option.bind_some, lookF_append_of_some ht]


/-! ## The roots the verifier answers afresh -/

section

/- The enumerations of `Digest256` and `KState` must never be unfolded by unification. -/
attribute [local irreducible] instFintypeDigest instFintypeKState

/-- At most this many roots in a run of the verifier: every commitment costs two quarters. -/
def rootCap : ℕ := leanVmCost / 2

/-- **The roots the extractor's replay reads** on the log `ℓ₀`'s answers, at most `rootCap`. -/
def replayRoots (bc : List K) (pd : Digest256) (π : Proof) (ℓ₀ : Log) : List Digest256 :=
  ((extractorReplay bc pd π (lookH ℓ₀) (lookF ℓ₀)).map fun u ↦
    (u.roots.map (·.1)).take rootCap).getD []

theorem length_replayRoots_le (bc : List K) (pd : Digest256) (π : Proof) (ℓ₀ : Log) :
    (replayRoots bc pd π ℓ₀).length ≤ rootCap := by
  unfold replayRoots
  rcases extractorReplay bc pd π (lookH ℓ₀) (lookF ℓ₀) with _ | u
  · simp
  · simp

/-- A hash entry past the adversary's log answers one of the replay's roots. -/
def RootsAnswered (bc : List K) (pd : Digest256) (π : Proof) (ℓ₀ ℓ : Log) : Prop :=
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
  let Φ : Log → ℝ≥0∞ := fun ℓ ↦ ind (∃ r ∈ R, ∃ x, .inl (x, r) ∈ ℓ.drop p.2.length)
  have hdrop : ∀ (ℓ : Log) (e : Entry), (ℓ ++ [e]).drop p.2.length ⊆ ℓ.drop p.2.length ++ [e] := by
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
        _ = (∑ u, ind (u ∈ R)) / Fintype.card Digest256 + Φ ℓ := Snark.Rom.avg_add_const _ _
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

/-! ## The agreement-set extractor -/

/-! ### The extractor -/

/-- The words of the roots `u` read, inverted through the hash answers `H`. -/
noncomputable def rootWords (H : Bytes → Option Digest256) (keys : List Bytes) (u : UpTo) :
    List (ℕ × ℕ × Word) :=
  u.roots.map fun x ↦ (x.2.1, x.2.2.1, Snark.Extraction.committedWordC H keys x.1 x.2.1 x.2.2.1)

/-- **The agreement-set extractor**, over the near-tuple decoder `D`: from the adversary's
Keccak-256 and Keccak-f answers `H`, `F` and the proof `π`, the extractor's replay, the roots'
words through `H`, the lifted descent of the replay's trace, and the run of level 0's stack. -/
noncomputable def extractAS (D : NearDecoder) (prog : LeanIsaProgram) (input : PublicInput)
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
theorem extractAS_keys_congr (D : NearDecoder) (prog : LeanIsaProgram) (input : PublicInput)
    {H : Bytes → Option Digest256} {keys keys' : List Bytes}
    (hc : Snark.Extraction.MerkleProofs.KeysCover H keys) (hc' : Snark.Extraction.MerkleProofs.KeysCover H keys')
    (F : KeccakState → Option KeccakState) (π : Proof) :
    extractAS D prog input H keys F π = extractAS D prog input H keys' F π := by
  simp only [extractAS, rootWords, Snark.Extraction.committedWordC,
    Snark.Extraction.ExtractProofs.committedLeaves_keys_congr hc hc']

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
def NoBadOK (D : NearDecoder) (bc : List K) (pd : Digest256) (π : Proof) (ℓ₀ ℓ : Log) : Prop :=
  ∀ u seed a tr s', extractorReplay bc pd π (lookH ℓ₀) (lookF ℓ₀) = some u →
    (leanVmSeed bc pd).run (lookH ℓ) (lookF ℓ) = some seed →
    replayU (lookF ℓ) (leanVmProgramCut bc pd) (startState π seed) = some ((true, (a, tr)), s') →
    NoBadTrace D (codesOf a.1.stackLog a.2)
      (rootWords (lookH ℓ₀) (Snark.Extraction.supportKeys (lookH ℓ₀)) u) u.knownRounds tr 0

variable {X : Type} {σs : Seeds X}

/-- **The extractor returns a valid execution within leanVM's limits**: without failure, on an
accepted proof whose extracted history is a good run of `openingIfaceAS D`, when the adversary's
answers give the seed, no lifted round is bad and no hash entry past its log answers a root the
replay reads. -/
theorem extractAS_valid (D : NearDecoder) {ℓ ℓ₀ : Log} {prog : LeanIsaProgram}
    {input : PublicInput} {π : Proof} (hf : ¬ Fail σs ℓ) (hpre : ℓ₀ <+: ℓ)
    (hv : Snark.Rom.verify (lookH ℓ) (lookF ℓ)
      (leanVmSeed (bytecodeWords prog) (publicInputDigest input))
      (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) π = some true)
    (hG : stmtG (openingIfaceAS D) prog input (extractedHistory (lookH ℓ) (lookF ℓ)
      (leanVmSeed (bytecodeWords prog) (publicInputDigest input))
      (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) π))
    (hs₀ : ((leanVmSeed (bytecodeWords prog) (publicInputDigest input)).run (lookH ℓ₀)
      (lookF ℓ₀)).isSome)
    (hnb : NoBadOK D (bytecodeWords prog) (publicInputDigest input) π ℓ₀ ℓ)
    (hroots : ¬ RootsAnswered (bytecodeWords prog) (publicInputDigest input) π ℓ₀ ℓ)
    {keys : List Bytes} (hkeys : Snark.Extraction.MerkleProofs.KeysCover (lookH ℓ₀) keys) :
    ∃ t, extractAS D prog input (lookH ℓ₀) keys (lookF ℓ₀) π = some t ∧
      ValidExecution prog input t ∧ WithinLimits t := by
  set bc := bytecodeWords prog
  set pd := publicInputDigest input
  have hℓ₀ : ℓ₀ = ℓ.take ℓ₀.length := List.prefix_iff_eq_take.mp hpre
  have hinj : Snark.Extraction.MerkleProofs.AnswersInj (lookH ℓ₀) := by
    rw [hℓ₀]; exact answersInj_lookH (not_fail_take hf _)
  obtain ⟨seed, s, hseed, hx⟩ := xrun_of_verify hv
  obtain ⟨d, hxg⟩ := xrun_leanVmProgramG hx
  obtain ⟨s₁, h₁, -, hrep, hroot⟩ :=
    replayU_cut (F' := lookF ℓ) hxg ⟨rfl, fun _ h ↦ by simp at h⟩ fun _ _ ↦ rfl
  -- The seed on `ℓ₀` is the run's.
  obtain ⟨seed₀, hseed₀⟩ := Option.isSome_iff_exists.mp hs₀
  have hseq : seed₀ = seed := by
    obtain ⟨rest, hrest⟩ := hpre
    have := seed_run_append hseed₀ rest
    rw [hrest, hseed] at this
    exact (Option.some.inj this).symm
  subst hseq
  -- The extractor's replay agrees with the run's up to its stuck point.
  have hF : ∀ x v, lookF ℓ₀ x = some v → lookF ℓ x = some v := fun x v hx ↦ by
    obtain ⟨rest, hrest⟩ := hpre
    rw [← hrest]
    exact lookF_append_of_some hx rest
  obtain ⟨u, t, hu, hua, hur, ht, hagree⟩ := replayUpToS_cut hF hrep
  have hext : extractorReplay bc pd π (lookH ℓ₀) (lookF ℓ₀) = some u := by
    simp only [extractorReplay, hseed₀, Option.bind_some]
    exact hu
  have hcomm := hroot.commits_eq
  -- The good run's data.
  obtain ⟨l, hl, hafter, -⟩ := xrun_after _ _ _ _ _ hxg
  rw [List.nil_append] at hl
  obtain ⟨hadm, hT⟩ := hG d (by rw [hl]; exact hafter)
  obtain ⟨hlay, hs, hwadm⟩ := hadm.choose_spec
  set s0 := hadm.choose
  -- The good trace's descent, over the history's commitments.
  obtain ⟨hS, m, T, hdesc, hm, hμ, hnb'⟩ := traceGood_descend D hT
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
  have hwords : ∀ ks, Snark.Extraction.MerkleProofs.KeysCover (lookH ℓ₀) ks →
      commits (extractedHistory (lookH ℓ) (lookF ℓ) (leanVmSeed bc pd)
        (leanVmVerifierProgram bc pd) π) = rootWords (lookH ℓ₀) ks u := by
    intro ks hks
    rw [hcomm, rootWords, hur]
    refine List.map_congr_left fun x hx ↦ ?_
    have hr : ∀ y, Sum.inl (y, x.1) ∉ ℓ.drop ℓ₀.length := fun y hy ↦
      hroots ⟨x.1, by rw [hRR]; exact List.mem_map_of_mem hx, y, hy⟩
    rw [Snark.Extraction.MerkleProofs.committedWordC_eq hinj hks, hℓ₀,
      committedWord_eq hf hr x.2.1 x.2.2.1]
  rw [hwords keys hkeys] at hdesc
  have hwadm' : Whir.Admissible (μs prog s0) d.1.2 := by rw [μs, ← hlay]; exact hwadm
  -- The lifted descent is that descent.
  have hNB := hnb u seed₀ d.1 d.2 _ hext hseed hrep
  rw [← hwords _ (Snark.Extraction.ExtractProofs.keysCover_supportKeys
      (Snark.Extraction.ExtractProofs.finite_of_keysCover hkeys)), hwords keys hkeys] at hNB
  simp only [μs] at hdesc hμ hwadm' hS
  rw [hlay] at hNB
  have hL := descendTraceL_eq D (codesOf (verifierLayout prog s0).stackLog d.1.2) _
    (fun i j h1 h2 ↦ codesOf_thr hwadm' i j h1 h2) d.2 0 u.knownRounds hNB hS hdesc
  rw [← descendTraceL_congr D _ _ 0 hagree] at hL
  have hM : (leanIsaInstance prog s0).toOracle.Holds input
      (toI prog s0 (tupleStack hμ (hm ▸ T))) :=
    not_not.mp hnb'
  obtain ⟨t', hct, hvt, hwl⟩ := Halting.candidateExecution_of_extracted hs hM
  refine ⟨t', ?_, hvt, hwl⟩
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
end LeanVM.Protocol.EndToEnd.Sound
