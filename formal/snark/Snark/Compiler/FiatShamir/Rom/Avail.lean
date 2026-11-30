/-
  Snark.Compiler.FiatShamir.Rom.Avail

  What the straight-line extractor of a cut can read off the adversary's answers: the seed and
  every permutation of the cut's replay, or else a fresh answer of the verifier hits the final
  query's proof of work.
-/

module

public import Snark.Compiler.FiatShamir.Rom.Statements
public import Snark.FiatShamir.Compile.Rom.Chain

/-!
# What the extractor of a cut can read

The extractor of a cut (`cutExtractOn`) reads the seed and replays the cut on the answers of the
adversary's part of the log, its first `k` entries. Without failure, the seed's hash precedes its
permutation (`Seeding.seed_chain`), and the cut's permutations follow it in order (`replay_chain`),
as does the final query's proof of work after the cut (`absorb_chain`, `duplex_chain`). So either
the first `k` entries answer the seed and every permutation of the cut (`Avail`), or the final
proof of work's permutation is first answered at an entry `j ≥ k`, a fresh answer of the verifier,
which hits it (`HitPast`): its lane `2` passes the proof of work and its challenge `c` has the
final query's `pos c` a prefix of the leaf indices of the next phase of openings, which the
opening checks (`xrun_finalQuery`). `avail_or_hit` says so for every accepted proof.

The final proof of work's permutation input, read off the log before it (`grindData`), persists as
the log grows (`grindData_append`).
-/

namespace LeanVM.Protocol.Compiler

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom
open LeanVM.Protocol.KeccakHash
open scoped ENNReal

@[expose] public section

/-! ## The seed -/

variable {X : Type} (σ : Seeding X)

theorem Seeding.toSeed_run_option (H : Bytes → Option Digest256) (F : KeccakState → Option KeccakState)
    (x : X) :
    (σ.toSeed x).run H F =
      (H (σ.ivPreimage x)).bind fun d ↦ F (seedInput d (σ.publicDigest x)) := by
  rcases hH : H (σ.ivPreimage x) with _ | d <;>
    simp [Seed.run, Seed.hsRun, Seeding.toSeed, hH, bind, pure]

theorem Seeding.seedOn_eq (H : Bytes → Option Digest256) (F : KeccakState → Option KeccakState)
    (x : X) : σ.seedOn H F x = (σ.toSeed x).run H F := by
  rw [σ.toSeed_run_option]
  rfl

/-- **The seed's chain**: without failure, the seed is the answer of a permutation entry `i₀`,
and a prefix of the log that does not give the seed ends at or before it. -/
theorem Seeding.seed_chain {Y : Type} {σs : Seeds Y} {ℓ : Log} (hf : ¬ Fail σs ℓ) {x : X}
    {seed : KeccakState} (h : (σ.toSeed x).run (lookH ℓ) (lookF ℓ) = some seed) :
    ∃ i₀, OutAt ℓ i₀ seed ∧
      ∀ m, (σ.toSeed x).run (lookH (ℓ.take m)) (lookF (ℓ.take m)) ≠ some seed → m ≤ i₀ := by
  rw [σ.toSeed_run_option] at h
  obtain ⟨d, hd, ht⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e, he, hee, hen⟩ := (lookH_eq_some_iff ℓ _ d).mp hd
  obtain ⟨i₀, hi₀, hei, hin⟩ := (lookF_eq_some_iff ℓ _ seed).mp ht
  have hlt : e < i₀ := lt_of_laneDigest hf he hi₀ hee hei (laneDigest_seedInput d _)
  refine ⟨i₀, ⟨hi₀, _, hei⟩, fun m hm ↦ ?_⟩
  by_contra hmi
  apply hm
  rw [σ.toSeed_run_option, lookH_take_of_first he hee hen (by omega), Option.bind_some]
  exact (FirstAt.lookF_take ⟨hi₀, seed, hei, hin⟩ (by omega)).trans ht

/-- The seed on a log's answers is the seed on any longer log's. -/
theorem Seeding.seed_run_append {x : X} {ℓ' : Log} {seed : KeccakState}
    (h : (σ.toSeed x).run (lookH ℓ') (lookF ℓ') = some seed) (ℓ'' : Log) :
    (σ.toSeed x).run (lookH (ℓ' ++ ℓ'')) (lookF (ℓ' ++ ℓ'')) = some seed := by
  rw [σ.toSeed_run_option] at h ⊢
  obtain ⟨d, hd, ht⟩ := Option.bind_eq_some_iff.mp h
  rw [lookH_append_of_some hd, Option.bind_some, lookF_append_of_some ht]

/-- The state the verifier starts from on the proof `π`, at the seed. -/
abbrev startState (π : Proof) (seed : KeccakState) : VerifierProgramState :=
  ⟨⟨seed, [], none⟩, π.stream, π.openings, []⟩

/-! ## The final query's run -/

/-- **The first opening is the next phase's**: where the run of a program opening first at
positions beginning with `T`, followed by anything, returns, the next phase of openings has leaf
indices beginning with `T`. -/
theorem OpensFirstAt.xrun_openings {T : List ℕ} {α β : Type} {H : Bytes → Option Digest256}
    {F : KeccakState → Option KeccakState} {p : VerifierProgram α} (hT : OpensFirstAt T p)
    (f : α → VerifierProgram β) {s : VerifierProgramState} {h : List Ev}
    {r : β × VerifierProgramState × List Ev} (hx : xrun H F (p.bind f) s h = some r) :
    ∃ phase rest, s.openings = phase :: rest ∧ T <+: phase.map Opening.leafIndex := by
  induction hT generalizing s h with
  | fail => simp [VerifierProgram.bind, xrun] at hx
  | read _ ih =>
    simp only [VerifierProgram.bind, xrun] at hx
    split at hx
    · obtain ⟨sp, -, hx⟩ := Option.bind_eq_some_iff.mp hx
      obtain ⟨phase, rest, ho, hp⟩ := ih _ hx
      exact ⟨phase, rest, ho, hp⟩
    · simp at hx
  | sample _ ih =>
    simp only [VerifierProgram.bind, xrun] at hx
    obtain ⟨c, -, hx⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨phase, rest, ho, hp⟩ := ih _ hx
    exact ⟨phase, rest, ho, hp⟩
  | grind _ ih =>
    simp only [VerifierProgram.bind, xrun] at hx
    split at hx
    · obtain ⟨c, -, hx⟩ := Option.bind_eq_some_iff.mp hx
      split_ifs at hx
      obtain ⟨phase, rest, ho, hp⟩ := ih hx
      exact ⟨phase, rest, ho, hp⟩
    · simp at hx
  | query hps =>
    simp only [VerifierProgram.bind, xrun] at hx
    split at hx
    · rename_i root ht w phase rest hroot hop
      split at hx
      · rename_i rows hrows
        refine ⟨phase, rest, hop, ?_⟩
        unfold openPhaseWithHash at hrows
        split_ifs at hrows with hc
        · rw [hc.2]
          exact hps
        · simp [pure] at hrows
      · simp at hx
    · simp at hx

/-- **The final query's run**: where a run of a proof of work of `bits` bits, then a challenge
`c` and a program opening first at `pos c`, returns, the nonce's permutation answers a state `u`
whose lane `2` passes the proof of work and whose challenge's `pos` begins the leaf indices of
the next phase of openings. -/
theorem xrun_finalQuery {H : Bytes → Option Digest256} {F : KeccakState → Option KeccakState}
    {bits : ℕ} {pos : E → List ℕ} {k : E → VerifierProgram Unit}
    (hpos : ∀ c, OpensFirstAt (pos c) (k c)) {g : Unit → VerifierProgram Bool}
    {s : VerifierProgramState} {h : List Ev} {r : Bool × VerifierProgramState × List Ev}
    (hx : xrun H F ((VerifierProgram.grind bits (.sample k)).bind g) s h = some r) :
    ∃ n xs sp1 sp2 phase rest, s.stream = n :: xs ∧ s.sponge.ground = none ∧
      absorb (m := Option) F s.sponge n dsPowNonce = some sp1 ∧
      duplex (m := Option) F sp1 = some sp2 ∧ s.openings = phase :: rest ∧
      powOk bits (Keccak.lane sp2.state 2) = true ∧
      pos (challengeOf sp2.state) <+: phase.map Opening.leafIndex := by
  simp only [VerifierProgram.bind, xrun] at hx
  split at hx
  · rename_i n xs hst hg
    obtain ⟨r', hr', hx⟩ := Option.bind_eq_some_iff.mp hx
    split_ifs at hx with hp
    have hr'' := hr'
    simp only [absorbNonce, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hr''
    obtain ⟨sp1, hsp1, sp2, hsp2, rfl⟩ := hr''
    obtain ⟨c, hc, hx⟩ := Option.bind_eq_some_iff.mp hx
    simp only [squeeze, pure, Option.some.injEq] at hc
    subst hc
    obtain ⟨phase, rest, hop, hpre⟩ := (hpos _).xrun_openings g hx
    exact ⟨n, xs, sp1, sp2, phase, rest, hst, hg, hsp1, hsp2, hop, hp, hpre⟩
  · simp at hx

/-! ## Available, or a fresh hit -/

variable {D : Type} (cut : X → VerifierProgram (D × VerifierProgram Unit)) (δ : ℝ≥0∞)

/-- **The first `k` entries answer the extractor's queries**: the seed, and every permutation
input of the cut's replay. -/
def Avail (x : X) (π : Proof) (ℓ : Log) (k : ℕ) (seed : KeccakState) : Prop :=
  (σ.toSeed x).run (lookH (ℓ.take k)) (lookF (ℓ.take k)) = some seed ∧
    ∀ y ∈ replayIn (lookF ℓ) (cut x) (startState π seed), lookF (ℓ.take k) y = lookF ℓ y

/-- **The final proof of work after the log `ℓ'`**: on `ℓ'`'s answers, the seed, the cut's replay
and the nonce's absorption return; the permutation input that follows, the program the cut
leaves, and the next phase of openings. -/
def grindData (x : X) (π : Proof) (ℓ' : Log) :
    Option (KeccakState × VerifierProgram Unit × List Opening) :=
  ((σ.toSeed x).run (lookH ℓ') (lookF ℓ')).bind fun seed ↦
  (replayU (lookF ℓ') (cut x) (startState π seed)).bind fun r ↦
  match r.2.openings, r.2.stream, r.2.sponge.ground with
  | phase :: _, n :: _, none =>
    (absorb (m := Option) (lookF ℓ') r.2.sponge n dsPowNonce).map fun sp1 ↦
      (duplexInput sp1, r.1.2, phase)
  | _, _, _ => none

/-- **The answer `u` hits the final query `t` at the leaf indices `L`**: `t` is a final query of
error `δ`, `u`'s lane `2` passes its proof of work, and its `pos` at `u`'s challenge is a prefix
of `L` (the witnesses of `FinalQuery` chosen once). -/
def finalHit (t : VerifierProgram Unit) (L : List ℕ) (u : KeccakState) : Prop :=
  ∃ hq : FinalQuery δ t, powOk hq.choose (Keccak.lane u 2) = true ∧
    hq.choose_spec.choose (challengeOf u) <+: L

/-- **The answer `u` at the input `t` hits the final query after the log `ℓ'`**: `t` is the final
proof of work's permutation input after `ℓ'`, and `u` hits the final query at the next phase's
leaf indices. -/
def FinalHit (x : X) (π : Proof) (ℓ' : Log) (t u : KeccakState) : Prop :=
  ∃ q phase, grindData σ cut x π ℓ' = some (t, q, phase) ∧
    finalHit δ q (phase.map Opening.leafIndex) u

/-- **A permutation entry at or past `k` answers a hit** of the final query after the log before
it. -/
def HitPast (x : X) (π : Proof) (k : ℕ) (ℓ : Log) : Prop :=
  ∃ j, k ≤ j ∧ ∃ (hj : j < ℓ.length) (t u : KeccakState), ℓ[j] = .inr (t, u) ∧
    FinalHit σ cut δ x π (ℓ.take j) t u

/-- **The final proof of work's data persists on a longer log.** -/
theorem grindData_append {x : X} {π : Proof} {ℓ' : Log}
    {Dt : KeccakState × VerifierProgram Unit × List Opening} (h : grindData σ cut x π ℓ' = some Dt)
    (ℓ'' : Log) : grindData σ cut x π (ℓ' ++ ℓ'') = some Dt := by
  unfold grindData at h ⊢
  obtain ⟨seed, hseed, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
  have hF : ∀ y v, lookF ℓ' y = some v → lookF (ℓ' ++ ℓ'') y = some v :=
    fun y v hy ↦ lookF_append_of_some hy ℓ''
  rw [σ.seed_run_append hseed ℓ'', Option.bind_some, replayU_mono hr hF, Option.bind_some]
  revert h
  split
  · intro h
    obtain ⟨sp1, hsp1, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [absorb_mono hsp1 hF, Option.map_some]
  · intro h
    simp at h

variable {δ}

variable {A : Argument} {W : A.Statement → Type} {Relation : (x : A.Statement) → W x → Prop}
  {ε : ℝ≥0∞}

/-- **Available, or a fresh hit**: without failure, on an accepted proof, the first `k` entries
answer the extractor's queries, or a permutation entry `j ≥ k` answers a hit of the final query
after the log before it. -/
theorem CutContract.avail_or_hit (K : CutContract A Relation ε δ) {Y : Type} {σs : Seeds Y}
    {ℓ : Log} (hf : ¬ Fail σs ℓ) {x : A.Statement} {π : Proof}
    (hv : Rom.verify (lookH ℓ) (lookF ℓ) (A.seeding.toSeed x) (A.program x) π = some true)
    (k : ℕ) :
    ∃ seed, (A.seeding.toSeed x).run (lookH ℓ) (lookF ℓ) = some seed ∧
      (Avail A.seeding K.cut x π ℓ k seed ∨ HitPast A.seeding K.cut δ x π k ℓ) := by
  obtain ⟨seed, s, hseed, hx⟩ := xrun_of_verify hv
  rw [K.program_eq, xrun_bind] at hx
  obtain ⟨⟨r, s₁, h₁⟩, hc, hx2⟩ := Option.bind_eq_some_iff.mp hx
  obtain ⟨l₁, -, hafter, -⟩ := xrun_after _ _ _ _ _ hc
  have hQ : FinalQuery δ r.2 := K.finalQuery hafter
  obtain ⟨hq, hpos, -⟩ := hQ.choose_spec.choose_spec.choose_spec
  dsimp only at hx2
  rw [hq] at hx2
  obtain ⟨nn, xs, sp1, sp2, phase, rest, hst, hg, hsp1, hsp2, hop, hpow, hpre⟩ :=
    xrun_finalQuery hpos hx2
  have hrep : replayU (lookF ℓ) (K.cut x) (startState π seed) = some (r, s₁) :=
    replayU_of_xrun _ _ _ _ _ hc
  refine ⟨seed, hseed, ?_⟩
  obtain ⟨i₀, hout₀, hseedk⟩ := A.seeding.seed_chain hf hseed
  obtain ⟨i', hi', hout', hchain⟩ := replay_chain hf _ (startState π seed) hrep hout₀
  obtain ⟨i₁, hi₁, hout₁, habs⟩ := absorb_chain hf hout' hsp1
  obtain ⟨j, hj, hfirst, hout⟩ := duplex_chain hf hout₁ hsp2
  by_cases hav : Avail A.seeding K.cut x π ℓ k seed
  · exact Or.inl hav
  right
  have hkj : k ≤ j := by
    by_contra hkj
    refine hav ⟨?_, fun y hy ↦ ?_⟩
    · by_contra hne
      have := hseedk k hne
      omega
    · obtain ⟨jy, h1, h2, hfy⟩ := hchain y hy
      exact hfy.lookF_take (by omega)
  have hseedj : (A.seeding.toSeed x).run (lookH (ℓ.take j)) (lookF (ℓ.take j)) = some seed := by
    by_contra hne
    have := hseedk j hne
    omega
  have hrepj : replayU (lookF (ℓ.take j)) (K.cut x) (startState π seed) = some (r, s₁) := by
    rw [replayU_congr _ _ fun y hy ↦ ?_]
    · exact hrep
    · obtain ⟨jy, h1, h2, hfy⟩ := hchain y hy
      exact hfy.lookF_take (by omega)
  have habsj : absorb (m := Option) (lookF (ℓ.take j)) s₁.sponge nn dsPowNonce = some sp1 := by
    rw [absorb_congr nn dsPowNonce fun y hy ↦ ?_]
    · exact hsp1
    · obtain ⟨jy, h1, h2, hfy⟩ := habs y hy
      exact hfy.lookF_take (by omega)
  obtain ⟨hjl, v, hej, -⟩ := hfirst
  obtain ⟨hjl', y, hej'⟩ := hout
  have hv' : v = sp2.state := by
    have := hej.symm.trans hej'
    simp only [Sum.inr.injEq, Prod.mk.injEq] at this
    exact this.2
  rw [hv'] at hej
  refine ⟨j, hkj, hjl, duplexInput sp1, sp2.state, hej, r.2, phase, ?_, hQ, hpow, hpre⟩
  simp only [grindData, hseedj, Option.bind_some, hrepj, hop, hst, hg, habsj, Option.map_some]

end
end LeanVM.Protocol.Compiler
