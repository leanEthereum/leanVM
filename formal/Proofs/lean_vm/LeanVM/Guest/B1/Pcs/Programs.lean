/-
  LeanVM.Guest.B1.Pcs.Programs

  leanPCS's opening a level at a time, runs of its programs from the sponge a guest carries, and
  what a run of a whole opening gives.
-/

module

public import LeanVM.Guest.Pcs.SkelBytes
public import LeanVM.Guest.B1.Common.Sponge
import LeanVM.Protocol.Compile.Prog

/-!
# The opening's programs, as the guest runs them

The guest runs an opening a level at a time (`pcs_level`, then `pcs_final`), from a sponge it
carries as a pointer and a stream of scalars it walks with a cursor. The statements of its roles
are on these:

* `levelStep`, `finalStep`: one level of `LeanPcs.whirLevelsOpen` before the final one, as a
  program from a `WhirState` to the next, and the final level; `whirLevelsOpen_cons`,
  `whirLevelsOpen_singleton`: `whirLevelsOpen` is a `levelStep` then the levels after it, and at
  one level the `finalStep`;
* `runPcs`: the deployed typed run, in the tree of SHAKE256-320 over Keccak-f[1600];
* `RunsWith p s xs os roots a s' roots'`: from any sponge the guest carries as `s`, the program
  `p` reads exactly the scalars `xs` and the phases of openings `os`, and returns `a`
  (`B1.Whir.RunsWith` for leanPCS's tree); `RunsTo`: with no opening, at any roots;
  `RunsWith.bind`: runs compose;
* **`OpenRun n commitment claim xs os`**: a run of the whole opening up to its terminal, from the
  claim's seed, that passes the terminal's check, its phases of openings agreeing;
  **`OpenRun.verify`**: then `LeanPcs.verify` accepts the proof written from `xs` and `os`
  (`proofOfRead`) on the claim's bytes.
-/

@[expose] public section

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest.B1 LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile (Bytes Proof VerifierProgram Sponge)
open LeanVM.Guest.B1.Whir (WhirEnd)
open LeanPcs

/-! ## A level at a time -/

/-- **A level before the final one**, as a program from the state `s`: its fold rounds, the next
level's commitment `next`, its out-of-domain sample, its queries and its batching challenge, then
the level's claims glued (`glueLevel`). `whirLevelsOpen`'s step at a level another follows. -/
def levelStep (logN index : ℕ) (level : Level) (next : Whir.Level) (s : WhirState) :
    VerifierProgram WhirState := do
  let (alphas, claim) ← foldRounds level.foldGrindingBits level.whir.fold s.claim
  let s := { s with claim := claim, alphas := s.alphas ++ alphas }
  let mu := logN - s.alphas.length
  let depth := mu + level.whir.logInvRate
  let lanesOf : List K → List E := fun row ↦
    if index = 0 then row.reverse.map ofK else extRow row
  VerifierProgram.readCommitment (levelHeight mu next) (3 * 2 ^ next.fold) (3 * 2 ^ next.fold)
  let oodPoint ← VerifierProgram.sampleChallenges mu
  let oodValue ← VerifierProgram.readScalar
  VerifierProgram.grindProofOfWork Whir.queryGrindingBits
  let queries ← sampleQueries depth level.whir.queries
  let lam ← VerifierProgram.sampleChallenge
  let queryWeights := powers lam queries.length
  let words ← VerifierProgram.queryOpenings index queries
  let batched := sumE (List.zipWith (fun row queryWeight ↦
    queryWeight * foldRow (lanesOf row) alphas) words queryWeights)
  return glueLevel s lam mu oodPoint oodValue queries queryWeights batched

/-- **The final level**, as a program from the state `s`: `whirLevelsOpen` at one level. -/
def finalStep (logN laneFolds index : ℕ) (level : Level) (s : WhirState) :
    VerifierProgram WhirEnd :=
  whirLevelsOpen logN laneFolds index [level] s

/-- **The levels are a `levelStep`, then the levels after it.** -/
theorem whirLevelsOpen_cons (logN laneFolds index : ℕ) (level next : Level) (rest : List Level)
    (s : WhirState) :
    whirLevelsOpen logN laneFolds index (level :: next :: rest) s =
      (levelStep logN index level next.whir s).bind fun s' ↦
        whirLevelsOpen logN laneFolds (index + 1) (next :: rest) s' := by
  obtain ⟨lv, bits⟩ := level
  obtain ⟨nx, nbits⟩ := next
  rw [whirLevelsOpen, levelStep]
  simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq, VerifierProgram.bind_assoc,
    VerifierProgram.ret_bind]

theorem whirLevelsOpen_singleton (logN laneFolds index : ℕ) (level : Level) (s : WhirState) :
    whirLevelsOpen logN laneFolds index [level] s = finalStep logN laneFolds index level s := rfl

/-! ## Runs from the sponge a guest carries -/

/-- The deployed reading of a leanPCS program on what was read of a proof: the typed run in the
tree of SHAKE256-320, over Keccak-f[1600]. -/
abbrev runPcs {α : Type} (p : VerifierProgram α) (st : LeanPcs.TypedState) :
    Option (α × LeanPcs.TypedState) :=
  LeanPcs.runTyped (m := Id) (shake256_320With (M := Id) keccakF1600) keccakF1600 p st

/-- From any Spec sponge the guest carries as `s`, the program `p` reads exactly the stream words
`xs` and the phases of openings `os`, the commitments read so far being `roots`, and returns `a`,
leaving a sponge the guest carries as `s'` and the commitments `roots'`, on any rest of the stream
and of the phases. -/
def RunsWith {α : Type} (p : VerifierProgram α) (s : Fs) (xs : List E)
    (os : List (List LeanPcs.Opening)) (roots : List (Digest320 × ℕ × ℕ × ℕ)) (a : α) (s' : Fs)
    (roots' : List (Digest320 × ℕ × ℕ × ℕ)) : Prop :=
  ∀ sp : Sponge, s.Carries sp → ∀ (rest : List E) (orest : List (List LeanPcs.Opening)),
    ∃ sp' : Sponge, s'.Carries sp' ∧
      runPcs p ⟨sp, xs ++ rest, os ++ orest, roots⟩ = some (a, ⟨sp', rest, orest, roots'⟩)

/-- `RunsWith` with no opening and no commitment, at any roots. -/
def RunsTo {α : Type} (p : VerifierProgram α) (s : Fs) (xs : List E) (a : α) (s' : Fs) : Prop :=
  ∀ roots : List (Digest320 × ℕ × ℕ × ℕ), RunsWith p s xs [] roots a s' roots

/-- **Runs compose**: the first part's words and phases, then the continuation's. -/
theorem RunsWith.bind {α β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β}
    {s s1 s2 : Fs} {xs xs' : List E} {os os' : List (List LeanPcs.Opening)}
    {roots roots1 roots2 : List (Digest320 × ℕ × ℕ × ℕ)} {a : α} {b : β}
    (h1 : RunsWith p s xs os roots a s1 roots1)
    (h2 : RunsWith (f a) s1 xs' os' roots1 b s2 roots2) :
    RunsWith (p.bind f) s (xs ++ xs') (os ++ os') roots b s2 roots2 := by
  intro sp hsp rest orest
  obtain ⟨sp1, hc1, hr1⟩ := h1 sp hsp (xs' ++ rest) (os' ++ orest)
  obtain ⟨sp2, hc2, hr2⟩ := h2 sp1 hc1 rest orest
  refine ⟨sp2, hc2, ?_⟩
  simp only [runPcs] at hr1 hr2 ⊢
  rw [List.append_assoc, List.append_assoc, LeanPcs.runTyped_bind, hr1]
  exact hr2

/-! ## A whole opening -/

/-- **A run of a whole opening**, of the claim `claim` on `commitment`, of `2^n` words at the rate
exponent `1`, on the scalars `xs` and the phases of openings `os`: from the claim's seed and the
commitment's root, the opening up to its terminal (`whirOpen` on `levelsOf n`) reads exactly `xs`
and `os`, what it returns passes the terminal's check at the weight of the two batched claims, and
every phase's openings agree. -/
structure OpenRun (n : ℕ) (commitment : Commitment) (claim : PcsClaim n) (xs : List E)
    (os : List (List LeanPcs.Opening)) : Prop where
  h16 : 16 ≤ n
  h32 : n ≤ 32
  runs : ∃ (epsilon : E) (opened : WhirEnd) (s' : Fs) (roots' : List (Digest320 × ℕ × ℕ × ℕ)),
    RunsWith (whirOpen (levelsOf n) n claim.value commitment.oodValue)
        ⟨claimSeedWith (M := Id) keccakF1600 commitment claim, []⟩ xs os
        (openRoots n commitment (levelAt n 0)) (epsilon, opened) s' roots' ∧
      opened.Accepts (batchedWeight claim.point.toList
        (oodPointWith (M := Id) keccakF1600 n commitment.root) epsilon)
  agrees : ∀ phase ∈ os, LeanPcs.PhaseAgrees (shake256_320With (M := Id) keccakF1600) phase

/-- **The verifier accepts the proof written from a run of a whole opening**, on the
claim's bytes. -/
theorem OpenRun.verify {n : ℕ} {commitment : Commitment} {claim : PcsClaim n} {xs : List E}
    {os : List (List LeanPcs.Opening)} (h : OpenRun n commitment claim xs os) :
    LeanPcs.verify (claimBytes commitment claim) (proofOfRead n commitment.root xs os) =
      true := by
  obtain ⟨epsilon, opened, s', roots', hrun, hacc⟩ := h.runs
  obtain ⟨sp', -, hr⟩ :=
      hrun ⟨claimSeedWith (M := Id) keccakF1600 commitment claim, [], none⟩
    ⟨rfl, rfl, rfl⟩ [] []
  rw [List.append_nil, List.append_nil] at hr
  exact verify_proofOfRead h.h16 h.h32 hr hacc h.agrees

end LeanVM.Guest.B1.Pcs

end
