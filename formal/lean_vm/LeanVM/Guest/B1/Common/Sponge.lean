/-
  LeanVM.Guest.B1.Common.Sponge

  The guest's Fiat-Shamir sponge as it carries it, the state its token names and the scalars
  waiting, its operations, and the Spec's sponge it stands for.
-/

module

public import LeanVM.Guest.B1.Common.Basic
public import LeanVM.Guest.Value.KeccakDuplex
public import LeanVM.Guest.B1.Common.Typed

/-!
# The sponge the guest carries

The verifier's transcript (`Statement/Verifier/Transcript.lean`, `Sponge`, `absorb`, `squeeze`, `duplex`) is a
duplex over Keccak-f[1600]: a state of 25 lanes and up to four waiting scalars, each with a tag,
added to the rate at the next permutation (`duplexInput`). The guest (`guests/lean_ethereum.py`, G
below, its Fiat-Shamir section) carries between permutations only the token of the last
permutation (`sp[FS_TOKEN]`, `fs0`), which names its output state in the `KECCAK` table
(`Core.Reader.TokenOf`), and the waiting scalars as rate cells (`fs_pack`) or as values its callers
re-pack. A permutation is one `KECCAK` continuing the state the token names (`fs_perm`,
`KeccakAt.out_perm`, `Common/Run.lean`), so the guest's sponge is the pair `Fs` of that state and
the waiting scalars:

* `rateOf pend`: the eight rate cells of the waiting scalars (`Keccak.rateCell`, `fs_pack`'s
  cells, zero past them);
* `Fs.perm`, `Fs.absorb`, `Fs.squeeze`, `Fs.absorbAll`: the Spec's sponge operations on the
  carried sponge (`absorb` permutes a full queue first, `squeeze` permutes and reads
  `challengeOf`);
* `Fs.Carries s sp`: the Spec's sponge `sp` is the one the guest carries as `s` (its state is
  `s.state`, its waiting scalars `s.pend`, no ground challenge);
* `Fs.CarriesGround S c sp`: right after a grind's permutation, the Spec's sponge is the state `S`
  with nothing waiting and holds the ground challenge `c` (`opening_message` returns the guest's
  side of it);
* `Fs.nonceState s n`, `Fs.grindSqueeze s bits n`, `Fs.GrindOk s bits n`: a grind of `bits` then
  a challenge (`fs_grind_squeeze`): the permutation that absorbs the nonce `n`, its challenge and
  state, and its proof of work passing (`runsTo_grindSample`, `Common/Run.lean`);
* `runId`: the deployed reading of a Spec program (`Compile.run` at `keccak256`, `keccakF1600`);
* `RunsTo p s xs a s'`: from any sponge the guest carries as `s`, the Spec program `p` reads
  exactly the stream words `xs`, returns `a` and leaves a sponge the guest carries as `s'`, on any
  rest of the stream, openings and roots; `RunsToG` ends, and `RunsFromG` starts, at a ground
  challenge.

A B1 meaning states what a function computes on the carried sponge with these operations; the
`…_run` theorems of each family turn it into a `RunsTo` of the Spec program the function
mirrors.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-! ## The rate cells -/

/-- The eight rate cells of the waiting scalars: scalar `k`'s two cells at `2k`, `2k + 1`
(`fs_pack`), zero past them. -/
def rateOf (pend : List (E × ℕ)) : List E := (List.range 8).map (Keccak.rateCell pend)

/-! ## The carried sponge -/

/-- The guest's sponge: the state its token names, and the scalars waiting with their tags. -/
structure Fs where
  /-- The state the last permutation left. -/
  state : KeccakState
  /-- The waiting scalars and their tags. -/
  pend : List (E × ℕ)

namespace Fs

/-- The state the next permutation writes: the waiting scalars added to the rate. -/
def perm (s : Fs) : KeccakState := keccakF1600 (duplexInput ⟨s.state, s.pend, none⟩)

/-- Absorb a scalar with a tag: a full queue is permuted first (`absorb`). -/
def absorb (s : Fs) (x : E) (t : ℕ) : Fs :=
  if s.pend.length = rateScalars then ⟨s.perm, [(x, t)]⟩ else ⟨s.state, s.pend ++ [(x, t)]⟩

/-- Absorb scalars in order, each with the tag `t`. -/
def absorbAll (s : Fs) (xs : List E) (t : ℕ) : Fs := xs.foldl (fun s x ↦ s.absorb x t) s

theorem absorbAll_cons (s : Fs) (x : E) (xs : List E) (t : ℕ) :
    s.absorbAll (x :: xs) t = (s.absorb x t).absorbAll xs t := rfl

/-- Squeeze a challenge: a permutation, its state's challenge (`squeeze`, `challengeOf`). -/
def squeeze (s : Fs) : E × Fs := (challengeOf s.perm, ⟨s.perm, []⟩)

/-- `n` challenges in order, and the sponge after them. -/
def squeezeN : ℕ → Fs → List E × Fs
  | 0, s => ([], s)
  | n + 1, s => ((s.squeeze.1 :: (squeezeN n s.squeeze.2).1), (squeezeN n s.squeeze.2).2)

/-- The Spec's sponge `sp` is the one the guest carries as `s`: no grind's challenge waits. -/
def Carries (s : Fs) (sp : Sponge) : Prop :=
  sp.state = s.state ∧ sp.pending = s.pend ∧ sp.ground = none

/-- The Spec's sponge right after a grind's permutation: the state `S`, nothing waiting, and the
ground challenge `c` the next sample returns. -/
def CarriesGround (S : KeccakState) (c : E) (sp : Sponge) : Prop :=
  sp.state = S ∧ sp.pending = [] ∧ sp.ground = some c

/-- The permutation a grind's nonce `n` takes (`fs_absorb_nonce`): `n` absorbed with
`dsPowNonce`, a full queue permuted first, then the permutation. -/
def nonceState (s : Fs) (n : E) : KeccakState := (s.absorb n dsPowNonce).perm

/-- **A grind of `bits` then a challenge** (`fs_grind_squeeze`): no grind at zero bits, a plain
squeeze; otherwise the nonce's permutation, its challenge and its state. -/
def grindSqueeze (s : Fs) (bits : ℕ) (n : E) : E × Fs :=
  if bits = 0 then s.squeeze
  else (challengeOf (s.nonceState n), ⟨s.nonceState n, []⟩)

/-- The grind's proof of work passes: lane `2` of the nonce's permutation has its low `bits` bits
zero (`powOk`), or there is no grind. -/
def GrindOk (s : Fs) (bits : ℕ) (n : E) : Prop :=
  bits = 0 ∨ powOk bits (Keccak.lane (s.nonceState n) 2) = true

theorem grindSqueeze_pos (s : Fs) {bits : ℕ} (h : bits ≠ 0) (n : E) :
    s.grindSqueeze bits n = (challengeOf (s.nonceState n), ⟨s.nonceState n, []⟩) := by
  simp [grindSqueeze, h]

end Fs

/-! ## Runs of the Spec's programs -/

/-- The deployed reading of a Spec program on what was read of a proof: the typed run at
Keccak-256 and Keccak-f. -/
abbrev runId {α : Type} (p : VerifierProgram α) (st : TypedState) : Option (α ×
    TypedState) :=
  runTyped (m := Id) keccak256 keccakF1600 p st

/-- From any Spec sponge the guest carries as `s`, the program `p` reads exactly the stream words
`xs` and returns `a`, leaving a sponge the guest carries as `s'`, on any rest of the stream, any
openings and any roots. -/
def RunsTo {α : Type} (p : VerifierProgram α) (s : Fs) (xs : List E) (a : α) (s' : Fs) : Prop :=
  ∀ sp : Sponge, s.Carries sp → ∀ (rest : List E) (os : List (List Opening))
    (roots : List (Digest256 × ℕ × ℕ × ℕ)), ∃ sp' : Sponge, s'.Carries sp' ∧
      runId p ⟨sp, xs ++ rest, os, roots⟩ = some (a, ⟨sp', rest, os, roots⟩)

/-- `RunsTo` ending right after a grind's permutation, at the state `S` and the ground
challenge `c`. -/
def RunsToG {α : Type} (p : VerifierProgram α) (s : Fs) (xs : List E) (a : α) (S : KeccakState)
    (c : E) : Prop :=
  ∀ sp : Sponge, s.Carries sp → ∀ (rest : List E) (os : List (List Opening))
    (roots : List (Digest256 × ℕ × ℕ × ℕ)), ∃ sp' : Sponge, Fs.CarriesGround S c sp' ∧
      runId p ⟨sp, xs ++ rest, os, roots⟩ = some (a, ⟨sp', rest, os, roots⟩)

/-- `RunsTo` starting right after a grind's permutation, at the state `S` and the ground
challenge `c`. -/
def RunsFromG {α : Type} (p : VerifierProgram α) (S : KeccakState) (c : E) (xs : List E) (a : α)
    (s' : Fs) : Prop :=
  ∀ sp : Sponge, Fs.CarriesGround S c sp → ∀ (rest : List E) (os : List (List Opening))
    (roots : List (Digest256 × ℕ × ℕ × ℕ)), ∃ sp' : Sponge, s'.Carries sp' ∧
      runId p ⟨sp, xs ++ rest, os, roots⟩ = some (a, ⟨sp', rest, os, roots⟩)

end
end LeanVM.Guest.B1
