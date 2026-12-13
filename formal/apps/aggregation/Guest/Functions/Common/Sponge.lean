/-
  Guest.Functions.Common.Sponge

  The guest's Fiat-Shamir sponge as it carries it, a pointer to the state its last permutation
  wrote and the scalars waiting, its operations, and the Spec's sponge it stands for.
-/

module

public import Guest.Functions.Common.Basic
public import Guest.Value.KeccakDuplex
public import Zkvm.FiatShamir.RunWithHash
import Zkvm.FiatShamir.WithHash
public import Guest.Functions.Common.Typed
public import Guest.Vc
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.GetD

/-!
# The sponge the guest carries

The verifier's transcript (`Spec/Common/Verifier/Transcript.lean`, `Sponge`, `absorb`, `squeeze`, `duplex`) is a
duplex over Keccak-f[1600] in overwrite mode: a state of 25 lanes and up to four waiting scalars,
each with a tag, written over the rate at the next permutation, the capacity kept (`duplexInput`).
The guest (`guests/lean_ethereum.py`, G below, its Fiat-Shamir section) carries between
permutations the thirteen cells its last permutation wrote in the even layout, in a frame run, or
a pointer to them (`fs_ptr`, `fs0`), and the waiting scalars as rate cells (`fs_pack`) or as values
its callers re-pack. A permutation is one `KECCAK` reading the rate cells and the state's cells
`8..12`, through five loads when it holds a pointer (`fs_perm`, `keccakHolds_fs`,
`Common/Run.lean`), so the guest's sponge is the pair `Fs` of that state and the waiting scalars:

* `capOf S`: the state's cells `8..12`, all a permutation reads of it; `rateOf pend`: the eight
  rate cells of the waiting scalars (`Keccak.rateCell`, `fs_pack`'s cells, zero past them);
  `permOf cells`: the state one `KECCAK` in the even layouts writes from thirteen cells read;
* `PtrOf rd p S`: the pointer `p` names the sponge `S`: every word at `p·g^8 … p·g^12` is a cell
  of `capOf S` (what a caller's `fs_ptr` gives a callee); `StateAt rd p S`: every word of the
  thirteen at `p` is a cell of `S` (`fs_ptr` of a permutation's output run, `addr`); `PtrAt rd p
  S`: the five words are there (what an honest memory gives);
* `Fs.perm`, `Fs.absorb`, `Fs.squeeze`, `Fs.absorbAll`: the Spec's sponge operations on the
  carried sponge (`absorb` permutes a full queue first, `squeeze` permutes and reads
  `challengeOf`);
* `Fs.Carries s sp`: the Spec's sponge `sp` is the one the guest carries as `s` (its state's
  `capOf` is `s.state`'s, its waiting scalars `s.pend`, no ground challenge);
* `Fs.CarriesGround S c sp`: right after a grind's permutation, the Spec's sponge has `S`'s
  capacity, nothing waiting, and holds the ground challenge `c` (`opening_message` returns the
  guest's side of it);
* `ofCap ws`: a state whose capacity lanes are those the five words `ws` loaded from a pointer hold
  (`fs_perm` from `fs0`), so that a meaning states its permutations on words it read;
* `Fs.nonceState s n`, `Fs.grindSqueeze s bits n`, `Fs.GrindOk s bits n`: a grind of `bits` then
  a challenge (`fs_grind_squeeze`): the permutation that absorbs the nonce `n`, its challenge and
  state, and its proof of work passing (`runsTo_grindSample`, `Common/Run.lean`);
* `runId`: the deployed reading of a Spec program (`Compile.run` at `keccak256`, `keccakF1600`);
* `RunsTo p s xs a s'`: from any sponge the guest carries as `s`, the Spec program `p` reads
  exactly the stream words `xs`, returns `a` and leaves a sponge the guest carries as `s'`, on any
  rest of the stream, openings and roots; `RunsToG` ends, and `RunsFromG` starts, at a ground
  challenge.

A function-level meaning states what a function computes on the carried sponge with these operations; the
`…_run` theorems of each family turn it into a `RunsTo` of the Spec program the function
mirrors.
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value Common
  Common.Parameters
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile Iop LeanVM.Protocol.Verifier Common
  Common.Transcript

@[expose] public section

/-! ## Cells of the sponge -/

/-- The five cells of a state a permutation reads: cells `8..12` of its even layout, lanes
`16..24` (`sp[8] .. sp[12]`). -/
def capOf (S : KeccakState) : List E :=
  [cellsOfState S false 8, cellsOfState S false 9, cellsOfState S false 10,
    cellsOfState S false 11, cellsOfState S false 12]

/-- The state one `KECCAK` in the even layouts writes from the thirteen cells it reads. -/
def permOf (cells : List E) : KeccakState := keccakF1600 (stateOfCells (cells13 cells) false)

/-- A permutation reads only its first thirteen cells: the value slots past them leave it. -/
theorem permOf_append {cells : List E} (h : cells.length = 13) (rest : List E) :
    permOf (cells ++ rest) = permOf cells := by
  have hc : cells13 (cells ++ rest) = cells13 cells := by
    funext c
    exact List.getD_append _ _ _ _ (by omega)
  rw [permOf, permOf, hc]

/-- The eight rate cells of the waiting scalars: scalar `k`'s two cells at `2k`, `2k + 1`
(`fs_pack`), zero past them. -/
def rateOf (pend : List (E × ℕ)) : List E := (List.range 8).map (Keccak.rateCell pend)

/-! ## Pointers to the sponge -/

/-- **The pointer `p` names the sponge `S`** (`fs0`, a returned `fs_ptr`): `p` is in `K` and
every word at `p·g^(8 + j)`, `j < 5`, is cell `j` of `capOf S`, the cells a permutation from `p`
loads. Memory is write-once, so it persists. -/
def PtrOf (rd : Reader) (p : E) (S : KeccakState) : Prop :=
  IsInK p ∧ ∀ j < 5, ∀ w, LoadHolds rd p (8 + j) w → w = (capOf S).getD j 0

/-- **The run of the state `S` at `p`** (`fs_ptr` of a permutation's output, an `addr` of its
thirteen cells): `p` is in `K` and every word at `p·g^k`, `k < 13`, is `S`'s cell `k` in the even
layout. -/
def StateAt (rd : Reader) (p : E) (S : KeccakState) : Prop :=
  IsInK p ∧ ∀ k (hk : k < 13), ∀ w, LoadHolds rd p k w → w = cellsOfState S false ⟨k, hk⟩

/-- **The sponge `S` lies at `p`**: its five cells `capOf S` are the words at `p·g^8 … p·g^12`
(what an honest memory holds where a permutation wrote). -/
def PtrAt (rd : Reader) (p : E) (S : KeccakState) : Prop :=
  ∀ j < 5, LoadHolds rd p (8 + j) ((capOf S).getD j 0)

theorem StateAt.ptrOf {rd : Reader} {p : E} {S : KeccakState} (h : StateAt rd p S) :
    PtrOf rd p S := by
  refine ⟨h.1, fun j hj w hw ↦ ?_⟩
  rw [h.2 (8 + j) (by omega) w hw]
  interval_cases j <;> rfl

theorem PtrAt.ptrOf {rd : Reader} {p : E} {S : KeccakState} (h : PtrAt rd p S) : PtrOf rd p S :=
  ⟨(h 0 (by omega)).1, fun j hj w hw ↦ Option.some.inj (hw.2.symm.trans (h j hj).2)⟩

/-- **A load from a pointer naming `S`** at `p·g^(8 + j)` is cell `j` of `capOf S`. -/
theorem PtrOf.load {rd : Reader} {p : E} {S : KeccakState} (h : PtrOf rd p S) {j : ℕ} (hj : j < 5)
    {w : E} (hw : LoadHolds rd p (8 + j) w) : w = (capOf S).getD j 0 :=
  h.2 j hj w hw

/-- **The five loads of a permutation from a pointer naming `S`** read `capOf S`. -/
theorem PtrOf.loads {rd : Reader} {p : E} {S : KeccakState} (h : PtrOf rd p S) {ws : List E}
    (hl : ws.length = 5) (hw : ∀ j (hj : j < 5), LoadHolds rd p (8 + j) (ws[j]'(by omega))) :
    ws = capOf S :=
  List.ext_getElem (by rw [hl]; rfl) fun j hj _ ↦ by
    rw [h.load (by omega) (hw j (by omega)), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem,
      Option.getD_some]

/-- **The five words `ws` a permutation loads through `p`** (`state=sp`, `sp` a pointer): word `j`
at `p·g^(8 + j)`. -/
def CapAt (rd : Reader) (p : E) (ws : List E) : Prop :=
  ws.length = 5 ∧ ∀ j < 5, LoadHolds rd p (8 + j) (ws.getD j 0)

/-- **The words loaded through a pointer naming `S`** are `capOf S`. -/
theorem CapAt.eq_capOf {rd : Reader} {p : E} {ws : List E} {S : KeccakState} (h : CapAt rd p ws)
    (hp : PtrOf rd p S) : ws = capOf S :=
  hp.loads h.1 fun j hj ↦ by
    have := h.2 j hj
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [h.1]; exact hj),
      Option.getD_some] at this

theorem PtrAt.capAt {rd : Reader} {p : E} {S : KeccakState} (h : PtrAt rd p S) :
    CapAt rd p (capOf S) :=
  ⟨rfl, h⟩

/-- **The run a frame's `addr` names**: the address of a thirteen-value run whose words are a
state's cells is a run of that state. -/
theorem stateAt_of_frameAddr {rd : Reader} {σ : Val} {p : V} {run : List V} {S : KeccakState}
    (h : (Atom.frameAddr p run).Holds rd σ) (hl : run.length = 13)
    (hc : ∀ k (hk : k < 13), σ (run[k]'(by omega)) = cellsOfState S false ⟨k, hk⟩) :
    StateAt rd (σ p) S :=
  ⟨h.1, fun k hk w hw ↦ by rw [h.2 k (by omega) w hw.2, hc k hk]⟩

/-- A state of the five words a permutation loads from a pointer (cells `8..12`), its rate zero:
its capacity lanes are the words' (`permOf_ofCap`). -/
def ofCap (ws : List E) : KeccakState := stateOfCells (cells13 (List.replicate 8 0 ++ ws)) false

/-! ## The carried sponge -/

/-- The guest's sponge: the state its last permutation wrote, and the scalars waiting with their
tags. -/
structure Fs where
  /-- The state the last permutation wrote. -/
  state : KeccakState
  /-- The waiting scalars and their tags. -/
  pend : List (E × ℕ)

namespace Fs

/-- The state the next permutation writes: the waiting scalars over the rate, the capacity
kept. -/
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

theorem squeeze_pend (s : Fs) : s.squeeze.2.pend = [] := rfl

/-- `n` challenges in order, and the sponge after them. -/
def squeezeN : ℕ → Fs → List E × Fs
  | 0, s => ([], s)
  | n + 1, s => ((s.squeeze.1 :: (squeezeN n s.squeeze.2).1), (squeezeN n s.squeeze.2).2)

theorem squeezeN_succ (n : ℕ) (s : Fs) :
    s.squeezeN (n + 1) = (s.squeeze.1 :: (s.squeeze.2.squeezeN n).1, (s.squeeze.2.squeezeN n).2) := rfl

/-- The Spec's sponge `sp` is the one the guest carries as `s`: the capacity, all the next
permutation reads of the state, is `s.state`'s, the waiting scalars are `s.pend`, and no grind's
challenge waits. -/
def Carries (s : Fs) (sp : Sponge) : Prop :=
  capOf sp.state = capOf s.state ∧ sp.pending = s.pend ∧ sp.ground = none

/-- The Spec's sponge right after a grind's permutation: the capacity of the state `S`, nothing
waiting, and the ground challenge `c` the next sample returns. -/
def CarriesGround (S : KeccakState) (c : E) (sp : Sponge) : Prop :=
  capOf sp.state = capOf S ∧ sp.pending = [] ∧ sp.ground = some c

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
end LeanVM.Guest.Functions
