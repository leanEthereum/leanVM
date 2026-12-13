/-
  LeanVM.Guest.B1.KeccakGkr.PlainComplete

  `keccak_plain_rounds`, completely: on a memory holding the stream words at the cursor, the
  carried sponge's capacity at `fs0`, the challenges at the point and the last permutation's state,
  the function relates its arguments to a pointer to that state, the cursor past the rounds and the
  final claim.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.Interface
import LeanVM.Guest.B1.KeccakGkr.Plain
import Mathlib.Data.List.GetD

/-!
# `keccak_plain_rounds`, completely

Each of the function's permutations holds of the state the Spec's sponge reaches (`MeaningPlainRounds`
is its relation, `keccak_plain_rounds_holds`), so the honest memory gives the rest: the five words at
`fs0·g^8` are the carried state's capacity (`PtrAt`), the point holds `plainRun`'s challenges, and
the returned pointer `p` a run of its last state (`StateAt`, the function's own frame run).
`keccak_plain_rounds_complete`: both specializations, at least one round.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- **`keccak_plain_rounds`' meaning on an honest memory**: `n > 0` rounds of stream words at the
cursor, from the sponge `⟨S, []⟩` whose capacity is at `fs0`, the challenges `plainRun` squeezes at
the point, and a run of the last state at `p`. -/
theorem meaningPlainRounds_of {rd : Reader} {n : ℕ} (hn : 0 < n) {fs0 cur value point p : E}
    {S : KeccakState} {rounds : List (E × E)} (hrl : rounds.length = n)
    (hcur : ReadsAt rd cur (rounds.flatMap fun c ↦ [c.1, c.2])) (hfs : PtrAt rd fs0 S)
    (hpt : ReadsAt rd point (plainRun rounds value ⟨S, []⟩).1)
    (hp : StateAt rd p (plainRun rounds value ⟨S, []⟩).2.2.state) :
    MeaningPlainRounds n rd [fs0, cur, value, point]
      [p, cur * gen ^ (2 * n), (plainRun rounds value ⟨S, []⟩).2.1] := by
  obtain ⟨c, rest, rfl⟩ : ∃ c rest, rounds = c :: rest :=
    match rounds, hrl with
    | c :: rest, _ => ⟨c, rest, rfl⟩
    | [], h => absurd h (by simp at h; omega)
  have e := (sim_ofWords S).plainRun_cons c rest value
  exact ⟨c :: rest, hrl, hcur, capOf S, hfs.capAt, by rw [e]; exact hpt, p, by rw [e]; exact hp,
    by rw [e]⟩

/-- **`keccak_plain_rounds` is complete**: on a memory holding the stream words `rounds` at the
cursor, the capacity of `S` at `fs0`, `plainRun`'s challenges at the point and a run of its last
state at `p`, both specializations relate their arguments to `p`, the cursor `2n` words on and the
final claim. -/
theorem keccak_plain_rounds_complete {n : ℕ} (hn : n ∈ [4, 6]) {rd : Reader}
    {fs0 cur value point p : E} {S : KeccakState} {rounds : List (E × E)}
    (hrl : rounds.length = n) (hcur : ReadsAt rd cur (rounds.flatMap fun c ↦ [c.1, c.2]))
    (hfs : PtrAt rd fs0 S) (hpt : ReadsAt rd point (plainRun rounds value ⟨S, []⟩).1)
    (hp : StateAt rd p (plainRun rounds value ⟨S, []⟩).2.2.state) :
    coreProgram.Rel rd (plainName n) [fs0, cur, value, point]
      [p, cur * gen ^ (2 * n), (plainRun rounds value ⟨S, []⟩).2.1] :=
  (keccak_plain_rounds_holds n hn rd _ _).mpr
    (meaningPlainRounds_of (by simp at hn; omega) hrl hcur hfs hpt hp)

end
end LeanVM.Guest.B1.VerifySub
