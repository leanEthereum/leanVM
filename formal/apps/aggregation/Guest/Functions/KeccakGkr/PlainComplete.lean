/-
  Guest.Functions.KeccakGkr.PlainComplete

  `keccak_plain_rounds`, completely: on a memory holding the stream words at the cursor, the
  carried sponge's capacity at `fs0`, the challenges at the point and the last permutation's state,
  the function relates its arguments to a pointer to that state, the cursor past the rounds and the
  final claim.
-/

module

public import Guest.Functions.KeccakGkr.Interface
import Guest.Functions.KeccakGkr.Plain
import Mathlib.Data.List.GetD

/-!
# `keccak_plain_rounds`, completely

Each of the function's permutations holds of the state the Spec's sponge reaches (`MeaningPlainRounds`
is its relation, `keccak_plain_rounds_holds`), so the honest memory gives the rest: the five words at
`fs0·g^8` are the carried state's capacity (`PtrAt`), the point holds `plainRun`'s challenges, and
the returned pointer `p` a run of its last state (`StateAt`, the function's own frame run).
`keccak_plain_rounds_complete`: both specializations, at least one round.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Common Common.Parameters

@[expose] public section

/-- Pairs read in order from `p`, one at a time. -/
theorem pairs_of_readsAt {rd : K → Option E} {p : E} : ∀ (ms : List (E × E)) (o : ℕ),
    ReadsAt rd (p * gen ^ o) (ms.flatMap fun m ↦ [m.1, m.2]) →
    ∀ q < ms.length, LoadHolds rd p (o + 2 * q) (ms.getD q (0, 0)).1 ∧
      LoadHolds rd p (o + 2 * q + 1) (ms.getD q (0, 0)).2
  | [], _, _, q, hq => absurd hq (by simp)
  | (g1, g2) :: ms, o, h, q, hq => by
    rw [List.flatMap_cons, show [(g1, g2).1, (g1, g2).2] = [g1, g2] from rfl, List.cons_append,
      List.cons_append, List.nil_append] at h
    rcases q with _ | q
    · have h0 := h 0 (by simp)
      have h1 := h 1 (by simp)
      simp only [loadHolds_mul_gen_pow] at h0 h1
      exact ⟨by simpa using h0, by simpa using h1⟩
    · have ih := pairs_of_readsAt ms (o + 2) (fun k hk ↦ by
        have := h (k + 2) (by simpa using hk)
        rw [loadHolds_mul_gen_pow] at this ⊢
        simpa [show o + (k + 2) = o + 2 + k by omega] using this) q (by simpa using hq)
      simp only [List.getD_cons_succ]
      rw [show o + 2 * (q + 1) = o + 2 + 2 * q by omega]
      exact ih

/-- **`keccak_plain_rounds`' meaning on an honest memory**: `n > 0` rounds of stream words at the
cursor, from the sponge `⟨S, []⟩` whose capacity is at `fs0`, the challenges `plainRun` squeezes at
the point, and a run of the last state at `p`. -/
theorem meaningPlainRounds_of {rd : Reader} {n : ℕ} (hn : 0 < n) {fs0 cur value point tabs p : E}
    {S : KeccakState} {rounds : List (E × E)} (hrl : rounds.length = n)
    (hcur : ReadsAt rd cur (rounds.flatMap fun c ↦ [c.1, c.2])) (hfs : PtrAt rd fs0 S)
    (hpt : ReadsAt rd point (plainRun rounds value ⟨S, []⟩).1)
    (hp : StateAt rd p (plainRun rounds value ⟨S, []⟩).2.2.state) :
    MeaningPlainRounds n rd [fs0, cur, value, point, tabs]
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
    {fs0 cur value point tabs p : E} {S : KeccakState} {rounds : List (E × E)}
    (hrl : rounds.length = n) (hcur : ReadsAt rd cur (rounds.flatMap fun c ↦ [c.1, c.2]))
    (hfs : PtrAt rd fs0 S) (hpt : ReadsAt rd point (plainRun rounds value ⟨S, []⟩).1)
    (hp : StateAt rd p (plainRun rounds value ⟨S, []⟩).2.2.state) :
    coreProgram.Rel rd (plainName n) [fs0, cur, value, point, tabs]
      [p, cur * gen ^ (2 * n), (plainRun rounds value ⟨S, []⟩).2.1] :=
  (keccak_plain_rounds_holds n hn rd _ _).mpr
    (meaningPlainRounds_of (by simp at hn; omega) hrl hcur hfs hpt hp)

end
end LeanVM.Guest.Functions.VerifySub
