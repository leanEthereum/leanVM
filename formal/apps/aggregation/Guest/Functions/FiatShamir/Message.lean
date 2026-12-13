/-
  Guest.Functions.FiatShamir.Message

  The interface of the opening's Fiat-Shamir functions: a message of stream words then a
  permutation, with or without a grinding nonce, and runs of challenges; what each computes on the
  carried sponge, the statement that its core IR computes it, and the Spec runs they are.
-/

module

public import Guest.Data.NameStrings
public import Guest.Functions.Common.Spec
public import Guest.Functions.FiatShamir.Templates

/-!
# Messages and challenge runs (`opening_message`, `squeeze_point_from`)

The functions of `guests/lean_ethereum.py` (G below) that WHIR's levels and
the level-0 OOD sample call:

| function | meaning |
| --- | --- |
| `opening_message__L{n}_L{nonce}` | `n` stream words read, absorbed and stored at `out`, then (`nonce = 1`) a grinding nonce, then the permutation; it returns that permutation's challenge cell (the next challenge), its second cell (its proof of work), a pointer to its state and the cursor (`MeaningOpeningMessage`) |
| `squeeze_point_from__L{n}` | the first challenge given (a message's permutation drew it), `n - 1` more (`MeaningSqueezePointFrom`) |

A meaning states the function's relation exactly: its first permutation reads the five words
through the pointer `fs0` (`CapAt`) and continues the sponge of them (`Fs.ofWords`), the next its
own output run, and the returned pointer is a run of the last state (`StateAt`). Through a pointer
naming the sponge `S` (`PtrOf`) the words are `capOf S` and the sponge `S`'s
(`MeaningOpeningMessage.sound`, `MeaningSqueezePointFrom.sound`). In the Spec, a message without a
nonce, then a sample, is `readScalars n` then `sampleChallenge`; with a nonce, `readScalars n` then a
grind leaves the challenge ground (`RunsToG`), which the next sample returns
(`runsFromG_sample`); the caller checks the proof of work (`grind_check` on the second cell,
`grindOk_iff`).
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value Common
  Common.Parameters
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Common.Parameters Common.Transcript

@[expose] public section

/-! ## `opening_message` -/

/-- The permutation a message's last step takes: after the words `xs` absorbed on the sponge `s`,
the nonce's (`Fs.nonceState`), or, without one, the plain permutation of what waits. -/
def omState (s : Fs) (xs : List E) (nonce : Option E) : KeccakState :=
  match nonce with
  | some nn => (s.absorbAll xs dsObserve).nonceState nn
  | none => (s.absorbAll xs dsObserve).perm

/-- The scalars a message absorbs: its words, then the nonce if any. -/
def omPairs (xs : List E) : Option E → List (E × ℕ)
  | some nn => xs.map (·, dsObserve) ++ [(nn, dsPowNonce)]
  | none => xs.map (·, dsObserve)

theorem absorbPairs_omPairs (s : Fs) (xs : List E) (nonce : Option E) :
    (s.absorbPairs (omPairs xs nonce)).perm = omState s xs nonce := by
  cases nonce with
  | none => simp only [omPairs, omState, Fs.absorbPairs, Fs.absorbAll, List.foldl_map]
  | some nn =>
    simp only [omPairs, omState, Fs.absorbPairs, Fs.absorbAll, Fs.nonceState, List.foldl_append,
      List.foldl_map, List.foldl_cons, List.foldl_nil]

theorem Fs.Sim.omState {s t : Fs} (h : s.Sim t) (xs : List E) (nonce : Option E) :
    omState s xs nonce = omState t xs nonce := by
  cases nonce with
  | none => exact (h.absorbAll xs dsObserve).perm
  | some nn => exact (h.absorbAll xs dsObserve).nonceState nn

/-- **`opening_message(fs0, cursor, out, n, nonce)`**: the `n` stream words at the cursor, also
stored at `out`, absorbed on the sponge of the five words `ws` loaded through `fs0`; with
`nonce = 1` the word after them is a grinding nonce, absorbed with `dsPowNonce`; then the last
permutation, of state `omState`. It returns that state's challenge cell, its second cell, a
pointer to its run and the cursor past what it read. -/
def MeaningOpeningMessage (n nonce : ℕ) (rd : Reader) : List E → List E → Prop
  | [fs0, cur, out], rets =>
      ∃ xs : List E, xs.length = n ∧ ReadsAt rd cur xs ∧ ReadsAt rd out xs ∧
        ∃ nn : E, (nonce = 1 → LoadHolds rd cur n nn) ∧ ∃ ws, CapAt rd fs0 ws ∧ ∃ p,
          StateAt rd p (omState (Fs.ofWords ws) xs (if nonce = 1 then some nn else none)) ∧
          rets = [challengeOf (omState (Fs.ofWords ws) xs (if nonce = 1 then some nn else none)),
            powCell (omState (Fs.ofWords ws) xs (if nonce = 1 then some nn else none)), p,
            cur * gen ^ (n + nonce)]
  | _, _ => False

/-- **`opening_message` through a pointer naming `S`**: the cells returned are those of
`omState` from `⟨S, []⟩`, and the pointer returned is a run of it. -/
theorem MeaningOpeningMessage.sound {n nonce : ℕ} {rd : Reader} {fs0 cur out : E} {rets : List E}
    {S : KeccakState} (h : MeaningOpeningMessage n nonce rd [fs0, cur, out] rets)
    (ht : PtrOf rd fs0 S) :
    ∃ xs : List E, xs.length = n ∧ ReadsAt rd cur xs ∧ ReadsAt rd out xs ∧
      ∃ nn : E, (nonce = 1 → LoadHolds rd cur n nn) ∧ ∃ p,
        StateAt rd p (omState ⟨S, []⟩ xs (if nonce = 1 then some nn else none)) ∧
        rets = [challengeOf (omState ⟨S, []⟩ xs (if nonce = 1 then some nn else none)),
          powCell (omState ⟨S, []⟩ xs (if nonce = 1 then some nn else none)), p,
          cur * gen ^ (n + nonce)] := by
  obtain ⟨xs, hl, hc, ho, nn, hn, ws, hw, p, hp, rfl⟩ := h
  rw [hw.eq_capOf ht, (sim_ofWords S).omState] at hp ⊢
  exact ⟨xs, hl, hc, ho, nn, hn, p, hp, rfl⟩

/-- The deployed messages: `(n, nonce)` of every `opening_message__L{n}_L{nonce}`. -/
def omDeployed : List (ℕ × ℕ) := [(1, 1), (6, 1), (8, 1), (12, 1), (20, 1), (36, 1)]

/-- `P`'s relation at `opening_message__L{n}_L{nonce}` is its meaning, for every deployed
message. -/
def opening_message_SpecP (P : Program) : Prop :=
  ∀ p ∈ omDeployed, ∀ (rd : Reader) (args rets : List E),
    P.Rel rd (omName p) args rets ↔ MeaningOpeningMessage p.1 p.2 rd args rets

/-! ## `squeeze_point_from` -/

/-- **`squeeze_point_from(fs0, first, point, n)`**, `n ≥ 2`: the challenge `first`, which a
permutation already drew, then `n - 1` more squeezed from the sponge of the five words loaded
through `fs0`, stored at `point`; it returns a pointer to the last state's run. -/
def MeaningSqueezePointFrom (n : ℕ) (rd : Reader) : List E → List E → Prop
  | [fs0, first, point], rets =>
      ∃ ws, CapAt rd fs0 ws ∧
        ReadsAt rd point (first :: ((Fs.ofWords ws).squeezeN (n - 1)).1) ∧ ∃ p,
          StateAt rd p ((Fs.ofWords ws).squeezeN (n - 1)).2.state ∧ rets = [p]
  | _, _ => False

theorem Fs.Sim.squeezeN_succ {s t : Fs} (h : s.Sim t) (n : ℕ) :
    s.squeezeN (n + 1) = t.squeezeN (n + 1) := by
  simp only [Fs.squeezeN, h.squeeze]

/-- **`squeeze_point_from` through a pointer naming `S`**, `n ≥ 2`: the challenges are
`Fs.squeezeN`'s from `⟨S, []⟩` and the pointer returned is a run of its state. -/
theorem MeaningSqueezePointFrom.sound {n : ℕ} (hn : 2 ≤ n) {rd : Reader} {fs0 first point : E}
    {rets : List E} {S : KeccakState} (h : MeaningSqueezePointFrom n rd [fs0, first, point] rets)
    (ht : PtrOf rd fs0 S) :
    ReadsAt rd point (first :: ((⟨S, []⟩ : Fs).squeezeN (n - 1)).1) ∧ ∃ p,
      StateAt rd p ((⟨S, []⟩ : Fs).squeezeN (n - 1)).2.state ∧ rets = [p] := by
  obtain ⟨ws, hw, hp, p, hs, rfl⟩ := h
  obtain ⟨m, hm⟩ : ∃ m, n - 1 = m + 1 := ⟨n - 2, by omega⟩
  rw [hm] at hp hs ⊢
  rw [hw.eq_capOf ht, (sim_ofWords S).squeezeN_succ] at hp hs
  exact ⟨hp, p, hs, rfl⟩

/-- The deployed `squeeze_point_from__L{n}`. -/
def spfDeployed : List ℕ := (List.range 25).map (· + 6)

/-- `P`'s relation at `squeeze_point_from__L{n}` is its meaning, for every deployed `n`. -/
def squeeze_point_from_SpecP (P : Program) : Prop :=
  ∀ n ∈ spfDeployed, ∀ (rd : Reader) (args rets : List E),
    P.Rel rd (spfName n) args rets ↔ MeaningSqueezePointFrom n rd args rets

end
end LeanVM.Guest.Functions
