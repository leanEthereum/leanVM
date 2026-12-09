/-
  LeanVM.Guest.B1.Fs.Message

  The interface of the opening's Fiat-Shamir functions: a message of stream words then a
  permutation, with or without a grinding nonce, and runs of challenges; what each computes on the
  carried sponge, the statement that its core IR computes it, and the Spec runs they are.
-/

module

public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.Common.Spec
public import LeanVM.Guest.B1.Fs.Templates

/-!
# Messages and challenge runs (`opening_message`, `squeeze_point_from`)

The functions of `guests/lean_ethereum.py` (G below) that WHIR's levels and
the level-0 OOD sample call:

| function | meaning |
| --- | --- |
| `opening_message__L{n}_L{nonce}` | `n` stream words read, absorbed and stored at `out`, then (`nonce = 1`) a grinding nonce, then the permutation; it returns that permutation's challenge cell (the next challenge), its second cell (its proof of work), its token and the cursor (`MeaningOpeningMessage`) |
| `squeeze_point_from__L{n}` | the first challenge given (a message's permutation drew it), `n - 1` more (`MeaningSqueezePointFrom`) |

A meaning holds of any reader, so its permutations are the guest's (`MsgR`, `SqueezesR`,
`B1/Fs/Templates.lean`); on a table's reader and a token naming the carried state they are the
Spec's (`MeaningOpeningMessage.sound`, `MeaningSqueezePointFrom.sound`). In the Spec, a message
without a nonce, then a sample, is `readScalars n` then `sampleChallenge`; with a nonce,
`readScalars n` then a grind leaves the challenge ground (`RunsToG`), which the next sample
returns (`runsFromG_sample`); the caller checks the proof of work (`grind_check` on the second
cell, `grindOk_iff`).
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-! ## `opening_message` -/

/-- The permutation a message's last step takes: after the words `xs` absorbed on the state `S`,
the nonce's (`Fs.nonceState`), or, without one, the plain permutation of what waits. -/
def omState (S : KeccakState) (xs : List E) (nonce : Option E) : KeccakState :=
  match nonce with
  | some nn => ((⟨S, []⟩ : Fs).absorbAll xs dsObserve).nonceState nn
  | none => ((⟨S, []⟩ : Fs).absorbAll xs dsObserve).perm

/-- The scalars a message absorbs: its words, then the nonce if any. -/
def omPairs (xs : List E) : Option E → List (E × ℕ)
  | some nn => xs.map (·, dsObserve) ++ [(nn, dsPowNonce)]
  | none => xs.map (·, dsObserve)

theorem absorbPairs_omPairs (S : KeccakState) (xs : List E) (nonce : Option E) :
    ((⟨S, []⟩ : Fs).absorbPairs (omPairs xs nonce)).perm = omState S xs nonce := by
  cases nonce with
  | none => simp only [omPairs, omState, Fs.absorbPairs, Fs.absorbAll, List.foldl_map]
  | some nn =>
    simp only [omPairs, omState, Fs.absorbPairs, Fs.absorbAll, Fs.nonceState, List.foldl_append,
      List.foldl_map, List.foldl_cons, List.foldl_nil]

/-- **`opening_message(fs0, cursor, out, n, nonce)`**: the `n` stream words at the cursor, also
stored at `out`, absorbed on the state the token `fs0` names; with `nonce = 1` the word after
them is a grinding nonce, absorbed with `dsPowNonce`; then the last permutation (`MsgR`, its
blocks of four). It returns that permutation's challenge cell, its second cell, its token and the
cursor past what it read. -/
def MeaningOpeningMessage (n nonce : ℕ) (rd : Reader) : List E → List E → Prop
  | [fs0, cur, out], rets =>
      ∃ xs : List E, xs.length = n ∧ ReadsAt rd cur xs ∧ ReadsAt rd out xs ∧
        ∃ nn : E, (nonce = 1 → LoadHolds rd cur n nn) ∧
          ∃ c d t', MsgR rd (omPairs xs (if nonce = 1 then some nn else none)) fs0 c d t' ∧
            rets = [c, d, t', cur * gen ^ (n + nonce)]
  | _, _ => False

/-- **`opening_message` on a table's reader**: from a token naming `S`, the cells returned are
those of `omState`, and the token returned names it. -/
theorem MeaningOpeningMessage.sound {n nonce : ℕ} {rd : Reader} (hf : rd.free = false)
    (hrows : rd.rows ≤ 2 ^ 30) {fs0 cur out : E} {rets : List E} {S : KeccakState}
    (h : MeaningOpeningMessage n nonce rd [fs0, cur, out] rets) (ht : rd.TokenOf fs0 S) :
    ∃ xs : List E, xs.length = n ∧ ReadsAt rd cur xs ∧ ReadsAt rd out xs ∧
      ∃ nn : E, (nonce = 1 → LoadHolds rd cur n nn) ∧ ∃ t',
        rd.TokenOf t' (omState S xs (if nonce = 1 then some nn else none)) ∧
        rets = [challengeOf (omState S xs (if nonce = 1 then some nn else none)),
          powCell (omState S xs (if nonce = 1 then some nn else none)), t',
          cur * gen ^ (n + nonce)] := by
  obtain ⟨xs, hl, hc, ho, nn, hn, c, d, t', hm, rfl⟩ := h
  obtain ⟨h1, h2, h3⟩ := hm.sound hf hrows ht
  rw [absorbPairs_omPairs] at h1 h2 h3
  exact ⟨xs, hl, hc, ho, nn, hn, t', h3, by rw [h1, h2]⟩

/-- The deployed messages: `(n, nonce)` of every `opening_message__L{n}_L{nonce}`. -/
def omDeployed : List (ℕ × ℕ) := [(1, 1), (6, 1), (8, 1), (12, 1), (20, 1), (36, 1)]

/-- `P`'s relation at `opening_message__L{n}_L{nonce}` is its meaning, for every deployed
message. -/
def opening_message_SpecP (P : Program) : Prop :=
  ∀ p ∈ omDeployed, ∀ (rd : Reader) (args rets : List E),
    P.Rel rd (omName p) args rets ↔ MeaningOpeningMessage p.1 p.2 rd args rets

/-! ## `squeeze_point_from` -/

/-- **`squeeze_point_from(fs0, first, point, n)`**: the challenge `first`, which a permutation
already drew, then `n - 1` more squeezed from the state the token `fs0` names (`SqueezesR`),
stored at `point`; it returns the token after them. -/
def MeaningSqueezePointFrom (n : ℕ) (rd : Reader) : List E → List E → Prop
  | [fs0, first, point], rets =>
      ∃ (rs : List E) (t' : E), SqueezesR rd (n - 1) fs0 rs t' ∧ ReadsAt rd point (first :: rs) ∧
        rets = [t']
  | _, _ => False

/-- **`squeeze_point_from` on a table's reader**: from a token naming `S`, the challenges are
`Fs.squeezeN`'s and the token returned names its state. -/
theorem MeaningSqueezePointFrom.sound {n : ℕ} {rd : Reader} (hf : rd.free = false)
    (hrows : rd.rows ≤ 2 ^ 30) {fs0 first point : E} {rets : List E} {S : KeccakState}
    (h : MeaningSqueezePointFrom n rd [fs0, first, point] rets) (ht : rd.TokenOf fs0 S) :
    ReadsAt rd point (first :: ((⟨S, []⟩ : Fs).squeezeN (n - 1)).1) ∧ ∃ t',
      rd.TokenOf t' ((⟨S, []⟩ : Fs).squeezeN (n - 1)).2.state ∧ rets = [t'] := by
  obtain ⟨rs, t', hs, hp, rfl⟩ := h
  obtain ⟨h1, h2, -⟩ := hs.sound hf hrows ht
  subst h1
  exact ⟨hp, t', h2, rfl⟩

/-- The deployed `squeeze_point_from__L{n}`. -/
def spfDeployed : List ℕ := (List.range 25).map (· + 6)

/-- `P`'s relation at `squeeze_point_from__L{n}` is its meaning, for every deployed `n`. -/
def squeeze_point_from_SpecP (P : Program) : Prop :=
  ∀ n ∈ spfDeployed, ∀ (rd : Reader) (args rets : List E),
    P.Rel rd (spfName n) args rets ↔ MeaningSqueezePointFrom n rd args rets

end
end LeanVM.Guest.B1
