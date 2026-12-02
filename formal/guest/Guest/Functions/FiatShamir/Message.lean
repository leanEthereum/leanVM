/-
  Guest.Functions.FiatShamir.Message

  The interface of the opening's Fiat-Shamir functions: a message of stream words then a
  permutation, with or without a grinding nonce, and runs of challenges; what each computes on the
  carried sponge, the statement that its core IR computes it, and the Spec runs they are.
-/

module

public import Guest.Functions.FiatShamir.Templates
public import Guest.Functions.Bits.MeaningP
public import Guest.Data.NameStrings
public import Guest.Functions.Common.Spec

/-!
# Messages and challenge runs (TRIAGE G, `opening_message`, `squeeze_point_from`)

The functions of `guests/lean_ethereum.py` (G below) that WHIR's levels and
the level-0 OOD sample call:

| function | meaning |
| --- | --- |
| `opening_message__L{n}_L{nonce}` | `n` stream words read, absorbed and stored at `out`, then (`nonce = 1`) a grinding nonce, then the permutation; it returns that permutation's cells `0` (the next challenge) and `1` (its proof of work), its capacity and the cursor (`MeaningOpeningMessage`) |
| `squeeze_point_from__L{n}` | the first challenge given (a message's permutation drew it), `n - 1` more (`MeaningSqueezePointFrom`) |

In the Spec, a message without a nonce, then a sample, is `readScalars n` then `sampleChallenge`; with a nonce, `readScalars n` then a grind
leaves the challenge ground (`RunsToG`), which the next sample returns (`runsFromG_sample`); the
caller checks the proof of work (`grind_check` on cell `1`, `grindOk_iff`).
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value Common
  Common.Parameters
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Common.Parameters Common.Transcript

@[expose] public section

/-! ## `opening_message` -/

/-- The permutation a message's last step takes: after the words `xs` absorbed on the capacity
`cap`, the nonce's (`Fs.nonceState`), or, without one, the plain permutation of what waits. -/
def omState (cap xs : List E) (nonce : Option E) : KeccakState :=
  match nonce with
  | some nn => ((⟨cap, []⟩ : Fs).absorbAll xs dsObserve).nonceState nn
  | none => ((⟨cap, []⟩ : Fs).absorbAll xs dsObserve).perm

/-- **`opening_message(fs0..fs4, cursor, out, n, nonce)`**: the `n` stream words at the cursor,
also stored at `out`, absorbed on the carried capacity; with `nonce = 1` the word after them is a
grinding nonce, absorbed with `dsPowNonce`; then the permutation `S` (`omState`). It returns
`S`'s cells `0` and `1`, its capacity and the cursor past what it read. -/
def MeaningOpeningMessage (n nonce : ℕ) (rd : Reader) : List E → List E → Prop
  | [f0, f1, f2, f3, f4, cur, out], rets =>
      ∃ xs : List E, xs.length = n ∧ ReadsAt rd cur xs ∧ ReadsAt rd out xs ∧
        ∃ nn : E, (nonce = 1 → LoadHolds rd cur n nn) ∧
          rets = [cellsOfState (omState [f0, f1, f2, f3, f4] xs (if nonce = 1 then some nn else none))
              false 0,
            cellsOfState (omState [f0, f1, f2, f3, f4] xs (if nonce = 1 then some nn else none))
              false 1] ++
            capOf (omState [f0, f1, f2, f3, f4] xs (if nonce = 1 then some nn else none)) ++
            [cur * gen ^ (n + nonce)]
  | _, _ => False

/-- The deployed messages: `(n, nonce)` of every `opening_message__L{n}_L{nonce}`. -/
def omDeployed : List (ℕ × ℕ) := [(1, 1), (6, 1), (8, 1), (12, 1), (20, 1), (36, 1)]

/-- `P`'s relation at `opening_message__L{n}_L{nonce}` is its meaning, for every deployed
message. -/
def opening_message_SpecP (P : Program) : Prop :=
  ∀ p ∈ omDeployed, ∀ (rd : Reader) (args rets : List E),
    P.Rel rd (omName p) args rets ↔ MeaningOpeningMessage p.1 p.2 rd args rets

/-! ## `squeeze_point_from` -/

/-- **`squeeze_point_from(fs0..fs4, first, point, n)`**: the challenge `first`, which a
permutation already drew, then `n - 1` more from the carried capacity, stored at `point`; it
returns the capacity after them. -/
def MeaningSqueezePointFrom (n : ℕ) (rd : Reader) : List E → List E → Prop
  | [f0, f1, f2, f3, f4, first, point], rets =>
      ReadsAt rd point (first :: ((⟨[f0, f1, f2, f3, f4], []⟩ : Fs).squeezeN (n - 1)).1) ∧
        rets = ((⟨[f0, f1, f2, f3, f4], []⟩ : Fs).squeezeN (n - 1)).2.cap
  | _, _ => False

/-- The deployed `squeeze_point_from__L{n}`. -/
def spfDeployed : List ℕ := (List.range 25).map (· + 6)

/-- `P`'s relation at `squeeze_point_from__L{n}` is its meaning, for every deployed `n`. -/
def squeeze_point_from_SpecP (P : Program) : Prop :=
  ∀ n ∈ spfDeployed, ∀ (rd : Reader) (args rets : List E),
    P.Rel rd (spfName n) args rets ↔ MeaningSqueezePointFrom n rd args rets

end
end LeanVM.Guest.Functions
