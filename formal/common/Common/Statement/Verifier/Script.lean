module

public import Common.Statement.Verifier.Transcript

/-!
# The prover's language

An honest prover written as a program of its own moves, in the order the verifier reads them:
send a scalar, receive a challenge, pass a proof of work, commit a matrix, receive the opened rows.
`Snark/Statement/Prover/Run.lean` runs a script against the verifier's program through the Fiat-Shamir sponge; a script
sees no hash or permutation answer but the challenges and its own matrices' rows.
-/

@[expose] public section

namespace LeanVM.Protocol.Compile

open LeanVM.Parameters

/-- A committed matrix: the row at each position; one of `2^height` rows is read at its first
`2^height` positions (`Transcript::merkle`, `crates/verifier/src/transcript.rs`). -/
abbrev Word : Type := ℕ → List K

end LeanVM.Protocol.Compile

namespace LeanVM.Prover

open LeanVM.Parameters LeanVM.Protocol.Compile

/-- An honest prover as a program of its own moves. -/
inductive Script (α : Type) : Type where
  /-- Stop with a value. -/
  | ret (a : α)
  /-- Send the scalar `x`. -/
  | send (x : E) (k : Script α)
  /-- Receive a challenge. -/
  | sample (k : E → Script α)
  /-- Pass a proof of work; with `outsideK`, by a nonce whose challenge lies outside `K`
  (`nonceUsable`). -/
  | grind (outsideK : Bool) (k : Script α)
  /-- Commit a matrix. -/
  | commit (word : Word) (k : Script α)
  /-- Receive the opened rows. -/
  | query (k : List (List K) → Script α)

namespace Script

variable {α β : Type}

/-- Sequencing. -/
def bind : Script α → (α → Script β) → Script β
  | ret a, f => f a
  | send x k, f => send x (k.bind f)
  | sample k, f => sample fun c ↦ (k c).bind f
  | grind o k, f => grind o (k.bind f)
  | commit w k, f => commit w (k.bind f)
  | query k, f => query fun r ↦ (k r).bind f

instance : Monad Script where
  pure := ret
  bind := bind

/-- Send one scalar. -/
def sendE (x : E) : Script Unit := send x (ret ())

/-- Send a list of scalars, in order. -/
def sendList : List E → Script Unit
  | [] => ret ()
  | x :: xs => send x (sendList xs)

/-- Receive one challenge. -/
def sampleE : Script E := sample ret

/-- Receive `n` challenges, in order. -/
def sampleN : ℕ → Script (List E)
  | 0 => ret []
  | n + 1 => do
    let x ← sampleE
    let xs ← sampleN n
    return x :: xs

/-- Pass a proof of work. -/
def grindS : Script Unit := grind false (ret ())

/-- Pass a proof of work of `bits` bits: nothing at `0` bits, as the verifier's
`grindProofOfWork` and the Rust's `grind` (`crates/fiat_shamir_prover/src/lib.rs`). -/
def grindBits (bits : ℕ) : Script Unit := if bits = 0 then ret () else grindS

/-- Pass a proof of work of `bits > 0` bits, then receive its challenge, which lies outside `K`
(`grind_sample`, `crates/fiat_shamir_prover/src/transcript.rs`, with `usable` the challenge's
second limb nonzero, as the Keccak GKR's `s` asks, `prove_layer` in `crates/keccak_gkr`); at
`0` bits, which the Rust refuses, only the challenge. -/
def grindSample (bits : ℕ) : Script E := if bits = 0 then sampleE else grind true sampleE

/-- Commit a matrix. -/
def commitS (word : Word) : Script Unit := commit word (ret ())

/-- Receive opened rows. -/
def queryS : Script (List (List K)) := query ret

/-- **The script `S` beside the verifier's program `P`**: `S`'s moves, ending in `P`'s result,
which `P` computes from them; `default` where they are not `P`'s, which an honest script never
meets. A phase's prover hands the next phase the verifier's own values (claims, points). -/
def alongside {α : Type} [Inhabited α] : VerifierProgram α → Script β → Script α
  | .ret a, _ => ret a
  | .read k, send x S => send x (alongside (k x) S)
  | .sample k, sample S => sample fun c ↦ alongside (k c) (S c)
  | .grind _ k, grind o S => grind o (alongside k S)
  | .commit _ _ k, commit w S => commit w (alongside k S)
  | .query _ _ k, query S => query fun rows ↦ alongside (k rows) (S rows)
  | _, _ => ret default

end Script

end LeanVM.Prover

end
