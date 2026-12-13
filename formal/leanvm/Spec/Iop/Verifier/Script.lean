module

public import Spec.Iop.Verifier.Program

/-!
# The prover's language

An honest prover written as a program of its own moves, in the order the verifier reads them:
send a scalar, receive a challenge, pass a proof of work, commit a matrix, receive the opened rows.
`Spec/Snark/Prover/Run.lean` runs a script against the verifier's program through the Fiat-Shamir sponge; a script
sees no hash or permutation answer but the challenges and its own matrices' rows.
-/

@[expose] public section

namespace Iop

open Common.Parameters

/-- A committed matrix: the row at each position; one of `2^height` rows is read at its first
`2^height` positions. -/
abbrev Word : Type := Nat → List K

end Iop

namespace Iop.Prover

open Common.Parameters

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
def sampleN : Nat → Script (List E)
  | 0 => ret []
  | n + 1 => do
    let x ← sampleE
    let xs ← sampleN n
    return x :: xs

/-- Pass a proof of work of `bits` bits: nothing at `0` bits, as the verifier's
`grindProofOfWork`. -/
def grindBits (bits : Nat) : Script Unit := if bits = 0 then ret () else grind false (ret ())

/-- Pass a proof of work of `bits > 0` bits, then receive its challenge, which lies outside `K`
(`nonceUsable`: its second limb nonzero, as the Keccak GKR's `s` asks); at `0` bits, only the
challenge. -/
def grindSample (bits : Nat) : Script E := if bits = 0 then sampleE else grind true sampleE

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
  | .commit _ _ _ k, commit w S => commit w (alongside k S)
  | .query _ _ k, query S => query fun rows ↦ alongside (k rows) (S rows)
  | _, _ => ret default

/-- **The script of a verifier program that reads nothing**: its samples and its grinds, ending in
its result; `default` where it reads, which such a program never does. -/
def follow {α : Type} [Inhabited α] : VerifierProgram α → Script α
  | .ret a => ret a
  | .sample k => sample fun c ↦ follow (k c)
  | .grind _ k => grind false (follow k)
  | _ => ret default

end Script

end Iop.Prover

end
