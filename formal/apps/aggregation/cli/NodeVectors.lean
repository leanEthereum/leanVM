import Guest.Bytecode
import Zkvm.Cli.FastBytecode
import Guest.Facts.DaWith
import GuestTests.Manifest
import GuestTests.Spec.NodeVectors

/-!
# `node-vectors`: the Rust vectors' costly checks, compiled

`lake exe node-vectors` checks what is slow in the interpreter, of the data
`scripts/guest-export` writes from the deployed Rust:

* the IV of the node vectors (`NodeVectors.iv`) and the guest's Fiat-Shamir IV the Rust
  reports (`Manifest.fiatShamirIv`, `fiat_shamir_iv`) are `deployedIv guestProgram`, the Keccak-256 IV of the assembled
  guest's `2^23` bytecode words: so the Lean `guestProgram` is the bytecode the Rust proves, every
  instruction (it is evaluated as `guestArray`, the same program, `guestArray_eq`); and so is the
  statement's pin `expectedGuestIv` (`Guest/Statement/LeanVmGuest.lean`);
* the DA root's membership challenge is the Rust's (`LeanVM.Da.membershipChallengeOf`).

The other vectors are `#guard`s of `GuestTests.Protocol.Typed`'s section `LeanVMTests.Spec.Node`.
The exit code is `0` when every check passes.
-/

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Node LeanVM.Guest LeanVMTests Common

/-- The guest's IV, evaluated once: `deployedIv guestArray` unfolded, so that its bytecode words
compile as `Zkvm.Cli.FastBytecode` restates them. -/
def guestIv : Digest256 := LeanVM.Protocol.Verifier.fiatShamirIv (LeanVM.bytecodeWords guestArray)

example : guestIv = deployedIv guestProgram := by rw [guestIv, guestArray_eq]

/-- `Manifest.fiatShamirIv`, two cells, as a digest. -/
def manifestIv : Option Digest256 :=
  match Guest.Manifest.fiatShamirIv with
  | [(a0, a1), (b0, b1)] =>
      some #v[UInt64.ofNat a0, UInt64.ofNat a1, UInt64.ofNat b0, UInt64.ofNat b1]
  | _ => none

/-- The checks, each by name. -/
def checks : List (String × (Unit → Bool)) := [
  ("iv: the vectors' iv is deployedIv guestProgram", fun _ ↦ guestIv == Spec.NodeVectors.iv),
  ("iv: the manifest's fiat_shamir_iv is deployedIv guestProgram", fun _ ↦ manifestIv == some guestIv),
  ("iv: the statement's pin expectedGuestIv is deployedIv guestProgram", fun _ ↦
    guestIv == expectedGuestIv),
  ("membershipChallenge: the DA root's membership challenge is the Rust's", fun _ ↦
    let c := Spec.NodeVectors.daClaim
    LeanVM.Da.membershipChallengeOf c.daRoot == c.membershipChallenge)]

/-- The driver. -/
def main : IO UInt32 := do
  let mut failed := false
  for (name, check) in checks do
    let ok := check ()
    IO.println s!"{name}: {if ok then "ok" else "FAILED"}"
    failed := failed || !ok
  return if failed then 1 else 0
