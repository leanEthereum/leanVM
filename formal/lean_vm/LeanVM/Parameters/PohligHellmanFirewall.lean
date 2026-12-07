import LeanVM.Parameters.PohligHellman

/-! **The kernel-checked Pohlig–Hellman constants read the field and its words' products alone.**
`PohligHellman` checks nine exponentiations in the kernel; it imports the field and the products and
powers on words (`Field`, `MulN` with `MulNBits` and `MulNPoly`, `PowN`) and nothing else of
`lean_vm`, so an edit of the discrete logarithm or its proofs (`Fast/DiscreteLog.lean`) rebuilds no
check. This module fails to build if its imports reach any other module of `lean_vm`. -/

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let allowed : List Name := [`LeanVM.Parameters.PohligHellman, `LeanVM.Parameters.PowN,
    `LeanVM.Parameters.MulN, `LeanVM.Parameters.MulNBits, `LeanVM.Parameters.MulNPoly,
    `LeanVM.Parameters.Field, `LeanVM.GetElemDecide]
  let reached := (← getEnv).header.moduleNames.filter fun m ↦
    (`LeanVM).isPrefixOf m && !allowed.contains m
  unless reached.isEmpty do
    throwError m!"the Pohlig–Hellman constants import {reached.toList}: keep them on the field \
      and its words' products (see `LeanVM/Parameters/PohligHellmanFirewall.lean`)"
