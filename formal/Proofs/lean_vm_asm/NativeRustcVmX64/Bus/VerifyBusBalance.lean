module

public import NativeRustcVmX64.Bus.VerifyBusBalance.Main

/-!
# `verify_bus_balance` on x86-64

The verifier's result and all five bus claims match `verifyBusBalance`; the contract uses
Lean's three standard axioms.
-/

/-- info: 'NativeRustcVmX64.Bus.VerifyBusBalance.verifyBusBalance_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcVmX64.Bus.VerifyBusBalance.verifyBusBalance_spec

