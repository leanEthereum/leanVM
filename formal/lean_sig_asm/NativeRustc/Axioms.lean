module

public import NativeRustc.Sphincs.Verify

/-!
# The byte models' axioms

The model of the Rust code is the statement's verifier on raw bytes:
`NativeRustc.Sphincs.sphincsVerifyBytes_eq_verifyWithKeccak` (`sphincsVerifyBytes`,
`Sphincs.verifyWithKeccak`), on the `Hasher`'s (`holds_new`, `holds_update`, `finalize_eq`). The build fails if their axiom
footprint grows beyond Lean's three standard axioms.
-/

/-- info: 'NativeRustc.Sphincs.sphincsVerifyBytes_eq_verifyWithKeccak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustc.Sphincs.sphincsVerifyBytes_eq_verifyWithKeccak

/-- info: 'NativeRustc.Keccak.holds_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustc.Keccak.holds_update

/-- info: 'NativeRustc.Keccak.finalize_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustc.Keccak.finalize_eq
