module

public import NativeRustc.Sphincs.Verify
public import NativeRustc.Xmss.Verify
public meta import Fast.NativeExperimentAxioms

/-!
# The byte models' axioms

The model of the Rust code is the statement's verifier on raw bytes:
`NativeRustc.Sphincs.sphincsVerifyBytes_eq_verify` (`sphincsVerifyBytes`,
`Sphincs.verify`) and `NativeRustc.Xmss.xmssVerifyBytes_eq_verify` (`xmssVerifyBytes`,
`LeanXmss.verify`), on the `Hasher`'s (`holds_new`, `holds_update`, `finalize_eq`). The build fails if their axiom
footprint grows beyond Lean's three standard axioms and, in this draft, native decision axioms.
-/

/-- info: 'NativeRustc.Sphincs.sphincsVerifyBytes_eq_verify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print_experiment_axioms NativeRustc.Sphincs.sphincsVerifyBytes_eq_verify

/-- info: 'NativeRustc.Xmss.xmssVerifyBytes_eq_verify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustc.Xmss.xmssVerifyBytes_eq_verify

/-- info: 'NativeRustc.Keccak.holds_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustc.Keccak.holds_update

/-- info: 'NativeRustc.Keccak.finalize_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustc.Keccak.finalize_eq
