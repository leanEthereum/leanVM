module

public import NativeRustc.Keccak.Hasher
public import NativeRustc.Xmss.Verify

/-!
# The byte models' axioms (shared Keccak + leanXMSS)

The build fails if their axiom footprint grows beyond Lean's three standard axioms.
-/

/-- info: 'NativeRustc.Keccak.holds_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustc.Keccak.holds_update

/-- info: 'NativeRustc.Keccak.finalize_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustc.Keccak.finalize_eq

/-- info: 'NativeRustc.Xmss.verify_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustc.Xmss.verify_eq

/-- info: 'NativeRustc.Xmss.verify_decode_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustc.Xmss.verify_decode_bytes
