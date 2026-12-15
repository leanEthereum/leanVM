module

public import NativeRustcVmX64.Field.Kmul
public import NativeRustcVmX64.Field.Ksquare
public import NativeRustcVmX64.Field.EWSquare
public import NativeRustcVmX64.Field.ScaledMul
public import NativeRustcVmX64.Field.EWMul
public import NativeRustcVmX64.Field.KinvSq
public import NativeRustcVmX64.Field.Kinv
public import NativeRustcVmX64.Field.Kpow
public import NativeRustcVmX64.Field.EWSqIter
public import NativeRustcVmX64.Field.BitLength

/-!
# `field.rs` on x86-64

The contracts (`NativeRustcVmX64.Spec.Field`, `NativeRustcVmX64.Spec.Scaled`) of rustc's `kmul`,
`ksquare`, `EW::mul`, `EW::square`, `Scaled::mul`, `kinv::sq`, `kinv`, `kpow`, `EW::sq_iter` and
`bit_length`, met: `Field.Kmul.kmul_spec`, `Field.Ksquare.ksquare_spec`, `Field.EWMul.ewMul_spec`,
`Field.EWSquare.ewSquare_spec`, `Field.ScaledMul.scaledMul_spec`,
`Field.KinvSq.kinvSq_spec`, `Field.Kinv.kinv_spec`, `Field.Kpow.kpow_spec`,
`Field.EWSqIter.ewSqIter_spec`, `Field.BitLength.bitLength_spec`. The build fails if an axiom
footprint grows beyond Lean's three standard axioms.
-/

/-- info: 'NativeRustcVmX64.Field.Kmul.kmul_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcVmX64.Field.Kmul.kmul_spec

/-- info: 'NativeRustcVmX64.Field.EWMul.ewMul_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcVmX64.Field.EWMul.ewMul_spec

/-- info: 'NativeRustcVmX64.Field.KinvSq.kinvSq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcVmX64.Field.KinvSq.kinvSq_spec

/-- info: 'NativeRustcVmX64.Field.Kinv.kinv_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcVmX64.Field.Kinv.kinv_spec

/-- info: 'NativeRustcVmX64.Field.Kpow.kpow_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcVmX64.Field.Kpow.kpow_spec

/-- info: 'NativeRustcVmX64.Field.EWSqIter.ewSqIter_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcVmX64.Field.EWSqIter.ewSqIter_spec

/-- info: 'NativeRustcVmX64.Field.BitLength.bitLength_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcVmX64.Field.BitLength.bitLength_spec

/-- info: 'NativeRustcVmX64.Field.Ksquare.ksquare_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcVmX64.Field.Ksquare.ksquare_spec

/-- info: 'NativeRustcVmX64.Field.EWSquare.ewSquare_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcVmX64.Field.EWSquare.ewSquare_spec

/-- info: 'NativeRustcVmX64.Field.ScaledMul.scaledMul_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcVmX64.Field.ScaledMul.scaledMul_spec
