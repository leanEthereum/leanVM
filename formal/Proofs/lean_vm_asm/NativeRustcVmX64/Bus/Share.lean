module

public import NativeRustcVmX64.Bus.AccumulateSide

/-!
# The sides' totals on x86-64

`accumulate_side`'s entry-to-return contract, on Lean's three axioms.
-/

/-- info: 'NativeRustcVmX64.Bus.AccumulateSide.accumulateSide_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcVmX64.Bus.AccumulateSide.accumulateSide_spec
