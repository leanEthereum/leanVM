module

public import NativeRustcVmX64.Arrays.MultilinearEvalByOfMultilinearEval.Spec
public meta import Fast.NativeExperimentAxioms

/-!
# `multilinear_eval_by` on x86-64

`field.rs`'s `multilinear_eval_by`, in its one instance, meets its contract
(`NativeRustcVmX64.Spec.Arrays`) given `EW::mul`'s:
`Arrays.MleOfMultilinearEval.mleOfMultilinearEval_spec` (`multilinear_eval`'s closure).
Their shared frame, steps and loops: `Arrays/MultilinearEvalBy/*` (`MleFrame`). The build fails if
an axiom footprint grows beyond Lean's three standard axioms and, in this draft, native decision axioms.
-/

/-- info: 'NativeRustcVmX64.Arrays.MleOfMultilinearEval.mleOfMultilinearEval_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print_experiment_axioms NativeRustcVmX64.Arrays.MleOfMultilinearEval.mleOfMultilinearEval_spec

