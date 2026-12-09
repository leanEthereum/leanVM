module

public import StackOffsetsX64.Body

/-!
# An x86-64 test image of `stack_offsets`, over Kraken

The linked body of leanVM's `verifier::multilinear::stack_offsets` in an x86-64 test image, at `0x400120`, is
laid out as Kraken directives (`StackOffsetsX64.Body`). The bytes of each directive rest on the encoding
replay: `README.md` says what is proved, assumed and not proved.

The results that `README.md` presents are pinned below, and `check-all.sh` names each of them in its axiom
footprint check, which also checks that every `StackOffsetsX64` declaration depends on Lean's three standard axioms
at most: a deleted or renamed result fails the build and that check.
-/

/-- info: 'StackOffsetsX64.Body.bodyTextAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.Body.bodyTextAt

/-- info: 'StackOffsetsX64.Body.bodyStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.Body.bodyStep

/-- info: 'StackOffsetsX64.Body.bodyBranchTargets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.Body.bodyBranchTargets

/-- info: 'StackOffsetsX64.Body.bodyCallTargets' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.Body.bodyCallTargets

/-- info: 'StackOffsetsX64.Body.bodyBsrNonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.Body.bodyBsrNonzero

/-- info: 'StackOffsetsX64.Body.bodyBsrZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.Body.bodyBsrZero
