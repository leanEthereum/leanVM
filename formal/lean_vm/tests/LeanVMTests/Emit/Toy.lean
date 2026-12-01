import LeanVM.Guest.Emit.Check

/-!
# Tests: the emitter on small functions

`emitOk` and `freshOk` decided by the kernel on a straight-line function returning a copy (the
`MUL` matched up to its operands' order, a wrong cell rejected) and on an `ite` whose target is
resolved through the powers of `g` (`PowTree`) and checked at the join.
-/
open LeanVM.Guest LeanVM.Guest.Emit LeanVM.Guest.Core LeanVM.Semantics

noncomputable def toyFn : Fn := ⟨0, [], [.atom (.const ⟨[], 0, 1⟩ 0), .ret [⟨[], 0, 1⟩]]⟩
noncomputable def toyA : Choices := ⟨[2, 3], [{}, { pre := [.const 4 1 0], cells := [4] }], 5, 0⟩
noncomputable def toyX : Ctx := { entry := 100, main := false, pows := .leaf, entries := [], halt := 0, tblBase := 0 }
def toyCode : List OffsetInstruction := [.set 3 0 0, .set 4 1 0, .mul 4 3 2, .jump 4 0 1]

example : emitOk toyX toyFn toyA toyCode = true := by decide +kernel
example : freshOk toyX toyFn toyA = true := by decide +kernel
example : emitOk toyX toyFn toyA [.set 3 0 0, .set 4 1 0, .mul 3 4 5, .jump 4 0 1] = false := by decide +kernel

noncomputable def iteFn : Fn := ⟨0, [⟨[], 0, 0⟩], [.ite ⟨[], 0, 0⟩ [.atom (.const ⟨[], 0, 1⟩ 0)] [], .ret []]⟩
noncomputable def iteA : Choices :=
  ⟨[2, 3], [{ pre := [.const 4 1 0, .selfFp 5 6], cells := [7, 6], tgts := [6] }, {}, { cells := [4] }], 8, 0⟩
noncomputable def iteX : Ctx :=
  { entry := 100, main := false, pows := .node 7 106 .leaf .leaf, entries := [], halt := 0, tblBase := 0 }
def iteCode : List OffsetInstruction :=
  [.set 4 1 0, .deref 5 0 0 .fp, .deref 5 0 6 .cell, .set 7 7 0, .jump 2 7 6, .set 3 0 0, .jump 4 0 1]
example : emitOk iteX iteFn iteA iteCode = true := by decide +kernel
example : freshOk iteX iteFn iteA = true := by decide +kernel
