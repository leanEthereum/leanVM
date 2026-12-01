module

public import X86.Pilot.NewCall0CW40
public import X86.Pilot.NewCall0CNs
public import X86.Pilot.NewCall0CSteps
public import X86.Pilot.NewCall0WBase
public import X86.Pilot.NewCall0CMc
public meta import X86.Code.F.New_call_8b9d0ddb
public meta import X86.Sym

/-!
# `New_call`: a child slot's announced scalars, after the eighth `next_scalar` (102)

`s102_7`: the tag zero, the eighth scalar stored, then the high limbs tested: all zero, `malloc(48)` for the table
rows (1193), the transcript in state 8 and the announced limbs in the frame; one nonzero, or the tag one (the stream
short), the error. `s102`: the step from 102, by the iteration.
-/

namespace X86.Pilot.NewCall0CSteps4

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_8b9d0ddb X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0CCuts X86.Pilot.NewCall0CComp X86.Pilot.NewCall0CKit
  X86.Pilot.NewCall0CModel

@[expose] public section

theorem tag0 : CmpOp.apply .eq .W8 (BitVec.ofNat 64 0) (BitVec.ofNat 64 0) = true := by decide
theorem tag1 : CmpOp.apply .eq .W8 (BitVec.ofNat 64 1) (BitVec.ofNat 64 0) = false := by decide

/-- `tag_off hc [rws]`: a leaf whose conditions (rewritten by `rws`) are false. -/
macro "tag_off " h:ident " [" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  exfalso
  have hc' := $h
  simp only [CondsOk, AllOf, SBool.eval, Sym.eval, and_true, $ts,*] at hc'
  all_goals simp only [Bool.not_true, Bool.not_false, Bool.true_eq_false, Bool.false_eq_true, false_and, and_false]
    at hc'))

variable [AllocModel] [XHostV]

end

end X86.Pilot.NewCall0CSteps4
