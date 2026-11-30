module

public import X86.Auto.Cuts
public meta import Lean.Elab.Tactic

/-!
# Jump tables: a case per table entry

The executor follows an indirect jump (`jmpq *T(,%rax,8)`) only to a known target. A function dispatching on a
tag `t` through a table (`isa::bytes::op`) is walked once per case: case `t`'s jumps are the code's with the
indirect jump sent to the table's entry `t` (`jumpTo`, the jump found by `indJmpAt`, the targets the table's labels
in order), its entry template knows `t` (a word of its region), and the proof splits `t` by `cases_lt h : t < n` into
`t = 0`, ..., `t = n - 1` and `n ≤ t` (where the binary's bound check traps or returns before the jump).
-/

namespace X86.Auto

open X86 X86.Sym

@[expose] public section

/-- An indirect jump through memory. -/
def indJmp? : Directive → Bool
  | .instr (.regular _ _ (.jmp (.mem _))) => true
  | _ => false

/-- The directive of the `nth` indirect jump; `0` if none. -/
def indJmpAt (code : List Directive) (nth : Nat := 0) : Nat :=
  (((List.range code.length).filter fun i => (code[i]?.map indJmp?).getD false)[nth]?).getD 0

/-- **Case `t` of a jump table**: the jumps with the indirect jump at directive `i` sent to the `t`th of the table's
target labels `tgts` (none past the table: the walk stops at the jump, a case the proof refutes). -/
def jumpTo (code : List Directive) (jumps : List (Nat × Nat)) (i : Nat) (tgts : List String) (t : Nat) :
    List (Nat × Nat) :=
  match tgts[t]? with
  | some l => (i, labelAt code l) :: jumps
  | none => jumps

end

open Lean Elab Tactic in
/-- `cases_lt h : e < n` (`n` a literal): one goal per case `h : e = i`, `i < n`, then `h : n ≤ e`. -/
syntax (name := casesLt) "cases_lt " ident " : " term:max " < " num : tactic

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| cases_lt $h : $e < $n) => do
    let mut cs : Array MVarId := #[]
    for i in [0:n.getNat] do
      let lit := Syntax.mkNumLit (toString i)
      evalTactic (← `(tactic| by_cases $h:ident : $e = $lit))
      match ← getGoals with
      | g1 :: g2 :: rest =>
        cs := cs.push g1
        setGoals (g2 :: rest)
      | _ => throwError "cases_lt: by_cases left no second goal"
    evalTactic (← `(tactic| have $h:ident : $n ≤ $e := by omega))
    setGoals (cs.toList ++ (← getGoals))

end X86.Auto
