import ProverX64V3Clmul.Pool.Fixups.ExecTask

namespace ProverX64V3Clmul.Pool.Fixups
open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool
open ProverX64V3Clmul.Execute.ExecuteRunClosure02

def ctorName (s : String) : String := "." ++ ((s.splitOn ".").getLast!)

partial def ppS : Sym → String
  | .lit n => s!"(.lit {n})"
  | .reg r => s!"(.reg {ctorName (repr r).pretty})"
  | .var i => s!"(.var {i})"
  | .ptr r o => s!"(.ptr {r} ({o}))"
  | .label l => s!"(.label \"{l}\")"
  | .load r o n => s!"(.load {r} {o} {n})"
  | .loadx r o i n => s!"(.loadx {r} {o} {ppS i} {n})"
  | .retAddr => ".retAddr"
  | .vreg r j => s!"(.vreg {ctorName (repr r).pretty} {j})"
  | .bin op w a b => s!"(.bin {ctorName (repr op).pretty} {ctorName (repr w).pretty} {ppS a} {ppS b})"
  | .un op w a => s!"(.un ({ctorName (repr op).pretty}) {ctorName (repr w).pretty} {ppS a})"
  | .tern _ _ a b c => s!"tern({ppS a},{ppS b},{ppS c})"
  | .ite c a b => s!"(.ite {ppB c} {ppS a} {ppS b})"
where ppB : SBool → String
  | .lit b => s!"(.lit {b})"
  | .not b => s!"(.not {ppB b})"
  | .and b c => s!"(.and {ppB b} {ppB c})"
  | .or b c => s!"(.or {ppB b} {ppB c})"
  | .cmp op w a b => s!"(.cmp {ctorName (repr op).pretty} {ctorName (repr w).pretty} {ppS a} {ppS b})"
  | _ => "SB?"

def showLeaf (lf : Leaf) : String :=
  let regs := allRegs.filterMap fun r =>
    match lf.S.reg r with
    | some v => if v == .reg r then none else some s!"{ctorName (repr r).pretty} := {ppS v}"
    | none => some s!"{ctorName (repr r).pretty} := ?"
  let stop := match lf.stop with
    | .ret a => s!".ret {ppS a}" | .jmpAt t => s!".jmpAt {ppS t}" | .at i => s!".at {i}" | s => (repr s).pretty
  s!"STOP {stop}\nCONDS [{", ".intercalate (lf.conds.map fun (c, b) => s!"({ppS.ppB c}, {b})")}]\nREGS {regs}\nMEM [{", ".intercalate (lf.S.mem.map fun w => s!"⟨{w.r}, {w.off}, {w.n}, {ppS w.v}⟩")}]\n"

def go (r : Option (List Leaf)) : IO Unit :=
  match r with | some l => IO.println (String.intercalate "\n----\n" (l.map showLeaf)) | none => IO.println "none"

#eval go (run code (jumpTable code) cuts 0 entryS)
#eval go (run code (jumpTable code) cuts 19 taskS)
#eval go (run code (jumpTable code) cuts 42 (afterDiv wTask.S1))
#eval go (run code (jumpTable code) cuts 32 (afterDiv wTask.S2))
#eval go (run code (jumpTable code) cuts 59 segS)
#eval go (run code (jumpTable code) cuts 284 frameS)
