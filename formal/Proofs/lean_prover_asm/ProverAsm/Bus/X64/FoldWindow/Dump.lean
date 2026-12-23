module

public import ProverAsm.Bus.X64.FoldWindow.Cuts
public meta import ProverAsm.Bus.X64.FoldWindow.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldScalarClosure2

namespace ProverAsm.Bus.X64.FoldWindow
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.FoldScalarClosure2 (code)

meta def wN : Width → String | .W8 => "8" | .W16 => "16" | .W32 => "32" | .W64 => ""
meta def bN (o : BinOp) : String := match o with
  | .add => "+" | .sub => "-" | .and => "&" | .or => "|" | .xor => "^" | .mul => "*" | .shl => "<<" | .shr => ">>"
  | .merge => "MRG" | o => (repr o).pretty
mutual
meta partial def lS : Sym → String
  | .lit n => s!"{n}"
  | .reg r => s!"R{((repr r).pretty.splitOn ".").getLast!}"
  | .var i => s!"v{i}"
  | .ptr r o => s!"p{r}[{o}]"
  | .load r o n => s!"M{r}[{o}]:{n}"
  | .bin o w a b => s!"({lS a} {bN o}{wN w} {lS b})"
  | .un o w a => s!"{((repr o).pretty.splitOn ".").getLast!}{wN w}({lS a})"
  | .ite c a b => s!"ite({lB c}, {lS a}, {lS b})"
  | s => s!"?{(repr s).pretty}"
meta partial def lB : SBool → String
  | .lit b => s!"{b}"
  | .not b => s!"!{lB b}"
  | .and a b => s!"({lB a} && {lB b})"
  | .or a b => s!"({lB a} || {lB b})"
  | .cmp o w a b => s!"{((repr o).pretty.splitOn ".").getLast!}{wN w}({lS a}, {lS b})"
  | _ => "BOOL?"
end

meta def go : IO Unit := do
  let mut out := ""
  for (nm, A) in [("n22", n22), ("pk", pk), ("r18", r18), ("st", st), ("c304", c304), ("c348", c348), ("c360", c360), ("c65", c65)] do
    match run code jt cuts A.i A.S with
    | none => out := out ++ s!"{nm} FAILED\n"
    | some lv =>
      for (lf, i) in lv.zipIdx do
        let stp := match lf.stop with | .at t => s!"at {t}" | .call l t => s!"call {l.take 30} {t}" | .ret _ => "ret" | _ => "other"
        out := out ++ s!"{nm} L{i} {stp}: " ++ "; ".intercalate (lf.conds.map fun c => s!"{lB c.1}={c.2}") ++ "\n"
  IO.FS.writeFile "/home/devops/prover-fv/tmp/fw/conds.txt" out

#eval go
end ProverAsm.Bus.X64.FoldWindow
