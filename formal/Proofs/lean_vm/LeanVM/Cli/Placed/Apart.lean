import LeanVM.Cli.Placed.Sound

/-!
# The temporaries' cells and the calling convention's

`Compiler/Complete/ApartN.lean` walks the placed body and the core once each, with three numbers written here.
-/

open LeanVM.Semantics LeanVM.Core LeanVM.Compiler LeanVM.Guest.Compiled.GuestInput LeanVM.Cli

namespace GuestPlaced

/-! ## The temporaries' cells and the calling convention's -/

mutual
/-- The temporaries, and the values of the frame runs. -/
partial def apartS (a : Array V × Array V) : Stmt → Array V × Array V
  | .atom (.rangeCheck _ _ x y _) => ((a.1.push x).push y, a.2)
  | .atom (.touch x _) => (a.1.push x, a.2)
  | .atom (.frameAddr _ r) => (a.1, a.2 ++ r)
  | .ite _ z n => apartL (apartL a z) n
  | .match_ _ as => as.foldl apartL a
  | _ => a
partial def apartL (a : Array V × Array V) (b : List Stmt) : Array V × Array V := b.foldl apartS a
end

/-- The numbers `T`, `P` and `I` of a function (`Compiler/Complete/ApartN.lean`). -/
def apartNums (f : FnData) : Nat × Nat × Nat := Id.run do
  let cell (v : V) : Option Nat := match f.pf.locs[v]? with | some (.cell c) => some c | _ => none
  let (ts, rs) := apartL (#[], #[]) f.tf.core.body
  let T := ts.foldl (fun m t => match cell t with | some c => m ||| 1 <<< c | none => m) 0
  let P := (blockOps f.pf.fn.body 0).foldl (fun m o => match o with
    | .deref p 0 d .cell => if T.testBit d then m ||| 1 <<< p else m
    | _ => m) 0
  let mut seen : Std.HashMap Nat Nat := {}
  let mut I := 0
  for v in rs do
    if let some c := cell v then
      unless seen.contains c do
        seen := seen.insert c v.idx
        I := I + v.idx <<< (32 * c)
  return (T, P, I)

/-- The cells of `T` a run of placed statements names. -/
def metOps (T : Nat) (b : List PStmt) : Nat :=
  (blockOps b 0).foldl (fun m o => match o with
    | .deref _ 0 d .cell => if T.testBit d then m ||| 1 <<< d else m
    | _ => m) 0

mutual
/-- How many values a core statement names, about. -/
partial def namesS : Stmt → Nat
  | .ite _ z n => 1 + namesL z + namesL n
  | .match_ _ as => 1 + (as.map namesL).sum
  | .atom (.keccak i o _) => i.length + o.length
  | .atom _ => 3
  | .call _ a r | .dispatch _ _ a r => a.length + r.length
  | .callIf _ _ a => a.length
  | .ret a => a.length
partial def namesL (b : List Stmt) : Nat := b.foldl (fun n s => n + namesS s) 0
end

/-- The checks of the runs `cs` of a body and the term that joins them: `walk l` is the walk of the list `l`, `met` the
cells of `T` a run names, `lem` the lemmas' prefix and arguments. -/
def cutThms {α : Type} (name walk body : String) (lem : String × String) (T : Nat) (met : List α → Nat)
    (cs : List (Nat × List α)) :
    String × String := Id.run do
  let mut out := ""
  let mut term := ""
  let mut M := 0
  for ((a, l), i) in cs.zipIdx do
    let M' := M ||| met l
    if i + 1 == cs.length then
      out := out ++ s!"kernel_rfl {name}_{i} : Apart.goes ({walk} (dropR {body} {a})) ({nhex M}) ({nhex T}) = true\n\n"
      term := term ++ s!"(Apart.{lem.1}_last {lem.2} {name}_{i}" ++ String.join (List.replicate (i + 1) ")")
    else
      out := out ++ s!"kernel_rfl {name}_{i} : \
        Apart.goes ({walk} (Apart.takeR (dropR {body} {a}) {l.length})) ({nhex M}) \
        ({nhex M'}) = true\n\n"
      term := term ++ s!"(Apart.{lem.1}_cut {lem.2} {name}_{i} "
    M := M'
  return (out, term)

/-- The temporaries apart and the layout, `ap{j} : Apart.Facts tf{j} pf{j}`: one check, or for a large function one for
each run of statements of the placed body and of the core's. -/
def apartText (f : FnData) : String :=
    let (cells, P, I) := apartNums f
    let T := s!"({nhex cells})"; let P := s!"({nhex P})"; let I := s!"({nhex I})"
    let j := f.j
    if f.size ≤ 50000 then
      s!"kernel_rfl ak{j} : Apart.apartB {T} {P} {I} tab{j} tf{j} body{j} = true\n\n" ++
      s!"theorem ap{j} : Apart.Facts tf{j} pf{j} := Apart.apartB_ok ak{j}\n\n"
    else
      let cell (v : V) : Nat := match f.pf.locs[v]? with | some (.cell c) => 1 <<< c | _ => 0
      let (o, ot) := cutThms s!"ao{j}" s!"Apart.opsW {T} {P}" s!"body{j}" ("ops", s!"(Apart.low_of ah{j})") cells
        (metOps cells)
        (cuts 50000 stmtSize f.pf.fn.body)
      let (c, ct) := cutThms s!"ac{j}" s!"Apart.coreW {T} {I} tab{j} (Apart.retAt tf{j}.core.params)"
        s!"tf{j}.core.body"
        ("core", s!"(Apart.low_of ah{j}) (Apart.retAt_ne _)") cells
        (fun b => (apartL (#[], #[]) b).1.foldl (fun m v => m ||| cell v) 0) (cuts 150000 namesS f.tf.core.body)
      s!"kernel_rfl ah{j} : Apart.headOk {T} tab{j} tf{j}.core.params (Apart.retAt tf{j}.core.params) tf{j}.rets = \
        true\n\n" ++
      o ++ c ++ s!"theorem ap{j} : Apart.Facts tf{j} pf{j} :=\n  Apart.facts_of ah{j} {ot}\n    {ct}\n\n"

end GuestPlaced
