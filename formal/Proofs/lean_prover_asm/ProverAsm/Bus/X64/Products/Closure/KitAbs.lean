module

public import Elf.X64.Sym.Cfg.Cut2
public import ProverAsm.Bus.X64.Products.Closure.KitFacts
public meta import Lean.Elab.Command
meta import Lean.Elab.Deriving.ToExpr

/-!
# The closures' kit: a cut from a walk's leaf

A field kernel runs hundreds of instructions between two cuts, and its cuts hold dozens of vectors:
rather than write each cut's template, `absCut` builds it from the leaf of the walk that reaches it.
Every value the template may hold as it is (`simpleS`: ghosts, pointers, literals, and XORs and
carry-less products of those, such as a message's partial sums) stays; every other value (a load,
a reduction) and every lane at the locations `force` (a product's unreduced coefficients, which the
next walk reduces) becomes a ghost, numbered from `fresh`, the same value the same ghost. The edge's
`σ` gives each new ghost its value in the leaf, so that `edgeOk2` holds of the leaf by
construction (each check still decided).

`deriveFacts` gives the new ghosts their facts (`Fact`): an accumulator's word by its place, an
unreduced product's word by its network, a limb by its leaves; the kept ghosts' facts carried. The
edge checks them (`factsOk`), so that the derivation is only an oracle. `lit_def` makes a cut, a
`σ` or facts a literal definition, so that a walk from it and its checks do not reduce the
derivation.
-/

namespace ProverAsm.Bus.X64.Products.Closure

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- A value a template holds as it is. -/
def simpleS : Sym → Bool
  | .var _ | .lit _ | .ptr _ _ | .label _ => true
  | .bin .xor .W64 a b | .bin .clmul .W64 a b | .bin .clmulhi .W64 a b => simpleS a && simpleS b
  | _ => false

/-- A location whose lanes become ghosts: a vector register, or a word of a region. -/
inductive Loc where
  | v (r : RegMm)
  | w (r off : Nat)
  deriving DecidableEq

/-- The next ghost and the ghosts given so far. -/
abbrev AbsSt := Nat × List (Nat × Sym)

/-- The ghost of `s`: the one already given, or the next. -/
def ghostS (st : AbsSt) (s : Sym) : Sym × AbsSt :=
  match st.2.find? (·.2 == s) with
  | some p => (.var p.1, st)
  | none => (.var st.1, (st.1 + 1, st.2 ++ [(st.1, s)]))

/-- `s` as the template holds it. -/
def absS (force : Bool) (st : AbsSt) (s : Sym) : Sym × AbsSt :=
  if !force && simpleS s then (s, st) else ghostS st s

/-- The newest write of each word. -/
def newest (ws : List Write) : List Write :=
  ws.foldl (fun acc w => if acc.any (fun v => v.r == w.r && v.off == w.off) then acc else acc ++ [w]) []

/-- A list's values, abstracted in order. -/
def absList (force : Bool) (st : AbsSt) : List Sym → List Sym × AbsSt
  | [] => ([], st)
  | s :: l =>
    let (s', st1) := absS force st s
    let (l', st2) := absList force st1 l
    (s' :: l', st2)

/-- The vector registers `keep` of a leaf, abstracted. -/
def absVregs (force : List Loc) (keep : List RegMm) (S : SState) (st : AbsSt) :
    List (RegMm × List Sym) × AbsSt :=
  keep.foldl (fun acc r => match S.vreg r with
    | some ls =>
      let (ls', st') := absList (force.contains (.v r)) acc.2 ls
      (acc.1 ++ [(r, ls')], st')
    | none => acc) ([], st)

/-- The words of a leaf in the regions `regs`, abstracted. -/
def absWords (force : List Loc) (regs : List Nat) (S : SState) (st : AbsSt) : List Write × AbsSt :=
  (newest (S.mem ++ S.known)).foldl (fun acc w =>
    if regs.contains w.r && w.n == 8 then
      let (v, st') := absS (force.contains (.w w.r w.off)) acc.2 w.v
      (acc.1 ++ [{ w with v := v }], st')
    else acc) ([], st)

/-- The general registers `keep` of a leaf, abstracted. -/
def absRegs (keep : List Reg64) (S : SState) (st : AbsSt) : List (Reg64 × Sym) × AbsSt :=
  keep.foldl (fun acc r => match S.reg r with
    | some s =>
      let (s', st') := absS false acc.2 s
      (acc.1 ++ [(r, s')], st')
    | none => acc) ([], st)

/-- **The cut at directive `i` from the leaf `S` of a walk from `A`**: `A`'s regions and frame, the
registers `regs` and `vregs` and the words of the regions `words` that the leaf knows, the
locations `force` and every value that is not `simpleS` ghosts from `fresh`; and the edge's `σ`. -/
def absCut (A : Cut2) (S : SState) (i : Nat) (regs : List Reg64) (vregs : List RegMm) (words : List Nat)
    (force : List Loc) (fresh : Nat) : Cut2 × List (Nat × Sym) :=
  let (rs, st1) := absRegs regs S (fresh, [])
  let (vs, st2) := absVregs force vregs S st1
  let (ws, st3) := absWords force words S st2
  ({ A with i := i, regs := rs, vregs := vs, words := ws }, st3.2)

/-- The ghosts a cut's values name. -/
def symVars : Sym → List Nat
  | .var j => [j]
  | .bin _ _ a b => symVars a ++ symVars b
  | .un _ _ a => symVars a
  | _ => []

/-- The ghosts a cut names. -/
def cutVars (B : Cut2) : List Nat :=
  (B.regs.flatMap fun p => symVars p.2) ++ (B.vregs.flatMap fun p => p.2.flatMap symVars) ++
    B.words.flatMap fun w => symVars w.v

/-- The facts of `B`'s ghosts: the source's kept, each new one by its value in `σ` (an accumulator's
word by its place `accAt`, a product's unreduced word among `prods`, a limb by its leaves). -/
def deriveFacts {A : Type} [DecidableEq A] (R : Arith A) (prods : List A) (F : List (Nat × Fact A))
    (σ : List (Nat × Sym)) (B : Cut2) (accAt : Nat → Nat → Option (Nat × Nat × Nat)) : List (Nat × Fact A) :=
  let vs := cutVars B
  let kept := F.filter fun q => vs.contains q.1 && (σ.lookup q.1).isNone
  let acc := B.words.filterMap fun w => match w.v, accAt w.r w.off with
    | .var j, some (k, c, q) => if (σ.lookup j).isSome then some (j, Fact.acc k c q) else none
    | _, _ => none
  let rest := σ.filterMap fun p =>
    if acc.any (·.1 == p.1) then none else
    let net := match termsD (leafOf R F) p.2 with
      | some l => prods.findSome? fun P => (List.range 3).findSome? fun m => (List.range 4).findSome? fun i =>
          [false, true].findSome? fun hi => match netOf R P m i hi with
            | some l' => if isZeroD (l ++ l') then some (Fact.net P m i hi) else none
            | none => none
      | none => none
    match net with
    | some f => some (p.1, f)
    | none => match opsD (leafOf R F) p.2 with
      | some (.at a m i :: l) =>
        let as := l.filterMap fun d => match d with
          | .at b m' i' => if m' == m && i' == i then some b else none
          | .word _ => none
        if as.length == l.length then some (p.1, Fact.lim (a :: as) m i) else none
      | _ => none
  kept ++ acc ++ rest

end

deriving instance Lean.ToExpr for Cut
deriving instance Lean.ToExpr for Cut2

public meta section

open Lean Elab Command

/-- Adds `name : T := v`, the value of `v` as a literal. -/
def addLitDef {T : Type} [ToExpr T] (name : Name) (v : T) : CommandElabM Unit := do
  let declName := (← getCurrNamespace) ++ name
  liftTermElabM do
    addDecl (.defnDecl (mkDefinitionValEx declName [] (toTypeExpr T) (toExpr v) .abbrev .safe []))
    compileDecls #[declName]

end

/-- `lit_def name : T := v`: the definition `name : T`, `v`'s value as a literal. -/
syntax (name := litDef) "lit_def " ident " : " term " := " term : command

open Lean in
macro_rules
  | `(lit_def $n : $T := $t) =>
    `(#eval show Lean.Elab.Command.CommandElabM Unit from
        ProverAsm.Bus.X64.Products.Closure.addLitDef (T := $T) $(quote n.getId) ($t))

@[expose] public section

end

end ProverAsm.Bus.X64.Products.Closure
