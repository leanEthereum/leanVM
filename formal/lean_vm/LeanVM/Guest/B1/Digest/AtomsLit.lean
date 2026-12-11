/-
  LeanVM.Guest.B1.Digest.AtomsLit

  `loop_atoms% s`: the atoms of the loop helper of stable name `s`, as a list literal;
  `atom_idx% s`: their index (`atomIdx`), as a trie literal.
-/

module

public meta import LeanVM.Guest.Ref.Elab
public meta import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Core
import LeanVM.Guest.ExecCore
public import LeanVM.Guest.Ref.Elab
public import LeanVM.Guest.CoreRef

/-!
# A loop helper's atoms, as a literal

A loop helper's body is its atoms, its conditional call and `ret []` (`splitLoop`). The kernel
reaches its atoms through the core data's appended chunks and `splitLoop`, a step of a structural
recursion each, again in every declaration that reads them. `loop_atoms% s` writes them out at
elaboration, as one list of the core data's own atom terms, read off the definition (the generated
lists, appends and the definitions they name, `Ref.Elab.decList`). Nothing here is trusted: a
module states `loopAtoms (coreProgram.getD (idx% s) default)` equal to it once, by `kernel_rfl`,
and the later checks read the literal. `atom_idx% s` writes out the index of those atoms by their keys
(`AtomIdx.lean`), the trie the kernel would build, which a module states equal to `atomIdx` of the
atoms once, by `kernel_rfl`.
-/

public meta section

namespace LeanVM.Guest.B1.Digest

open Lean Elab Term Meta LeanVM.Guest.Core

/-- The atoms of the loop helper of stable name `s`: its body but the last two statements. -/
def loopAtomsE (s : Ident) : TermElabM Expr := do
  let .const c _ ← CoreRef.valueOf `F s | throwErrorAt s "{s.getId} is not a generated function"
  let some v := (← getEnv).find? c |>.bind (·.value?) | throwErrorAt s "no value of {c}"
  let (``Fn.mk, #[_, _, b]) := v.getAppFnArgs | throwErrorAt s "{c} is not a `Fn.mk`"
  let es ← Ref.Elab.decList pure b
  unless es.length ≥ 2 do throwErrorAt s "{c}: not a loop helper"
  let as ← (es.take (es.length - 2)).mapM fun e => match e.getAppFnArgs with
    | (``Stmt.atom, #[a]) => pure a
    | _ => throwErrorAt s "{c}: not an atom: {e}"
  return Ref.Elab.listE (mkConst ``Atom) as

/-- `loop_atoms% s`: the atoms of the loop helper of stable name `s`, a list literal. -/
elab:max "loop_atoms% " s:ident : term => loopAtomsE s

/-- The index of a value term `.n i`. -/
def vIdxE (v : Expr) : Option Nat :=
  let n := match v.getAppFnArgs with
    | (``V.n, #[n]) => some n
    | (``V.mk, #[_, _, n]) => some n
    | _ => none
  n.bind fun n => n.rawNatLit? <|> n.nat?

/-- An atom term's key (`searchKey`): `none` for an atom no search reads, an error for a form not
read here. -/
def searchKeyE (a : Expr) : MetaM (Option Nat) := do
  let args := a.getAppArgs
  let some c := a.getAppFn.constName? | throwError "atom_idx%: not an atom: {a}"
  let key (v : Expr) : MetaM (Option Nat) := match vIdxE v with
    | some k => pure (some k)
    | none => throwError "atom_idx%: not a value: {v}"
  if c == ``Atom.const || c == ``Atom.add || c == ``Atom.mul || c == ``Atom.copy ||
      c == ``Atom.load || c == ``Atom.rangeCheck then key args[0]!
  else if c == ``Atom.keccak then
    match args[1]!.getAppFnArgs with
    | (``List.cons, #[_, h, _]) => key h
    | _ => pure none
  else pure none

/-- The trie of the buckets `bs` (key, atoms): a node where a key ends or a path passes, as
`Exec.Trie.set` makes it. -/
partial def trieE (bs : List (Nat × List Expr)) : Expr :=
  let ty := mkApp (mkConst ``List [.zero]) (mkConst ``Atom)
  if bs.isEmpty then mkApp (mkConst ``Exec.Trie.nil) ty else
  let v := match bs.find? (·.1 == 0) with
    | some (_, as) => mkApp2 (mkConst ``Option.some [.zero]) ty (Ref.Elab.listE (mkConst ``Atom) as)
    | none => mkApp (mkConst ``Option.none [.zero]) ty
  let rest := bs.filter (·.1 != 0)
  let l := rest.filterMap fun (k, as) => if (k - 1) % 2 == 0 then some ((k - 1) / 2, as) else none
  let r := rest.filterMap fun (k, as) => if (k - 1) % 2 == 1 then some ((k - 1) / 2, as) else none
  mkApp4 (mkConst ``Exec.Trie.node) ty v (trieE l) (trieE r)

/-- `atom_idx% s`: the index of the atoms of loop helper `s` (a stable name), a trie literal. -/
elab:max "atom_idx% " s:ident : term => do
  let l ← loopAtomsE s
  let as ← Ref.Elab.decList pure l
  let mut bs : Std.HashMap Nat (Array Expr) := {}
  for a in as do
    if let some k ← searchKeyE a then
      bs := bs.insert k ((bs.getD k #[]).push a)
  return trieE (bs.toList.map fun (k, xs) => (k, xs.toList))

end LeanVM.Guest.B1.Digest
