/-
  LeanVM.Cli.ReadCore

  The core IR's data read back from its elaborated terms, for compiled code. No proof imports it.
-/

module

public import Lean.Environment
public import LeanVM.Core
public import LeanVM.Core.Renumber
public import LeanVM.Core.Word

/-!
# Reading the core IR's terms

`fn` gives the core function a definition of `Guest/Pack` is, from the environment of its `.olean`: the definitions
are noncomputable.
-/

namespace LeanVM.Cli.ReadCore

open Lean LeanVM.Parameters LeanVM.Core

@[expose] public section

/-- Reading a term back, its constants unfolded to their definitions. -/
abbrev R := ReaderT Environment (Except String)

def bad {α : Type} (what : String) (e : Expr) : R α :=
  throw s!"not {what}: {e.dbgToString.take 200}"

partial def unfold (e : Expr) : R Expr := do
  let e := e.consumeMData
  if let .const n _ := e then
    if let some (.defnInfo d) := (← read).find? n then return ← unfold d.value
  return e

def nat (e : Expr) : R Nat := do
  match (← unfold e) with
  | .lit (.natVal n) => return n
  | e@(.app ..) => match e.getAppFnArgs with
    | (``OfNat.ofNat, #[_, .lit (.natVal n), _]) => return n
    | _ => bad "a numeral" e
  | e => bad "a numeral" e

def str (e : Expr) : R String := do
  match (← unfold e) with
  | .lit (.strVal s) => return s
  | e => bad "a string" e

partial def list {α : Type} (f : Expr → R α) (e : Expr) : R (List α) := do
  let e ← unfold e
  match e.getAppFnArgs with
  | (``List.nil, #[_]) => return []
  | (``List.cons, #[_, h, t]) => return (← f h) :: (← list f t)
  | (``HAppend.hAppend, #[_, _, _, _, a, b]) => return (← list f a) ++ (← list f b)
  | (``LeanVM.Core.flatR, #[_, cs]) => return (← list (list f) cs).flatten
  | _ => bad "a list" e

def app (e : Expr) : R (Name × Array Expr) := do
  return (← unfold e).getAppFnArgs

def seg (e : Expr) : R Seg := do
  match ← app e with
  | (``Seg.s, #[i]) => return .s (← nat i)
  | (``Seg.u, #[j]) => return .u (← nat j)
  | (``Seg.t, #[]) => return .t
  | (``Seg.e, #[]) => return .e
  | (``Seg.a, #[j]) => return .a (← nat j)
  | (``Seg.i, #[f, k]) => return .i (← str f) (← nat k)
  | _ => bad "a step" e

def val (e : Expr) : R V := do
  match ← app e with
  | (``V.mk, #[p, t, i]) => return ⟨← list seg p, ← nat t, ← nat i⟩
  | (``V.n, #[i]) => return .n (← nat i)
  | _ => bad "a value" e

def word' (e : Expr) : R E := do
  match e.consumeMData.getAppFnArgs with
  | (``word, #[a, b, c]) => return word (← nat a) (← nat b) (← nat c)
  | _ => bad "a word" e

def vals (e : Expr) : R (List V) := list val e

def bool (e : Expr) : R Bool := do
  match ← app e with
  | (``Bool.true, #[]) => return true
  | (``Bool.false, #[]) => return false
  | _ => bad "a Bool" e

def option {α : Type} (f : Expr → R α) (e : Expr) : R (Option α) := do
  match ← app e with
  | (``Option.none, #[_]) => return none
  | (``Option.some, #[_, a]) => return some (← f a)
  | _ => bad "an Option" e

/-- An index below `5`, of a packed layout or a cut. -/
def fin5 (e : Expr) : R (Fin 5) := do
  let k ← match ← app e with
    | (``Fin.mk, #[_, k, _]) => nat k
    | _ => nat e
  if h : k < 5 then return ⟨k, h⟩ else bad "an index below 5" e

/-- A layout, by its name, which is not unfolded: it is defined as a row's number. -/
def keccakLayout (e : Expr) : R LeanVM.Semantics.KeccakLayout := do
  match e.consumeMData.getAppFnArgs with
  | (``LeanVM.Semantics.KeccakLayout.even, #[]) => return .even
  | (``LeanVM.Semantics.KeccakLayout.odd, #[]) => return .odd
  | (``LeanVM.Semantics.KeccakLayout.head, #[]) => return .head
  | (``LeanVM.Semantics.KeccakLayout.packed, #[p]) => return .packed (← fin5 p)
  | _ => bad "a layout of KECCAK's message words" e

def keccakOutLayout (e : Expr) : R LeanVM.Semantics.KeccakOutLayout := do
  match e.consumeMData.getAppFnArgs with
  | (``LeanVM.Semantics.KeccakOutLayout.even, #[]) => return .even
  | (``LeanVM.Semantics.KeccakOutLayout.odd, #[]) => return .odd
  | (``LeanVM.Semantics.KeccakOutLayout.packed, #[p]) => return .packed (← fin5 p)
  | _ => bad "an output layout of KECCAK" e

/-- A write mode, by its name, as a layout. -/
def keccakWrite (e : Expr) : R LeanVM.Semantics.KeccakWrite := do
  match e.consumeMData.getAppFnArgs with
  | (``LeanVM.Semantics.KeccakWrite.state, #[l]) => return .state (← keccakOutLayout l)
  | (``LeanVM.Semantics.KeccakWrite.two, #[]) => return .two
  | (``LeanVM.Semantics.KeccakWrite.value, #[]) => return .value
  | (``LeanVM.Semantics.KeccakWrite.cut, #[p]) => return .cut (← fin5 p)
  | _ => bad "a write mode of KECCAK" e

def keccakFlags (e : Expr) : R LeanVM.Semantics.KeccakFlags := do
  match ← app e with
  | (``LeanVM.Semantics.KeccakFlags.mk, #[r, w]) => return ⟨← keccakLayout r, ← keccakWrite w⟩
  | _ => bad "KECCAK flags" e

def dest (e : Expr) : R Dest := do
  match ← app e with
  | (``Dest.stack, #[cs]) => return .stack (← vals cs)
  | (``Dest.heap, #[p, o, l]) => return .heap (← val p) (← nat o) (← nat l)
  | _ => bad "a destination" e

def hint (e : Expr) : R Hint := do
  match ← app e with
  | (``Hint.witness, #[s, d]) => return .witness (← str s) (← dest d)
  | (``Hint.bits, #[v, s, n, d]) => return .bits (← val v) (← nat s) (← nat n) (← dest d)
  | (``Hint.bitsExp, #[v, n, d]) => return .bitsExp (← val v) (← nat n) (← dest d)
  | (``Hint.digitsExp, #[v, n, k, b, s, c, d]) =>
      return .digitsExp (← val v) (← nat n) (← nat k) (← nat b) (← nat s) (← option val c) (← dest d)
  | (``Hint.windowsExp, #[v, s, w, k, d]) =>
      return .windowsExp (← val v) (← nat s) (← nat w) (← nat k) (← dest d)
  | (``Hint.limbs, #[v, d]) => return .limbs (← val v) (← vals d)
  | (``Hint.log2Ceil, #[b, n, f, d]) => return .log2Ceil (← dest b) (← nat n) (← nat f) (← val d)
  | (``Hint.inverse, #[x, d]) => return .inverse (← val x) (← val d)
  | (``Hint.alloc, #[d, n]) => return .alloc (← val d) (← nat n)
  | (``Hint.allocDyn, #[d, s]) => return .allocDyn (← val d) (← val s)
  | _ => bad "a hint" e

def atom (e : Expr) : R Atom := do
  match ← app e with
  | (``Atom.const, #[d, c]) => return .const (← val d) (← word' c)
  | (``Atom.add, #[d, a, b]) => return .add (← val d) (← val a) (← val b)
  | (``Atom.mul, #[d, a, b]) => return .mul (← val d) (← val a) (← val b)
  | (``Atom.copy, #[d, s]) => return .copy (← val d) (← val s)
  | (``Atom.load, #[d, p, o]) => return .load (← val d) (← val p) (← nat o)
  | (``Atom.assertEq, #[a, b]) => return .assertEq (← val a) (← val b)
  | (``Atom.assertNe, #[x, i, p]) => return .assertNe (← val x) (← val i) (← val p)
  | (``Atom.rangeCheck, #[x, y, t1, t2, k]) =>
      return .rangeCheck (← val x) (← val y) (← val t1) (← val t2) (← val k)
  | (``Atom.assertInK, #[a, b]) => return .assertInK (← val a) (← val b)
  | (``Atom.keccak, #[ins, outs, f]) =>
      return .keccak (← vals ins) (← vals outs) (← keccakFlags f)
  | (``Atom.frameAddr, #[p, r]) => return .frameAddr (← val p) (← vals r)
  | (``Atom.hint, #[h]) => return .hint (← hint h)
  | (``Atom.touch, #[t, p]) => return .touch (← val t) (← val p)
  | _ => bad "an atom" e

partial def stmt (e : Expr) : R Stmt := do
  match ← app e with
  | (``Stmt.atom, #[a]) => return .atom (← atom a)
  | (``Stmt.ite, #[c, z, n]) => return .ite (← val c) (← list stmt z) (← list stmt n)
  | (``Stmt.match_, #[x, as]) => return .match_ (← val x) (← list (list stmt) as)
  | (``Stmt.call, #[f, a, r]) => return .call (← nat f) (← vals a) (← vals r)
  | (``Stmt.callIf, #[c, f, a]) => return .callIf (← val c) (← nat f) (← vals a)
  | (``Stmt.dispatch, #[x, fs, a, r]) =>
      return .dispatch (← val x) (← list nat fs) (← vals a) (← vals r)
  | (``Stmt.ret, #[vs]) => return .ret (← vals vs)
  | _ => bad "a statement" e

def fn (e : Expr) : R Fn := do
  match ← app e with
  | (``Fn.mk, #[i, ps, b]) => return ⟨← nat i, ← vals ps, ← list stmt b⟩
  | _ => bad "a function" e

end
end LeanVM.Cli.ReadCore
