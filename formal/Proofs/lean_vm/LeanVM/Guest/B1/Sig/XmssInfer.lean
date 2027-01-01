/-
  LeanVM.Guest.B1.Sig.XmssInfer

  The link's map inference (`LeanVM.Guest.Ref.infer`) on arrays, for a body of many values.
-/

module

public import LeanVM.Guest.Ref.Link

/-!
# The map, inferred on arrays

`inferA` is `LeanVM.Guest.Ref.infer`'s walk (`Acc`) with the entries in an array, so that reading
and giving a value's entry costs a step, not a walk of the entries after it: `main_loop3`'s
`verify_lean_xmss` has about `10^5` values, which `infer`'s lists make quadratic. One choice
differs: a fresh value defined and copied at once into another fresh value (a `match` arm's
constant into the cell every arm writes) owns no name, so that the copy's target owns the name
the arm's `Cmd.eq` gives it. Nothing here is trusted: the kernel checks the map it writes, and a
wrong entry can only make a check fail.
-/

namespace LeanVM.Guest.Ref

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core

public section

variable {X : Type} [DecidableEq X] [Coded X]

/-- The map being inferred: the entries by value, and the bit set of the names owned. -/
structure AccA (X : Type) where
  ent : Array (Option (Tm X × Bool))
  used : Nat
  /-- Copies `d = s` of a value no entry yet covers into a value no entry covers: the name a
  command gives `d` is also `s`'s. -/
  pend : List (Nat × Nat) := []

/-- The entry of a value so far. -/
def AccA.entry (a : AccA X) (k : Nat) : Option (Tm X × Bool) := (a.ent[k]?).getD none

/-- The term of a value so far. -/
def AccA.h (a : AccA X) (d : V) : Tm X := ((a.entry d.idx).map Prod.fst).getD (.const 0)

/-- Give `d` the entry `e` unless it has one. -/
def AccA.give (a : AccA X) (d : V) (e : Tm X × Bool) (used : Nat) : AccA X :=
  if (a.entry d.idx).isSome then a
  else
    let ent := if d.idx < a.ent.size then a.ent else a.ent ++ Array.replicate (d.idx + 1 - a.ent.size) none
    { a with ent := ent.set! d.idx (some e), used := used }

def AccA.name (a : AccA X) (d : V) (t : Tm X) : AccA X :=
  match t with
  | .v x => if a.used.testBit (Coded.code x) then a.give d (t, false) a.used
      else
        match a.pend.find? (·.1 == d.idx) with
        | some (_, s) =>
            let a := { a with pend := a.pend.filter (·.1 != d.idx) }
            (a.give ⟨d.path, d.tag, s⟩ (t, true) (a.used ||| 1 <<< Coded.code x)).give d (t, false)
              (a.used ||| 1 <<< Coded.code x)
        | none => a.give d (t, true) (a.used ||| 1 <<< Coded.code x)
  | _ => a.give d (t, false) a.used

def AccA.names (a : AccA X) : List V → List (Tm X) → AccA X
  | d :: ds, t :: ts => (a.name d t).names ds ts
  | _, _ => a

/-- `d` has an entry: a value given one, which the parameters' entries, however high, do not
make of the values below them. -/
def AccA.seen (a : AccA X) (d : V) : Bool := (a.entry d.idx).isSome

def AccA.assign (a : AccA X) (d : V) (t : Tm X) (rs : List (Cmd X)) : AccA X × List (Cmd X) :=
  if a.seen d then
    match rs with
    | .eq _ _ :: rs' => if (a.h d).eqbS t then (a, rs) else (a, rs')
    | rs => (a, rs)
  else
    match rs with
    | .eq (.v x) t' :: rs' =>
        if t'.eqbS t && !a.used.testBit (Coded.code x) then
          (a.give d (.v x, true) (a.used ||| 1 <<< Coded.code x), rs')
        else (a.give d (t, false) a.used, rs)
    | rs => (a.give d (t, false) a.used, rs)

/-- Whether the next command is an `eq`. -/
def isEqCmd : List (Cmd X) → Bool
  | .eq .. :: _ => true
  | _ => false

/-- The value a definition (`SET`, `XOR`, `MUL`, a copy) defines. -/
def defOf : Atom → Option V
  | .const d _ | .copy d _ | .add d _ _ | .mul d _ _ => some d
  | _ => none

/-- The term a definition gives its value. -/
def AccA.termOf (a : AccA X) (x : Atom) : Tm X :=
  match x with
  | .const _ c => .const c
  | .copy _ s => a.h s
  | .add _ y z => .add (a.h y) (a.h z)
  | .mul _ y z => .mul (a.h y) (a.h z)
  | _ => .const 0

def AccA.atom (a : AccA X) : Atom → List (Cmd X) → AccA X × List (Cmd X)
  | .const d c, rs => a.assign d (.const c) rs
  | .copy d s, rs =>
      if !a.seen s && !a.seen d && !isEqCmd rs then ({ a with pend := (d.idx, s.idx) :: a.pend }, rs)
      else a.assign d (a.h s) rs
  | .add d x y, rs => a.assign d (.add (a.h x) (a.h y)) rs
  | .mul d x y, rs => a.assign d (.mul (a.h x) (a.h y)) rs
  | .load d _ _, .load td _ _ :: rs => (a.name d td, rs)
  | .touch t p, .load td tp _ :: rs => ((a.name t td).name p tp, rs)
  | .keccak _ [o0, o1] _, .hash2 _ _ _ _ t0 t1 :: rs => ((a.name o0 t0).name o1 t1, rs)
  | .keccak ins outs _, .keccak tins touts _ :: rs => ((a.names ins tins).names outs touts, rs)
  | .assertEq x y, .eq tx ty :: rs => (a.names [x, y] [tx, ty], rs)
  | .rangeCheck x y t1 t2 k, .range tx ty tt1 tt2 tk :: rs =>
      (a.names [x, y, t1, t2, k] [tx, ty, tt1, tt2, tk], rs)
  | .assertInK x y, .inK tx ty :: rs => (a.names [x, y] [tx, ty], rs)
  | _, rs => (a, rs)

mutual
partial def AccA.stmt (a : AccA X) : Stmt → List (Cmd X) → AccA X × List (Cmd X)
  | .atom x, rs => a.atom x rs
  | .ite _ z n, .ifNz _ rz rn :: rs => ((AccA.stmts (AccA.stmts a z rz).1 n rn).1, rs)
  | .match_ _ arms, .match_ _ rarms :: rs => (AccA.arms a arms rarms, rs)
  | .call _ args rets, .call _ _ targs trets :: rs => (a.names (args ++ rets) (targs ++ trets), rs)
  | .callIf _ _ args, .ifNz _ _ [.call _ _ targs _] :: rs => (a.names args targs, rs)
  | .dispatch _ _ args rets, .match_ _ ([.call _ _ targs trets] :: _) :: rs =>
      (a.names (args ++ rets) (targs ++ trets), rs)
  | _, rs => (a, rs)

partial def AccA.stmts (a : AccA X) : List Stmt → List (Cmd X) → AccA X × List (Cmd X)
  | [], rs => (a, rs)
  | s :: ss, rs =>
      let (a, rs) := match s, ss with
        | .atom x, .atom (.copy d' src) :: _ =>
            match defOf x with
            | some d => if d == src && !a.seen d && !a.seen d' then (a.give d (a.termOf x, false) a.used, rs)
                else AccA.stmt a s rs
            | none => AccA.stmt a s rs
        | _, _ => AccA.stmt a s rs
      AccA.stmts a ss rs

partial def AccA.arms (a : AccA X) : List (List Stmt) → List (List (Cmd X)) → AccA X
  | b :: bs, r :: rs => AccA.arms (AccA.stmts a b r).1 bs rs
  | _, _ => a
end

/-- `infer` on arrays. -/
def inferA (f : Fn) (r : Func X) : Map X :=
  let a := ((⟨#[], 0, []⟩ : AccA X).names f.params (r.params.map .v)).stmts f.body r.body
  Map.ofList (a.1.ent.toList.map (·.getD (.const 0, false)))

/-! ## The check on arrays

`Map.stmts`' walk with the entries read from an array, for elaboration-time use (the cuts' known
values, the debugging of a reference function): `Map.e` is the kernel's form, which compiled code
evaluates in time linear in the value's chunk number. -/

/-- A map's entries as an array. -/
def Map.arr (m : Map X) : Array (Tm X × Bool) := m.ent.toArray

section
variable (A : Array (Tm X × Bool))

def eA (k : Nat) : Tm X × Bool := A.getD k (.const 0, false)
def hA (d : V) : Tm X := (eA A d.idx).1

def useA (K : Nat) (d : V) : Option Nat :=
  if isN d then
    if K.testBit d.idx then some K
    else match eA A d.idx with
      | (.v _, true) => some (K ||| 1 <<< d.idx)
      | _ => none
  else none

def usesA (K : Nat) : List V → Option Nat
  | [] => some K
  | d :: ds => (useA A K d).bind fun K => usesA K ds

def defineA (K : Nat) (d : V) (t : Tm X) : Option Nat :=
  if isN d && (hA A d).eqbS t then some (K ||| 1 <<< d.idx) else none

def assignA (K : Nat) (d : V) (t : Tm X) (rs : List (Cmd X)) : Option (Nat × List (Cmd X)) :=
  match defineA A K d t, rs with
  | some K, rs => some (K, rs)
  | none, .eq a t' :: rs => (useA A K d).bind fun K =>
      if (hA A d).eqbS a && t.eqbS t' then some (K, rs) else none
  | none, _ => none

def answerA (K : Nat) : List V → List (Tm X) → List (Cmd X) → Option (Nat × List (Cmd X))
  | [], [], rs => some (K, rs)
  | d :: ds, t :: ts, rs => (useA A K d).bind fun K => if (hA A d).eqbS t then answerA K ds ts rs else none
  | _, _, _ => none

def atomA (K : Nat) : Atom → List (Cmd X) → Option (Nat × List (Cmd X))
  | .const d c, rs => assignA A K d (.const c) rs
  | .copy d s, rs => (useA A K s).bind fun K => assignA A K d (hA A s) rs
  | .add d a b, rs => (useA A K a).bind fun K => (useA A K b).bind fun K =>
      assignA A K d (.add (hA A a) (hA A b)) rs
  | .mul d a b, rs => (useA A K a).bind fun K => (useA A K b).bind fun K =>
      assignA A K d (.mul (hA A a) (hA A b)) rs
  | .load d p off, .load td tp off' :: rs => if off == off' then answerA A K [p, d] [tp, td] rs else none
  | .touch t p, .load td tp off :: rs => if off == 0 then answerA A K [p, t] [tp, td] rs else none
  | .keccak ins [o0, o1] flags, .hash2 l0 l1 r0 r1 t0 t1 :: rs =>
      if flags == hash2Flags then
        answerA A K (ins ++ [o0, o1]) ([l0, l1, r0, r1] ++ pad64 ++ [t0, t1]) rs
      else none
  | .keccak ins outs flags, .keccak tins touts flags' :: rs =>
      if ins.length == tins.length && flags == flags' then
        answerA A K (ins ++ outs) (tins ++ touts) rs
      else none
  | .assertEq a b, .eq ta tb :: rs => answerA A K [a, b] [ta, tb] rs
  | .rangeCheck x y t1 t2 k, .range tx ty tt1 tt2 tk :: rs =>
      answerA A K [x, y, t1, t2, k] [tx, ty, tt1, tt2, tk] rs
  | .assertInK a b, .inK ta tb :: rs => answerA A K [a, b] [ta, tb] rs
  | .hint _, rs => some (K, rs)
  | _, _ => none

def dispArmsA (K : Nat) (args rets : List V) : List FnId → List (List (Cmd X)) → Bool
  | [], [] => true
  | f :: fs, [.call f' _ targs trets] :: as =>
      f == f' && args.length == targs.length &&
        (answerA A K (args ++ rets) (targs ++ trets) []).isSome && dispArmsA K args rets fs as
  | _, _ => false

mutual
partial def stmtA (K : Nat) : Stmt → List (Cmd X) → Option (Nat × List (Cmd X))
  | .atom a, rs => atomA A K a rs
  | .ite c z n, .ifNz tc rz rn :: rs => (useA A K c).bind fun K =>
      if (hA A c).eqbS tc then
        match stmtsA K z rz, stmtsA K n rn with
        | some (_, []), some (_, []) => some (K, rs)
        | _, _ => none
      else none
  | .match_ x arms, .match_ tc rarms :: rs => (useA A K x).bind fun K =>
      if (hA A x).eqbS tc && armsA K arms rarms then some (K, rs) else none
  | .call f args rets, .call f' _ targs trets :: rs =>
      if f == f' && args.length == targs.length then answerA A K (args ++ rets) (targs ++ trets) rs
      else none
  | .callIf c f args, .ifNz tc [] [.call f' _ targs []] :: rs => (useA A K c).bind fun K =>
      if (hA A c).eqbS tc && f == f' then answerA A K args targs rs else none
  | .dispatch x fs args rets, .match_ tc rarms :: rs => (useA A K x).bind fun K =>
      if (hA A x).eqbS tc && dispArmsA A K args rets fs rarms then some (K, rs) else none
  | _, _ => none

partial def stmtsA (K : Nat) : List Stmt → List (Cmd X) → Option (Nat × List (Cmd X))
  | [], rs => some (K, rs)
  | s :: ss, rs => (stmtA K s rs).bind fun p => stmtsA p.1 ss p.2

partial def armsA (K : Nat) : List (List Stmt) → List (List (Cmd X)) → Bool
  | [], [] => true
  | a :: as, r :: rs => (match stmtsA K a r with | some (_, []) => true | _ => false) && armsA K as rs
  | _, _ => false
end
end

end
end LeanVM.Guest.Ref
