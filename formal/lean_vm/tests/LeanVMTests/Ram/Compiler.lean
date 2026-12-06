import LeanVM.Ram.Rules.Data
import LeanVM.Ram.Rules.Nat
import LeanVM.Ram.Compiler

/-!
# Tests: the RAM compiler

The parts, in order:

* What the compiler emits on the RAM
* `ram_compile`
-/

/-!
## What the compiler emits on the RAM

By hand, the declarations `ram_compile` emits per function, on three small
functions: `f.costBody`, `f.costIdx`, `f.costDeps`; the price `f.price`, a Lean function
of the arguments (a function argument `g` brings its price `pg`); `f.price_eq`, its recurrence;
the branch equations; `f.costSpec`, the run at `f.price` from the rules.

* non-recursive (`double`): `f.price` is the folded sum of the rules' prices;
* recursive with `measure m` (`len`): `f.price` is `WellFounded.fix` on `m`, each recursive price
  guarded by `m y < m x` (true wherever the recursive call runs), `f.price_eq` by `fix_eq`, the
  spec by `RunsBody.induction`;
* a function argument (`twice`): the spec takes the argument's runs at its price `pg`
  (`RunsApp`), as a hypothesis on its closure `gv`.
-/

namespace LeanVMTests.Ram

open LeanVM.Ram.Lang (MachineValue MachineProgram Term Includes encodeValue)
open LeanVM.Ram

/-! ### Non-recursive -/

def double (n : ℕ) : ℕ := n + n

def double.costBody : Term := .primitive .add [.position 0, .position 0]
def double.costIdx : ℕ := 1
def double.costDeps : List (ℕ × Term) := [(double.costIdx, double.costBody)]

def double.price (n : ℕ) : ℕ := Price.op .add n n + Price.body

theorem double.costSpec (P : MachineProgram) (hP : Includes P double.costDeps) (n : ℕ) :
    RunsBody P double.costIdx [encodeValue n] (encodeValue (double n)) (double.price n) :=
  (RunsBody.intro (hP.get List.mem_cons_self) (Rule.natAdd (Rule.var rfl) (Rule.var rfl))).of_eq
    (by simp [double.price])

/-! ### Recursive -/

def len : List ℕ → ℕ
  | [] => 0
  | _ :: xs => len xs + 1

def len.costIdx : ℕ := 2
def len.costBody : Term :=
  .case (.position 0)
    [.literal (.nat 0), .primitive .add [.call len.costIdx [.position 1], .literal (.nat 1)]] [0, 2]
def len.costDeps : List (ℕ × Term) := [(len.costIdx, len.costBody)]

/-- The price, by `fix` on `List.length`: the recursive call's price guarded by its measure. -/
noncomputable def len.price : List ℕ → ℕ :=
  (invImage List.length Nat.lt_wfRel).wf.fix fun l pr ↦
    List.casesOn (motive := fun _ ↦ ℕ) l 0 (fun _ xs ↦
      (if h : xs.length < l.length then pr xs h else 0) + Price.call 1 +
        Price.op .add (len xs) 1 + Price.fields 2) + Price.case + Price.body

theorem len.price_eq (l : List ℕ) : len.price l =
    List.casesOn (motive := fun _ ↦ ℕ) l 0 (fun _ xs ↦
      (if xs.length < l.length then len.price xs else 0) + Price.call 1 +
        Price.op .add (len xs) 1 + Price.fields 2) + Price.case + Price.body := by
  rw [len.price, WellFounded.fix_eq]
  simp only [dite_eq_ite]

theorem len.price_nil : len.price [] = Price.case + Price.body := by
  rw [len.price_eq]; simp

theorem len.price_cons (x : ℕ) (xs : List ℕ) : len.price (x :: xs) =
    len.price xs + Price.call 1 + Price.op .add (len xs) 1 + Price.fields 2 + Price.case +
      Price.body := by
  rw [len.price_eq]; simp

theorem len.costSpec (P : MachineProgram) (hP : Includes P len.costDeps) :
    ∀ l, RunsBody P len.costIdx [encodeValue l] (encodeValue (len l)) (len.price l) := by
  refine RunsBody.induction List.length (fun l ↦ [encodeValue l]) (fun l ↦ encodeValue (len l))
    len.price fun l ih ↦ ?_
  have hb := hP.get List.mem_cons_self
  cases l with
  | nil =>
    exact (RunsBody.intro hb (Rule.caseList (l := ([] : List ℕ)) (e₁ := fun _ xs ↦ len xs + 1)
      (c₁ := fun _ _ ↦ 0) (Rule.var rfl) (fun _ ↦ Rule.natLit 0)
      (fun _ _ h ↦ nomatch h))).of_eq (by rw [len.price_nil]; simp)
  | cons x xs =>
    have hrec := Rule.natAdd (P := P)
      (env := [encodeValue x, encodeValue xs, encodeValue (x :: xs)])
      (Rule.call (RunsList.cons (Rule.var (i := 1) rfl) RunsList.nil) (ih xs (by simp)))
      (Rule.natLit 1)
    exact (RunsBody.intro hb (Rule.caseList (l := x :: xs) (e₀ := 0)
      (e₁ := fun _ ys ↦ len ys + 1)
      (c₀ := 0) (c₁ := fun _ _ ↦ len.price xs + Price.call 1 + Price.op .add (len xs) 1)
      (Rule.var rfl)
      (fun h ↦ nomatch h) (fun _ _ h ↦ by cases h; exact hrec.of_eq (by simp)))).of_eq
      (by rw [len.price_cons]; simp)

/-! ### A function argument -/

def twice (g : ℕ → ℕ) (n : ℕ) : ℕ := g (g n)

def twice.costIdx : ℕ := 3
def twice.costBody : Term :=
  .applyClosure (.position 0) [.applyClosure (.position 0) [.position 1]]
def twice.costDeps : List (ℕ × Term) := [(twice.costIdx, twice.costBody)]

/-- The price, `g`'s price `pg` a parameter. -/
def twice.price (g : ℕ → ℕ) (pg : ℕ → ℕ) (n : ℕ) : ℕ :=
  pg n + Price.apply 1 + pg (g n) + Price.apply 1 + Price.body

theorem twice.costSpec (P : MachineProgram) (hP : Includes P twice.costDeps) (g : ℕ → ℕ)
    (gv : MachineValue) (pg : ℕ → ℕ)
    (hg : ∀ a, RunsApp P gv [encodeValue a] (encodeValue (g a)) (pg a)) (n : ℕ) :
    RunsBody P twice.costIdx [gv, encodeValue n] (encodeValue (twice g n)) (twice.price g pg n) :=
  (RunsBody.intro (hP.get List.mem_cons_self)
    (Rule.applyClosure (Rule.rawVar rfl)
      (RunsList.cons (Rule.applyClosure (Rule.rawVar rfl) (RunsList.cons (Rule.var rfl)
        RunsList.nil) (hg n)) RunsList.nil) (hg (g n)))).of_eq
    (by simp [twice.price])

end LeanVMTests.Ram

/-!
## `ram_compile`

`ram_compile` reproduces the hand-written declarations above (`double`, `len`,
`twice`): the same code, prices and statements (`#same_as`, the names of `Gen` mapped to
`Shape`'s), and compiles a list function, a match on a structure, a recursive function with a
measure, an array function, library functions with function arguments, words, products in `K`,
and functions of a dictionary: recursive, calling each other, through pairs and branches, and
the fast extractor's and decoder's tables.
-/

namespace LeanVMTests.Ram.Gen

open Lean Meta Elab Command in

/-- `#same_as a b [s…] [t…]`: `a.s` and `b.s` have the same type and value, `a.t` and `b.t` the
same type (a hand-written price's value holds an auxiliary proof), the constants under `a`'s
namespace read under `b`'s. -/
elab "#same_as " a:ident b:ident "[" ss:ident,* "]" "[" ts:ident,* "]" : command =>
  liftTermElabM do
    let gen ← getCurrNamespace
    let a := gen ++ a.getId
    let b := b.getId
    let map (e : Expr) : Expr := e.replace fun s ↦ match s with
      | .const n ls =>
        if gen.isPrefixOf n then some (.const (n.replacePrefix gen gen.getPrefix) ls) else none
      | _ => none
    for (s, values) in ss.getElems.map (·, true) ++ ts.getElems.map (·, false) do
      let ca ← getConstInfo (a ++ s.getId)
      let cb ← getConstInfo (b ++ s.getId)
      unless map ca.type == cb.type do
        throwError "{s.getId}: the types differ:{indentExpr ca.type}\nvs{indentExpr cb.type}"
      if let (some va, some vb) := (ca.value?, cb.value?) then
        unless !values || ca.isThm || map va == vb do
          throwError "{s.getId}: the values differ:{indentExpr va}\nvs{indentExpr vb}"

/-! ### `Shape.lean`'s functions -/

ram_compile double at 1 := LeanVMTests.Ram.double
ram_compile len at 2 measure fun l ↦ l.length := LeanVMTests.Ram.len
ram_compile twice at 3 := LeanVMTests.Ram.twice

#same_as double LeanVMTests.Ram.double [costBody, costIdx, costDeps, price, costSpec] []
#same_as len LeanVMTests.Ram.len [costBody, costIdx, costDeps, price_eq, price_nil, price_cons,
  costSpec] [price]
#same_as twice LeanVMTests.Ram.twice [costBody, costIdx, costDeps, price, costSpec] []

/-! ### More functions -/

/-- A list function, structurally recursive. -/
def dbl : List ℕ → List ℕ
  | [] => []
  | x :: xs => (x + x) :: dbl xs
ram_compile dbl measure fun l ↦ l.length := dbl

/-- A recursive function with a measure on both arguments. -/
def interleave : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | x :: xs, ys => x :: interleave ys xs
termination_by xs ys => xs.length + ys.length
ram_compile interleave measure fun xs ys ↦ xs.length + ys.length := interleave

/-- A structure, encoded by its constructor. -/
structure Pt where
  x : ℕ
  y : ℕ

instance : LeanVM.Ram.Lang.MachineEncoding Pt :=
  ⟨fun p ↦ .constructor 0 [LeanVM.Ram.Lang.encodeValue p.x, LeanVM.Ram.Lang.encodeValue p.y]⟩

/-- A match on a structure. -/
def Pt.sum : Pt → ℕ
  | ⟨a, b⟩ => a + b
ram_compile Pt.sum := Pt.sum

/-- Projections and a constructor. -/
def Pt.swap (p : Pt) : Pt := ⟨p.y, p.x⟩
ram_compile Pt.swap := Pt.swap

/-- An array function, calling a compiled function. -/
def sizes (a : Array ℕ) (l : List ℕ) : ℕ := a.size + LeanVMTests.Ram.len l
ram_compile sizes := sizes

-- Library functions with a function argument (`Ram/Library.lean`'s).
ram_compile listFoldl measure fun _ _ l ↦ l.length := @List.foldl ℕ ℕ
ram_compile listZipWith measure fun _ as _ ↦ as.length := @List.zipWith ℕ ℕ ℕ

/-- A lambda capturing a variable, passed to a compiled function: lifted to a function of its
own, its price with the capture's. -/
def addTwice (n : ℕ) : ℕ := LeanVMTests.Ram.twice (fun a ↦ a + n) n
ram_compile addTwice := addTwice

/-- A lambda passed to `foldl`. -/
def sumScaled (d : ℕ) (l : List ℕ) : ℕ := l.foldl (fun acc x ↦ acc + x + d) 0
ram_compile sumScaled := sumScaled

/--
info: dbl.price_eq : ∀ (a : List ℕ),
  dbl.price a =
    (List.casesOn a 0 fun head tail ↦
          (LeanVM.Ram.Price.op LeanVM.Ram.Lang.PrimitiveOperation.add head head +
                  if tail.length < a.length then dbl.price tail else 0) +
                LeanVM.Ram.Price.call 1 +
              LeanVM.Ram.Price.ctor 2 +
            LeanVM.Ram.Price.fields 2) +
        LeanVM.Ram.Price.case +
      LeanVM.Ram.Price.body
-/
#guard_msgs (whitespace := lax) in
#check @dbl.price_eq
/--
info: dbl.price_cons : ∀ (head : ℕ) (tail : List ℕ),
  dbl.price (head :: tail) =
    LeanVM.Ram.Price.op LeanVM.Ram.Lang.PrimitiveOperation.add head head + dbl.price tail +
      LeanVM.Ram.Price.call 1 +
            LeanVM.Ram.Price.ctor 2 +
          LeanVM.Ram.Price.fields 2 +
        LeanVM.Ram.Price.case +
      LeanVM.Ram.Price.body
-/
#guard_msgs (whitespace := lax) in
#check @dbl.price_cons
/--
info: interleave.price_eq : ∀ (a a_1 : List ℕ),
  interleave.price a a_1 =
    (List.casesOn a 0 fun head tail ↦
          (if a_1.length + tail.length < a.length + a_1.length then interleave.price a_1 tail else
            0) +
                LeanVM.Ram.Price.call 2 +
              LeanVM.Ram.Price.ctor 2 +
            LeanVM.Ram.Price.fields 2) +
        LeanVM.Ram.Price.case +
      LeanVM.Ram.Price.body
-/
#guard_msgs (whitespace := lax) in
#check @interleave.price_eq
/--
info: interleave.costSpec : ∀ (P : LeanVM.Ram.Lang.MachineProgram),
  LeanVM.Ram.Lang.Includes P interleave.costDeps →
    ∀ (a a_1 : List ℕ),
      LeanVM.Ram.RunsBody P interleave.costIdx [LeanVM.Ram.Lang.encodeValue a, LeanVM.Ram.Lang.encodeValue
        a_1]
        (LeanVM.Ram.Lang.encodeValue (interleave a a_1)) (interleave.price a a_1)
-/
#guard_msgs (whitespace := lax) in
#check @interleave.costSpec
/--
info: Pt.sum.price_eq : ∀ (a : Pt),
  Pt.sum.price a =
    (Pt.casesOn a fun x y ↦ LeanVM.Ram.Price.op LeanVM.Ram.Lang.PrimitiveOperation.add x y +
      LeanVM.Ram.Price.fields 2) +
        LeanVM.Ram.Price.case +
      LeanVM.Ram.Price.body
-/
#guard_msgs (whitespace := lax) in
#check @Pt.sum.price_eq
/--
info: Pt.swap.price_eq : ∀ (p : Pt),
  Pt.swap.price p = LeanVM.Ram.Price.field + LeanVM.Ram.Price.field + LeanVM.Ram.Price.ctor 2 +
    LeanVM.Ram.Price.body
-/
#guard_msgs (whitespace := lax) in
#check @Pt.swap.price_eq
/--
info: sizes.price_eq : ∀ (a : Array ℕ) (l : List ℕ),
  sizes.price a l =
    LeanVM.Ram.Price.arrSize + len.price l + LeanVM.Ram.Price.call 1 +
        LeanVM.Ram.Price.op LeanVM.Ram.Lang.PrimitiveOperation.add a.size (len l) +
      LeanVM.Ram.Price.body
-/
#guard_msgs (whitespace := lax) in
#check @sizes.price_eq
/--
info: listFoldl.price_eq : ∀ (f pf : ℕ → ℕ → ℕ) (init : ℕ) (a : List ℕ),
  listFoldl.price f pf init a =
    (List.casesOn a 0 fun head tail ↦
          (pf init head + LeanVM.Ram.Price.apply 2 +
                if tail.length < a.length then listFoldl.price f pf (f init head) tail else 0) +
              LeanVM.Ram.Price.call 3 +
            LeanVM.Ram.Price.fields 2) +
        LeanVM.Ram.Price.case +
      LeanVM.Ram.Price.body
-/
#guard_msgs (whitespace := lax) in
#check @listFoldl.price_eq
/--
info: listFoldl.price_cons : ∀ (f pf : ℕ → ℕ → ℕ) (init head : ℕ) (tail : List ℕ),
  listFoldl.price f pf init (head :: tail) =
    pf init head + LeanVM.Ram.Price.apply 2 + listFoldl.price f pf (f init head) tail +
      LeanVM.Ram.Price.call 3 +
          LeanVM.Ram.Price.fields 2 +
        LeanVM.Ram.Price.case +
      LeanVM.Ram.Price.body
-/
#guard_msgs (whitespace := lax) in
#check @listFoldl.price_cons
/--
info: listZipWith.price_eq : ∀ (f pf : ℕ → ℕ → ℕ) (xs ys : List ℕ),
  listZipWith.price f pf xs ys =
    (List.casesOn xs 0 fun head tail ↦
          (List.casesOn ys 0 fun head_1 tail_1 ↦
                (pf head head_1 + LeanVM.Ram.Price.apply 2 +
                        if tail.length < xs.length then listZipWith.price f pf tail tail_1 else 0) +
                      LeanVM.Ram.Price.call 3 +
                    LeanVM.Ram.Price.ctor 2 +
                  LeanVM.Ram.Price.fields 2) +
              LeanVM.Ram.Price.case +
            LeanVM.Ram.Price.fields 2) +
        LeanVM.Ram.Price.case +
      LeanVM.Ram.Price.body
-/
#guard_msgs (whitespace := lax) in
#check @listZipWith.price_eq
/--
info: addTwice.price_eq : ∀ (n : ℕ),
  addTwice.price n =
    LeanVM.Ram.Price.closure 1 +
          twice.price (fun a ↦ a + n) (fun a ↦ addTwice.lam0.price n a + LeanVM.Ram.Price.capture
            1) n +
        LeanVM.Ram.Price.call 2 +
      LeanVM.Ram.Price.body
-/
#guard_msgs (whitespace := lax) in
#check @addTwice.price_eq
/--
info: addTwice.lam0.price_eq : ∀ (n a : ℕ),
  addTwice.lam0.price n a = LeanVM.Ram.Price.op LeanVM.Ram.Lang.PrimitiveOperation.add a n +
    LeanVM.Ram.Price.body
-/
#guard_msgs (whitespace := lax) in
#check @addTwice.lam0.price_eq
/--
info: sumScaled.price_eq : ∀ (d : ℕ) (l : List ℕ),
  sumScaled.price d l =
    LeanVM.Ram.Price.closure 1 +
          listFoldl.price (fun acc x ↦ acc + x + d)
            (fun acc x ↦ sumScaled.lam0.price d acc x + LeanVM.Ram.Price.capture 1) 0 l +
        LeanVM.Ram.Price.call 3 +
      LeanVM.Ram.Price.body
-/
#guard_msgs (whitespace := lax) in
#check @sumScaled.price_eq
/--
info: sumScaled.costSpec : ∀ (P : LeanVM.Ram.Lang.MachineProgram),
  LeanVM.Ram.Lang.Includes P sumScaled.costDeps →
    ∀ (d : ℕ) (l : List ℕ),
      LeanVM.Ram.RunsBody P sumScaled.costIdx [LeanVM.Ram.Lang.encodeValue d, LeanVM.Ram.Lang.encodeValue l]
        (LeanVM.Ram.Lang.encodeValue (sumScaled d l)) (sumScaled.price d l)
-/
#guard_msgs (whitespace := lax) in
#check @sumScaled.costSpec

/-! ### Words and `K` -/

/-- A word operation, at `Price.word`. -/
def wmix (a b : UInt64) : UInt64 := (a ^^^ b) &&& a
ram_compile wmix := wmix

-- `K`'s product, compiled once; every product then calls it.
ram_compile kMulC := @LeanVM.Ram.Rule.kMulFn

/-- A product in `K`: a call of `kMulC`. -/
def kCube (a : LeanVM.Parameters.K) : LeanVM.Parameters.K := a * a * a
ram_compile kCube := kCube

/--
info: wmix.price_eq : ∀ (a b : UInt64), wmix.price a b = LeanVM.Ram.Price.word +
  LeanVM.Ram.Price.word + LeanVM.Ram.Price.body
-/
#guard_msgs (whitespace := lax) in
#check @wmix.price_eq
/--
info: kCube.price_eq : ∀ (a : LeanVM.Parameters.K),
  kCube.price a =
    LeanVM.Ram.Price.kMul + LeanVM.Ram.Price.body + LeanVM.Ram.Price.call 2 + LeanVM.Ram.Price.kMul
      +
          LeanVM.Ram.Price.body +
        LeanVM.Ram.Price.call 2 +
      LeanVM.Ram.Price.body
-/
#guard_msgs (whitespace := lax) in
#check @kCube.price_eq

/-! ### A dictionary -/

open LeanVM.Ram (Dict)

/-- A read and a write, the read bound by `let`. -/
def bump (d : Dict) (k : ℕ) : Dict :=
  let v := d.get k
  d.set k (v + 1)
ram_compile bump := bump

/-- A read. -/
def look (d : Dict) (k : ℕ) : ℕ := d.get (k + 1)
ram_compile look := look

/-- A read in a match. -/
def headVal (d : Dict) (l : List ℕ) : ℕ :=
  match l with
  | [] => 0
  | k :: _ => d.get k
ram_compile headVal := headVal

/--
info: bump.price_eq : ∀ (d : Dict) (k : ℕ),
  bump.price d k =
    LeanVM.Ram.Price.dictGet k + LeanVM.Ram.Price.op LeanVM.Ram.Lang.PrimitiveOperation.add (d.get k) 1
      +
          LeanVM.Ram.Price.dictSet k +
        LeanVM.Ram.Price.letIn +
      LeanVM.Ram.Price.body
-/
#guard_msgs (whitespace := lax) in
#check @bump.price_eq
/--
info: bump.costSpec : ∀ (P : LeanVM.Ram.Lang.MachineProgram),
  LeanVM.Ram.Lang.Includes P bump.costDeps →
    ∀ (d : Dict) (k : ℕ),
      LeanVM.Ram.RunsBodyS P bump.costIdx d [LeanVM.Ram.dictToken, LeanVM.Ram.Lang.encodeValue k]
        (LeanVM.Ram.Lang.encodeValue (bump d k)) (bump d k) (bump.price d k)
-/
#guard_msgs (whitespace := lax) in
#check @bump.costSpec
/--
info: look.costSpec : ∀ (P : LeanVM.Ram.Lang.MachineProgram),
  LeanVM.Ram.Lang.Includes P look.costDeps →
    ∀ (d : Dict) (k : ℕ),
      LeanVM.Ram.RunsBodyS P look.costIdx d [LeanVM.Ram.dictToken, LeanVM.Ram.Lang.encodeValue k]
        (LeanVM.Ram.Lang.encodeValue (look d k)) d (look.price d k)
-/
#guard_msgs (whitespace := lax) in
#check @look.costSpec
/--
info: headVal.price_eq : ∀ (d : Dict) (l : List ℕ),
  headVal.price d l =
    (List.casesOn l 0 fun head tail ↦ LeanVM.Ram.Price.dictGet head + LeanVM.Ram.Price.fields 2) +
      LeanVM.Ram.Price.case +
      LeanVM.Ram.Price.body
-/
#guard_msgs (whitespace := lax) in
#check @headVal.price_eq
/--
info: headVal.price_cons : ∀ (d : Dict) (head : ℕ) (tail : List ℕ),
  headVal.price d (head :: tail) =
    LeanVM.Ram.Price.dictGet head + LeanVM.Ram.Price.fields 2 + LeanVM.Ram.Price.case +
      LeanVM.Ram.Price.body
-/
#guard_msgs (whitespace := lax) in
#check @headVal.price_cons
/--
info: headVal.costSpec : ∀ (P : LeanVM.Ram.Lang.MachineProgram),
  LeanVM.Ram.Lang.Includes P headVal.costDeps →
    ∀ (d : Dict) (l : List ℕ),
      LeanVM.Ram.RunsBodyS P headVal.costIdx d [LeanVM.Ram.dictToken, LeanVM.Ram.Lang.encodeValue l]
        (LeanVM.Ram.Lang.encodeValue (headVal d l)) d (headVal.price d l)
-/
#guard_msgs (whitespace := lax) in
#check @headVal.costSpec

/-! ### Dictionaries: recursion, calls, pairs, branches -/

/-- A table filled from a list, recursively. -/
def fill : List (ℕ × ℕ) → Dict → Dict
  | [], d => d
  | (k, v) :: kvs, d => fill kvs (d.set k v)
ram_compile fill measure fun l _ ↦ l.length := fill

/-- Branches leaving different dictionaries. -/
def setOnce (d : Dict) (k v : ℕ) : Dict := if d.get k = 0 then d.set k (v + 1) else d
ram_compile setOnce := setOnce

/-- A call of a function of a dictionary, the result a pair holding it. -/
def bumpRead (d : Dict) (k : ℕ) : Dict × ℕ :=
  let d := bump d k
  (d, d.get k)
ram_compile bumpRead := bumpRead

/-- Pairs matched, the dictionary rebound to their first fields. -/
def bumpTwice (d : Dict) (k : ℕ) : Dict × ℕ :=
  match bumpRead d k with
  | (d, a) =>
    match bumpRead d (k + 1) with
    | (d, b) => (d, a + b)
ram_compile bumpTwice := bumpTwice

/-- Branches of pairs, each holding its own dictionary. -/
def readOrInit (d : Dict) (k : ℕ) : Dict × ℕ :=
  let v := d.get k
  if v = 0 then (d.set k 1, 1) else (d, v)
ram_compile readOrInit := readOrInit

/-- Recursion through pairs: the keys seen for the first time. -/
def countNew : List ℕ → Dict → Dict × ℕ
  | [], d => (d, 0)
  | k :: ks, d =>
    match readOrInit d k with
    | (d, v) =>
      match countNew ks d with
      | (d, n) => (d, if v = 1 then n + 1 else n)
ram_compile countNew measure fun l _ ↦ l.length := countNew

/-- Well-founded recursion: keys `i, …, n - 1` set. -/
def fillRange (n i : ℕ) (d : Dict) : Dict :=
  if i < n then fillRange n (i + 1) (d.set i 1) else d
termination_by n - i
ram_compile fillRange measure fun n i _ ↦ n - i := fillRange

/-! A stale dictionary: read, passed or returned after a run threaded it on. -/

/-- error: translate: d.get k is not on the current dictionary d.set k 1 -/
#guard_msgs in
ram_compile staleRead := fun (d : Dict) (k : ℕ) ↦ (d.set k 1).get k + d.get k

/-- error: translate: the call of bump is not on the current dictionary d.set k 1 -/
#guard_msgs in
ram_compile staleCall := fun (d : Dict) (k : ℕ) ↦ let d' := d.set k 1; (bump d k, d'.get k)

/--
error: compile LeanVMTests.Ram.Gen.staleResult: the dictionary after the body is d.set k 1, not
(d, (d.set k 1).get k).1 (a stale dictionary, or a change the result does not hold)
-/
#guard_msgs (whitespace := lax) in
ram_compile staleResult := fun (d : Dict) (k : ℕ) ↦ (d, (d.set k 1).get k)

#check @fill.price_cons
#check @fill.costSpec
#check @fillRange.price_eq
#check @fillRange.costSpec
#check @setOnce.costSpec
#check @bumpRead.costSpec
#check @bumpTwice.costSpec
#check @readOrInit.costSpec
#check @countNew.price_cons
#check @countNew.costSpec

/-! ### The fast extractor's and decoder's tables

Small copies: `AS/Fast/HashIndex.lean`'s `fwdHStepD` and its fold `fwdHIndexD` (on table `0`),
`AS/Fast/Replay.lean`'s `replayStepD` and a fold of it (a state packed to a number, the paths'
array a list), and `Guest/DecodeR/Tables.lean`'s `fillLanes` (on `Dict`). -/

/-- A permutation query. -/
inductive Query where
  | fwd (x : ℕ)
  | inv (y : ℕ)

instance : LeanVM.Ram.Lang.MachineEncoding Query := ⟨fun
  | .fwd x => .constructor 0 [LeanVM.Ram.Lang.encodeValue x]
  | .inv y => .constructor 1 [LeanVM.Ram.Lang.encodeValue y]⟩

/-- Key `k` of table `t < 256`. -/
def tagKey (t k : ℕ) : ℕ := k <<< 8 ||| t

/-- One query: a forward query's answer kept unless its input has one. -/
def fwdStepD (d : Dict) : Query × ℕ → Dict
  | (.fwd x, y) => if d.get (tagKey 0 x) = 0 then d.set (tagKey 0 x) (y + 1) else d
  | (.inv _, _) => d
ram_compile fwdStepD := fwdStepD

/-- The transcript's first forward answers. -/
def fwdIndexD : List (Query × ℕ) → Dict → Dict
  | [], d => d
  | q :: qs, d => fwdIndexD qs (fwdStepD d q)
ram_compile fwdIndexD measure fun qs _ ↦ qs.length := fwdIndexD

/-- One query of the replay, on the dictionary and the paths. -/
def replayStep (d : Dict) (ns : List ℕ) : Query × ℕ → Dict × List ℕ
  | (.fwd x, y) =>
    if d.get (tagKey 1 x) = 0 then
      let c := d.get (tagKey 3 x)
      let d := (d.set (tagKey 1 x) 1).set (tagKey 2 y) 1
      if c = 0 then (d, ns)
      else (d.set (tagKey 3 y) (ns.length + 1), y :: ns)
    else (d, ns)
  | (.inv y, x) =>
    if d.get (tagKey 2 y) = 0 then ((d.set (tagKey 1 x) 1).set (tagKey 2 y) 1, ns)
    else (d, ns)
ram_compile replayStep := replayStep

/-- The replay of a transcript. -/
def replayD : List (Query × ℕ) → Dict → List ℕ → Dict × List ℕ
  | [], d, ns => (d, ns)
  | q :: qs, d, ns =>
    match replayStep d ns q with
    | (d, ns) => replayD qs d ns
ram_compile replayD measure fun qs _ _ ↦ qs.length := replayD

/-- The replay from its start, then the forward answers. -/
def indexD (T : List (Query × ℕ)) (d : Dict) : Dict × List ℕ :=
  match replayD T (d.set (tagKey 3 0) 1) [0] with
  | (d, ns) => (fwdIndexD T d, ns)
ram_compile indexD := indexD

open LeanVM.Parameters (K) in
/-- The lane table's key of `x`. -/
def laneKey (x : K) : ℕ := 8 * x.lane.toNat

open LeanVM.Parameters (K) in
/-- `i + 1, …, i + n` at the lanes of `x, 3·x, …`. -/
def fillLanes : ℕ → Dict → K → ℕ → Dict
  | 0, d, _, _ => d
  | n + 1, d, x, i => fillLanes n (d.set (laneKey x) (i + 1)) (3 * x) (i + 1)
ram_compile fillLanes measure fun n _ _ _ ↦ n := fillLanes

#check @fwdStepD.costSpec
#check @fwdIndexD.price_cons
#check @fwdIndexD.costSpec
#check @replayStep.costSpec
#check @replayD.costSpec
#check @indexD.costSpec
#check @fillLanes.price_succ
#check @fillLanes.costSpec

/-! ### The fast extractor's shapes

Each needed a compiler change: equal branches' dictionaries collapsed (`if`, dependent `if`, a
match on a number), a proof built from the dictionary left in place, a non-recursive function
given a lambda calling the function being compiled unfolded (an `Option` bind), a recursive call
in a `let` captured by a lambda, and a closure of a dependent function type. `K`'s embedding in
`E` compiles through its limbs (`ofBase_eq`), not `E`'s constructor (whose one field is not the
two limbs `E` encodes as). -/

/-- A read under `if`, both branches leaving the dictionary. -/
def readNz (d : Dict) (k : ℕ) : Option ℕ :=
  let v := d.get k
  if v = 0 then none else some (v - 1)
ram_compile readNz := readNz

/-- A dependent `if` on a read, its proof in the result. -/
def readFin (d : Dict) (k n : ℕ) : Option (Fin n) :=
  let v := d.get k
  if h : v < n then some ⟨v, h⟩ else none
ram_compile readFin := readFin

/-- A match on a number, both branches leaving the dictionary. -/
def readPred (d : Dict) : ℕ → ℕ
  | 0 => d.get 0
  | k + 1 => d.get k
ram_compile readPred := readPred

/-- Recursion inside an `Option` bind's lambda. -/
def sumOpt : List ℕ → Option ℕ
  | [] => some 0
  | a :: l => (some a).bind fun b ↦ (sumOpt l).map (· + b)
ram_compile sumOpt measure fun l ↦ l.length := sumOpt

/-- A recursive call bound by `let`, read by a lambda. -/
def rows : ℕ → Array ℕ
  | 0 => #[1, 2]
  | c + 1 =>
    let r := rows c
    let s := r.getD 0 0
    (r.toList.map fun v ↦ v + s).toArray
ram_compile rows measure fun c ↦ c := rows

/-- A function argument of a dependent type. -/
def appDep (f : (n : ℕ) → List (Fin n) → ℕ) (k : ℕ) : ℕ := f k []
ram_compile appDep := appDep

/-- `appDep` given a partial application. -/
def useDep (a : ℕ) : ℕ := appDep (fun n l ↦ a + n + l.length) 3
ram_compile useDep := useDep

open LeanVM.Parameters (K E) in
/-- `K`'s embedding in `E`, through its limbs. -/
def embed (a : K) : E := CompPoly.Extension.Ext.ofBase a

open LeanVM.Parameters (K E) in
theorem ofBase_eq (a : K) : (CompPoly.Extension.Ext.ofBase a : E) = E.ofLimbs a 0 :=
  LeanVM.Parameters.ofK_eq_ofLimbs a

ram_rewrite ofBase_eq
ram_compile embed := embed

#check @readNz.costSpec
#check @readFin.costSpec
#check @readPred.costSpec
#check @sumOpt.costSpec
#check @rows.costSpec
#check @useDep.costSpec
#check @embed.costSpec

end LeanVMTests.Ram.Gen
