import LeanVM.Ram.Compiler
import LeanVMTests.Ram.Shape

/-!
# Tests: `ram_compile`

`ram_compile` reproduces the hand-written declarations of `Ram/Shape.lean` (`double`, `len`,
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

/-! ## `Shape.lean`'s functions -/

ram_compile double at 1 := LeanVMTests.Ram.double
ram_compile len at 2 measure fun l ↦ l.length := LeanVMTests.Ram.len
ram_compile twice at 3 := LeanVMTests.Ram.twice

#same_as double LeanVMTests.Ram.double [costBody, costIdx, costDeps, price, costSpec] []
#same_as len LeanVMTests.Ram.len [costBody, costIdx, costDeps, price_eq, price_nil, price_cons,
  costSpec] [price]
#same_as twice LeanVMTests.Ram.twice [costBody, costIdx, costDeps, price, costSpec] []

/-! ## More functions -/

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

instance : LeanVM.Cost.MachineEncoding Pt :=
  ⟨fun p ↦ .constructor 0 [LeanVM.Cost.encodeValue p.x, LeanVM.Cost.encodeValue p.y]⟩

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

-- Library functions with a function argument (`Cost/Library.lean`'s).
ram_compile listFoldl measure fun _ _ l ↦ l.length := @List.foldl ℕ ℕ
ram_compile listZipWith measure fun _ as _ ↦ as.length := @List.zipWith ℕ ℕ ℕ

/-- A lambda capturing a variable, passed to a compiled function: lifted to a function of its
own, its price with the capture's. -/
def addTwice (n : ℕ) : ℕ := LeanVMTests.Ram.twice (fun a ↦ a + n) n
ram_compile addTwice := addTwice

/-- A lambda passed to `foldl`. -/
def sumScaled (d : ℕ) (l : List ℕ) : ℕ := l.foldl (fun acc x ↦ acc + x + d) 0
ram_compile sumScaled := sumScaled

#check @dbl.price_eq
#check @dbl.price_cons
#check @interleave.price_eq
#check @interleave.costSpec
#check @Pt.sum.price_eq
#check @Pt.swap.price_eq
#check @sizes.price_eq
#check @listFoldl.price_eq
#check @listFoldl.price_cons
#check @listZipWith.price_eq
#check @addTwice.price_eq
#check @addTwice.lam0.price_eq
#check @sumScaled.price_eq
#check @sumScaled.costSpec

/-! ## Words and `K` -/

/-- A word operation, at `Price.word`. -/
def wmix (a b : UInt64) : UInt64 := (a ^^^ b) &&& a
ram_compile wmix := wmix

-- `K`'s product, compiled once; every product then calls it.
ram_compile kMulC := @LeanVM.Ram.Rule.kMulFn

/-- A product in `K`: a call of `kMulC`. -/
def kCube (a : LeanVM.Parameters.K) : LeanVM.Parameters.K := a * a * a
ram_compile kCube := kCube

#check @wmix.price_eq
#check @kCube.price_eq

/-! ## A dictionary -/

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

#check @bump.price_eq
#check @bump.costSpec
#check @look.costSpec
#check @headVal.price_eq
#check @headVal.price_cons
#check @headVal.costSpec

/-! ## Dictionaries: recursion, calls, pairs, branches -/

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

/-! ## The fast extractor's and decoder's tables

Faithful copies: `AS/Fast/Forward.lean`'s `fwdStepD`, `fwdIndexD` and `AS/Fast/Replay.lean`'s
`replayStep`, `replayD` (a state packed to a number, the paths' array a list), and
`Guest/DecodeR/Tables.lean`'s `fillLanes` (on `Dict`). -/

/-- A permutation query. -/
inductive Query where
  | fwd (x : ℕ)
  | inv (y : ℕ)

instance : LeanVM.Cost.MachineEncoding Query := ⟨fun
  | .fwd x => .constructor 0 [LeanVM.Cost.encodeValue x]
  | .inv y => .constructor 1 [LeanVM.Cost.encodeValue y]⟩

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

end LeanVMTests.Ram.Gen
