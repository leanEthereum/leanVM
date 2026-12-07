import LeanVM.Ram.Library
import LeanVM.Ram.Compiler.Lemmas
import LeanVM.Ram.Compiler.Price
import LeanVM.Ram.Compiler

/-!
# Tests: `ram_compile` on the library's functions and the project's kind of types

Init's merge sort through its exposed copy (`ram_rewrite`), `List.ofFn` and `List.finRange` from
an index (`ram_measure`), a power by squaring, `ofK` through its limbs (`E`'s encoding is not its
constructor's), an inductive type encoded by `ram_enc`, and a recursive function's call on a
constant.
-/

namespace LeanVMTests.Ram.Chains

open LeanVM.Parameters

/-- A merge sort: `InitLib`'s copy, its merge a call. -/
def sortNat (l : List ℕ) : List ℕ := l.mergeSort fun a b ↦ a ≤ b
ram_compile sortNatC := sortNat

/-- `List.ofFn` through `ofFnFrom`. -/
def succs (n : ℕ) : List ℕ := List.ofFn (n := n) fun i ↦ i.val + 1
ram_compile succsC := succs

/-- `List.finRange` through `finRangeFrom`. -/
def finRange (n : ℕ) : List (Fin n) := List.finRange n
ram_compile finRangeC := finRange

/-- A power in `K`, by squaring. -/
def kPow (a : K) (n : ℕ) : K := a ^ n
ram_compile kPowC := kPow

/-- `K` in `E`: the limbs `a, 0`. -/
def lift (a : K) : E := ofK a
ram_compile liftC := lift

/-- A type of three constructors. -/
inductive Tri where
  | a
  | b (n : ℕ)
  | c (x : ℕ) (l : List ℕ)
ram_enc Tri

/-- A match on it. -/
def Tri.sum : Tri → ℕ
  | .a => 0
  | .b n => n
  | .c x l => x + l.length
ram_compile triSumC := Tri.sum

/-- A count, at a price linear in `n`. -/
def count : ℕ → ℕ
  | 0 => 0
  | n + 1 => count n + 1
ram_compile countC measure fun n ↦ n := count

/-- A call on a constant: the kernel checks its price's equations without computing it. -/
def countBig : ℕ := count 100000
ram_compile countBigC := countBig

/--
info: sortNatC.costSpec : ∀ (P : LeanVM.Ram.Lang.MachineProgram),
  LeanVM.Ram.Lang.Includes P sortNatC.costDeps →
    ∀ (l : List ℕ),
      LeanVM.Ram.RunsBody P sortNatC.costIdx [LeanVM.Ram.Lang.encodeValue l] (LeanVM.Ram.Lang.encodeValue
        (sortNat l))
        (sortNatC.price l)
-/
#guard_msgs (whitespace := lax) in
#check @sortNatC.costSpec
/--
info: succsC.price_eq : ∀ (n : ℕ),
  succsC.price n =
    LeanVM.Ram.Price.closure 1 +
          LeanVM.Ram.Auto.LeanVM.Ram.Lang.Rewrite.ofFnFrom.c0.price (fun i ↦ ↑i + 1)
            (fun i ↦ succsC.lam0.price n i + LeanVM.Ram.Price.capture 1) 0 +
        LeanVM.Ram.Price.call 3 +
      LeanVM.Ram.Price.body
-/
#guard_msgs (whitespace := lax) in
#check @succsC.price_eq
/--
info: finRangeC.price_eq : ∀ (n : ℕ),
  finRangeC.price n =
    LeanVM.Ram.Auto.LeanVM.Ram.Lang.Rewrite.finRangeFrom.c0.price n 0 + LeanVM.Ram.Price.call 2 +
      LeanVM.Ram.Price.body
-/
#guard_msgs (whitespace := lax) in
#check @finRangeC.price_eq
/--
info: kPowC.price_eq : ∀ (a : K) (n : ℕ),
  kPowC.price a n =
    LeanVM.Ram.Auto.LeanVM.Ram.Lang.Rewrite.powSq.c0.price a n + LeanVM.Ram.Price.call 2 +
      LeanVM.Ram.Price.body
-/
#guard_msgs (whitespace := lax) in
#check @kPowC.price_eq
/--
info: liftC.price_eq : ∀ (a : K), liftC.price a = LeanVM.Ram.Price.ctor 2 + LeanVM.Ram.Price.body
-/
#guard_msgs (whitespace := lax) in
#check @liftC.price_eq
/--
info: triSumC.price_c : ∀ (x : ℕ) (l : List ℕ),
  triSumC.price (Tri.c x l) =
    LeanVM.Ram.Auto.List.length.c0.price l + LeanVM.Ram.Price.call 1 +
            LeanVM.Ram.Price.op LeanVM.Ram.Lang.PrimitiveOperation.add x l.length +
          LeanVM.Ram.Price.fields 2 +
        LeanVM.Ram.Price.case +
      LeanVM.Ram.Price.body
-/
#guard_msgs (whitespace := lax) in
#check @triSumC.price_c
/--
info: countBigC.price_eq : countBigC.price = countC.price 100000 + LeanVM.Ram.Price.call 1 +
  LeanVM.Ram.Price.body
-/
#guard_msgs (whitespace := lax) in
#check @countBigC.price_eq

end LeanVMTests.Ram.Chains
