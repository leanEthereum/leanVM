import LeanVM.Compiler.Check.Moded.Hints
import LeanVM.Compiler.Complete.ApartN
import LeanVM.Guest.Compiled.Cpl.ModedSites
import LeanVMTests.Compiler.Check.Functions

/-!
# Functions the walks over the placed code accept and refuse

The checks of a generated function besides soundness and completeness, on the functions of `Functions.lean`: the
modedness walk (`ModedWalk.walkN`), the call sites (`ModedWalk.sitesOk`), the temporaries (`Apart.apartB`), the hints
written out (`spread`) and the advice (`sparseAre`). Each group has a function accepted, then the same with
one thing wrong.
-/

set_option maxRecDepth 20000

namespace LeanVMTests.Compiler.Check.Walks

open LeanVM LeanVM.Core LeanVM.Compiler LeanVM.Guest.Compiled.Cpl
open Functions (n one ret base table add mul rt xo mu st ld)

/-- Function `9` with this body, its trace empty. -/
def fn (body : List Stmt) : TracedFn :=
  { core := ⟨9, [n 2, n 3], body⟩, trace := #[], rets := 1, loop := (false, none) }

/-! ## Modedness -/

/-- Whether the walk passes on the two instructions `v10 = v2 + v3` and `v9 = v10 * v2`, placed as `pb`. -/
noncomputable def md (l : List (Nat × Loc)) (pb : List PStmt) (size : Nat := 4) : Bool :=
  let b := one :: pb
  ModedWalk.walkN (table (l ++ base)) (ModedWalk.hintsN b) size (fn [add 10 2 3, mul 9 10 2, rt]) b

example : md [] [xo 3 4 20, mu 20 3 5, ret] = true := by decide +kernel
/-- The two instructions exchanged; the first missing; a cell nothing writes. -/
example : md [] [mu 20 3 5, xo 3 4 20, ret] = false := by decide +kernel
example : md [] [mu 20 3 5, ret] 3 = false := by decide +kernel
example : md [] [xo 3 24 20, mu 20 3 5, ret] = false := by decide +kernel
/-- The number of instructions is another. -/
example : md [] [xo 3 4 20, mu 20 3 5, ret] 5 = false := by decide +kernel
/-- When the function starts its own pointer is written, its return cell is not. -/
example : md [] [xo 2 4 20, mu 20 3 5, ret] = true := by decide +kernel
example : md [] [xo 5 4 20, mu 20 3 5, ret] = false := by decide +kernel

/-! ## Call sites -/

/-- A call of `callee`, its frame reserved by `loop`; a dispatch to the functions `cs`, its slots from `first` on. -/
def cs (callee : FnId) (loop : Option LoopCount) : PStmt :=
  .call [] ⟨callee, 26, 27, 6, 2, 28, [3], [20], loop, false⟩
def dis (cs : List FnId) (first : Nat) : PStmt := .dispatch [] cs 26 27 3 28 6 2 first [4] [20]
/-- Whether the calls of function `9`, no loop, pass, in a program with the jump table `[11, 12]`. -/
def sites (b : List PStmt) (S : Slots := .ofArray #[.entry 11, .entry 12]) : Bool :=
  ModedWalk.sitesOk {} 9 false [] S [.entry 11, .entry 12] 2 b

example : sites [cs 11 none, ret] = true := by decide +kernel
/-- The function calls itself; a call reserves a run of frames for a callee that is no loop. -/
example : sites [cs 9 none, ret] = false := by decide +kernel
example : sites [cs 11 (some (.constant 3)), ret] = false := by decide +kernel
/-- The same in a program where function `12` is a loop helper, its exit bound `g^3`: its run reserved; one frame
reserved for it, by a call and by a dispatch. -/
def sitesL (b : List PStmt) : Bool :=
  ModedWalk.sitesOk (({} : Loops).insert 12 ⟨true, some 3, []⟩) 9 false [] (.ofArray #[.entry 11, .entry 12])
    [.entry 11, .entry 12] 2 b
example : sitesL [cs 11 none, cs 12 (some (.constant 4)), ret] = true := by decide +kernel
example : sitesL [cs 12 none, ret] = false := by decide +kernel
example : sitesL [dis [11, 12] 0, ret] = false := by decide +kernel
/-- A dispatch, its slots in the jump table; the callees exchanged; the slots past the table. -/
example : sites [dis [11, 12] 0, ret] = true := by decide +kernel
example : sites [dis [12, 11] 0, ret] = false := by decide +kernel
example : sites [dis [11, 12] 1, ret] = false := by decide +kernel
/-- The two slots of a group: of function `9` and of its callees; of no function; function `9` of no group, its callees
of one. -/
def grouped (fns : Nat) : Slots := ⟨#[.entry 11, .entry 12], 0, ⟨fns, [(5, 0, 2)]⟩⟩
example : sites [dis [11, 12] 0, ret] (grouped (1 <<< 36 ||| 1 <<< 44 ||| 1 <<< 48)) = true := by decide +kernel
example : sites [dis [11, 12] 0, ret] (grouped 0) = false := by decide +kernel
example : sites [cs 11 none, ret] (grouped 0) = true := by decide +kernel
example : sites [cs 11 none, ret] (grouped (1 <<< 44)) = false := by decide +kernel

/-! ## Temporaries -/

/-- `range_check`, its temporaries in the cells `t1` and `t2`, `T` the mask the certificate gives. -/
noncomputable def tmp (T t1 t2 : Nat) (pb : List PStmt) : Bool :=
  Apart.apartB T 0 (table ([(13, .cell t1), (14, .cell t2)] ++ base))
    (fn [mul 10 2 3, .atom (.rangeCheck (n 2) (n 11) (n 13) (n 14) (n 10)), mul 9 11 2, rt])
    (one :: mu 3 4 20 :: pb ++ [mu 21 3 5, ret])

example : tmp (2 ^ 23 + 2 ^ 24) 23 24 [ld 3 0 23, mu 3 21 20, ld 21 0 24] = true := by decide +kernel
/-- The mask misses a temporary, has another cell, has a cell of the header. -/
example : tmp (2 ^ 23) 23 24 [ld 3 0 23, mu 3 21 20, ld 21 0 24] = false := by decide +kernel
example : tmp (2 ^ 23 + 2 ^ 24 + 2 ^ 25) 23 24 [ld 3 0 23, mu 3 21 20, ld 21 0 24] = false := by decide +kernel
example : tmp (2 ^ 23 + 2 ^ 24 + 1) 23 24 [ld 3 0 23, mu 3 21 20, ld 21 0 24] = false := by decide +kernel
/-- Both temporaries in one cell; a temporary read by an instruction; one loaded past its pointer, one through the
other. -/
example : tmp (2 ^ 23) 23 23 [ld 3 0 23, mu 3 21 20, ld 21 0 23] = false := by decide +kernel
example : tmp (2 ^ 23 + 2 ^ 24) 23 24 [ld 3 0 23, mu 3 23 20, ld 21 0 24] = false := by decide +kernel
example : tmp (2 ^ 23 + 2 ^ 24) 23 24 [ld 3 1 23, mu 3 21 20, ld 21 0 24] = false := by decide +kernel
example : tmp (2 ^ 23 + 2 ^ 24) 23 24 [ld 3 0 23, mu 3 21 20, ld 23 0 24] = false := by decide +kernel

/-! ## Hints written out -/

/-- Whether the hints `hs` by position are those of three instructions. -/
def out (hs : List (Nat × List LHint)) : Bool := hintsSparse 0 (spread 3 0 hs) == hs

example : out [(0, [.allocFrame 26 11]), (2, [.allocFrame 27 12])] = true := by decide +kernel
/-- The positions exchanged; one twice; one past the code; no hint at one. -/
example : out [(2, [.allocFrame 26 11]), (0, [.allocFrame 27 12])] = false := by decide +kernel
example : out [(0, [.allocFrame 26 11]), (0, [.allocFrame 27 12])] = false := by decide +kernel
example : out [(0, [.allocFrame 26 11]), (3, [.allocFrame 27 12])] = false := by decide +kernel
example : out [(0, [.allocFrame 26 11]), (1, [])] = false := by decide +kernel

/-! ## Advice -/

def lay : Layout := ⟨{}, {}, 0, 0, #[]⟩
/-- An instruction with a hint that pops one word of the stream `s`. -/
def ask (s : String) : PStmt := .op [.resolved (.witnessStack s 20 1)] (.xor 3 4 21)
/-- Whether the hints of the body `b`, its first instruction at the pc `100`, are the advice `A`. -/
noncomputable def adv (b : List PStmt) (A : Adv) : Bool := sparseAre lay 40 100 (ModedWalk.hintsN (one :: b)) A

example : adv [ask "a", ask "b", ret] [(101, [.witnessStack "a" 20 1]), (102, [.witnessStack "b" 20 1])] = true := by
  decide +kernel
/-- The hints exchanged; one missing; one too many; another pc; another cell. -/
example : adv [ask "a", ask "b", ret] [(101, [.witnessStack "b" 20 1]), (102, [.witnessStack "a" 20 1])] = false := by
  decide +kernel
example : adv [ask "a", ask "b", ret] [(101, [.witnessStack "a" 20 1])] = false := by decide +kernel
example : adv [ask "a", ret] [(101, [.witnessStack "a" 20 1]), (102, [.witnessStack "b" 20 1])] = false := by
  decide +kernel
example : adv [ask "a", ret] [(102, [.witnessStack "a" 20 1])] = false := by decide +kernel
example : adv [ask "a", ret] [(101, [.witnessStack "a" 21 1])] = false := by decide +kernel
/-- A call's reservation, at its first store: past the `SET`s of the entry and of the return address, a tail call's
past the entry's alone. -/
def res : PStmt := .op [.resolved (.alloc 22 3)] (.xor 3 4 21)
def tl : PStmt := .call [] ⟨11, 26, 27, 6, 1, 0, [3], [], none, true⟩
example : adv [res, cs 11 none, ret] [(101, [.alloc 22 3]), (104, [.alloc 26 0])] = true := by decide +kernel
example : adv [res, cs 11 none, ret] [(101, [.alloc 22 3]), (103, [.alloc 26 0])] = false := by decide +kernel
example : adv [res, tl, ret] [(101, [.alloc 22 3]), (103, [.alloc 26 0])] = true := by decide +kernel
example : adv [res, tl, ret] [(101, [.alloc 22 3]), (104, [.alloc 26 0])] = false := by decide +kernel

end LeanVMTests.Compiler.Check.Walks
