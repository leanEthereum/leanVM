/-
  Guest.Functions.Da.LevelsCDefs

  `da_levels`, completely: the honest tree memory, and the checks the completeness proof
  evaluates.
-/

module

public import Guest.Functions.Da.LevelsTab
public import Guest.Functions.ForwardEval.Canon
import Guest.ValRef
import Guest.Data.ValNames.da_levels__L

/-!
# `da_levels`, completely: definitions

`treeLvl leaves l`: level `l` of the tree (`cellLevel` iterated). `TreeMem rd tree k leaves`: the
memory an honest run of `da_levels(tree, 2^k, k)` reads and writes, every level's cells at its
offset. `lvlCOk`: a level loop evaluates (`ForwardEval.chk`), its keccak inputs are its four loaded cells,
its only other side conditions those loads, the pair hash's `KECCAK` (`lvlK`) and its two stores of
the hash's two output values (at two indices) through the next level's pointer, and its pointers
are products of pure atoms. `dlCEntryOk k`: the specialization evaluates, its side conditions its
two loads of the root, its calls the guarded level loops, every loop checked.
-/

namespace LeanVM.Guest.Functions.Da

open LeanVM.Guest.Value.Keccak LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
  LeanVM.Guest.Value.Keccak Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Common.Parameters
open LeanVM.Guest.Functions.Digest LeanVM.Guest.Functions.Main LeanVM.Guest.Functions.ForwardEval

@[expose] public section

/-- Level `l` of the tree over `leaves`. -/
def treeLvl (leaves : List (E × E)) (l : ℕ) : List (E × E) := cellLevel^[l] leaves

/-- **The honest memory of `da_levels` over `2^k` leaves at `tree`**: level `l`'s cells at
`tree·g^(off k l)`. -/
def TreeMem (rd : Reader) (tree : E) (k : ℕ) (leaves : List (E × E)) : Prop :=
  ∀ l ≤ k, ReadsAt rd (tree * gen ^ off k l) (pairCells (treeLvl leaves l))

/-- A load of cell `c0 + i`, `i < 4`, through `p`. -/
def isLoadVia (p : V) (c0 : ℕ) : Atom → Bool
  | .load d q i => decide (q = p) && decide (d = .n (c0 + i)) && decide (i < 4)
  | _ => false

/-- The non-store atoms of a loop's block. -/
noncomputable def lvlA' (fn : Fn) : List Atom :=
  (atomsIn (loopPre fn)).filter (fun a => decide (a ∉ storesOf 3 fn.body))

/-- The chain of a level loop's pair hash, without the stores. -/
noncomputable def lvlSp (fn : Fn) (c0 : ℕ) : ChainSpec :=
  pairSpec (.n c0) (.n (c0 + 1)) (.n (c0 + 2)) (.n (c0 + 3)) (lvlA' fn)

/-- The pair hash's `KECCAK`: its one block's. -/
noncomputable def lvlK (fn : Fn) (c0 : ℕ) : Atom → Bool :=
  isKeccakAt ((lvlSp fn c0).blk 0).1 ((lvlSp fn c0).outsV 0) (chainFlags true 2 1 0)

/-- **A level loop, evaluated.** -/
noncomputable def lvlCOk (fn : Fn) (offA offB : ℕ) : Bool :=
  let A := atomsIn (loopPre fn)
  let pa := if offA = 0 then 5 else 7
  let pb := if offA = 0 then 9 else 11
  let c0 := if offA = 0 then 10 else 12
  let o := (lvlSp fn c0).lastOuts
  (chk 3 fn.body).isSome &&
  (loopPre fn).all (fun s => match s with | .atom _ => true | _ => false) &&
  A.all (fun a => !needsSide a || lvlK fn c0 a || decide (a ∈ storesOf 3 fn.body) || isLoadVia (.n pa) c0 a) &&
  decide (o.length = 2) &&
  decide (storesOf 3 fn.body = [.load (o.getD 0 default) (.n pb) 0, .load (o.getD 1 default) (.n pb) 1]) &&
  ptrOk (A.filter pureB) (.n pa) (.n 2) (.n 0) offA 4 &&
  ptrOk (A.filter pureB) (.n pb) (.n 2) (.n 0) offB 2 &&
  (lvlSp fn c0).check (lvlA' fn)

/-- A level loop, at core function `j0`, found and evaluated. -/
noncomputable def loopCOk (f : FnId) (j0 offA offB : ℕ) : Bool :=
  decide (f = j0 + 1) && lvlCOk (coreProgram.getD j0 default) offA offB

/-- The guarded call of level `lvl`'s loop `f`. -/
def lvlCall (lvl : ℕ) (f : FnId) : Stmt :=
  .callIf (.n (5 * lvl + 3)) f [.n (5 * lvl + 4), .n (5 * lvl + 5), .n (valf% «da_levels» "tree")]

/-- **Entry `k` of `dlTab`, evaluated.** -/
noncomputable def dlCEntryOk (k : ℕ) : Bool :=
  let e := dlEntry k
  let fn := coreProgram.getD e.2.2.1 default
  (chk 1 fn.body).isSome && (storesOf 1 fn.body).isEmpty &&
  (match splitRet fn.body with
   | some (P, _) =>
     (atomsIn P).all (fun a => !needsSide a ||
       isLoadAt (.n (5 * k + 1)) (.n (valf% «da_levels» "tree")) (4 * 2 ^ k - 4) a ||
       isLoadAt (.n (5 * k + 2)) (.n (valf% «da_levels» "tree")) (4 * 2 ^ k - 3) a) &&
     P.all (fun s => match s with
       | .atom _ => true
       | .callIf .. => (List.range k).any fun lvl => stmtEqb s (lvlCall lvl (e.2.2.2.getD lvl 0))
       | _ => false)
   | none => false) &&
  (List.range k).all fun lvl =>
    loopCOk (e.2.2.2.getD lvl 0) (dlLoopAt k lvl) (off k lvl) (off k (lvl + 1))

end
end LeanVM.Guest.Functions.Da
