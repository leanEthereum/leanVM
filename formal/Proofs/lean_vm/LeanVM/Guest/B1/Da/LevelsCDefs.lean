/-
  LeanVM.Guest.B1.Da.LevelsCDefs

  `da_levels`, completely: the honest tree memory, and the checks the completeness proof
  evaluates.
-/

module

public import LeanVM.Guest.B1.Da.LevelsTab
public import LeanVM.Guest.B1.Fwd.Canon
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.da_levels__L

/-!
# `da_levels`, completely: definitions

`TreeMem rd tree k leaves`: the memory an honest run of `da_levels(tree, 2^k, k)` reads and writes,
every level's cells (`treeLvl`) at its offset. `lvlCOk`: a level loop evaluates (`Fwd.chk`), its only
side conditions are those of `lvlAtoms`, its stores the node's three cells through the next level's
pointer, and its pointers are products of pure atoms. `dlCEntryOk k`: the specialization evaluates,
its side conditions its three loads of the root, its calls the guarded level loops, every loop
checked.
-/

namespace LeanVM.Guest.B1.Da

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest LeanVM.Guest.B1.Main LeanVM.Guest.B1.Fwd

@[expose] public section

/-- **The honest memory of `da_levels` over `2^k` leaves at `tree`**: level `l`'s cells at
`tree·g^(off k l)`. -/
def TreeMem (rd : Reader) (tree : E) (k : ℕ) (leaves : List LeanPcs.Digest320) : Prop :=
  ∀ l ≤ k, ReadsAt rd (tree * gen ^ off k l) (treeCells (treeLvl leaves l))

/-- **A level loop, evaluated.** -/
noncomputable def lvlCOk (fn : Fn) (offA offB : ℕ) : Bool :=
  let A := atomsIn (loopPre fn)
  let pa := if offA = 0 then 6 else 8
  let pb := if offA = 0 then 11 else 13
  (chk 3 fn.body).isSome &&
  (loopPre fn).all (fun s => match s with | .atom _ => true | _ => false) &&
  A.all (fun a => !needsSide a || decide (a ∈ lvlAtoms pa pb (pb + 1))) &&
  decide (storesOf 3 fn.body = lvlStores pb (pb + 1)) &&
  ptrOk (A.filter pureB) (.n pa) (.n 2) (.n 0) offA 6 &&
  ptrOk (A.filter pureB) (.n pb) (.n 2) (.n 0) offB 3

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
       isLoadAt (.n (5 * k + 1)) (.n (valf% «da_levels» "tree")) (6 * 2 ^ k - 6) a ||
       isLoadAt (.n (5 * k + 2)) (.n (valf% «da_levels» "tree")) (6 * 2 ^ k - 5) a ||
       isLoadAt (.n (5 * k + 3)) (.n (valf% «da_levels» "tree")) (6 * 2 ^ k - 4) a) &&
     P.all (fun s => match s with
       | .atom _ => true
       | .callIf .. => (List.range k).any fun lvl => stmtEqb s (lvlCall lvl (e.2.2.2.getD lvl 0))
       | _ => false)
   | none => false) &&
  (List.range k).all fun lvl =>
    loopCOk (e.2.2.2.getD lvl 0) (dlLoopAt k lvl) (off k lvl) (off k (lvl + 1))

end
end LeanVM.Guest.B1.Da
