import LeanVM.Compiler.Check.Sound.PiecesSound
import LeanVM.Compiler.Complete.OfCheck
import LeanVM.Compiler.Sound.OfCheck
import LeanVMTests.Programs.Basic

/-!
# The checks on what the compiler makes of a small program

`match_arms` (two `match`es whose arms call) and `conditionals` (branches and a loop) are elaborated and placed by the
compiler while this file is elaborated. The placed functions are literals, and the kernel checks that each is sound and
complete and that its head passes, with the checks and the theorems the guest's generated modules use.
-/

set_option maxRecDepth 100000

namespace LeanVMTests.Compiler.Check.Compiled

open Lean (ToExpr toExpr mkConst mkApp2 mkApp3)
open LeanVM LeanVM.Core LeanVM.Compiler LeanVM.Semantics LeanVM.Compiler.CheckS LeanVM.Compiler.CheckT
open LeanVM.Compiler.Complete (CplChecked tmpsApartB givenOf cplChecked_of_check)
open LeanVM.Compiler.CheckC (checkC)

/-! ## The compiler's output as a term -/

instance : ToExpr LeanVM.Parameters.E where
  toTypeExpr := mkConst ``LeanVM.Parameters.E
  toExpr c := let (x, y, z) := limbsOf c; mkApp3 (mkConst ``word) (toExpr x) (toExpr y) (toExpr z)

def flags (b : KeccakFlagBits) (h : b.valid = true) : KeccakFlags := ⟨b, h⟩

/-- `ToExpr` of each type, in this order. -/
local macro "terms_of " ts:ident+ : command => do
  return ⟨Lean.mkNullNode (← ts.mapM fun t => `(deriving instance ToExpr for $t))⟩

terms_of KeccakFlagBits

instance : ToExpr KeccakFlags where
  toTypeExpr := mkConst ``KeccakFlags
  toExpr f := mkApp2 (mkConst ``flags) (toExpr f.toKeccakFlagBits)
    (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true))

terms_of Core.Seg V Dest Hint Atom Stmt Core.Fn
terms_of KVal BitsDest RHint LoopCount LHint LOp CallSite PStmt PFn Tables

/-- A compiled function: its core function, its values numbered, its returned words, its loop entry, its constant
parameters and its name; its placed code; and the codes of its values' places. -/
abbrev Out := (Core.Fn × Nat × (Bool × Option Nat) × List (Nat × LeanVM.Parameters.E) × String) ×
  PFn × List Nat

/-- The functions of a program, by the compiler, and its jump tables. -/
def compile (t : Programs.TestProgram) : Except String (List Out × Tables) := do
  let p := withConstTable ((← t.elab).map (·.1))
  let (pfs, tables) ← placeProgram p
  return ((p.zip pfs).map fun (tf, pf) => ((tf.core.renumber, tf.rets, tf.loop, tf.consts, tf.name), pf.fn,
    tf.core.numbering.2.toList.map fun v => packLoc pf.locs[v]?), tables)

/-- The value of `compile t`, as a literal. -/
local macro "compiled% " t:ident : term =>
  `(by_elab do match compile $t with
    | .ok r => return toExpr r
    | .error e => throwError e)

/-! ## The checks -/

def tfOf (o : Out) : TracedFn := let (core, rets, loop, consts, name) := o.1; ⟨core, #[], rets, loop, consts, name⟩
noncomputable def tabOf (o : Out) : PlaceTable := .ofRow ((o.2.2.length + 63) / 64) o.2.2
noncomputable def pfOf (o : Out) : Placed := ⟨o.2.1, (tabOf o).locs⟩

variable (loops : Loops) (sigs : FMap (Nat × Nat)) (tables : Tables)

/-- The soundness check, in one piece, every fact learned. -/
noncomputable def soundB (o : Out) : Bool :=
  let fn := (tfOf o).core
  let cx := ctxT loops sigs fn.id fn.params.length (tfOf o).rets
  let W := 2 ^ o.2.1.frameSize - 1
  runAt (tabOf o).places fn.params 2 &&
    chkBT.kc cx tables.shared (fun _ => 0) (tabOf o).places W fn.body none o.2.1.body (initFacts cx)
      (pieceEnd.kc W ⟨[], []⟩)

/-- The completeness check, with no table of instructions. -/
noncomputable def completeB (o : Out) : Bool :=
  tmpsApartB (tfOf o) (pfOf o) &&
    checkC (givenOf loops #[] tables o.1.1.id (tabOf o) ⟨.leaf 0, .leaf 0⟩) o.1.1 (tfOf o).rets o.2.1

/-- Every function of the program passes both. -/
noncomputable def checks (p : List Out × Tables) : Bool :=
  let l := p.1.map tfOf
  p.1.all fun o => soundB (loopTable l) (sigTable l) p.2 o && completeB (loopTable l) p.2 o

theorem checked {p : List Out × Tables} (h : checks p = true) : ∀ o ∈ p.1,
    SoundFn (loopTable (p.1.map tfOf)) (sigTable (p.1.map tfOf)) p.2.shared (tabOf o).locs (tfOf o).core (tfOf o).rets
      o.2.1.body ∧ CplChecked (loopTable (p.1.map tfOf)) #[] p.2 (tfOf o) (pfOf o) := by
  intro o ho
  have h := List.all_eq_true.mp h o ho
  simp only [soundB, completeB, Bool.and_eq_true] at h
  have hP := fun v l h => PlaceTable.locs_of_places (t := tabOf o) (v := v) (l := l) h
  exact ⟨SoundFn.of_seg hP h.1.1 (Seg.of_kc hP (fun _ _ h h1 _ => absurd h1 (by omega)) h.1.2),
    cplChecked_of_check h.2.1 rfl h.2.2⟩

/-! ## The programs -/

noncomputable def matchArms : List Out × Tables := compiled% Programs.Basic.matchArms
noncomputable def conditionals : List Out × Tables := compiled% Programs.Basic.conditionals

example : (matchArms.1.length, conditionals.1.length) = (3, 2) := by decide +kernel
example : checks matchArms = true := by decide +kernel
example : checks conditionals = true := by decide +kernel
/-- Without its first instruction, each function is refused by the soundness check and by the completeness check. -/
example : [matchArms, conditionals].all (fun (l, tables) =>
    let fs := l.map tfOf
    l.all fun (c, pf, row) =>
      let o := (c, { pf with body := pf.body.drop 1 }, row)
      !soundB (loopTable fs) (sigTable fs) tables o && !completeB (loopTable fs) tables o) = true := by
  decide +kernel

/-! ## The heads -/

/-- `o` with one return cell more. -/
def oneMoreRet (o : Out) : Out := let (core, rets, rest) := o.1; ((core, rets + 1, rest), o.2)

/-- Each function's head passes (`headOk`), and is refused with one return cell more than its `return`s have values:
its caller would store its frame pointer one cell past where it reads it. -/
example : [matchArms, conditionals].all (fun (l, _) => l.all fun o =>
    headOk (tfOf o) (pfOf o) && !headOk (tfOf (oneMoreRet o)) (pfOf (oneMoreRet o))) = true := by decide +kernel
/-- A `return` of another count than the return cells: the last one, one in a branch, one in an arm. -/
example : [retsLenLR 1 [.ret [.n 0]], retsLenLR 1 [.ret []],
    retsLenLR 1 [.ite (.n 0) [.ret [.n 0, .n 0]] [], .ret [.n 0]],
    retsLenLR 1 [.match_ (.n 0) [[.ret [.n 0]], [.ret []]], .ret [.n 0]]] = [true, false, false, false] := by
  decide +kernel

end LeanVMTests.Compiler.Check.Compiled
