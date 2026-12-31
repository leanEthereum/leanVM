/-
  LeanVM.Guest.B1.Tables.Vt.Base

  `verify_tables`' body as facts of a valuation: its chunks, read by position.
-/

module

public import LeanVM.Guest.CoreRef
public import LeanVM.Guest.B1.Tables.Basic
public import LeanVM.Guest.CoreData
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_tables»
import LeanVM.Core.StmtsAppend
import LeanVM.KernelRfl
import LeanVM.Guest.KernelLit
meta import Lean.Elab.Term
public import LeanVM.Guest.Data.NameStrings

/-!
# `verify_tables`' body

`verify_tables` is one function of thousands of statements, stored in chunks
(`core% «verify_tables» c0`, `c1`, …, the last ending in its `ret`). Its soundness reads each fact it
needs off a chunk, by position (`VtH.atom`, `VtH.slice`, …), the kernel checking each statement read
against the chunk: a valuation satisfying every chunk is what `vt_unfold` gives.

Two weaker readings, each what a family of lemmas needs, so that soundness and completeness share
those lemmas: `VtF`, every block inside the window `x@10 ..< air_acc@6+1` holds (the forms, the
evaluations, the air terms); `VtP`, every pure atom and every read of the bus weights holds (the bus
sides' totals). `VtH.toF` and `VtH.toP` give them from `VtH`; the completeness proof gives them of
the honest valuation (`vtF_of_vsh`, `vtP_honest`).
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core

meta section

open Lean Elab Term Meta

/-- The elements of a list literal. -/
partial def vtListElems (e : Expr) (acc : Array Expr := #[]) : MetaM (Array Expr) := do
  match e.getAppFnArgs with
  | (``List.cons, #[_, x, xs]) => vtListElems xs (acc.push x)
  | (``List.nil, #[_]) => return acc
  | _ => throwError "vt_tab%: not a list literal{indentExpr e}"

/-- A list literal of `ty`. -/
def vtListLit (ty : Expr) (l : List Expr) : Expr :=
  l.foldr (mkApp3 (Lean.mkConst ``List.cons [.zero]) ty) (mkApp (Lean.mkConst ``List.nil [.zero]) ty)

/-- `l` cut into lists of `n`, within `f` cuts. -/
def vtCuts {α : Type} (n : Nat) : Nat → List α → List (List α)
  | 0, _ => []
  | f + 1, l => if l.isEmpty then [] else l.take n :: vtCuts n f (l.drop n)

/-- `verify_tables`' chunks, the constants its body concatenates. -/
def vtChunkConsts : MetaM (Array Expr) := do
  let c := `LeanVM.Guest.Fn ++ `«verify_tables» ++ `core ++ `body
  let some (.defnInfo v) := (← getEnv).find? c | throwError "vt_chunks%: no body"
  let (``Core.flatR, #[_, l]) := v.value.getAppFnArgs | throwError "vt_chunks%: not a concatenation{indentExpr v.value}"
  vtListElems l

/-- `vt_init%`: `verify_tables`' chunks but the last. -/
syntax (name := vtInitStx) "vt_init%" : term

def elabVtInit : TermElab := fun _ _ => do
  return vtListLit (mkApp (Lean.mkConst ``List [.zero]) (Lean.mkConst ``Core.Stmt)) (← vtChunkConsts).pop.toList

/-- `vt_last%`: `verify_tables`' last chunk, which ends in its `ret`. -/
syntax (name := vtLastStx) "vt_last%" : term

def elabVtLast : TermElab := fun _ _ => return (← vtChunkConsts).back!

/-- `vt_tab%`: `vtPre`'s statements, each chunk's literal cut into lists of `32`. -/
syntax (name := vtTabStx) "vt_tab%" : term

def elabVtTab : TermElab := fun _ _ => do
  let cs ← (← vtChunkConsts).mapM fun c ↦ do
    let some (.defnInfo v) := (← getEnv).find? c.constName! | throwError "vt_tab%: no chunk {c}"
    vtListElems v.value
  let st := Lean.mkConst ``Core.Stmt
  let lst := mkApp (Lean.mkConst ``List [.zero]) st
  return vtListLit (mkApp (Lean.mkConst ``List [.zero]) lst)
    ((cs.pop.push cs.back!.pop).toList.map fun g ↦ vtListLit lst ((vtCuts 32 100 g.toList).map (vtListLit st)))

end

attribute [local term_elab vtInitStx] elabVtInit
attribute [local term_elab vtLastStx] elabVtLast
attribute [local term_elab vtTabStx] elabVtTab

@[expose] public section

/-- The chunks of `verify_tables`' body but the last. -/
noncomputable def vtInit : List (List Stmt) := vt_init%

/-- The last chunk of `verify_tables`' body. -/
noncomputable def vtLast : List Stmt := vt_last%

/-- The chunks of `verify_tables`' body, the last without its `ret`. -/
noncomputable def vtChunks : List (List Stmt) := vtInit ++ [vtLast.dropLast]

/-- `verify_tables`' returned values. -/
def vtRets : List V := [.n (val% «verify_tables» "s73#0"), .n (val% «verify_tables» "s73#0[1]"),
  .n (val% «verify_tables» "s73#0[2]"), .n (val% «verify_tables» "s73#0[3]"), .n (val% «verify_tables» "s73#0[4]"),
  .n (val% «verify_tables» "s73#0[5]")]

/-- `verify_tables`' statements before its `ret`. -/
noncomputable def vtPre : List Stmt := vtChunks.flatten

theorem vtPre_noRet : Stmt.noRetList vtPre = true :=
  Core.noRetList_flatten vtChunks (by decide +kernel)

private theorem vtLast_ret : vtLast.getLast? = some (.ret vtRets) := by kernel_rfl

private theorem body_chunks : (core% «verify_tables» body) = Core.flatR (vtInit ++ [vtLast]) := by kernel_rfl

theorem verify_tables_body : (core% «verify_tables» body) = vtPre ⧺ [.ret vtRets] := by
  rw [body_chunks, Core.flatR_eq, vtPre, vtChunks, List.flatten_append, List.flatten_append, List.flatten_singleton,
    List.flatten_singleton, List.append_assoc, List.dropLast_append_getLast? _ vtLast_ret]

noncomputable def vtCheck : Bool :=
  fnIs coreProgram (fn_idx% «verify_tables») ((List.range 16).map V.n)
    (core% «verify_tables» body)

theorem vtCheck_eq : vtCheck = true := by decide +kernel

theorem vtFound : ∃ fn : Fn, coreProgram.find? fn_idx% «verify_tables» = some fn ∧
    fn.params = (List.range 16).map V.n ∧
    fn.body = vtPre ⧺ [.ret vtRets] := by
  obtain ⟨fn, hf, hp, hb⟩ := fnIs_sound vtCheck_eq
  exact ⟨fn, hf, hp, hb.trans verify_tables_body⟩

/-- `vtPre` by chunk, each in lists of `32` statements, as a literal (`vt_tab%`, cut from the chunks' literals when this
module is elaborated; `vtTab_chunks` checks it). -/
noncomputable def vtTab : List (List (List Stmt)) := vt_tab%

private theorem vtTab_chunks : vtTab.map List.flatten = vtChunks := by kernel_rfl

theorem vtTab_flatten : (vtTab.map List.flatten).flatten = vtPre := congrArg List.flatten vtTab_chunks

/-- The lengths of `vtTab`'s groups. -/
kernel_lit vtTabLensG : List ℕ := vtTab.map fun g ↦ g.flatten.length

/-- The lengths of `vtTab`'s lists. -/
kernel_lit vtTabLensB : List (List ℕ) := vtTab.map fun g ↦ g.map List.length

/-- `vtPre` from position `n` (`vtPre_drop`), as the kernel reads it fast: the groups and lists of
`vtTab` before `n` passed by their lengths, a few dozen statements walked at most. Every kernel
check of a statement of `verify_tables` at a position reads it so. -/
noncomputable def vtAt (n : ℕ) : List Stmt := dropFlat2 vtTabLensG vtTabLensB vtTab n

theorem vtPre_drop (n : ℕ) : vtPre.drop n = vtAt n := by
  rw [vtAt, ← vtTabLensG_eq, ← vtTabLensB_eq, dropFlat2_eq, vtTab_flatten]

/-- The valuation `σ` satisfies every statement of `verify_tables` before its `ret`. -/
def VtH (rd : Reader) (σ : Val) : Prop :=
  ∃ kret : List E → Prop, Stmt.HoldsList (coreProgram.Rel rd) rd σ vtPre True kret

/-- **`verify_tables` unfolded**: a valuation of its parameters, satisfying its body, returning
`vtRets`. -/
theorem vt_unfold {rd : Reader} {args rets : List E}
    (h : coreProgram.Rel rd fn_idx% «verify_tables» args rets) :
    ∃ σ : Val, (List.range 16).map (fun k ↦ σ (.n k)) = args ∧ VtH rd σ ∧
      vtRets.map σ = rets := by
  obtain ⟨fn, hf, hpar, hb⟩ := vtFound
  obtain ⟨σ, hp, hbd, hr⟩ := (tb_rel_pre hf hb vtPre_noRet args rets).mp h
  refine ⟨σ, ?_, ⟨_, hbd⟩, hr⟩
  rw [← hp, hpar, List.map_map]
  rfl

section Read

variable {rd : Reader} {σ : Val}

theorem VtH.atom (h : VtH rd σ) (n : ℕ) (a : Atom)
    (heq : stmtsEqb [.atom a] ((vtPre.drop n).take 1) = true) : a.Holds rd σ := by
  obtain ⟨k, h⟩ := h
  exact tb_holds_atom vtPre_noRet h n a heq

theorem VtH.slice (h : VtH rd σ) (n : ℕ) (blk : List Stmt)
    (heq : stmtsEqb blk ((vtPre.drop n).take blk.length) = true) :
    ∃ kret : List E → Prop, Stmt.HoldsList (coreProgram.Rel rd) rd σ blk True kret := by
  obtain ⟨k, h⟩ := h
  exact ⟨k, tb_holds_slice vtPre_noRet h n blk heq⟩

theorem VtH.call (h : VtH rd σ) (n : ℕ) (f : FnId) (args rets : List V)
    (heq : stmtsEqb [.call f args rets] ((vtPre.drop n).take 1) = true) :
    coreProgram.Rel rd f (args.map σ) (rets.map σ) := by
  obtain ⟨k, h⟩ := h
  exact tb_holds_call vtPre_noRet h n f args rets heq

theorem VtH.callIf (h : VtH rd σ) (n : ℕ) (c : V) (f : FnId)
    (args : List V) (heq : stmtsEqb [.callIf c f args] ((vtPre.drop n).take 1) = true) :
    IsInK (σ c) ∧ (σ c ≠ 0 → coreProgram.Rel rd f (args.map σ) []) := by
  obtain ⟨k, h⟩ := h
  exact tb_holds_callIf vtPre_noRet h n c f args heq

theorem VtH.dispatch (h : VtH rd σ) (n : ℕ) (x : V) (fs : List FnId)
    (args rets : List V)
    (heq : stmtsEqb [.dispatch x fs args rets] ((vtPre.drop n).take 1) = true) :
    ∃ (j : ℕ) (h : j < fs.length), σ x = ofK (Parameters.addressOfIndex j) ∧
      coreProgram.Rel rd fs[j] (args.map σ) (rets.map σ) := by
  obtain ⟨k, h⟩ := h
  exact tb_holds_dispatch vtPre_noRet h n x fs args rets heq

/-! The same at `vtAt`: what a kernel check of a statement at a position evaluates fast. -/

theorem VtH.atomAt (h : VtH rd σ) (n : ℕ) (a : Atom)
    (heq : stmtsEqb [.atom a] ((vtAt n).take 1) = true) : a.Holds rd σ :=
  h.atom n a (vtPre_drop n ▸ heq)

theorem VtH.sliceAt (h : VtH rd σ) (n : ℕ) (blk : List Stmt)
    (heq : stmtsEqb blk ((vtAt n).take blk.length) = true) :
    ∃ kret : List E → Prop, Stmt.HoldsList (coreProgram.Rel rd) rd σ blk True kret :=
  h.slice n blk (vtPre_drop n ▸ heq)

theorem VtH.callAt (h : VtH rd σ) (n : ℕ) (f : FnId) (args rets : List V)
    (heq : stmtsEqb [.call f args rets] ((vtAt n).take 1) = true) :
    coreProgram.Rel rd f (args.map σ) (rets.map σ) :=
  h.call n f args rets (vtPre_drop n ▸ heq)

theorem VtH.callIfAt (h : VtH rd σ) (n : ℕ) (c : V) (f : FnId) (args : List V)
    (heq : stmtsEqb [.callIf c f args] ((vtAt n).take 1) = true) :
    IsInK (σ c) ∧ (σ c ≠ 0 → coreProgram.Rel rd f (args.map σ) []) :=
  h.callIf n c f args (vtPre_drop n ▸ heq)

theorem VtH.dispatchAt (h : VtH rd σ) (n : ℕ) (x : V) (fs : List FnId)
    (args rets : List V)
    (heq : stmtsEqb [.dispatch x fs args rets] ((vtAt n).take 1) = true) :
    ∃ (j : ℕ) (h : j < fs.length), σ x = ofK (Parameters.addressOfIndex j) ∧
      coreProgram.Rel rd fs[j] (args.map σ) (rets.map σ) :=
  h.dispatch n x fs args rets (vtPre_drop n ▸ heq)

/-! ## The window and the pure atoms -/

/-- The window's first statement. -/
abbrev vtFLo : ℕ := pos% «verify_tables» "x@7"

/-- The window's end: the final check (`assert air_acc == claim`). -/
abbrev vtFHi : ℕ := pos% «verify_tables» "air_acc@6" + 1

/-- **Every block read inside the window holds.** -/
def VtF (rd : Reader) (σ : Val) : Prop :=
  ∀ (n : ℕ) (blk : List Stmt), stmtsEqb blk ((vtPre.drop n).take blk.length) = true →
    vtFLo ≤ n → n + blk.length ≤ vtFHi →
      ∃ kret : List E → Prop, Stmt.HoldsList (coreProgram.Rel rd) rd σ blk True kret

theorem VtF.slice (h : VtF rd σ) (n : ℕ) (blk : List Stmt)
    (heq : stmtsEqb blk ((vtPre.drop n).take blk.length) = true)
    (hr : vtFLo ≤ n ∧ n + blk.length ≤ vtFHi := by decide) :
    ∃ kret : List E → Prop, Stmt.HoldsList (coreProgram.Rel rd) rd σ blk True kret :=
  h n blk heq hr.1 hr.2

theorem VtF.atom (h : VtF rd σ) (n : ℕ) (a : Atom)
    (heq : stmtsEqb [.atom a] ((vtPre.drop n).take 1) = true)
    (hr : vtFLo ≤ n ∧ n + 1 ≤ vtFHi := by decide) : a.Holds rd σ := by
  obtain ⟨_, hs⟩ := h.slice n [.atom a] heq hr
  exact hs.1

/-- `VtF.slice` at `vtAt`, what a kernel check evaluates fast. -/
theorem VtF.sliceAt (h : VtF rd σ) (n : ℕ) (blk : List Stmt)
    (heq : stmtsEqb blk ((vtAt n).take blk.length) = true)
    (hr : vtFLo ≤ n ∧ n + blk.length ≤ vtFHi := by decide) :
    ∃ kret : List E → Prop, Stmt.HoldsList (coreProgram.Rel rd) rd σ blk True kret :=
  h.slice n blk (vtPre_drop n ▸ heq) hr

/-- `VtF.atom` at `vtAt`, what a kernel check evaluates fast. -/
theorem VtF.atomAt (h : VtF rd σ) (n : ℕ) (a : Atom)
    (heq : stmtsEqb [.atom a] ((vtAt n).take 1) = true)
    (hr : vtFLo ≤ n ∧ n + 1 ≤ vtFHi := by decide) : a.Holds rd σ :=
  h.atom n a (vtPre_drop n ▸ heq) hr

/-- The atoms `VtP` keeps: constants, sums, copies, products of older values, reads through
`fp_w` below `16`. -/
def okP : Atom → Bool
  | .load _ p off => decide (p = .n (val% «verify_tables» "fp_w")) && decide (off < 16)
  | .const .. => true
  | .add .. => true
  | .copy .. => true
  | .mul d x y => decide (x.idx < d.idx) && decide (y.idx < d.idx)
  | _ => false

/-- **The kept atoms of `vtPre` hold.** -/
def VtP (rd : Reader) (σ : Val) : Prop :=
  ∀ (n : ℕ) (a : Atom), stmtsEqb [.atom a] ((vtPre.drop n).take 1) = true → okP a = true →
    a.Holds rd σ

/-- A kept atom of `vtPre` at a position holds: its reading at `vtAt` and its kind checked by one
kernel evaluation. -/
theorem VtP.atomAt (h : VtP rd σ) (n : ℕ) (a : Atom)
    (heq : (stmtsEqb [.atom a] ((vtAt n).take 1) && okP a) = true) : a.Holds rd σ := by
  rw [Bool.and_eq_true] at heq
  exact h n a (vtPre_drop n ▸ heq.1) heq.2

theorem VtH.toF (h : VtH rd σ) : VtF rd σ := fun n blk heq _ _ ↦ h.slice n blk heq

theorem VtH.toP (h : VtH rd σ) : VtP rd σ := fun n a heq _ ↦ h.atom n a heq

end Read

end
end LeanVM.Guest.B1.Tables
