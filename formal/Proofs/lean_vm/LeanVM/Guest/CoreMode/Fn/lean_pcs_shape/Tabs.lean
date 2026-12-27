/-
  LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.Tabs

  The window and split tables at the `tabs` parameter of every function from `main`'s loop over the
  raw leanPCS statement down to a level (`tabsAll`), carried down from `main`'s call of
  `exponent_tables`.
-/

module

import LeanVM.Guest.CoreMode.Fam.RefAll
public import LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.PqPre
import LeanVM.Guest.CoreMode.Fn.verify_bus_gkr.GlCaller
import LeanVM.Guest.CoreMode.Fam.ResF
import LeanVM.Guest.B1.LeanPcs.Interface
import LeanVM.Guest.B1.Bits.Tables
import LeanVM.Guest.EndExecW
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main
import LeanVM.Guest.Data.Consts
import LeanVM.Core.Value.Bits

/-!
# The tables down to a level

`main` builds the exponent tables once (`exponent_tables`) and passes
`tabs = g_squares · g^WIN_TAB_AT` to its loop over the raw leanPCS statement. From there every
function passes the same word on: `verify_lean_pcs_statement`, its loop, `lean_pcs_claim_opening_proof`,
`lean_pcs_open`, its loop over the levels, a level. `TabC` says, at an instance of each, that its `tabs`
parameter holds the window and split tables (`WinTabs`, `SplitTabs`); `tabC_all` gives it at every
honest instance, and `tabsAll` is what `PqPre.lean` assumes (`TabsAll`).
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory
    LeanVM.Guest.B1
open LeanVM.Guest.B1.LeanPcs
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- The window and split tables at `t`. -/
def TabsAt (rd : Reader) (t : E) : Prop := WinTabs rd t ∧ SplitTabs rd t

/-- **The tables at an instance's `tabs` parameter**, by function: `main`'s loop over the raw
leanPCS statements, `verify_lean_pcs_statement`, its loop, `lean_pcs_claim_opening_proof`, `lean_pcs_open`, its loop
over the levels, a level. -/
def TabC (r : PRef) (J : Inst) : Prop :=
  (∀ σ bufs kids, J.t = .node fn_idx% «main_loop5» σ bufs kids → TabsAt r.img.read (σ (.n 5))) ∧
  (∀ σ bufs kids, J.t = .node fn_idx% «verify_lean_pcs_statement» σ bufs kids →
      TabsAt r.img.read (σ (.n 1))) ∧
  (∀ σ bufs kids, J.t = .node fn_idx% «verify_lean_pcs_statement_loop0» σ bufs kids →
    TabsAt r.img.read (σ (.n 3))) ∧
  (∀ σ bufs kids, J.t = .node fn_idx% «lean_pcs_claim_opening_proof» σ bufs kids →
      TabsAt r.img.read (σ (.n 1))) ∧
  (∀ σ bufs kids, J.t = .node fn_idx% «lean_pcs_open» σ bufs kids → TabsAt r.img.read (σ (.n 4))) ∧
  (∀ σ bufs kids, J.t = .node fn_idx% «lean_pcs_open_loop0» σ bufs kids → TabsAt r.img.read (σ (.n 5))) ∧
  (∀ σ bufs kids, J.t = .node fn_idx% «lean_pcs_level__L1_L6» σ bufs kids →
      TabsAt r.img.read (σ (.n 3))) ∧
  (∀ σ bufs kids, J.t = .node fn_idx% «lean_pcs_level__L0_L5» σ bufs kids →
      TabsAt r.img.read (σ (.n 3))) ∧
  (∀ σ bufs kids, J.t = .node fn_idx% «lean_pcs_final» σ bufs kids → TabsAt r.img.read (σ (.n 3)))

/-- **`a = v · g^e`**, the constant recognised by the guest's powers of `g`. -/
noncomputable def mulConstB (atoms : List Atom) (a v : V) (e : ℕ) : Bool := atoms.any fun
  | .mul d x c =>
      Memory.vBeq d a && Memory.vBeq x v && ((Res.constOf atoms c).bind Res.powOf == some e)
  | _ => false

/-- Every call of `g` passes its caller's value `k'` at the parameter `k`. -/
noncomputable def passB (g : FnId) (k k' : ℕ) (body : List Stmt) : Bool :=
  Res.sitesB (fun f args _ ↦ f != g || match args[k]? with
    | some a => Memory.vBeq a (.n k')
    | none => false) body

/-- `main`'s value `g_squares`, the exponent tables' base. -/
abbrev mainGsq : V := .n (val% «main» "g_squares")

/-- `main` enters its loop over the raw leanPCS statement on `g_squares · g^WIN_TAB_AT`,
`g_squares` the return of its call of `exponent_tables`. -/
noncomputable def mainTabsB : Bool :=
  Res.scanCall
      (fun f args rets ↦ f == fn_idx% «exponent_tables» && args.isEmpty && rets == [mainGsq])
    (fn% «main»).body &&
  Res.sitesB (fun f args _ ↦ f != fn_idx% «main_loop5» || match args[5]? with
    | some a => mulConstB (Res.topAtoms (fn% «main»).body) a mainGsq winTabAt
    | none => false) (fn% «main»).body

end

public section

/-! ## The bodies' checks -/

theorem main_tabs : mainTabsB = true := by decide +kernel

theorem tab_sites :
    passB fn_idx% «main_loop5» 5 5 (fn% «main_loop5»).body = true ∧
    passB fn_idx% «verify_lean_pcs_statement» 1 5 (fn% «main_loop5»).body = true ∧
    passB fn_idx% «verify_lean_pcs_statement_loop0» 3 1
    (fn% «verify_lean_pcs_statement»).body = true ∧
    passB fn_idx% «verify_lean_pcs_statement_loop0» 3 3
    (fn% «verify_lean_pcs_statement_loop0»).body = true ∧
    passB fn_idx% «lean_pcs_claim_opening_proof» 1 3 (fn% «verify_lean_pcs_statement_loop0»).body = true ∧
    passB fn_idx% «lean_pcs_open» 4 1 (fn% «lean_pcs_claim_opening_proof»).body = true ∧
    passB fn_idx% «lean_pcs_open_loop0» 5 4 (fn% «lean_pcs_open»).body = true ∧
    passB fn_idx% «lean_pcs_open_loop0» 5 5 (fn% «lean_pcs_open_loop0»).body = true ∧
    passB fn_idx% «lean_pcs_level__L1_L6» 3 4 (fn% «lean_pcs_open»).body = true ∧
    passB fn_idx% «lean_pcs_level__L0_L5» 3 5 (fn% «lean_pcs_open_loop0»).body = true ∧
    passB fn_idx% «lean_pcs_final» 3 4 (fn% «lean_pcs_open»).body = true := by
  decide +kernel

/-- Where `tabs` sits among each function's parameters, and the functions that are no loop helpers.
-/
theorem tab_params :
    ((fn% «main_loop5»).params[5]? = some (.n 5) ∧
      (fn% «verify_lean_pcs_statement»).params[1]? = some (.n 1) ∧
      (fn% «verify_lean_pcs_statement_loop0»).params[3]? = some (.n 3) ∧
      (fn% «lean_pcs_claim_opening_proof»).params[1]? = some (.n 1) ∧
          (fn% «lean_pcs_open»).params[4]? = some (.n 4) ∧
      (fn% «lean_pcs_open_loop0»).params[5]? = some (.n 5) ∧
          (fn% «lean_pcs_level__L1_L6»).params[3]? = some (.n 3) ∧
      (fn% «lean_pcs_level__L0_L5»).params[3]? = some (.n 3) ∧ (fn% «lean_pcs_final»).params[3]? =
          some (.n 3)) ∧
    (fn% «verify_lean_pcs_statement»).loop = false ∧ (fn% «lean_pcs_claim_opening_proof»).loop = false ∧
    (fn% «lean_pcs_open»).loop = false := by
  decide +kernel

/-- The callers of the functions the tables are carried to (`Own.lean_pcs_shape.glCallers`). -/
theorem tab_callers :
    Res.glCallers.lookup fn_idx% «main_loop5» = some [fn_idx% «main»] ∧
    Res.glCallers.lookup fn_idx% «verify_lean_pcs_statement» = some [fn_idx% «main_loop5»] ∧
    Res.glCallers.lookup fn_idx% «verify_lean_pcs_statement_loop0» =
      some [fn_idx% «verify_lean_pcs_statement»] ∧
    Res.glCallers.lookup fn_idx% «lean_pcs_claim_opening_proof» =
        some [fn_idx% «verify_lean_pcs_statement_loop0»] ∧
    Res.glCallers.lookup fn_idx% «lean_pcs_open» = some [fn_idx% «lean_pcs_claim_opening_proof»] := by
  decide +kernel

/-! ## The steps -/

section

variable {rd : Reader} {σ : Val}

theorem mulConstB_sound {atoms : List Atom} {a v : V} {e : ℕ} (h : mulConstB atoms a v e = true)
    (hat : ∀ b ∈ atoms, b.Holds rd σ) : σ a = σ v * gen ^ e := by
  obtain ⟨b, hb, hp⟩ := List.any_eq_true.mp h
  cases b with
  | mul d x c =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    obtain rfl := Memory.vBeq_iff.mp h1
    obtain rfl := Memory.vBeq_iff.mp h2
    obtain ⟨w, hw, hpw⟩ := Option.bind_eq_some_iff.mp h3
    have hc : σ c = w := hat _ (constOf_sound hw)
    have hm : σ d = σ x * σ c := hat _ hb
    rw [hm, hc, powOf_sound hpw, Value.gen_pow_eq_ofK]
  | _ => cases hp

end

section

variable {r : PRef} {I J : Inst} {fI : FnId} {σI : Val} {fnI : Fn} {es : List Ev}
    {vs : List V} {c : Call}

/-- A callee's parameter is its caller's value, where every call of it passes that value there. -/
theorem pass_word (K : KidCtx r I J fI σI fnI es vs c) {g : FnId} {k k' : ℕ}
    (hsite : passB g k k' fnI.body = true) {fn : Fn} (hfn : coreProgram.find? g = some fn)
    (hv : fn.params[k]? = some (.n k)) {σ : Val} {bufs : List ℕ} {kids : List Tree}
    (hJt : J.t = .node g σ bufs kids) : σ (.n k) = σI (.n k') := by
  have hs := Res.calls_sites hsite K.hw c K.hc
  rw [K.callee hJt, bne_self_eq_false, Bool.false_or] at hs
  split at hs
  · rename_i a ha
    rw [K.words hJt hfn hv ha, Memory.vBeq_iff.mp hs]
  · cases hs

end

/-- **`main` hands its loop the tables**: `g_squares · g^WIN_TAB_AT`, `g_squares` the return of
`exponent_tables`. -/
theorem main_loop_tabs {r : PRef} (hr : r.Ok) {I J : Inst} {σI : Val} {fnI : Fn} {es : List Ev}
    {vs : List V} {c : Call} (K : KidCtx r I J fn_idx% «main» σI fnI es vs c) {σ : Val}
    {bufs : List ℕ} {kids : List Tree} (hJt : J.t = .node fn_idx% «main_loop5» σ bufs kids) :
    TabsAt r.img.read (σ (.n 5)) := by
  obtain rfl : fnI = fn% «main» := Option.some.inj (K.hfI.symm.trans (find% «main»))
  obtain ⟨hp5, -⟩ := tab_params.1
  have hm := main_tabs
  rw [mainTabsB, Bool.and_eq_true] at hm
  obtain ⟨hcall, hsite⟩ := hm
  -- the tables at `g_squares`
  obtain ⟨g, args, rets, hp, he⟩ := scanCall_sound hcall K.hw
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hp
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hp
  obtain ⟨bufsI, kidsI, hIt⟩ := K.hIt
  obtain ⟨args', rets', hv⟩ := inst_valid' hr K.hI hIt
  obtain ⟨fn', hf', -, es', vs', hw', -, -, hk⟩ := hv
  obtain rfl : fn% «main» = fn' := Option.some.inj ((find% «main»).symm.trans hf')
  rw [K.hw] at hw'
  obtain ⟨rfl, -⟩ := Out.ret.inj hw'
  have hrel := Tree.KidsValid.rel σI kidsI (calls es) hk _ (mem_calls_of_call he) rfl
  have h3 : B1.ExpTables r.img.read (σI mainGsq) ∧ B1.ExpWinTab r.img.read (σI mainGsq) ∧
      B1.ExpSplitTab r.img.read (σI mainGsq) :=
    B1.exponent_tables_holds.1 (hr.log28.trans (by decide)) _ _ _ hrel
  -- the argument
  have hs := Res.calls_sites hsite K.hw c K.hc
  rw [K.callee hJt, bne_self_eq_false, Bool.false_or] at hs
  split at hs
  · rename_i a ha
    rw [K.words hJt (find% «main_loop5») hp5 ha, mulConstB_sound hs K.atoms]
    exact leanPcsPre_of_exp (slot := 0) h3.2.1 h3.2.2
  · cases hs

/-- **The tables pass down a call.** -/
theorem tabC_step {r : PRef} (hr : r.Ok) :
    Res.KidStep coreProgram r.img.read r.H (honestInsts coreProgram r.fs r.H r.hdr r.T)
    (TabC r) := by
  intro I hI fI σI bufsI kidsI hIt fnI hfI es vs hw hh i c J hci hJS hk _ _ hname hval hph hQ
  have K : KidCtx r I J fI σI fnI es vs c :=
      ⟨hI, hJS, ⟨bufsI, kidsI, hIt⟩, hfI, hw, hh, ⟨i, hci⟩, hname, hval, hph⟩
  obtain ⟨s55, s5v, svl, sll, slp, spo, sol, sll0, so1, sl0, sof⟩ := tab_sites
  obtain ⟨⟨p5, pv, pl, pp, po, pl0, p1, p0, pf⟩, hnv, hnp, hno⟩ := tab_params
  obtain ⟨c5, cv, cl, cp, co⟩ := tab_callers
  obtain ⟨-, hnl1, hnl0, hnf, -⟩ := shape_params.1
  obtain ⟨c0, -, cl1, cl0, -, cf, -, -⟩ := shape_callers
  obtain ⟨q5, qv, ql, qp, qo, ql0, q1, q0, qf⟩ := hQ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `main`'s loop: entered by `main`, or by itself
    intro σ bufs kids hJt
    rcases gl_caller hfI hw K.hc c5 (K.callee hJt) with h | ⟨rfl, -⟩
    · obtain rfl := List.mem_singleton.mp h
      exact main_loop_tabs hr K hJt
    · obtain rfl : fnI = fn% «main_loop5» := Option.some.inj (hfI.symm.trans (find% «main_loop5»))
      rw [pass_word K s55 (find% «main_loop5») p5 hJt]
      exact q5 σI bufsI kidsI hIt
  · intro σ bufs kids hJt
    obtain rfl := K.caller (K.callee hJt) cv (find% «verify_lean_pcs_statement») hnv
    obtain rfl : fnI = fn% «main_loop5» := Option.some.inj (hfI.symm.trans (find% «main_loop5»))
    rw [pass_word K s5v (find% «verify_lean_pcs_statement») pv hJt]
    exact q5 σI bufsI kidsI hIt
  · intro σ bufs kids hJt
    rcases gl_caller hfI hw K.hc cl (K.callee hJt) with h | ⟨rfl, -⟩
    · obtain rfl := List.mem_singleton.mp h
      obtain rfl : fnI = fn% «verify_lean_pcs_statement» :=
        Option.some.inj (hfI.symm.trans (find% «verify_lean_pcs_statement»))
      rw [pass_word K svl (find% «verify_lean_pcs_statement_loop0») pl hJt]
      exact qv σI bufsI kidsI hIt
    · obtain rfl : fnI = fn% «verify_lean_pcs_statement_loop0» :=
        Option.some.inj (hfI.symm.trans (find% «verify_lean_pcs_statement_loop0»))
      rw [pass_word K sll (find% «verify_lean_pcs_statement_loop0») pl hJt]
      exact ql σI bufsI kidsI hIt
  · intro σ bufs kids hJt
    obtain rfl := K.caller (K.callee hJt) cp (find% «lean_pcs_claim_opening_proof») hnp
    obtain rfl : fnI = fn% «verify_lean_pcs_statement_loop0» :=
      Option.some.inj (hfI.symm.trans (find% «verify_lean_pcs_statement_loop0»))
    rw [pass_word K slp (find% «lean_pcs_claim_opening_proof») pp hJt]
    exact ql σI bufsI kidsI hIt
  · intro σ bufs kids hJt
    obtain rfl := K.caller (K.callee hJt) co (find% «lean_pcs_open») hno
    obtain rfl : fnI = fn% «lean_pcs_claim_opening_proof» :=
        Option.some.inj (hfI.symm.trans (find% «lean_pcs_claim_opening_proof»))
    rw [pass_word K spo (find% «lean_pcs_open») po hJt]
    exact qp σI bufsI kidsI hIt
  · intro σ bufs kids hJt
    rcases gl_caller hfI hw K.hc c0 (K.callee hJt) with h | ⟨rfl, -⟩
    · obtain rfl := List.mem_singleton.mp h
      obtain rfl : fnI = fn% «lean_pcs_open» := Option.some.inj (hfI.symm.trans (find% «lean_pcs_open»))
      rw [pass_word K sol (find% «lean_pcs_open_loop0») pl0 hJt]
      exact qo σI bufsI kidsI hIt
    · obtain rfl : fnI = fn% «lean_pcs_open_loop0» :=
        Option.some.inj (hfI.symm.trans (find% «lean_pcs_open_loop0»))
      rw [pass_word K sll0 (find% «lean_pcs_open_loop0») pl0 hJt]
      exact ql0 σI bufsI kidsI hIt
  · intro σ bufs kids hJt
    obtain rfl := K.caller (K.callee hJt) cl1 (find% «lean_pcs_level__L1_L6») hnl1
    obtain rfl : fnI = fn% «lean_pcs_open» := Option.some.inj (hfI.symm.trans (find% «lean_pcs_open»))
    rw [pass_word K so1 (find% «lean_pcs_level__L1_L6») p1 hJt]
    exact qo σI bufsI kidsI hIt
  · intro σ bufs kids hJt
    obtain rfl := K.caller (K.callee hJt) cl0 (find% «lean_pcs_level__L0_L5») hnl0
    obtain rfl : fnI = fn% «lean_pcs_open_loop0» :=
        Option.some.inj (hfI.symm.trans (find% «lean_pcs_open_loop0»))
    rw [pass_word K sl0 (find% «lean_pcs_level__L0_L5») p0 hJt]
    exact ql0 σI bufsI kidsI hIt
  · intro σ bufs kids hJt
    obtain rfl := K.caller (K.callee hJt) cf (find% «lean_pcs_final») hnf
    obtain rfl : fnI = fn% «lean_pcs_open» := Option.some.inj (hfI.symm.trans (find% «lean_pcs_open»))
    rw [pass_word K sof (find% «lean_pcs_final») pf hJt]
    exact qo σI bufsI kidsI hIt

/-- **The tables at every honest instance** of the functions from `main`'s loop down to a level. -/
theorem tabC_all {r : PRef} (hr : r.Ok) :
    ∀ J ∈ honestInsts coreProgram r.fs r.H r.hdr r.T, TabC r J := by
  refine insts_all hr (tabC_step hr) fun J hm ↦ ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro σ bufs kids hJt <;>
    exact absurd (hm _ _ _ _ hJt) (by decide)

/-- **The tables at the levels' `tabs`** (`TabsAll`, what `pqPre_all` assumes). -/
theorem tabsAll : TabsAll := by
  intro r hr J hJ f σ bufs kids hJt
  obtain ⟨-, -, -, -, -, -, q1, q0, qf⟩ := tabC_all hr J hJ
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with rfl | rfl
    · exact q1 σ bufs kids hJt
    · exact q0 σ bufs kids hJt
  · subst h
    exact qf σ bufs kids hJt

end

end LeanVM.Guest.EndExec
