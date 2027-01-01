/-
  LeanVM.Guest.B1.Terminal.TermFacts

  `check_opening_terminal`'s body, checked by the kernel for its completeness: its evaluation
  pattern, its stores, its buffers, its calls.
-/

module

public import LeanVM.Guest.B1.Tables.FlatAt
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.check_opening_terminal
import LeanVM.Core.StmtsAppend
public import LeanVM.Guest.B1.Terminal.Template
public import LeanVM.Guest.B1.Fwd.Eval
import LeanVM.Guest.B1.Terminal.HoldsOf
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.LitRef

/-!
# `check_opening_terminal`'s body, for completeness

`termPre`, the body before its `ret` (`term_body'`): the head, the selectors, the claims' blocks
(`termClaims.1`) and the tail before its `ret`. By kernel evaluation: it defines its values in
order (`term_chk`), it has no store
(`term_stores`), it is flat, takes no address, allocates its three buffers (`term_allocs`: the
prefix chains at `zeta` and `chi`, the out-of-domain claim's chain) and
makes its calls in order (`term_callSF`).
-/

namespace LeanVM.Guest.B1.VerifySub

set_option guest.valFn "check_opening_terminal"

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Core.Memory LeanVM.Guest.B1.Fwd

@[expose] public section

/-- The tail before its `ret`. -/
def termTailPre : List Stmt := (termTailT v% "slot_w" v% "claims_sum" v% "lam_out").dropLast

/-- **`check_opening_terminal`'s statements before its `ret`.** -/
def termPre : List Stmt := termHeadT ⧺ selsT ⧺ termClaims.1 ⧺ termTailPre

theorem termTail_split : termTailT v% "slot_w" v% "claims_sum" v% "lam_out" = termTailPre ⧺ [.ret []] := by
  simp only [termTailPre, termTailT]; rfl

theorem termT_split : termT = termPre ⧺ [.ret []] := by
  rw [termT, termClaims_end, termTail_split, termPre]
  simp only [List.append_assoc]

theorem find_term : coreProgram.find? fn_idx% «check_opening_terminal» = some fn% «check_opening_terminal»
    :=
  coreProgram_find?_at (j := idx% «check_opening_terminal») rfl

theorem term_body' : (fn% «check_opening_terminal»).body = termPre ⧺ [.ret []] := by
  obtain ⟨fn, hf, -, hb⟩ := termFound
  rw [find_term, Option.some.injEq] at hf
  subst hf
  exact hb.trans termT_split

theorem term_params : (fn% «check_opening_terminal»).params = (List.range 18).map Core.V.n := by
  obtain ⟨fn, hf, hp, -⟩ := termFound
  rw [find_term, Option.some.injEq] at hf
  subst hf
  rw [hp]; rfl

/-- The template is the core data's body. -/
theorem termT_body : termT = (fn% «check_opening_terminal»).body := termT_split.trans term_body'.symm

/-- The statements before the `ret` are the core data's body's. -/
theorem termPre_body : termPre = (fn% «check_opening_terminal»).body.dropLast := by
  rw [term_body', List.dropLast_concat]

/-- The body's facts below, by one kernel evaluation of the core data. -/
private theorem term_facts : chk 18 termT = some lit% (v% "slot_w" + 10) ∧ storesOf 18 termT = [] ∧
    termPre.all Stmt.flat = true ∧ termPre.filterMap Main.Stmt.addrS = [] ∧
    termPre.filterMap Main.Stmt.allocSz = [(.n v% "zeta_eq_chain", .inl 35), (.n v% "chi_eq_chain", .inl 35),
        (.n v% "ood_chain", .inl 33)] := by
  rw [termT_body, termPre_body]
  decide +kernel

theorem term_chk : chk 18 termT = some lit% (v% "slot_w" + 10) := term_facts.1

theorem term_stores : storesOf 18 termT = [] := term_facts.2.1

theorem term_flat : termPre.all Stmt.flat = true := term_facts.2.2.1

theorem term_addrs : termPre.filterMap Main.Stmt.addrS = [] := term_facts.2.2.2.1

theorem term_allocs : termPre.filterMap Main.Stmt.allocSz = [(.n v% "zeta_eq_chain", .inl 35),
    (.n v% "chi_eq_chain", .inl 35), (.n v% "ood_chain", .inl 33)] := term_facts.2.2.2.2

theorem term_not_loop : coreProgram.loop fn_idx% «check_opening_terminal» = false := by decide +kernel

/-! ## The calls -/

/-- No dispatch. -/
def noDispB : Stmt → Bool
  | .dispatch .. => false
  | _ => true

theorem callSF_of_noDisp (σ : Val) {l : List Stmt} (h : l.all noDispB = true) :
    l.filterMap (Stmt.callSF σ) = l.filterMap Main.Stmt.callS :=
  List.filterMap_congr fun s hs => by
    have := List.all_eq_true.mp h s hs
    cases s <;> simp_all [Stmt.callSF, noDispB]

theorem head_noDisp : termHeadT.all noDispB = true := by decide +kernel

/-- The claims' blocks have no dispatch and no call, by one kernel evaluation of them. -/
private theorem claims_facts :
    termClaims.1.all noDispB = true ∧ termClaims.1.filterMap Main.Stmt.callS = [] := by
  decide +kernel

theorem claims_noDisp : termClaims.1.all noDispB = true := claims_facts.1

theorem tail_noDisp : termTailPre.all noDispB = true := by decide +kernel

theorem head_callS : termHeadT.filterMap Main.Stmt.callS =
    [(none, fn_idx% «eq_prefix_chain», [.n v% "zeta_eq_chain", .n v% "s1#0", .n v% "zeta", .n v% "point1",
        .n v% "g_bus_mu"], []),
      (none, fn_idx% «eq_prefix_chain», [.n v% "chi_eq_chain", .n v% "s3#0", .n v% "chi", .n v% "point1",
          .n v% "g_zc_n"], []),
      (none, fn_idx% «selector_tables», [.n v% "point", .n v% "point1"], [.n v% "sel_eq"])] := by decide +kernel

theorem claims_callS : termClaims.1.filterMap Main.Stmt.callS = [] := claims_facts.2

theorem tail_callS : termTailPre.filterMap Main.Stmt.callS =
    [(none, fn_idx% «ring_switch_weight», [.n v% "z_vals", .n v% "point1", .n v% "c_table", .n v% "s23#2"],
        [.n v% "s23#0"]),
      (none, fn_idx% «eq_prefix_chain», [.n v% "ood_chain", .n v% "lam_out", .n v% "ood_z", .n v% "point1",
          .n v% "gmv"], [])] := by
  decide +kernel

/-- Committed column `c`'s selector's call. -/
noncomputable def selCall (σ : Val) (c : ℕ) : Option V × FnId × List V × List V :=
  (none, colSelNames.getD (logG (σ (.n (selKap c).2.1))) 0,
    [.n (selStart c), .n v% "sel_eq", .n ((selKap c).2.2 + 1)], [.n (selV c)])

theorem kapT_callSF (σ : Val) (src adj r : ℕ) : (kapT src adj r).1.filterMap (Stmt.callSF σ) = [] := by
  unfold kapT; split <;> rfl

theorem selBlock_callSF (σ : Val) (c : ℕ) : (selBlockT c).filterMap (Stmt.callSF σ) = [selCall σ c] := by
  rw [selBlockT, List.filterMap_append, List.filterMap_append, selKap, kapT_callSF]
  rfl

theorem sels_callSF (σ : Val) :
    selsT.filterMap (Stmt.callSF σ) = (List.range Tables.nCommittedCols).map (selCall σ) := by
  rw [selsT, List.filterMap_flatMap,
    show (fun c => (selBlockT c).filterMap (Stmt.callSF σ)) = fun c => [selCall σ c] from
      funext fun c => selBlock_callSF σ c]
  generalize List.range Tables.nCommittedCols = l
  induction l with
  | nil => rfl
  | cons c l ih => simp only [List.flatMap_cons, List.map_cons, ih, List.singleton_append]

/-- **The calls, in order.** -/
theorem term_callSF (σ : Val) : termPre.filterMap (Stmt.callSF σ) =
    ([(none, fn_idx% «eq_prefix_chain», [.n v% "zeta_eq_chain", .n v% "s1#0", .n v% "zeta", .n v% "point1",
        .n v% "g_bus_mu"], []),
      (none, fn_idx% «eq_prefix_chain», [.n v% "chi_eq_chain", .n v% "s3#0", .n v% "chi", .n v% "point1",
          .n v% "g_zc_n"], []),
      (none, fn_idx% «selector_tables», [.n v% "point", .n v% "point1"], [.n v% "sel_eq"])] : List
          (Option V × FnId × List V × List V)) ++
    (List.range Tables.nCommittedCols).map (selCall σ) ++
    ([(none, fn_idx% «ring_switch_weight», [.n v% "z_vals", .n v% "point1", .n v% "c_table", .n v% "s23#2"],
        [.n v% "s23#0"]),
      (none, fn_idx% «eq_prefix_chain», [.n v% "ood_chain", .n v% "lam_out", .n v% "ood_z", .n v% "point1",
          .n v% "gmv"], [])] :
      List (Option V × FnId × List V × List V)) := by
  rw [termPre, List.filterMap_append, List.filterMap_append, List.filterMap_append,
    callSF_of_noDisp σ head_noDisp, head_callS, sels_callSF, callSF_of_noDisp σ claims_noDisp,
    claims_callS, callSF_of_noDisp σ tail_noDisp, tail_callS, List.append_nil]

end
end LeanVM.Guest.B1.VerifySub
