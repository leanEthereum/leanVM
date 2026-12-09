/-
  LeanVM.Guest.B1.Tables.VtC.ARelIn

  **`verify_tables`' calls load from its layout**: on the honest memory and oracle, every
  statement holds with its calls by relations loading from the caller's and the own buffers only.
-/

module

public import LeanVM.Guest.B1.Tables.VtC.AMain
import LeanVM.Guest.B1.Tables.Kids.Families
import LeanVM.Guest.B1.Tables.Kids.BlockSelTab
import LeanVM.Guest.B1.Tables.Kids.Shared
import LeanVM.Guest.B1.Tables.Kids.Loop10
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_tables
import LeanVM.Guest.StmtsAppend
import LeanVM.Guest.B1.Tables.Kids.Walk
import LeanVM.Guest.B1.Tables.FlatLift
import LeanVM.Guest.Memory.PlacedIn
public import LeanVM.Guest.B1.Eq.EqPrefixRev
import LeanVM.Guest.Data.ValNames.eq_prefix_chain_rev
public import LeanVM.Guest.B1.Tables.Kids.Direct
public import LeanVM.Guest.B1.Tables.FlatAt
public import LeanVM.Guest.B1.Selectors.BlockSelectorTab
import LeanVM.Guest.B1.Tables.VtC.BStack
import LeanVM.Guest.B1.Selectors.BlockSelectorTabComplete
import LeanVM.Guest.B1.Tables.Vt.SelsAll
import LeanVM.Guest.B1.Tables.Vt.SharedT
import LeanVM.Guest.B1.Tables.Vt.SelFw
import LeanVM.Guest.B1.Tables.VtC.FData
import LeanVM.Parameters.Generator

/-!
# The calls, placed

`plainStB`: an atom, or an `ite` of atoms, whose `VSH` does not depend on the call relation
(`vsh_plain`). `verify_tables`' other statements are its `94` calls (`vt_calls`, by the kernel):
the padding weights (`pwCall`), `plus_one_run` (`porCall`), the shared selector tables (`shCall`),
the framework blocks' selectors and `index_mle` (`fwCall`, `imCall`), the table blocks' selectors
on their hinted digits (`selCall`), the slot sumcheck's tail rounds (`otrCall`),
`verify_tables_loop0`, `eq_prefix_chain_rev` and `KECCAK`'s row index MLE at `chi` (`kidxCall`).

A call's pointers are buffer bases times powers of `g` (from the statements' equations,
`kappa_base` and the shared lengths of `vt_rel_completeF`), inside the buffers (`ptr_lin`,
`ptr_own`), so the callees' `RelIn` lemmas (`Tables/Kids`) apply; `block_selector_tab`'s digits
are `g^u`, `u` a nibble (`offDigits_reads`, `btk_digit`). `vt_relIn_complete`: under
`vt_rel_completeF`'s hypotheses, every statement holds by `coreProgram.RelIn` on `RegionL` of the
caller's and the own buffers.
-/

/-!
# `eq_prefix_chain_rev`, loading from a region

`eq_prefix_run_rev_relIn`: `eq_prefix_run_rev__L{n}` (`n ≤ 32`, `[chain, out, src, b1]`) loads the
chain's `n + 1` words and `out`'s, `src`'s and `b1`'s `n` (`dloadCheck`, the kernel).
`eq_prefix_chain_rev_relIn`: on `count_g = g^n` it dispatches to it and loads nothing itself.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

theorem eprr_dload : ∀ n < 33, dloadCheck (eqPrefixRunRevNames.getD n 0) [n + 1, n, n, n] = true := by
  decide +kernel

section
variable {rd : Reader} {R : ℕ → Prop}

theorem eq_prefix_run_rev_relIn {n : ℕ} (hn : n ≤ 32) {chain out src b1 : E} {rets : List E}
    (hc : PtrIn R chain (n + 1)) (ho : PtrIn R out n) (hs : PtrIn R src n) (hb : PtrIn R b1 n)
    (h : coreProgram.Rel rd (eqPrefixRunRevNames.getD n 0) [chain, out, src, b1] rets) :
    coreProgram.RelIn rd R (eqPrefixRunRevNames.getD n 0) [chain, out, src, b1] rets :=
  relIn_of_dload (eprr_dload n (by omega)) (fun p hp ↦ by
    simp only [List.length_cons, List.length_nil] at hp
    interval_cases p
    · exact fun _ ↦ hc
    · exact fun _ ↦ ho
    · exact fun _ ↦ hs
    · exact fun _ ↦ hb) h

end

/-- `eq_prefix_chain_rev`'s statements before its `ret`. -/
def epcrPre : List Stmt :=
  [.atom (.const (.n (val% «eq_prefix_chain_rev» "s0#0")) (word (2 ^ 32) 0)),
    .atom (.rangeCheck (.n (val% «eq_prefix_chain_rev» "count_g")) (.n (val% «eq_prefix_chain_rev» "s0#1")) (.n (val% «eq_prefix_chain_rev» "s0#2")) (.n (val% «eq_prefix_chain_rev» "s0#3")) (.n (val% «eq_prefix_chain_rev» "s0#0"))),
    .dispatch (.n (val% «eq_prefix_chain_rev» "count_g")) eqPrefixRunRevNames [.n (val% «eq_prefix_chain_rev» "chain"), .n (val% «eq_prefix_chain_rev» "out"), .n (val% «eq_prefix_chain_rev» "src"), .n (val% «eq_prefix_chain_rev» "b1")] [.n (val% «eq_prefix_chain_rev» "done")]]

theorem epcr_body : Fn.body fn% «eq_prefix_chain_rev» = epcrPre ⧺ [.ret []] := by
  rw [B1.eq_prefix_chain_rev_body]; rfl

theorem epcr_flat : epcrPre.all Stmt.flat = true := by decide +kernel

/-- **`eq_prefix_chain_rev` loads from `R`.** -/
theorem eq_prefix_chain_rev_relIn {rd : Reader} {R : ℕ → Prop} {chain out src b1 : E} {n : ℕ}
    (hn : n ≤ 32) {rets : List E} (hc : PtrIn R chain (n + 1)) (ho : PtrIn R out n)
    (hs : PtrIn R src n) (hb : PtrIn R b1 n)
    (h : coreProgram.Rel rd fn_idx% «eq_prefix_chain_rev» [chain, out, src, b1, gen ^ n] rets) :
    coreProgram.RelIn rd R fn_idx% «eq_prefix_chain_rev» [chain, out, src, b1, gen ^ n] rets := by
  refine relIn_of_flatRel B1.find_eq_prefix_chain_rev epcr_body epcr_flat h fun σ hpar hh ↦ ?_
  rw [show Fn.params fn% «eq_prefix_chain_rev» = [.n (val% «eq_prefix_chain_rev» "chain"), .n (val% «eq_prefix_chain_rev» "out"), .n (val% «eq_prefix_chain_rev» "src"), .n (val% «eq_prefix_chain_rev» "b1"), .n (val% «eq_prefix_chain_rev» "count_g")] from rfl] at hpar
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hpar
  obtain ⟨p0, p1, p2, p3, p4⟩ := hpar
  rw [epcr_body] at hh
  simp only [epcrPre, List.cons_append, List.nil_append, Stmt.HoldsList, Stmt.Holds, Atom.Holds,
    List.map_cons, List.map_nil] at hh
  obtain ⟨-, -, ⟨j, hj, hx, hcall⟩, -⟩ := hh
  have hlen : eqPrefixRunRevNames.length = 33 := rfl
  have hjn : j = n := by
    rw [p4, gen_pow_eq_ofK] at hx
    exact gpow_injOn (by simp only [Set.mem_Iio]; omega) (by simp only [Set.mem_Iio]; omega)
      (ofK_injective hx).symm
  subst hjn
  refine ⟨fun s hs ↦ ?_, by simp [epcrPre, Stmt.loadS], fun c hc' ht ↦ ?_⟩
  · simp only [epcrPre, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · trivial
    · trivial
    · exact ⟨j, hj, by omega, hx⟩
  · simp only [epcrPre, Stmt.callSF, List.filterMap_cons, List.filterMap_nil, Main.Stmt.callS,
      List.map_cons, List.map_nil, List.mem_singleton] at hc'
    subst hc'
    have hlog : logG (σ (.n (val% «eq_prefix_chain_rev» "count_g"))) = j := by rw [hx]; exact logG_spec (by omega)
    simp only [Main.mkCall, hlog, List.map_cons, List.map_nil, p0, p1, p2, p3]
    have hname : eqPrefixRunRevNames[j] = eqPrefixRunRevNames.getD j 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    rw [hname] at hcall
    simp only [p0, p1, p2, p3] at hcall
    exact eq_prefix_run_rev_relIn (by omega) hc ho hs hb hcall

end
end LeanVM.Guest.B1.Tables


namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Fwd
open LeanVM.Guest.B1.Main (RegionL)

@[expose] public section

/-! ## Statements without calls -/

/-- An atom. -/
def atomStB : Stmt → Bool
  | .atom _ => true
  | _ => false

/-- An atom, or an `ite` of atoms. -/
def plainStB : Stmt → Bool
  | .atom _ => true
  | .ite _ z n => z.all atomStB && n.all atomStB
  | _ => false

theorem sholds_atom {C C' : CallRel} {rd : Reader} {σ : Val} {s : Stmt} (h : atomStB s = true)
    (hs : SHolds C rd σ s) : SHolds C' rd σ s := by
  cases s with
  | atom a => exact hs
  | _ => simp [atomStB] at h

theorem vsh_plain {C C' : CallRel} {rd : Reader} {σ : Val} {s : Stmt} (h : plainStB s = true)
    (hs : VSH C rd σ s) : VSH C' rd σ s := by
  cases s with
  | atom a => exact hs
  | ite c z n =>
    simp only [plainStB, Bool.and_eq_true, List.all_eq_true] at h
    exact ⟨hs.1, fun h0 s hs' ↦ sholds_atom (h.1 s hs') (hs.2.1 h0 s hs'),
      fun h0 s hs' ↦ sholds_atom (h.2 s hs') (hs.2.2 h0 s hs')⟩
  | _ => simp [plainStB] at h

/-- A dispatch on `g^m` by `C` is one by `C'` when arm `m`'s call is. -/
theorem vsh_disp {C C' : CallRel} {rd : Reader} {σ : Val} {x : V} {fs : List FnId}
    {a r : List V} {m : ℕ} (hx : σ x = gen ^ m) (hm : m < fs.length) (hfs : fs.length ≤ 64)
    (hup : C fs[m] (a.map σ) (r.map σ) → C' fs[m] (a.map σ) (r.map σ))
    (h : VSH C rd σ (.dispatch x fs a r)) : VSH C' rd σ (.dispatch x fs a r) := by
  rw [vsh_dispatch] at h ⊢
  obtain ⟨j, hj, e, hc⟩ := h
  obtain rfl : m = j := by
    rw [hx, gen_pow_eq_ofK] at e
    have := congrArg LeanVM.Guest.Memory.logG e
    rwa [LeanVM.Guest.Memory.logG_spec (e := m) (by omega),
      LeanVM.Guest.Memory.logG_spec (e := j) (by omega)] at this
  exact ⟨m, hm, by rw [hx, gen_pow_eq_ofK], hup hc⟩

/-! ## The calls -/

/-- Table `t`'s `padding_weight` dispatch. -/
def pwCall (t : ℕ) : Stmt :=
  .dispatch (.n (val% «verify_tables» "kb[2]" + t)) vtPadNames [.n (val% «verify_tables» "rows@1" + 13 * t), .n (val% «verify_tables» "zeta")]
    [.n (val% «verify_tables» "pad_weight[0]" + 13 * t), .n (val% «verify_tables» "lead@1" + 13 * t), .n (val% «verify_tables» "rest@1" + 13 * t)]

/-- The `plus_one_run` dispatch. -/
def porCall : Stmt := .dispatch (.n (val% «verify_tables» "g_bus_mu")) plusOneRunNames [.n (val% «verify_tables» "zeta1"), .n (val% «verify_tables» "zeta")] [.n (val% «verify_tables» "zeta1_done")]

/-- Table `t`'s `shared_selector_tables` call. -/
def shCall (t : ℕ) : Stmt :=
  .call fn_idx% «shared_selector_tables» [.n (vtEqV t), .n (vtGV t), .n (vtShZ t), .n (vtShZ t + 1),
    .n (vtShZ t + 2), .n (vtShLen t)] []

/-- Framework block `b`'s `block_selector` dispatch. -/
def fwCall (b : ℕ) : Stmt :=
  .dispatch (.n (vtFwW b)) vtBsNames [.n (vtFwW b + 7), .n (vtFwW b + 8), .n (vtFwW b + 9)]
    [.n (vtFwW b + 10), .n (vtFwW b + 11)]

/-- An `index_mle` dispatch on `g^κ` at `kv`. -/
def imCall (kv r : ℕ) : Stmt := .dispatch (.n kv) vtImNames [.n (val% «verify_tables» "zeta")] [.n r]

/-- A table block's `block_selector_tab` dispatch (`vtSelT`). -/
def selCall (x : ℕ × ℕ × ℕ × ℕ × Option ℕ) : Stmt :=
  .dispatch (.n (vtShLen x.2.2.2.1)) vtBstNames [.n x.2.2.1, .n (vtEqV x.2.2.2.1), .n (vtGV x.2.2.2.1)]
    [.n (vtSelE x.2.2.1 x.2.2.2.1), .n (vtSelE x.2.2.1 x.2.2.2.1 + 1)]

/-- The tail rounds' token, cursor and claim. -/
def otrArgs : List (List V) :=
  [[.n (val% «verify_tables» "nxt[2]@2"), .n (val% «verify_tables» "bfs0@1~5"), .n (val% «verify_tables» "bc_claim@1")],
    [.n (val% «verify_tables» "bfs0@1"), .n (val% «verify_tables» "cursor@2"), .n (val% «verify_tables» "bc_claim@2")],
    [.n (val% «verify_tables» "bfs0@2"), .n (val% «verify_tables» "cursor@3"), .n (val% «verify_tables» "bc_claim@3")]]

/-- The tail rounds' returns: the token, the cursor, the claim, the challenge. -/
def otrRets : List (List V) :=
  [[.n (val% «verify_tables» "bfs0@1"), .n (val% «verify_tables» "cursor@2"), .n (val% «verify_tables» "bc_claim@2"), .n (val% «verify_tables» "bc_r@1")],
    [.n (val% «verify_tables» "bfs0@2"), .n (val% «verify_tables» "cursor@3"), .n (val% «verify_tables» "bc_claim@3"), .n (val% «verify_tables» "bc_r@2")],
    [.n (val% «verify_tables» "bfs0@3"), .n (val% «verify_tables» "cursor@4"), .n (val% «verify_tables» "bc_claim@4"), .n (val% «verify_tables» "bc_r@3")]]

/-- The slot sumcheck's tail round `k` (`k < 3`). -/
def otrCall (k : ℕ) : Stmt :=
  .call fn_idx% «opening_tail_round» (otrArgs.getD k [] ++ [.n (val% «verify_tables» "tabs")]) (otrRets.getD k [])

/-- The `verify_tables_loop0` call. -/
def loopCall : Stmt :=
  .callIf (.n (val% «verify_tables» "s67#1")) fn_idx% «verify_tables_loop0» [.n (val% «verify_tables» "s67#2"), .n (val% «verify_tables» "g_zc_n"), .n (val% «verify_tables» "zc_rounds"), .n (val% «verify_tables» "tabs"), .n (val% «verify_tables» "zc_rk"), .n (val% «verify_tables» "zc_cprod")]

/-- The `eq_prefix_chain_rev` call. -/
def epcCall : Stmt := .call fn_idx% «eq_prefix_chain_rev» [.n (val% «verify_tables» "zc_peq"), .n (val% «verify_tables» "chi"), .n (val% «verify_tables» "zc_rk"), .n (val% «verify_tables» "zeta1"), .n (val% «verify_tables» "g_zc_n")] []

/-- `KECCAK`'s row index MLE at `chi`: an `index_mle` dispatch on table `5`'s `g^τ`. -/
def kidxCall : Stmt :=
  .dispatch (.n (val% «verify_tables» "kb[2]" + 5)) vtImNames [.n (val% «verify_tables» "chi")] [.n (val% «verify_tables» "col_evals[105]")]

/-- `verify_tables`' calls, in order. -/
def vtCalls : List Stmt :=
  (List.range 6).map pwCall ⧺ [porCall] ⧺ (List.range 6).map shCall ⧺
    [fwCall 0, fwCall 1, imCall (val% «verify_tables» "kb[1]") (val% «verify_tables» "coord_val@1"), fwCall 2,
      imCall (val% «verify_tables» "kappa_g@2") (val% «verify_tables» "coord_val@2")] ⧺
    (List.range 38).map (fun i ↦ selCall (vtPushSel.getD i default)) ⧺
    (List.range 32).map (fun i ↦ selCall (vtCountSel.getD i default)) ⧺
    [otrCall 0, otrCall 1, otrCall 2, loopCall, epcCall, kidxCall]

/-- **The calls, by the kernel**: the statements that are not plain. -/
theorem vt_calls : stmtsEqb (vtPre.filter fun s ↦ !plainStB s) vtCalls = true := by
  decide +kernel

theorem vt_call_mem {s : Stmt} (hs : s ∈ vtPre) (hp : plainStB s = false) : s ∈ vtCalls := by
  rw [← stmtsEqb_sound vt_calls]
  exact List.mem_filter.mpr ⟨hs, by simp [hp]⟩

/-- A framework block's `kappa_g` value, the value before its running sum, and its position. -/
def vtFwKv (b : ℕ) : ℕ := [val% «verify_tables» "kb[0]", val% «verify_tables» "kb[1]", val% «verify_tables» "kappa_g@2"].getD b 0
def vtFwPrev (b : ℕ) : Option ℕ := [none, some (val% «verify_tables» "eq_hi@1"), some (val% «verify_tables» "selector_sum@1")].getD b none
def vtFwPos (b : ℕ) : ℕ := [pos% «verify_tables» "sel_len_g@1", pos% «verify_tables» "sel_len_g@2", pos% «verify_tables» "sel_len_g@3"].getD b 0

/-- The framework blocks' statements. -/
theorem vt_fw_check : ∀ b < 3, stmtsEqb (vtFwSelT (vtFwW b) b (vtFwKv b) (vtFwPrev b))
    ((vtPre.drop (vtFwPos b)).take (vtFwSelT (vtFwW b) b (vtFwKv b) (vtFwPrev b)).length) = true := by
  intro b hb
  rw [vtPre_drop]
  interval_cases b
  · exact vtFw0_check
  · exact vtFw1_check
  · exact vtFw2_check

theorem vt_fw_idx : ∀ b < 3, vtFwKv b < vtFwW b ∧ val% «verify_tables» "zeta1" < vtFwW b ∧
    val% «verify_tables» "idxc_tab" < vtFwW b ∧ val% «verify_tables» "g_bus_mu" < vtFwW b := by
  decide

theorem vt_sel_shapes : (∀ i < 38, (vtPushSel.getD i default).2.2.2.1 < 6 ∧
      val% «verify_tables» "block_index_mle" < (vtPushSel.getD i default).2.2.1) ∧
    ∀ i < 32, (vtCountSel.getD i default).2.2.2.1 < 6 ∧
      val% «verify_tables» "block_index_mle" < (vtCountSel.getD i default).2.2.1 := by
  decide +kernel

/-! ## Regions -/

/-- The region of the caller's and the own buffers. -/
abbrev VtHonest.reg (H : VtHonest) (B : VtBases) : ℕ → Prop := RegionL (H.linL B ++ H.ownL B)

/-- **A region holding the caller's buffers and the own buffers but the round records' (`91`).** -/
def VtHonest.RegOk (H : VtHonest) (B : VtBases) (Rg : ℕ → Prop) : Prop :=
  (∀ q ∈ H.linL B, ∀ k < q.2.length, Rg (q.1 + k)) ∧
    ∀ j < 95, j ≠ 91 → ∀ k < ((H.ownW B).getD j []).length, Rg ((H.ownB B).getD j 0 + k)

/-- **The caller's buffers and the own buffers but the round records'.** -/
def VtHonest.regX (H : VtHonest) (B : VtBases) (i : ℕ) : Prop :=
  RegionL (H.linL B) i ∨ ∃ j < 95, j ≠ 91 ∧ ∃ k < ((H.ownW B).getD j []).length, i = (H.ownB B).getD j 0 + k

theorem allocVars_mem {j : ℕ} (hj : j < 95) : vtAllocVars.getD j 0 ∈ vtAllocVars := by
  rw [List.getD_eq_getElem _ _ (by rw [vtAllocVars_length]; exact hj)]
  exact List.getElem_mem _

theorem getD_length_map : ∀ (l : List (List E)) (j : ℕ),
    (l.getD j []).length = (l.map List.length).getD j 0
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, j + 1 => by simpa using getD_length_map l j

theorem shSizes_length (H : VtHonest) : H.shSizes.length = 12 := by
  simp [VtHonest.shSizes]

/-- A list index bound, by the lists' lengths. -/
local macro "len_omega" : tactic => `(tactic| (simp (config := { failIfUnchanged := false }) only
  [List.length_cons, List.length_nil, List.length_append, List.length_replicate, shSizes_length]; omega))

theorem sizes_digits (H : VtHonest) {j : ℕ} (h1 : 21 ≤ j) (h2 : j < 91) : H.sizes.getD j 0 = 9 := by
  unfold VtHonest.sizes
  rw [List.getD_append _ _ _ _ (by simp [shSizes_length]; omega),
    List.getD_append_right _ _ _ _ (by simp [shSizes_length]; omega),
    List.getD_eq_getElem _ _ (by simp [shSizes_length]; omega), List.getElem_replicate]

theorem sizes_bits (H : VtHonest) {b : ℕ} (hb : b < 3) : H.sizes.getD (18 + b) 0 = 34 := by
  unfold VtHonest.sizes
  simp only [List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by len_omega), List.getD_append_right _ _ _ _ (by len_omega),
    List.getD_append _ _ _ _ (by len_omega)]
  simp only [shSizes_length, List.length_cons, List.length_nil]
  interval_cases b <;> rfl

theorem sizes_mid (H : VtHonest) : H.sizes.getD 16 0 = H.μ := by
  unfold VtHonest.sizes
  simp only [List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by len_omega), List.getD_append_right _ _ _ _ (by len_omega),
    List.getD_append _ _ _ _ (by len_omega)]
  simp [shSizes_length]

theorem sizes_Z (H : VtHonest) : H.sizes.getD 91 0 = 105 ∧ H.sizes.getD 92 0 = 35 ∧
    H.sizes.getD 93 0 = 34 ∧ H.sizes.getD 94 0 = 35 := by
  unfold VtHonest.sizes
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  rw [List.getD_append_right _ _ _ _ (by simp [shSizes_length])] <;> simp [shSizes_length]

theorem sizes_sh (H : VtHonest) {t : ℕ} (ht : t < 6) :
    H.sizes.getD (4 + 2 * t) 0 = 8 * (H.μ - H.τ t + 1) ∧
      H.sizes.getD (5 + 2 * t) 0 = 4 * (H.μ - H.τ t + 1) := by
  have e : ∀ k < 12, H.sizes.getD (4 + k) 0 = H.shSizes.getD k 0 := by
    intro k hk
    unfold VtHonest.sizes
    simp only [List.append_assoc]
    rw [List.getD_append_right _ _ _ _ (by len_omega), List.getD_append _ _ _ _ (by len_omega)]
    simp
  rw [show 5 + 2 * t = 4 + (2 * t + 1) by omega, e _ (by omega), e _ (by omega)]
  simp only [VtHonest.shSizes]
  interval_cases t <;> exact ⟨rfl, rfl⟩

/-- **What `verify_tables`' placed calls need**: the shapes, the oracle, the memory, and what
`vt_rel_completeF` gives of `kappa_base` and the shared lengths. -/
structure VtIn (H : VtHonest) (B : VtBases) (w : ℕ → E) (rd : Reader) : Prop where
  ok : H.Ok
  hs : VtShape H
  hw : w = vtW H B
  hm : MemLay rd (H.linL B ++ H.ownL B)
  kbsh : VtKbSh H (vtσ rd w (H.args B))

section
variable {H : VtHonest} {B : VtBases} {w : ℕ → E} {rd : Reader}

theorem ptr_lin {q : ℕ × List E} (hq : q ∈ H.linL B) {j n : ℕ} (h : j + n ≤ q.2.length) :
    PtrIn (H.reg B) (ofK (addressOfIndex q.1) * gen ^ j) n := by
  refine ptrIn_mul (ptrIn_ofK fun i hi ↦ ?_)
  unfold VtHonest.reg RegionL
  exact ⟨q, List.mem_append_left _ hq, by omega, by omega⟩

theorem ptr_lin0 {q : ℕ × List E} (hq : q ∈ H.linL B) {n : ℕ} (h : n ≤ q.2.length) :
    PtrIn (H.reg B) (ofK (addressOfIndex q.1)) n := by
  simpa using ptr_lin hq (j := 0) (n := n) (by omega)

theorem ptr_own (hw : w = vtW H B) {j v : ℕ} (hj : j < 95) (hv : vtAllocVars.getD j 0 = v)
    {a n : ℕ} (h : a + n ≤ H.sizes.getD j 0) : PtrIn (H.reg B) (w v * gen ^ a) n := by
  subst hv hw
  rw [vtW_alloc H B hj]
  have hl : ((H.ownW B).getD j []).length = H.sizes.getD j 0 := by
    rw [getD_length_map, ownW_lengths]
  refine ptrIn_mul (ptrIn_ofK fun i hi ↦ ?_)
  unfold VtHonest.reg RegionL
  exact ⟨_, List.mem_append_right _ (vt_own_mem hj), by simp, by simp only; omega⟩

theorem ptr_own0 (hw : w = vtW H B) {j v : ℕ} (hj : j < 95) (hv : vtAllocVars.getD j 0 = v)
    {n : ℕ} (h : n ≤ H.sizes.getD j 0) : PtrIn (H.reg B) (w v) n := by
  simpa using ptr_own hw hj hv (a := 0) (n := n) (by omega)

theorem regOk_reg : H.RegOk B (H.reg B) :=
  ⟨fun q hq k hk ↦ ⟨q, List.mem_append_left _ hq, by omega, by omega⟩,
    fun j hj _ k hk ↦ ⟨_, List.mem_append_right _ (vt_own_mem hj), by simp, by simp only; omega⟩⟩

theorem regOk_regX : H.RegOk B (H.regX B) :=
  ⟨fun q hq k hk ↦ Or.inl ⟨q, hq, by omega, by omega⟩,
    fun j hj h91 k hk ↦ Or.inr ⟨j, hj, h91, k, hk, rfl⟩⟩

theorem regX_reg {i : ℕ} (h : H.regX B i) : H.reg B i := by
  rcases h with ⟨q, hq, h1, h2⟩ | ⟨j, hj, -, k, hk, rfl⟩
  · exact ⟨q, List.mem_append_left _ hq, h1, h2⟩
  · exact ⟨_, List.mem_append_right _ (vt_own_mem hj), by simp, by simp only; omega⟩

theorem ptr_linX {Rg : ℕ → Prop} (hRg : H.RegOk B Rg) {q : ℕ × List E} (hq : q ∈ H.linL B) {j n : ℕ}
    (h : j + n ≤ q.2.length) : PtrIn Rg (ofK (addressOfIndex q.1) * gen ^ j) n :=
  ptrIn_mul (ptrIn_ofK fun i hi ↦ hRg.1 q hq i (by omega))

theorem ptr_lin0X {Rg : ℕ → Prop} (hRg : H.RegOk B Rg) {q : ℕ × List E} (hq : q ∈ H.linL B) {n : ℕ}
    (h : n ≤ q.2.length) : PtrIn Rg (ofK (addressOfIndex q.1)) n := by
  simpa using ptr_linX hRg hq (j := 0) (n := n) (by omega)

theorem ptr_ownX {Rg : ℕ → Prop} (hRg : H.RegOk B Rg) (hw : w = vtW H B) {j v : ℕ} (hj : j < 95)
    (hv : vtAllocVars.getD j 0 = v) {a n : ℕ} (h : a + n ≤ H.sizes.getD j 0) (hj91 : j ≠ 91 := by omega) :
    PtrIn Rg (w v * gen ^ a) n := by
  subst hv hw
  rw [vtW_alloc H B hj]
  have hl : ((H.ownW B).getD j []).length = H.sizes.getD j 0 := by
    rw [getD_length_map, ownW_lengths]
  exact ptrIn_mul (ptrIn_ofK fun i hi ↦ hRg.2 j hj hj91 i (by omega))

theorem ptr_own0X {Rg : ℕ → Prop} (hRg : H.RegOk B Rg) (hw : w = vtW H B) {j v : ℕ} (hj : j < 95)
    (hv : vtAllocVars.getD j 0 = v) {n : ℕ} (h : n ≤ H.sizes.getD j 0) (hj91 : j ≠ 91 := by omega) :
    PtrIn Rg (w v) n := by
  simpa using ptr_ownX hRg hw hj hv (a := 0) (n := n) (by omega) hj91

/-! ## The valuation's values -/

local notation "σv" => vtσ rd w (H.args B)

theorem vt_p {i : ℕ} (hi : i < 18) : σv (.n i) = (H.args B).getD i 0 := vt_param rfl hi

theorem vt_s8 : σv (.n (val% «verify_tables» "zeta")) = ofK (addressOfIndex B.zeta) := vt_p (by norm_num)

theorem vt_s9 : σv (.n (val% «verify_tables» "g_bus_mu")) = gen ^ H.μ := vt_p (by norm_num)

theorem vt_s12 : σv (.n (val% «verify_tables» "g_squares")) = ofK (addressOfIndex B.sq) := vt_p (by norm_num)

theorem vt_s16 : σv (.n (val% «verify_tables» "chi")) = ofK (addressOfIndex B.chi) := vt_p (by norm_num)

theorem vt_sIdxc : σv (.n (val% «verify_tables» "idxc_tab")) = ofK (addressOfIndex B.idxc) := vt_p (by norm_num)

theorem vt_alloc' {v : ℕ} (hv : v ∈ vtAllocVars) : σv (.n v) = w v := vt_alloc_var rfl hv

theorem vt_allocJ {j : ℕ} (hj : j < 95) : σv (.n (vtAllocVars.getD j 0)) = w (vtAllocVars.getD j 0) :=
  vt_alloc' (allocVars_mem hj)

theorem vt_const {d : ℕ} {e : E} (hs : Stmt.atom (.const (.n d) e) ∈ vtPre) : σv (.n d) = e :=
  vt_goodS rfl hs

theorem vt_add {d x y : ℕ} (hs : Stmt.atom (.add (.n d) (.n x) (.n y)) ∈ vtPre) :
    σv (.n d) = σv (.n x) + σv (.n y) :=
  vt_goodS rfl hs

theorem vt_mulF {d x y : ℕ} (hs : Stmt.atom (.mul (.n d) (.n x) (.n y)) ∈ vtPre) (h1 : x < d)
    (h2 : y < d) : σv (.n d) = σv (.n x) * σv (.n y) := by
  have g : GoodS rd vtSL w σv (fixNe (.atom (.mul (.n d) (.n x) (.n y)))) := vt_goodS rfl hs
  simp only [fixNe, GoodS, Good] at g
  rwa [ite_pos' (show (V.n x).idx < (V.n d).idx ∧ (V.n y).idx < (V.n d).idx from ⟨h1, h2⟩)] at g

theorem vt_mulB {d x y : ℕ} (hs : Stmt.atom (.mul (.n d) (.n x) (.n y)) ∈ vtPre) (h : d < x) :
    σv (.n x) = σv (.n d) * (σv (.n y))⁻¹ := by
  have g : GoodS rd vtSL w σv (fixNe (.atom (.mul (.n d) (.n x) (.n y)))) := vt_goodS rfl hs
  simp only [fixNe, GoodS, Good] at g
  rwa [ite_neg' (show ¬((V.n x).idx < (V.n d).idx ∧ (V.n y).idx < (V.n d).idx) from
    fun h' ↦ absurd h'.1 (by show ¬x < d; omega))] at g

theorem gen_div {a b : ℕ} (h : b ≤ a) : gen ^ a * (gen ^ b)⁻¹ = gen ^ (a - b) :=
  (pow_sub₀ _ gen_ne_zero h).symm

theorem vt_kbt (I : VtIn H B w rd) {t : ℕ} (ht : t < 6) : σv (.n (val% «verify_tables» "kb[2]" + t)) = gen ^ H.τ t := by
  have := I.kbsh.1 (2 + t) (by omega)
  rw [show val% «verify_tables» "kb[0]" + (2 + t) = val% «verify_tables» "kb[2]" + t by omega,
    show 2 + t = t + 1 + 1 by omega] at this
  rw [this]
  simp only [List.cons_append, List.nil_append, List.getD_cons_succ]
  rw [vtTauList_getD ht]

theorem vt_kb0 (I : VtIn H B w rd) : σv (.n (val% «verify_tables» "kb[0]")) = 1 := by simpa using I.kbsh.1 0 (by norm_num)

theorem vt_kb1 (I : VtIn H B w rd) : σv (.n (val% «verify_tables» "kb[1]")) = gen ^ H.lm := by
  simpa using I.kbsh.1 1 (by norm_num)

theorem vt_nμ (I : VtIn H B w rd) : H.n ≤ H.μ := by
  obtain ⟨t, ht, e⟩ := vt_n_ex I.hs.hr
  rw [← e]; exact I.hs.hτμ t ht

theorem vt_gzc (hw : w = vtW H B) : σv (.n (val% «verify_tables» "g_zc_n")) = gen ^ H.n := by
  have g : GoodS rd vtSL w σv
      (fixNe (.atom (.hint (.witness "zc_tau_max" (.stack [.n (val% «verify_tables» "g_zc_n")]))))) :=
    vt_goodS rfl (vt_mem_at (pos% «verify_tables» "g_zc_n") _ (by decide +kernel))
  have := g (.n (val% «verify_tables» "g_zc_n")) (by simp)
  rw [this, hw]; exact (vtW_misc H B).2.1

theorem vt_zeta1v : σv (.n (val% «verify_tables» "zeta1")) = w (val% «verify_tables» "zeta1") := by
  have := vt_allocJ (H := H) (B := B) (w := w) (rd := rd) (j := 16) (by norm_num)
  rwa [vtAllocVars_head.2.2.2.2.1] at this

/-- `zeta1`'s buffer in a region holding the own buffers but the round records'. -/
theorem vt_zeta1_ptrX {Rg : ℕ → Prop} (hRg : H.RegOk B Rg) (hw : w = vtW H B) {a n : ℕ} (h : a + n ≤ H.μ) :
    PtrIn Rg (w (val% «verify_tables» "zeta1") * gen ^ a) n :=
  ptr_ownX hRg hw (j := 16) (by norm_num) vtAllocVars_head.2.2.2.2.1 (by rw [sizes_mid]; exact h)

/-! ## Each family -/

theorem vt_pw_up (I : VtIn H B w rd) {Rg : ℕ → Prop} (hRg : H.RegOk B Rg) {t : ℕ} (ht : t < 6)
    (h : VSH (coreProgram.Rel rd) rd σv (pwCall t)) :
    VSH (coreProgram.RelIn rd Rg) rd σv (pwCall t) := by
  have h31 : H.τ t < 31 := I.hs.hτ31 t ht
  have hl : vtPadNames.length = 31 := by simp [vtPadNames]
  refine vsh_disp (vt_kbt I ht) (by rw [hl]; exact h31) (by rw [hl]; norm_num) (fun hc ↦ ?_) h
  simp only [vtPadNames, List.getElem_map, List.getElem_range, List.map_cons, List.map_nil] at hc ⊢
  refine padding_weight_relIn h31 ?_ hc
  rw [vt_s8]
  exact ptr_lin0X hRg (q := (B.zeta, H.point)) (by simp [VtHonest.linL]) (I.hs.hτμ t ht)

theorem vt_por_up (I : VtIn H B w rd) {Rg : ℕ → Prop} (hRg : H.RegOk B Rg)
    (h : VSH (coreProgram.Rel rd) rd σv porCall) :
    VSH (coreProgram.RelIn rd Rg) rd σv porCall := by
  have hμ : H.μ < 33 := I.hs.hμ33
  have hl : plusOneRunNames.length = 34 := rfl
  have hm' : H.μ < plusOneRunNames.length := by rw [hl]; omega
  refine vsh_disp vt_s9 hm' (by rw [hl]; norm_num) (fun hc ↦ ?_) h
  simp only [List.map_cons, List.map_nil] at hc ⊢
  rw [← List.getD_eq_getElem _ 0 hm'] at hc ⊢
  refine plus_one_run_relIn (by omega) ?_ ?_ hc
  · rw [vt_zeta1v]
    simpa using vt_zeta1_ptrX hRg I.hw (a := 0) (n := H.μ) (by omega)
  · rw [vt_s8]
    exact ptr_lin0X hRg (q := (B.zeta, H.point)) (by simp [VtHonest.linL]) le_rfl

/-- Table `t`'s shared tables' pointers: the oracle's allocations. -/
theorem vt_shptr {t : ℕ} (ht : t < 6) :
    σv (.n (vtEqV t)) = w (vtShV t + 11) ∧ σv (.n (vtGV t)) = w (vtShV t + 15) := by
  obtain ⟨-, eE, eG⟩ := vtSh_vals t ht
  have hm : ∀ s ∈ vtShAT t, s ∈ vtPre := fun s hs ↦
    vt_mem_slice (n := vtShA t) (by rw [vtPre_drop]; exact vtShAT_check t ht) hs
  have c1 : σv (.n (vtShV t + 12)) = σv (.n (vtShV t + 11)) :=
    vt_goodS rfl (hm (.atom (.copy (.n (vtShV t + 12)) (.n (vtShV t + 11)))) (by simp [vtShAT]))
  have c2 : σv (.n (vtShV t + 16)) = σv (.n (vtShV t + 15)) :=
    vt_goodS rfl (hm (.atom (.copy (.n (vtShV t + 16)) (.n (vtShV t + 15)))) (by simp [vtShAT]))
  have a1 : vtShV t + 11 ∈ vtAllocVars := (vtAllocVars_Sh t ht).1 ▸ allocVars_mem (by omega)
  have a2 : vtShV t + 15 ∈ vtAllocVars := (vtAllocVars_Sh t ht).2 ▸ allocVars_mem (by omega)
  rw [eE, eG, c1, c2, vt_alloc' a1, vt_alloc' a2]
  exact ⟨rfl, rfl⟩

theorem vt_sh_up (I : VtIn H B w rd) {Rg : ℕ → Prop} (hRg : H.RegOk B Rg) {t : ℕ} (ht : t < 6)
    (h : VSH (coreProgram.Rel rd) rd σv (shCall t)) :
    VSH (coreProgram.RelIn rd Rg) rd σv (shCall t) := by
  have hτ : H.τ t ≤ H.μ := I.hs.hτμ t ht
  have hμ : H.μ < 33 := I.hs.hμ33
  have hlen := I.kbsh.2 t ht
  obtain ⟨ep, eg⟩ := vt_shptr (H := H) (B := B) (w := w) (rd := rd) ht
  have hz0 : 733 ≤ vtShZ t := by unfold vtShZ; omega
  have mem : ∀ s ∈ vtShCT t, s ∈ vtPre := fun s hs ↦
    vt_mem_slice (n := vtShC t) (by rw [vtPre_drop]; exact vtShCT_check t ht) hs
  have ez := vt_mulF (H := H) (B := B) (w := w) (rd := rd)
    (mem (.atom (.mul (.n (vtShZ t)) (.n 4) (.n (20 + t)))) (by simp [vtShCT])) (by omega) (by omega)
  have ez1 := vt_mulF (H := H) (B := B) (w := w) (rd := rd)
    (mem (.atom (.mul (.n (vtShZ t + 1)) (.n 731) (.n (20 + t)))) (by simp [vtShCT])) (by omega) (by omega)
  have egs := vt_mulF (H := H) (B := B) (w := w) (rd := rd)
    (mem (.atom (.mul (.n (vtShZ t + 2)) (.n 8) (.n (20 + t)))) (by simp [vtShCT])) (by omega) (by omega)
  have kb : σv (.n (20 + t)) = gen ^ H.τ t := vt_kbt I ht
  obtain ⟨sE, sG⟩ := sizes_sh H ht
  simp only [shCall, vsh_call, List.map_cons, List.map_nil] at h ⊢
  rw [hlen] at h ⊢
  refine shared_selector_tables_relIn (by omega) ?_ ?_ ?_ ?_ ?_ h
  · rw [ep]
    exact ptr_own0X hRg I.hw (j := 4 + 2 * t) (by omega) (vtAllocVars_Sh t ht).1 (by rw [sE]; omega)
  · rw [eg]
    exact ptr_own0X hRg I.hw (j := 5 + 2 * t) (by omega) (vtAllocVars_Sh t ht).2 (by rw [sG]; omega)
  · rw [ez, kb, vt_s8]
    exact ptr_linX hRg (q := (B.zeta, H.point)) (by simp [VtHonest.linL]) (by
      show H.τ t + (H.μ - H.τ t) ≤ H.μ; omega)
  · rw [ez1, kb, vt_zeta1v]
    exact vt_zeta1_ptrX hRg I.hw (by omega)
  · rw [egs, kb, vt_s12]
    exact ptr_linX hRg (q := (B.sq, expTableWordsW)) (by simp [VtHonest.linL]) (by
      rw [length_expTableWordsW, show (2 : ℕ) ^ winTabBits = 2048 from rfl]; omega)

theorem vt_fw_kv (I : VtIn H B w rd) {b : ℕ} (hb : b < 3) :
    σv (.n (vtFwKv b)) = gen ^ ([0, H.lm, 19].getD b 0) := by
  interval_cases b
  · show σv (.n (val% «verify_tables» "kb[0]")) = gen ^ 0
    rw [vt_kb0 I, pow_zero]
  · exact vt_kb1 I
  · show σv (.n (val% «verify_tables» "kappa_g@2")) = gen ^ 19
    rw [vt_mulF (H := H) (B := B) (w := w) (rd := rd) (d := val% «verify_tables» "kappa_g@2")
        (x := val% «verify_tables» "kb[0]") (y := val% «verify_tables» "kappa_g@2~0")
        (vt_mem_at (pos% «verify_tables» "kappa_g@2") _ (by decide +kernel)) (by decide) (by decide),
      vt_const (H := H) (B := B) (w := w) (rd := rd) (d := val% «verify_tables» "kappa_g@2~0") (e := word 524288 0)
        (vt_mem_at (pos% «verify_tables» "kappa_g@2~0") _ (by decide +kernel)), show (524288 : ℕ) = 2 ^ 19 by norm_num,
      word_two_pow (by norm_num), vt_kb0 I, one_mul]

theorem vt_fw_up (I : VtIn H B w rd) {Rg : ℕ → Prop} (hRg : H.RegOk B Rg) {b : ℕ} (hb : b < 3)
    (h : VSH (coreProgram.Rel rd) rd σv (fwCall b)) :
    VSH (coreProgram.RelIn rd Rg) rd σv (fwCall b) := by
  have hμ : H.μ < 33 := I.hs.hμ33
  have hκ : [0, H.lm, 19].getD b 0 ≤ H.μ := by
    have h1 : H.lm ≤ H.μ := I.hs.hlmμ
    have h2 : 19 ≤ H.μ := I.hs.h19
    interval_cases b <;> simp <;> omega
  obtain ⟨hkvW, hz1, hidx, hgm⟩ := vt_fw_idx b hb
  generalize hκd : [0, H.lm, 19].getD b 0 = κ at hκ
  have e0 : σv (.n (vtFwKv b)) = gen ^ κ := by rw [← hκd]; exact vt_fw_kv I hb
  have mem : ∀ s ∈ vtFwSelT (vtFwW b) b (vtFwKv b) (vtFwPrev b), s ∈ vtPre :=
    fun s hs ↦ vt_mem_slice (vt_fw_check b hb) hs
  have hjv : vtAllocVars.getD (18 + b) 0 = vtFwW b + 6 := vtAllocVars_F b hb
  generalize vtFwKv b = kv at hkvW e0 mem
  unfold fwCall at h ⊢
  generalize vtFwW b = v at hkvW hz1 hidx hgm mem hjv h ⊢
  have ew : σv (.n v) = gen ^ (H.μ - κ) := by
    rw [vt_mulB (mem (.atom (.mul (.n (val% «verify_tables» "g_bus_mu")) (.n v) (.n kv))) (by simp [vtFwSelT])) hgm,
      vt_s9, e0, gen_div hκ]
  have e7 := vt_mulF (H := H) (B := B) (w := w) (rd := rd)
    (mem (.atom (.mul (.n (v + 7)) (.n (v + 6)) (.n kv))) (by simp [vtFwSelT])) (by omega)
    (by omega)
  have e8 := vt_mulF (H := H) (B := B) (w := w) (rd := rd)
    (mem (.atom (.mul (.n (v + 8)) (.n (val% «verify_tables» "zeta1")) (.n kv))) (by simp [vtFwSelT])) (by omega) (by omega)
  have e9 := vt_mulF (H := H) (B := B) (w := w) (rd := rd)
    (mem (.atom (.mul (.n (v + 9)) (.n (val% «verify_tables» "idxc_tab")) (.n kv))) (by simp [vtFwSelT])) (by omega) (by omega)
  have a6 : σv (.n (v + 6)) = w (v + 6) := by
    rw [← hjv]; exact vt_allocJ (by omega)
  have hl : vtBsNames.length = 34 := by simp [vtBsNames]
  refine vsh_disp ew (by rw [hl]; omega) (by rw [hl]; norm_num) (fun hc ↦ ?_) h
  simp only [vtBsNames, List.getElem_map, List.getElem_range, List.map_cons,
    List.map_nil] at hc ⊢
  refine block_selector_relIn (by omega) ?_ ?_ ?_ hc
  · rw [e7, a6, e0]
    exact ptr_ownX hRg I.hw (j := 18 + b) (by omega) hjv (by rw [sizes_bits H hb]; omega)
  · rw [e8, vt_zeta1v, e0]
    exact vt_zeta1_ptrX hRg I.hw (by omega)
  · rw [e9, vt_sIdxc, e0]
    exact ptr_linX hRg (q := (B.idxc, vtIdxcW)) (by simp [VtHonest.linL]) (by
      simp only [vtIdxcW, List.length_map, List.length_range]; omega)

theorem vt_im_up (I : VtIn H B w rd) {Rg : ℕ → Prop} (hRg : H.RegOk B Rg) {b r : ℕ} (hb : b = 1 ∨ b = 2)
    (h : VSH (coreProgram.Rel rd) rd σv (imCall (vtFwKv b) r)) :
    VSH (coreProgram.RelIn rd Rg) rd σv (imCall (vtFwKv b) r) := by
  have hμ : H.μ < 33 := I.hs.hμ33
  have hκ : [0, H.lm, 19].getD b 0 ≤ H.μ := by
    have h1 : H.lm ≤ H.μ := I.hs.hlmμ
    have h2 : 19 ≤ H.μ := I.hs.h19
    rcases hb with rfl | rfl <;> simp <;> omega
  have hl : vtImNames.length = 34 := by simp [vtImNames]
  refine vsh_disp (vt_fw_kv I (by omega)) (by rw [hl]; omega) (by rw [hl]; norm_num)
    (fun hc ↦ ?_) h
  simp only [vtImNames, List.getElem_map, List.getElem_range, List.map_cons,
    List.map_nil] at hc ⊢
  refine index_mle_relIn (by omega) ?_ hc
  rw [vt_s8]
  exact ptr_lin0X hRg (q := (B.zeta, H.point)) (by simp [VtHonest.linL]) hκ

/-- **`block_selector_tab`'s digits**: nibbles of the offset above `τ`. -/
theorem vt_digits {sb : E} {off τ n : ℕ} (hob : off < 2 ^ (τ + n)) (hn : n ≤ 36)
    (h : ReadsAt rd sb (offDigits off τ)) :
    ∀ k < btN n, ∃ u < 2 ^ btW n k, LoadHolds rd sb k (gen ^ u) := by
  intro k hk
  have hr := offDigits_reads hn hob h
  have hbl : (selBitsOf off τ n).length = n := selBitsOf_length _ _ _
  have hlen : k < (nibDigits (selBitsOf off τ n)).length := by
    simp only [nibDigits, List.length_map, List.length_range, hbl]; exact hk
  refine ⟨btkU n (selBitsOf off τ n) k, btkU_lt _ _ _, ?_⟩
  have := hr k hlen
  rwa [← List.getD_eq_getElem _ 0 hlen, btk_digit hbl hk] at this

theorem vt_sel_up (I : VtIn H B w rd) {Rg : ℕ → Prop} (hRg : H.RegOk B Rg)
    {x : ℕ × ℕ × ℕ × ℕ × Option ℕ}
    (ht : x.2.2.2.1 < 6) (hw0 : val% «verify_tables» "block_index_mle" < x.2.2.1)
    {j : ℕ} (hj1 : 21 ≤ j) (hj : j < 91) (hjv : vtAllocVars.getD j 0 = x.2.2.1) {off : ℕ}
    (hob : off < 2 ^ H.μ)
    (hdig : ReadsAt rd (w x.2.2.1) (offDigits off (H.τ x.2.2.2.1)))
    (h : VSH (coreProgram.Rel rd) rd σv (selCall x)) :
    VSH (coreProgram.RelIn rd Rg) rd σv (selCall x) := by
  obtain ⟨b, pos, v, t, prev⟩ := x
  simp only at ht hw0 hjv hdig
  have hμ : H.μ < 33 := I.hs.hμ33
  have hτ : H.τ t ≤ H.μ := I.hs.hτμ t ht
  have av : σv (.n v) = w v := by
    rw [← hjv]; exact vt_allocJ (by omega)
  obtain ⟨ep, eg⟩ := vt_shptr (H := H) (B := B) (w := w) (rd := rd) ht
  obtain ⟨sE, sG⟩ := sizes_sh H ht
  have hl : vtBstNames.length = 34 := by simp [vtBstNames]
  refine vsh_disp (I.kbsh.2 t ht) (by rw [hl]; omega) (by rw [hl]; norm_num) (fun hc ↦ ?_) h
  simp only [vtBstNames, List.getElem_map, List.getElem_range, List.map_cons,
    List.map_nil] at hc ⊢
  refine block_selector_tab_relIn (by omega) ?_ ?_ ?_ ?_ hc
  · rw [av]
    exact ptr_own0X hRg I.hw (by omega) hjv (by
      rw [sizes_digits H hj1 hj]; simp only [btN]; omega)
  · rw [av]
    exact vt_digits (by rw [show H.τ t + (H.μ - H.τ t) = H.μ by omega]; exact hob) (by omega)
      hdig
  · rw [ep]
    exact ptr_own0X hRg I.hw (j := 4 + 2 * t) (by omega) (vtAllocVars_Sh t ht).1 (by rw [sE]; omega)
  · rw [eg]
    exact ptr_own0X hRg I.hw (j := 5 + 2 * t) (by omega) (vtAllocVars_Sh t ht).2 (by rw [sG]; omega)

/-- The stream's length: past the nonce, three words a round. -/
theorem vt_curW_len (I : VtIn H B w rd) : 15 + 3 * H.n ≤ H.curW.length := by
  simp only [VtHonest.curW, VtHonest.words, List.length_append, List.length_cons, List.length_nil,
    I.ok.hx4, I.ok.hbcW, I.ok.hxR]
  omega

theorem vt_loop_up (I : VtIn H B w rd) (h : VSH (coreProgram.Rel rd) rd σv loopCall) :
    VSH (coreProgram.RelIn rd (H.reg B)) rd σv loopCall := by
  unfold loopCall at h ⊢
  refine ⟨h.1, fun hne ↦ ?_⟩
  have hc := h.2 hne
  have egz := vt_gzc (rd := rd) I.hw
  have e1 : σv (.n (val% «verify_tables» "s67#1")) = 1 + gen ^ H.n := by
    rw [vt_add (d := val% «verify_tables» "s67#1") (x := val% «verify_tables» "s67#0") (y := val% «verify_tables» "g_zc_n")
        (vt_mem_at (pos% «verify_tables» "s67#1") _ (by decide +kernel)),
      vt_const (vt_mem_at (pos% «verify_tables» "s67#0") (.atom (.const (.n (val% «verify_tables» "s67#0")) (word 1 0)))
        (by decide +kernel)),
      word_one, egz]
  have e2 : σv (.n (val% «verify_tables» "s67#2")) = gen ^ 0 := by
    rw [vt_const (vt_mem_at (pos% «verify_tables» "s67#2") (.atom (.const (.n (val% «verify_tables» "s67#2")) (word 1 0)))
      (by decide +kernel)), word_one, pow_zero]
  have hK : 0 < H.n := by
    rcases Nat.eq_zero_or_pos H.n with h0 | h0
    · exact absurd (by rw [e1, h0, pow_zero]; exact CharTwo.add_self_eq_zero 1) hne
    · exact h0
  obtain ⟨z0, z1, z2, z3⟩ := vtAllocVars_Z
  have aR : σv (.n (val% «verify_tables» "zc_rounds")) = w (val% «verify_tables» "zc_rounds") := by
    rw [← z0]; exact vt_allocJ (by norm_num)
  have aP : σv (.n (val% «verify_tables» "zc_cprod")) = w (val% «verify_tables» "zc_cprod") := by
    rw [← z1]; exact vt_allocJ (by norm_num)
  have aK : σv (.n (val% «verify_tables» "zc_rk")) = w (val% «verify_tables» "zc_rk") := by
    rw [← z2]; exact vt_allocJ (by norm_num)
  simp only [List.map_cons, List.map_nil] at hc ⊢
  rw [e2, egz, aR, aP, aK] at hc ⊢
  obtain ⟨d, hd⟩ := hc
  have hn := vt_nμ I
  have hμ : H.μ < 33 := I.hs.hμ33
  -- the rounds' records
  have hR : ReadsAt rd (w (val% «verify_tables» "zc_rounds"))
      (zcRoundsW (fun _ ↦ 0) H.Sz H.target (vtCurZ B) H.xsR H.n) := by
    have e := ownW_getD_Z H B (k := 0) (by norm_num)
    simp only [Nat.add_zero, List.getD_cons_zero] at e
    have := vt_own_reads' I.hm (j := 91) (by norm_num) z0 e
    rw [I.hw]
    exact tbReads_unpad this (by rw [zcRoundsW_len]; omega)
  have hcur : ∀ k < H.n, ∀ c, LoadHolds rd (w (val% «verify_tables» "zc_rounds") * gen ^ (3 * k)) 1 c →
      PtrIn (H.reg B) c 3 := by
    intro k hk c hcl
    have r := zcRoundsW_reads hR k hk.le
    have l1 := tb_load_of r (k := 1) (by simp [zcRecW_len])
    have e : c = ofK (addressOfIndex B.cur) * gen ^ (15 + 3 * k) := by
      rw [Option.some.inj (hcl.2.symm.trans l1.2)]
      simp only [zcRecW, vtCurZ, List.getD_cons_succ, List.getD_cons_zero]
      ring
    rw [e]
    have hl : 15 + 3 * k + 3 ≤ H.curW.length := by have := vt_curW_len I; omega
    exact ptr_lin (q := (B.cur, H.curW)) (by simp [VtHonest.linL]) hl
  obtain ⟨sR, sP, sK, -⟩ := sizes_Z H
  refine loop10_relIn ?_ ?_ ?_ hcur d 0 hK hd
  · exact ptr_own0 I.hw (j := 91) (by norm_num) z0 (by rw [sR]; omega)
  · exact ptr_own0 I.hw (j := 93) (by norm_num) z2 (by rw [sK]; omega)
  · exact ptr_own0 I.hw (j := 92) (by norm_num) z1 (by rw [sP]; omega)

theorem vt_epc_up (I : VtIn H B w rd) {Rg : ℕ → Prop} (hRg : H.RegOk B Rg)
    (h : VSH (coreProgram.Rel rd) rd σv epcCall) :
    VSH (coreProgram.RelIn rd Rg) rd σv epcCall := by
  have egz := vt_gzc (rd := rd) I.hw
  obtain ⟨-, -, z2, z3⟩ := vtAllocVars_Z
  have aQ : σv (.n (val% «verify_tables» "zc_peq")) = w (val% «verify_tables» "zc_peq") := by
    rw [← z3]; exact vt_allocJ (by norm_num)
  have aK : σv (.n (val% «verify_tables» "zc_rk")) = w (val% «verify_tables» "zc_rk") := by
    rw [← z2]; exact vt_allocJ (by norm_num)
  have hnμ := vt_nμ I
  have hμ : H.μ < 33 := I.hs.hμ33
  obtain ⟨-, -, sK, sQ⟩ := sizes_Z H
  simp only [epcCall, vsh_call, List.map_cons, List.map_nil] at h ⊢
  rw [egz] at h ⊢
  refine eq_prefix_chain_rev_relIn (by omega) ?_ ?_ ?_ ?_ h
  · rw [aQ]; exact ptr_own0X hRg I.hw (j := 94) (by norm_num) z3 (by rw [sQ]; omega)
  · rw [vt_s16]
    exact ptr_lin0X hRg (q := (B.chi, H.chiW)) (by simp [VtHonest.linL]) (by
      simp [VtHonest.chiW, zcChis, zcRkW])
  · rw [aK]
    exact ptr_own0X hRg I.hw (j := 93) (by norm_num) z2 (by rw [sK]; omega)
  · rw [vt_zeta1v]; simpa using vt_zeta1_ptrX hRg I.hw (a := 0) (n := H.n) (by omega)

theorem vt_kidx_up (I : VtIn H B w rd) {Rg : ℕ → Prop} (hRg : H.RegOk B Rg)
    (h : VSH (coreProgram.Rel rd) rd σv kidxCall) :
    VSH (coreProgram.RelIn rd Rg) rd σv kidxCall := by
  have h31 : H.τ 5 < 31 := I.hs.hτ31 5 (by norm_num)
  have hl : vtImNames.length = 34 := by simp [vtImNames]
  refine vsh_disp (vt_kbt I (t := 5) (by norm_num)) (by rw [hl]; omega) (by rw [hl]; norm_num)
    (fun hc ↦ ?_) h
  simp only [vtImNames, List.getElem_map, List.getElem_range, List.map_cons, List.map_nil] at hc ⊢
  refine index_mle_relIn (by omega) ?_ hc
  rw [vt_s16]
  exact ptr_lin0X hRg (q := (B.chi, H.chiW)) (by simp [VtHonest.linL]) (by
    simp only [VtHonest.chiW, zcChis, zcRkW, List.length_reverse, List.length_map, List.length_range]
    exact vt_n_ge I.hs.hr (by norm_num))

/-- The tail rounds' cursors: `7 + 2k` words into the stream. -/
theorem vt_otr_cursor (I : VtIn H B w rd) {k : ℕ} (hk : k < 3) :
    σv (.n ([val% «verify_tables» "bfs0@1~5", val% «verify_tables» "cursor@2", val% «verify_tables» "cursor@3"].getD k 0)) =
      ofK (addressOfIndex B.cur) * gen ^ (7 + 2 * k) := by
  interval_cases k
  · show σv (.n (val% «verify_tables» "bfs0@1~5")) = ofK (addressOfIndex B.cur) * gen ^ 7
    rw [vt_mulF (H := H) (B := B) (w := w) (rd := rd) (d := val% «verify_tables» "bfs0@1~5")
        (x := val% «verify_tables» "cursor@1") (y := val% «verify_tables» "bfs0@1~4")
        (vt_mem_at (pos% «verify_tables» "bfs0@1~5") _ (by decide +kernel)) (by decide) (by decide),
      vt_const (H := H) (B := B) (w := w) (rd := rd) (d := val% «verify_tables» "bfs0@1~4") (e := word 128 0)
        (vt_mem_at (pos% «verify_tables» "bfs0@1~4") _ (by decide +kernel)), show (128 : ℕ) = 2 ^ 7 by norm_num,
      word_two_pow (by norm_num), vt_p (by norm_num)]
    rfl
  · show σv (.n (val% «verify_tables» "cursor@2")) = ofK (addressOfIndex B.cur) * gen ^ 9
    have g : GoodS rd vtSL w σv (otrCall 0) :=
      vt_goodS rfl (vt_mem_at (pos% «verify_tables» "bfs0@1") (otrCall 0) (by decide +kernel))
    rw [g (.n (val% «verify_tables» "cursor@2")) (by simp [otrRets]),
      show (V.n (val% «verify_tables» "cursor@2")).idx = val% «verify_tables» "cursor@2" from rfl, I.hw,
      (vtW_bc H B).2.1]
  · show σv (.n (val% «verify_tables» "cursor@3")) = ofK (addressOfIndex B.cur) * gen ^ 11
    have g : GoodS rd vtSL w σv (otrCall 1) :=
      vt_goodS rfl (vt_mem_at (pos% «verify_tables» "bfs0@2") (otrCall 1) (by decide +kernel))
    rw [g (.n (val% «verify_tables» "cursor@3")) (by simp [otrRets]),
      show (V.n (val% «verify_tables» "cursor@3")).idx = val% «verify_tables» "cursor@3" from rfl, I.hw,
      (vtW_bc H B).2.2.2.2.1]

theorem vt_otr_up (I : VtIn H B w rd) {Rg : ℕ → Prop} (hRg : H.RegOk B Rg) {k : ℕ} (hk : k < 3)
    (h : VSH (coreProgram.Rel rd) rd σv (otrCall k)) :
    VSH (coreProgram.RelIn rd Rg) rd σv (otrCall k) := by
  have hc := vt_otr_cursor I hk
  have hlen : 7 + 2 * k + 2 ≤ H.curW.length := by have := vt_curW_len I; omega
  have hp := ptr_linX hRg (H := H) (B := B) (q := (B.cur, H.curW)) (by simp [VtHonest.linL]) hlen
  interval_cases k
  all_goals
    simp only [otrCall, otrArgs, otrRets, vsh_call, List.getD_cons_zero, List.getD_cons_succ, List.cons_append,
      List.nil_append, List.map_cons, List.map_nil] at h ⊢
    refine opening_tail_round_relIn ?_ h
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hc
    rw [hc]
    exact hp

end

/-! ## Every statement -/

/-- **`verify_tables` is complete at the `RelIn` level, its callees but the table sumcheck's loop loading from a
region `Rg` without the round records**: under `vt_rel_completeF`'s hypotheses, every statement holds with its calls
by relations loading from `Rg` (holding the caller's buffers and the own buffers but the round records'), the loop's
from the caller's and the own buffers. -/
theorem vt_relIn_completeX {H : VtHonest} (h : H.Ok) (hs : VtShape H) (B : VtBases) {rd : Reader}
    (hlow : LowDef 14 rd) (hm : MemLay rd (H.linL B ++ H.ownL B)) {Rg : ℕ → Prop} (hRg : H.RegOk B Rg)
    (hsub : ∀ i, Rg i → H.reg B i) :
    ∀ s ∈ vtPre, VSH (fun g ↦ coreProgram.RelIn rd
      (if g = fn_idx% «verify_tables_loop0» then H.reg B else Rg) g) rd (vtσ rd (vtW H B) (H.args B)) s := by
  obtain ⟨⟨hV, -⟩, hks⟩ := vt_rel_completeF h hs B hlow hm
  generalize hw : vtW H B = w at hV hks ⊢
  have I : VtIn H B w rd := ⟨h, hs, hw.symm, hm, hks⟩
  have hfitP := hs.hfitP
  have hfitC := hs.hfitC
  have hle : CallRel.Le (coreProgram.RelIn rd Rg) (fun g ↦ coreProgram.RelIn rd
      (if g = fn_idx% «verify_tables_loop0» then H.reg B else Rg) g) := fun g a r hr ↦ by
    dsimp only
    split
    · exact Program.RelIn.mono hr hsub
    · exact hr
  intro s hs'
  have hv := hV s hs'
  cases hp : plainStB s
  · have hc := vt_call_mem hs' hp
    simp only [vtCalls, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hc
    obtain ⟨hP, hC⟩ := vt_sel_shapes
    rcases hc with (((((⟨t, ht, rfl⟩ | rfl) | ⟨t, ht, rfl⟩) | (rfl | rfl | rfl | rfl | rfl)) |
      ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact vsh_mono hle (vt_pw_up I hRg ht hv)
    · exact vsh_mono hle (vt_por_up I hRg hv)
    · exact vsh_mono hle (vt_sh_up I hRg ht hv)
    · exact vsh_mono hle (vt_fw_up I hRg (b := 0) (by norm_num) hv)
    · exact vsh_mono hle (vt_fw_up I hRg (b := 1) (by norm_num) hv)
    · exact vsh_mono hle (vt_im_up I hRg (b := 1) (Or.inl rfl) hv)
    · exact vsh_mono hle (vt_fw_up I hRg (b := 2) (by norm_num) hv)
    · exact vsh_mono hle (vt_im_up I hRg (b := 2) (Or.inr rfl) hv)
    · refine vsh_mono hle <| vt_sel_up I hRg (hP i hi).1 (hP i hi).2 (j := 21 + i) (by omega)
        (by omega) (vtAllocVars_P i hi)
        (off := H.offP.getD (3 + i) 0)
        (vtB_stack_lt (vtSizesP H.lm (vtHt H.rows)) (b := 3 + i) (by rw [vtSizesP_length]; omega)
          hfitP) ?_ hv
      rw [← hw]
      exact vt_own_reads' hm (j := 21 + i) (by omega) (vtAllocVars_P i hi) (ownW_getD_P H B hi)
    · refine vsh_mono hle <| vt_sel_up I hRg (hC i hi).1 (hC i hi).2 (j := 59 + i) (by omega)
        (by omega) (vtAllocVars_C i hi)
        (off := H.offC.getD i 0)
        (vtB_stack_lt (vtSizesC (vtHt H.rows)) (b := i) (by rw [vtSizesC_length]; omega)
          hfitC) ?_ hv
      rw [← hw]
      exact vt_own_reads' hm (j := 59 + i) (by omega) (vtAllocVars_C i hi) (ownW_getD_C H B hi)
    · exact vsh_mono hle (vt_otr_up I hRg (k := 0) (by norm_num) hv)
    · exact vsh_mono hle (vt_otr_up I hRg (k := 1) (by norm_num) hv)
    · exact vsh_mono hle (vt_otr_up I hRg (k := 2) (by norm_num) hv)
    · refine vsh_mono_on (fun g hg a r hr ↦ ?_) (vt_loop_up I hv)
      simp only [loopCall, stmtCallees, List.mem_singleton] at hg
      subst hg
      simpa only [↓reduceIte] using hr
    · exact vsh_mono hle (vt_epc_up I hRg hv)
    · exact vsh_mono hle (vt_kidx_up I hRg hv)
  · exact vsh_plain hp hv

/-- **`verify_tables` is complete at the `RelIn` level**: under `vt_rel_completeF`'s hypotheses,
every statement holds with its calls by relations loading from the caller's and the own buffers
only. -/
theorem vt_relIn_complete {H : VtHonest} (h : H.Ok) (hs : VtShape H) (B : VtBases) {rd : Reader}
    (hlow : LowDef 14 rd) (hm : MemLay rd (H.linL B ++ H.ownL B)) :
    ∀ s ∈ vtPre, VSH (coreProgram.RelIn rd (RegionL (H.linL B ++ H.ownL B))) rd
      (vtσ rd (vtW H B) (H.args B)) s := fun s hs' ↦
  vsh_mono (fun _ _ _ hr ↦ by simpa only [ite_self] using hr)
    (vt_relIn_completeX h hs B hlow hm regOk_reg (fun _ hi ↦ hi) s hs')

end
end LeanVM.Guest.B1.Tables
