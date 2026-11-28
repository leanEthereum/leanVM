/-
  LeanVM.Guest.B1.Selectors.SharedWeight

  Every valid tree of `shared_selector_tables` on a length `g^n`, `n < 64`, weighs at most its
  frame's weight, `shared_selector_tables_loop0`'s `n / 4` iterations' bound and the partial
  nibble's bound.
-/

module

public import LeanVM.Guest.B1.Selectors.SharedTotal
public import LeanVM.Guest.Budget.Static
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«shared_selector_tables»
import LeanVM.Guest.StmtsAppend

/-!
# `shared_selector_tables` within its weight

`ss_weightLeOn`: `ss_totalLeOn` for a weight `ω`, `shared_selector_tables_loop0` within `K9` an
iteration (`Budget.LoopW`) and the partial nibbles within `Ksp` (`WeightLe`): at most
`ω "shared_selector_tables" + max (ω "shared_selector_tables_loop0") (15·K9) + Ksp` (a loop not
entered weighs its frame).
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- **`shared_selector_tables` is within its weight**: every valid tree on a length `g^n`, `n < 64`,
split as `g^(n / 4)`. -/
theorem ss_weightLeOn (ω : String → ℕ) (K9 Ksp : ℕ) (h9 : Budget.LoopW ω
    name% «shared_selector_tables_loop0» K9)
    (hsp : ∀ j < 4, WeightLe coreProgram ω (lName "sel_partial_nibble" j) (fun _ ↦ Ksp)) :
    ∀ (rd : Reader) (t : Tree) (args rets : List E), t.name = "shared_selector_tables" →
      (∃ n < 64, args.getD 5 0 = gen ^ n ∧ args.getD 6 0 = gen ^ (n / 4)) →
      t.Valid coreProgram rd args rets →
      t.BufsOk coreProgram → t.weight ω ≤ ω "shared_selector_tables" + 15 * K9 + Ksp := by
  intro rd t args rets hname ⟨n, hn, h5, h6⟩ hv hb
  cases t with
  | phantom => exact hv.elim
  | node f σ bufs ks =>
  simp only [Tree.name] at hname
  subst hname
  obtain ⟨fn, hf, hp, hbody⟩ := ssFound
  have hv' := hv
  obtain ⟨fn', hf', hpar, es, vs, hw, -, hes, -⟩ := hv'
  rw [hf, Option.some.injEq] at hf'
  subst hf'
  have hσ5 : σ (.n (val% «shared_selector_tables» "len_g")) = gen ^ n := by
    rw [← h5, ← hpar, hp]; rfl
  have e39 : σ (.n 6) = gen ^ (n / 4) := by
    rw [← h6, ← hpar, hp]; rfl
  -- the walk: the straight statements, then the dispatch
  have hws : walk σ fn.body =
      (walk σ [ssDispV, .ret []]).pre (ssS.flatMap (Main.slEvs σ)) := by
    rw [hbody, ssPre_eq_disp, List.append_assoc]
    exact walk_pre_straight σ _ ssS ssS_straight
  -- the atoms before the loop hold
  have hatoms : ∀ a, Stmt.atom a ∈ ssA → a.Holds rd σ := by
    intro a ha
    have hX : Ev.atom a ∈ ssS.flatMap (Main.slEvs σ) := by
      refine List.mem_flatMap.mpr ⟨.atom a, ?_, by simp [Main.slEvs]⟩
      rw [← ssA_eq_take] at ha
      exact List.mem_of_mem_take ha
    rw [hws] at hw
    cases hd : walk σ [ssDispV, .ret []] with
    | ret es0 vs0 =>
      rw [hd, Out.pre, Out.ret.injEq] at hw
      exact hes _ (hw.1 ▸ List.mem_append_left _ hX)
    | fall _ => rw [hd, Out.pre] at hw; cases hw
    | stuck => rw [hd, Out.pre] at hw; cases hw
  obtain ⟨e20, e44, e45⟩ := ss_body_vals
    (holdsList_of_atoms (C := fun _ _ _ ↦ True) ssA ssA_atoms hatoms) hσ5 e39
  -- the dispatch enters `sel_partial_nibble__L{n % 4}`
  have hdisp : walk σ [ssDispV, .ret []] =
      .ret [.call (lName "sel_partial_nibble" (n % 4)) [.n (val% «shared_selector_tables» "done~2"), .n (val% «shared_selector_tables» "done~3"), .n (val% «shared_selector_tables» "done~4"), .n (val% «shared_selector_tables» "done~5"), .n (val% «shared_selector_tables» "done~6")]
        [.n (val% «shared_selector_tables» "done")]] [] := by
    have hpk := LeanVM.Guest.B1.pick_eq σ (.n (val% «shared_selector_tables» "r_g")) [.n (val% «shared_selector_tables» "done~2"), .n (val% «shared_selector_tables» "done~3"), .n (val% «shared_selector_tables» "done~4"), .n (val% «shared_selector_tables» "done~5"), .n (val% «shared_selector_tables» "done~6")] [.n (val% «shared_selector_tables» "done")]
      ["sel_partial_nibble__L0", "sel_partial_nibble__L1", "sel_partial_nibble__L2",
        "sel_partial_nibble__L3"] 0 (n % 4) (Nat.zero_le _) (by simp; omega) (by omega)
      (by rw [e20, gen_pow_eq_ofK])
    simp only [Nat.sub_zero] at hpk
    rw [lName_sel_partial (n % 4) (by omega)] at hpk
    simp only [ssDispV, walk, walk1, hpk, Out.seq, Out.pre, List.append_nil]
  have hes : es = ssS.flatMap (Main.slEvs σ) ++
      [.call (lName "sel_partial_nibble" (n % 4)) [.n (val% «shared_selector_tables» "done~2"), .n (val% «shared_selector_tables» "done~3"), .n (val% «shared_selector_tables» "done~4"), .n (val% «shared_selector_tables» "done~5"), .n (val% «shared_selector_tables» "done~6")] [.n (val% «shared_selector_tables» "done")]] := by
    rw [hws, hdisp, Out.pre, Out.ret.injEq] at hw
    exact hw.1.symm
  obtain ⟨-, i2, -, i4⟩ := Main.straight_parts σ ssS ssS_straight
  -- the calls
  let cs : List Call := [⟨name% «shared_selector_tables_loop0», [.n (val% «shared_selector_tables» "s8#2"), .n (val% «shared_selector_tables» "q_g@4"), .n (val% «shared_selector_tables» "eq_tab"), .n (val% «shared_selector_tables» "zeta_hi"), .n (val% «shared_selector_tables» "zeta1_hi"),
      .n (val% «shared_selector_tables» "g_tab"), .n (val% «shared_selector_tables» "gsq_hi")], [],
      decide (σ (.n (val% «shared_selector_tables» "s8#1")) ≠ 0)⟩,
    ⟨lName "sel_partial_nibble" (n % 4), [.n (val% «shared_selector_tables» "done~2"), .n (val% «shared_selector_tables» "done~3"), .n (val% «shared_selector_tables» "done~4"), .n (val% «shared_selector_tables» "done~5"), .n (val% «shared_selector_tables» "done~6")], [.n (val% «shared_selector_tables» "done")], true⟩]
  have hcalls : calls es = cs := by
    rw [hes, calls, List.filterMap_append, ← calls, i4, ssS_callS]
    rfl
  have hq15 : n / 4 ≤ 15 := by omega
  have hw' := Budget.node_weight_le ω
    (fun c ↦ if c.f = name% «shared_selector_tables_loop0» then n / 4 * K9 else Ksp) [fun _ ↦ True,
        fun _ ↦ True] hv hb
    (fun fn' es' vs' hf'' hw' ↦ by
      rw [hf, Option.some.injEq] at hf''
      subst hf''
      rw [hw, Out.ret.injEq] at hw'
      rw [← hw'.1, hcalls])
    (by simp [cs]) (kidsT_true2 _ _) (fun c Q hc ht t rets' htn htv htb _ ↦ ?_)
  · refine hw'.trans ?_
    simp only [Budget.callsW, cs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      lName_sel_ne (show n % 4 < 4 by omega), ↓reduceIte, add_zero]
    have h1 : (if decide (σ (.n (val% «shared_selector_tables» "s8#1")) ≠ 0) = true then n / 4 * K9 else 0) ≤ 15 * K9 := by
      split
      · have := Nat.mul_le_mul_right K9 hq15; omega
      · omega
    omega
  · simp only [cs, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
      List.not_mem_nil, or_false, Prod.mk.injEq] at hc
    rcases hc with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · simp only [decide_eq_true_eq] at ht
      have hq0 : n / 4 ≠ 0 := by
        intro h0
        apply ht; rw [e44, h0, pow_zero]; exact e_add_eq_zero_iff.mpr rfl
      have := h9.at htn htv htb (e := n / 4)
        (by simp only [List.map_cons, List.map_nil, List.getD_cons_zero, e45])
        (by simp only [List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero, e39])
        hq0 (by omega)
      simpa using this
    · have := hsp (n % 4) (by omega) rd t _ rets' htn htv htb
      simpa [lName_sel_ne (show n % 4 < 4 by omega)] using this

end
end LeanVM.Guest.B1.Tables
