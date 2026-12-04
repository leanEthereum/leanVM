/-
  LeanVM.Guest.B1.Selectors.SharedWeight

  Every valid tree of `shared_selector_tables` on a length `g^n`, `n < 64`, weighs at most its
  frame's weight, `shared_selector_tables_loop0`'s `n / 4` iterations' bound and the partial
  nibble's bound.
-/

module

public import LeanVM.Guest.Budget.Static
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«shared_selector_tables»
import LeanVM.Guest.StmtsAppend
public import LeanVM.Guest.B1.Selectors.SharedVals
public import LeanVM.Guest.Budget.Kids
public import LeanVM.Guest.Memory.SizeTotal
public import LeanVM.Guest.Memory.LoopPre

/-!
# `shared_selector_tables` within its weight

`ss_weightLeOn`: `ss_totalLeOn` for a weight `ω`, `shared_selector_tables_loop0` within `K9` an
iteration (`Budget.LoopW`) and the partial nibbles within `Ksp` (`WeightLe`): at most
`ω fn_idx% «shared_selector_tables» + max (ω "shared_selector_tables_loop0") (15·K9) + Ksp` (a loop not
entered weighs its frame).
-/

/-!
# `shared_selector_tables` within its words

On a valid tree at arguments whose length is `g^n`, `n < 64` (`TotalLeOn`): the body's atoms
before its loop hold (they are events of its walk), so its loop runs to `g^(n / 4)` and its
dispatch enters `sel_partial_nibble__L{n % 4}` (`ss_body_vals`); its walk's calls are those two
(`ss_calls`). With `shared_selector_tables_loop0`'s run's bound (`TotalLeOn … LoopPre`: `K9` per
iteration and its one phantom frame) and the partial nibbles' (`TotalLe`), as hypotheses over any
frame sizes `fs`, `ss_totalLeOn` bounds the tree by `fs fn_idx% «shared_selector_tables» + (fs
"shared_selector_tables_loop0" + 15·K9) + Ksp` (`n / 4 ≤ 15`; when skipped,
`shared_selector_tables_loop0`'s phantom, at most its frame, `htk`).
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

theorem ssS_straight : ssS.all Main.Stmt.straight = true := by decide

theorem ssS_callS : ssS.filterMap Main.Stmt.callS =
    [(some (.n (val% «shared_selector_tables» "s8#1")), fn_idx% «shared_selector_tables_loop0», [.n (val% «shared_selector_tables» "s8#2"), .n (val% «shared_selector_tables» "q_g@4"), .n (val% «shared_selector_tables» "eq_tab"), .n (val% «shared_selector_tables» "zeta_hi"), .n (val% «shared_selector_tables» "zeta1_hi"), .n (val% «shared_selector_tables» "g_tab"),
        .n (val% «shared_selector_tables» "gsq_hi")], [])] := rfl

theorem ssS_allocSz : ssS.filterMap Main.Stmt.allocSz = [] := rfl

theorem ssA_atoms : ssA.all (fun s ↦ match s with | .atom _ => true | _ => false) = true := by
  decide

/-- A block of atoms each of which holds holds. -/
theorem holdsList_of_atoms {C : CallRel} {rd : Reader} {σ : Val} :
    ∀ (l : List Stmt), l.all (fun s ↦ match s with | .atom _ => true | _ => false) = true →
      (∀ a, Stmt.atom a ∈ l → a.Holds rd σ) → Stmt.HoldsList C rd σ l True (fun _ ↦ True)
  | [], _, _ => trivial
  | s :: l, hl, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hl
    match s, hl.1 with
    | .atom a, _ =>
      exact ⟨h a List.mem_cons_self,
        holdsList_of_atoms l hl.2 fun b hb ↦ h b (List.mem_cons_of_mem _ hb)⟩

theorem kidsT_true2 : ∀ (cs : List Call) (ks : List Tree),
    KidsT cs [fun _ ↦ True, fun _ ↦ True] ks
  | [], _ => by simp [KidsT]
  | _ :: [], [] => by simp [KidsT]
  | _ :: [], _ :: _ => by simp [KidsT]
  | _ :: _ :: _, [] => by simp [KidsT]
  | _ :: _ :: _, _ :: [] => by simp [KidsT]
  | _ :: _ :: _, _ :: _ :: _ => by simp [KidsT]

theorem lName_sel_ne {j : ℕ} (hj : j < 4) : lName selPartialNibbleS j ≠
    fn_idx% «shared_selector_tables_loop0» := by
  interval_cases j <;> decide

/-- The calls of `shared_selector_tables`' walk at a length `g^n`: `shared_selector_tables_loop0`,
entered when `s8#1 ≠ 0`, then the partial nibble `sel_partial_nibble__L{n % 4}`. -/
def ssCalls (σ : Val) (n : ℕ) : List Call :=
  [⟨fn_idx% «shared_selector_tables_loop0», [.n (val% «shared_selector_tables» "s8#2"), .n (val% «shared_selector_tables» "q_g@4"), .n (val% «shared_selector_tables» "eq_tab"), .n (val% «shared_selector_tables» "zeta_hi"), .n (val% «shared_selector_tables» "zeta1_hi"),
    .n (val% «shared_selector_tables» "g_tab"), .n (val% «shared_selector_tables» "gsq_hi")], [],
    decide (σ (.n (val% «shared_selector_tables» "s8#1")) ≠ 0)⟩,
  ⟨lName selPartialNibbleS (n % 4), [.n (val% «shared_selector_tables» "done~2"), .n (val% «shared_selector_tables» "done~3"), .n (val% «shared_selector_tables» "done~4"), .n (val% «shared_selector_tables» "done~5"), .n (val% «shared_selector_tables» "done~6")], [.n (val% «shared_selector_tables» "done")], true⟩]

/-- **A valid tree of `shared_selector_tables`** on a length `g^n`, `n < 64`: its walk returns with
the calls `ssCalls`, it allocates no buffer, and its loop's counter and guard are `g^(n / 4)` and
`1 + g^(n / 4)` (`ss_body_vals`). -/
theorem ss_node {rd : Reader} {σ : Val} {bufs : List ℕ} {ks : List Tree} {args rets : List E}
    {n : ℕ} (hn : n < 64) (h5 : args.getD 5 0 = gen ^ n)
    (hv : (Memory.Tree.node fn_idx% «shared_selector_tables» σ bufs ks).Valid coreProgram rd args rets)
    (hb : (Memory.Tree.node fn_idx% «shared_selector_tables» σ bufs ks).BufsOk coreProgram) :
    ∃ fn es vs, coreProgram.find? fn_idx% «shared_selector_tables» = some fn ∧ walk σ fn.body = .ret es vs ∧
      calls es = ssCalls σ n ∧ bufs = [] ∧ σ (.n (val% «shared_selector_tables» "q_g@4")) = gen ^ (n / 4) ∧
      σ (.n (val% «shared_selector_tables» "s8#1")) = 1 + gen ^ (n / 4) ∧
      σ (.n (val% «shared_selector_tables» "s8#2")) = 1 := by
  obtain ⟨fn, hf, hp, hbody⟩ := ssFound
  have hv' := hv
  obtain ⟨fn', hf', hpar, es, vs, hw, -, hes, -⟩ := hv'
  rw [hf, Option.some.injEq] at hf'
  subst hf'
  have hσ5 : σ (.n (val% «shared_selector_tables» "len_g")) = gen ^ n := by
    rw [← h5, ← hpar, hp]; rfl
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
  obtain ⟨e39, e20, e44, e45⟩ := ss_body_vals
    (holdsList_of_atoms (C := fun _ _ _ ↦ True) ssA ssA_atoms hatoms) hn hσ5
  -- the dispatch enters `sel_partial_nibble__L{n % 4}`
  have hdisp : walk σ [ssDispV, .ret []] =
      .ret [.call (lName selPartialNibbleS (n % 4)) [.n (val% «shared_selector_tables» "done~2"), .n (val% «shared_selector_tables» "done~3"), .n (val% «shared_selector_tables» "done~4"), .n (val% «shared_selector_tables» "done~5"), .n (val% «shared_selector_tables» "done~6")]
        [.n (val% «shared_selector_tables» "done")]] [] := by
    have hpk := LeanVM.Guest.B1.pick_eq σ (.n (val% «shared_selector_tables» "r_g")) [.n (val% «shared_selector_tables» "done~2"), .n (val% «shared_selector_tables» "done~3"), .n (val% «shared_selector_tables» "done~4"), .n (val% «shared_selector_tables» "done~5"), .n (val% «shared_selector_tables» "done~6")] [.n (val% «shared_selector_tables» "done")]
      [fn_idx% «sel_partial_nibble__L0», fn_idx% «sel_partial_nibble__L1», fn_idx% «sel_partial_nibble__L2»,
        fn_idx% «sel_partial_nibble__L3»] 0 (n % 4) (Nat.zero_le _) (by simp; omega) (by omega)
      (by rw [e20, gen_pow_eq_ofK])
    simp only [Nat.sub_zero] at hpk
    rw [lName_sel_partial (n % 4) (by omega)] at hpk
    simp only [ssDispV, walk, walk1, hpk, Out.seq, Out.pre, List.append_nil]
  have hes : es = ssS.flatMap (Main.slEvs σ) ++
      [.call (lName selPartialNibbleS (n % 4)) [.n (val% «shared_selector_tables» "done~2"), .n (val% «shared_selector_tables» "done~3"), .n (val% «shared_selector_tables» "done~4"), .n (val% «shared_selector_tables» "done~5"), .n (val% «shared_selector_tables» "done~6")] [.n (val% «shared_selector_tables» "done")]] := by
    rw [hws, hdisp, Out.pre, Out.ret.injEq] at hw
    exact hw.1.symm
  obtain ⟨-, i2, -, i4⟩ := Main.straight_parts σ ssS ssS_straight
  -- the calls
  have hcalls : calls es = ssCalls σ n := by
    rw [hes, calls, List.filterMap_append, ← calls, i4, ssS_callS]
    rfl
  have hbufs : bufs = [] := by
    have := hb.1
    rw [Tree.events, Tree.name, hf] at this
    simp only [Tree.val] at this
    rw [hw, hes, allocs, List.filterMap_append, ← allocs, i2, ssS_allocSz] at this
    exact this.trans rfl
  exact ⟨fn, es, vs, hf, hw, hcalls, hbufs, e39, e44, e45⟩

variable {fs : FnId → ℕ}

/-- **`shared_selector_tables` is within its words.** -/
theorem ss_totalLeOn (K9 Ksp : ℕ)
    (h9 : TotalLeOn coreProgram fs fn_idx% «shared_selector_tables_loop0» LoopPre
      (fun a ↦ logG (a.getD 1 0) * K9 + fs fn_idx% «shared_selector_tables_loop0»))
    (hsp : ∀ j < 4, TotalLe coreProgram fs (lName selPartialNibbleS j) (fun _ ↦ Ksp))
    (htk : fs (tailKey fn_idx% «shared_selector_tables_loop0») ≤ fs fn_idx% «shared_selector_tables_loop0») :
    TotalLeOn coreProgram fs fn_idx% «shared_selector_tables» (fun a ↦ ∃ n < 64, a.getD 5 0 = gen ^ n)
      (fun _ ↦ fs fn_idx% «shared_selector_tables» + (fs fn_idx% «shared_selector_tables_loop0» + 15 * K9) +
          Ksp) := by
  intro rd t args rets hname ⟨n, hn, h5⟩ hv hb
  cases t with
  | phantom => exact hv.elim
  | node f σ bufs ks =>
  simp only [Tree.name] at hname
  subst hname
  obtain ⟨fn, es, vs, hf, hw, hcalls, rfl, e39, e44, e45⟩ := ss_node hn h5 hv hb
  have hq15 : n / 4 ≤ 15 := by omega
  have htot := Budget.node_total_le fs
    (fun c ↦ if c.f = fn_idx% «shared_selector_tables_loop0» then n / 4 * K9 + fs
        fn_idx% «shared_selector_tables_loop0» else Ksp) [fun _ ↦ True, fun _ ↦ True] hv hb
    (fun fn' es' vs' hf'' hw' ↦ by
      rw [hf, Option.some.injEq] at hf''
      subst hf''
      rw [hw, Out.ret.injEq] at hw'
      rw [← hw'.1, hcalls])
    (by simp [ssCalls]) (kidsT_true2 _ _) (fun c Q hc ht t rets' htn htv htb _ ↦ ?_)
  · refine htot.trans ?_
    simp only [Budget.callsT, ssCalls, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      lName_sel_ne (show n % 4 < 4 by omega), ↓reduceIte, add_zero]
    have h1 : (if decide (σ (.n (val% «shared_selector_tables» "s8#1")) ≠ 0) = true then n / 4 * K9 + fs
        fn_idx% «shared_selector_tables_loop0» else fs (tailKey fn_idx% «shared_selector_tables_loop0»)) ≤
        fs fn_idx% «shared_selector_tables_loop0» + 15 * K9 := by
      split
      · have := Nat.mul_le_mul_right K9 hq15; omega
      · omega
    omega
  · simp only [ssCalls, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
      List.not_mem_nil, or_false, Prod.mk.injEq] at hc
    rcases hc with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · simp only [decide_eq_true_eq] at ht
      have hq0 : 0 < n / 4 := by
        rcases Nat.eq_zero_or_pos (n / 4) with h0 | h0
        · exfalso; apply ht; rw [e44, h0, pow_zero]; exact e_add_eq_zero_iff.mpr rfl
        · exact h0
      have := h9 rd t _ rets' htn (by
        simp only [List.map_cons, List.map_nil, e45, e39]
        exact loopPre_gen hq0 (by omega) _) htv htb
      simp only [List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero, e39,
        gen_pow_eq_ofK, logG_spec (show n / 4 < 2 ^ 64 - 1 by omega)] at this
      simpa using this
    · have := hsp (n % 4) (by omega) rd t _ rets' htn htv htb
      simpa [lName_sel_ne (show n % 4 < 4 by omega)] using this

end
end LeanVM.Guest.B1.Tables

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- **`shared_selector_tables` is within its weight**: every valid tree on a length `g^n`, `n < 64`. -/
theorem ss_weightLeOn (ω : FnId → ℕ) (K9 Ksp : ℕ) (h9 : Budget.LoopW ω
    fn_idx% «shared_selector_tables_loop0» K9)
    (hsp : ∀ j < 4, WeightLe coreProgram ω (lName selPartialNibbleS j) (fun _ ↦ Ksp)) :
    ∀ (rd : Reader) (t : Tree) (args rets : List E), t.name = fn_idx% «shared_selector_tables» →
      (∃ n < 64, args.getD 5 0 = gen ^ n) → t.Valid coreProgram rd args rets →
      t.BufsOk coreProgram → t.weight ω ≤ ω fn_idx% «shared_selector_tables» + 15 * K9 + Ksp := by
  intro rd t args rets hname ⟨n, hn, h5⟩ hv hb
  cases t with
  | phantom => exact hv.elim
  | node f σ bufs ks =>
  simp only [Tree.name] at hname
  subst hname
  obtain ⟨fn, es, vs, hf, hw, hcalls, rfl, e39, e44, e45⟩ := ss_node hn h5 hv hb
  have hq15 : n / 4 ≤ 15 := by omega
  have hw' := Budget.node_weight_le ω
    (fun c ↦ if c.f = fn_idx% «shared_selector_tables_loop0» then n / 4 * K9 else Ksp) [fun _ ↦ True,
        fun _ ↦ True] hv hb
    (fun fn' es' vs' hf'' hw' ↦ by
      rw [hf, Option.some.injEq] at hf''
      subst hf''
      rw [hw, Out.ret.injEq] at hw'
      rw [← hw'.1, hcalls])
    (by simp [ssCalls]) (kidsT_true2 _ _) (fun c Q hc ht t rets' htn htv htb _ ↦ ?_)
  · refine hw'.trans ?_
    simp only [Budget.callsW, ssCalls, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      lName_sel_ne (show n % 4 < 4 by omega), ↓reduceIte, add_zero]
    have h1 : (if decide (σ (.n (val% «shared_selector_tables» "s8#1")) ≠ 0) = true then n / 4 * K9 else 0) ≤ 15 * K9 := by
      split
      · have := Nat.mul_le_mul_right K9 hq15; omega
      · omega
    omega
  · simp only [ssCalls, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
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
