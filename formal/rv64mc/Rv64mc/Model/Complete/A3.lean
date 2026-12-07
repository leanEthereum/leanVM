module

public import Rv64mc.Model.Complete.Goals

/-!
# Completeness, step 3: the bus

* `busComp_goal : BusCompGoal`: `Comp.verifyBusBalance` with its side conditions discharged from
  step 1's `AnnouncedOk`; the bytecode's `2^(log_bytecode + 4)` words come from `build_layout`'s
  `log2_strict`.
* `busReturns_goal : BusReturnsGoal`: from any transcript, the bus's claims are sized (the GKR's
  point has the push side's depth, at least `log_memory` and `log_bytecode`), its totals are three
  and its forms a row of three per table (`sideRust` only modifies them in place).
-/

namespace Rv64mc.Model

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
  LeanVM.Protocol.Verifier

public section

/-! ## The bytecode's size -/

private theorem eq_two_pow_of_log2Strict {n k : ℕ} (h : log2Strict n = some k) : n = 2 ^ k := by
  unfold log2Strict at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨h0, hand⟩ := hc
    rw [bitLength, ite_eq_right h0.ne', Nat.add_sub_cancel]
    have hlo := Nat.log2_self_le h0.ne'
    have hhi := Nat.lt_log2_self (n := n)
    generalize Nat.log2 n = k at hlo hhi ⊢
    by_contra hne
    obtain ⟨m, hm⟩ : ∃ m, n = 2 ^ k + m := ⟨n - 2 ^ k, by omega⟩
    have hmk : m < 2 ^ k := by rw [pow_succ] at hhi; omega
    have h1 : n.testBit k = true := by
      rw [hm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hmk]; rfl
    have h2 : (n - 1).testBit k = true := by
      rw [show n - 1 = 2 ^ k + (m - 1) by omega, Nat.testBit_two_pow_add_eq,
        Nat.testBit_lt_two_pow (by omega)]
      rfl
    have := congrArg (Nat.testBit · k) hand
    simp [Nat.testBit_and, h1, h2] at this
  · cases h

/-- `build_layout` returns only on a bytecode of `2^(log_bytecode + 4)` words. -/
theorem buildLayoutRust_len {len : ℕ} {lm : BitVec 64} {rows : List (BitVec 64)} {l : LayoutRust}
    (hlen : len < 2 ^ 64) (h : buildLayoutRust len lm rows = some l) :
    len = 2 ^ (l.logBytecode + 4) := by
  unfold buildLayoutRust at h
  cases hs : log2StrictRust (BitVec.ofNat 64 len) with
  | none => rw [hs] at h; cases h
  | some ll =>
    rw [hs] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    split_ifs at h with hc
    simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨ps, -, rfl⟩ := h
    rw [log2StrictRust_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen] at hs
    dsimp only
    rw [Nat.sub_add_cancel hc.2.2.2.1]
    exact eq_two_pow_of_log2Strict hs

/-- **Step 3 is complete** on the layout step 1 leaves. -/
theorem busComp_goal : BusCompGoal := by
  intro words bc a b hbc hlen h
  have hb := h.layoutBuilt.bounds
  obtain ⟨lm, hl⟩ := h.built
  exact Comp.verifyBusBalance a.1 b.1 h.rel words bc hbc h.bytecode hb.logMemory hb.logBytecode
    hb.blocks hb.counts (buildLayoutRust_len hlen hl) (logBytecode_le_pushDepth hb)

/-! ## The GKR's point, from any transcript -/

theorem Returns.ofOption {α : Type} (o : Option α) : Returns (TM.ofOption o) fun a ↦ o = some a := by
  intro t a t' h
  cases o with
  | none => cases h
  | some b =>
    simp only [TM.ofOption, StateT.run_pure, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at h
    rw [h.1]

theorem Returns.gkrStep (layer : ℕ) (values point : List E) :
    Returns (gkrStepRust layer values point) fun r ↦
      r.2.length = (if layer % 2 = 1 then 1 else 2) + point.length := by
  unfold gkrStepRust
  refine Returns.bindAll fun _ ↦ Returns.bindAll fun _ ↦ ?_
  refine Returns.bind (Returns.sumcheck _ _ _) fun xc hx ↦ ?_
  obtain ⟨x, c⟩ := xc
  simp only [List.length_map] at hx
  refine Returns.bindAll fun _ ↦ Returns.bindAll fun _ ↦ Returns.bindAll fun _ ↦
    Returns.bindAll fun _ ↦ Returns.bindAll fun _ ↦ ?_
  refine Returns.bind (Returns.samples _) fun y hy ↦ Returns.bindAll fun _ ↦ Returns.pure ?_
  simp only [List.length_append, hy, hx]

theorem Returns.gkrLoop (layer : ℕ) : ∀ values point,
    Returns (gkrLoopRust layer values point) fun r ↦ r.2.length = layer + point.length := by
  induction layer using Nat.strong_induction_on with
  | _ layer ih =>
    intro values point
    rw [gkrLoopRust]
    match layer with
    | 0 => exact Returns.pure (by simp)
    | n + 1 =>
      simp only [Nat.zero_lt_succ, dite_true]
      refine Returns.bind (Returns.gkrStep (n + 1) values point) fun vp hvp ↦ ?_
      obtain ⟨v, p⟩ := vp
      refine fun t r t' h ↦ ?_
      have := ih _ (by split <;> omega) v p t r t' h
      simp only at hvp this ⊢
      rw [this, hvp]
      split <;> omega

theorem Returns.verifyGkr (depth : ℕ) :
    Returns (verifyGkrRust depth) fun r ↦ r.2.1.length = depth := by
  unfold verifyGkrRust
  refine Returns.bindAll fun _ ↦ Returns.bindAll fun _ ↦ ?_
  refine Returns.bind (Returns.gkrLoop depth _ []) fun vp hvp ↦ ?_
  obtain ⟨v, p⟩ := vp
  exact Returns.pure (by simpa using hvp)

/-! ## The forms keep their shape -/

/-- Forms a row of three per table. -/
def FormsShaped (n : ℕ) (forms : List (List Form)) : Prop :=
  forms.length = n ∧ ∀ f ∈ forms, f.length = 3

private theorem FormsShaped.modify {n : ℕ} {forms : List (List Form)} (h : FormsShaped n forms)
    (i side : ℕ) (g : Form → Form) : FormsShaped n (forms.modify i fun row ↦ row.modify side g) := by
  refine ⟨by rw [List.length_modify, h.1], fun f hf ↦ ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hf
  rw [List.getElem_modify]
  split
  · rw [List.length_modify]
    exact h.2 _ (List.getElem_mem _)
  · exact h.2 _ (List.getElem_mem _)

private theorem sideFold_shaped (tables : List TableRust) (point : List E) (side : ℕ)
    (sw : List E) (beta : E) (n : ℕ) :
    ∀ (zs : List (E × BusBlock)) (acc : List (List Form) × E), FormsShaped n acc.1 →
      FormsShaped n (zs.foldl (sideStepRust tables point side sw beta) acc).1
  | [], _, h => h
  | _ :: zs, _, h => sideFold_shaped tables point side sw beta n zs _ (h.modify _ _ _)

theorem sideRust_shaped {tables : List TableRust} {point treeValues : List E}
    {forms : List (List Form)} {side : ℕ} {blocks : List BusBlock} {sl : BusLayoutRust}
    {fps sw : List E} {beta : E} {n : ℕ} {f : List (List Form)} {t : E}
    (h : sideRust tables point treeValues forms side blocks sl fps sw beta = some (f, t))
    (hf : FormsShaped n forms) : FormsShaped n f := by
  unfold sideRust at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨_, -, _, -, _, -, rfl, -⟩ := h
  exact sideFold_shaped _ _ _ _ _ n _ _ hf

/-! ## Step 3's result -/

/-- **Step 3's result**: its claims sized, three totals, a row of three forms per table. -/
theorem busReturns_goal : BusReturnsGoal := by
  intro l bc hl
  have hb := hl.bounds
  obtain ⟨htab, -, -, hvc, -⟩ := hl.shape
  have hdm := logMemory_le_pushDepth hb
  have hdb := logBytecode_le_pushDepth hb
  unfold verifyBusBalanceRust
  refine Returns.bindAll fun _ ↦ Returns.bindAll fun _ ↦ Returns.bindAll fun weights ↦
    Returns.bindAll fun beta ↦ ?_
  refine Returns.bind (Returns.verifyGkr _) fun g hg ↦ ?_
  obtain ⟨countRoot, point, treeValues⟩ := g
  simp only at hg
  refine Returns.bindAll fun _ ↦ Returns.bindAll fun memory ↦ Returns.bindAll fun memoryFinal ↦
    Returns.bindAll fun bytecodeFinal ↦ Returns.bindAll fun share ↦ Returns.bindAll fun sc ↦ ?_
  obtain ⟨slotPoint, claim⟩ := sc
  refine Returns.bindAll fun _ ↦ Returns.bindAll fun _ ↦ Returns.bindAll fun pushF ↦
    Returns.bindAll fun pullF ↦ ?_
  have h0 : FormsShaped 6 (List.replicate l.tables.length (List.replicate 3 ({} : Form))) :=
    ⟨by rw [List.length_replicate, htab]; rfl, fun f hf ↦ by
      rw [List.eq_of_mem_replicate hf, List.length_replicate]⟩
  refine Returns.bind (Returns.ofOption _) fun ft1 h1 ↦ ?_
  obtain ⟨f1, t1⟩ := ft1
  refine Returns.bind (Returns.ofOption _) fun ft2 h2 ↦ ?_
  obtain ⟨f2, t2⟩ := ft2
  refine Returns.bind (Returns.ofOption _) fun ft3 h3 ↦ ?_
  obtain ⟨f3, t3⟩ := ft3
  have hs := sideRust_shaped h3 (sideRust_shaped h2 (sideRust_shaped h1 h0))
  refine Returns.pure ⟨?_, rfl, hs.1, hs.2⟩
  have hk : ∀ c, c < 3 → (columnKappas l.logMemory l.logBytecode l.tableLogHeights).getD c 0 =
      l.logMemory := by
    intro c hc
    interval_cases c <;> rfl
  have hk3 : (columnKappas l.logMemory l.logBytecode l.tableLogHeights).getD 3 0 =
      l.logBytecode := rfl
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false]
  rintro c (rfl | rfl | rfl | rfl) p hp <;> rw [hvc _ _ hp] <;>
    simp only [hk 0 (by norm_num), hk 1 (by norm_num), hk 2 (by norm_num), hk3,
      List.length_take, hg] <;> omega

end

/-- info: 'Rv64mc.Model.busComp_goal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms busComp_goal

/-- info: 'Rv64mc.Model.busReturns_goal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms busReturns_goal

end Rv64mc.Model
