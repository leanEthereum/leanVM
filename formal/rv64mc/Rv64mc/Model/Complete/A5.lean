module

public import Rv64mc.Model.Complete.A3

/-!
# Completeness, step 5: the public input

* `publicInputComp_goal : PublicInputCompGoal`: the Rust's three `Option` steps return on a built
  layout: `MEMORY_0` is committed (`LayoutBuilt.committed`), with `log_memory ≥ 1` variables, and
  the two `multilinear_eval`s are of two values at one point.
* `publicReturns_goal : PublicReturnsGoal`: both claims sit at the public point, of `MEMORY_0`'s
  variables, which are `MEMORY_1`'s (both `log_memory`).
-/

namespace Rv64mc.Model

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
  LeanVM.Protocol.Verifier

public section

/-- A column with no `q_keccak` slot that is no `KECCAK` output lane is placed. -/
theorem placementsOf_placed (kappas : List ℕ) {c : ℕ} (hl : c < kappas.length)
    (hs : keccakSlot c = none) (ho : c ∉ keccakOutputColumns) :
    ∃ p, (placementsOf kappas).1.getD c none = some p := by
  simp only [placementsOf, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_zipIdx, List.getElem?_eq_getElem hl, Option.map_some, Option.getD_some,
    Nat.zero_add, hs, ite_eq_right ho]
  exact ⟨_, rfl⟩

/-- **A built layout commits** every column with no `q_keccak` slot that is no output lane. -/
theorem LayoutBuilt.committed_of {l : LayoutRust} (h : LayoutBuilt l) {c : ℕ} (hc : c < 158)
    (hs : keccakSlot c = none) (ho : c ∉ keccakOutputColumns) : ∃ p, l.committed c = some p := by
  obtain ⟨len, lm, rows, -, h⟩ := h
  unfold buildLayoutRust at h
  cases hls : log2StrictRust (BitVec.ofNat 64 len) with
  | none => rw [hls] at h; cases h
  | some logLength =>
    rw [hls] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    split_ifs at h with hcond
    simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨ps, hps, rfl⟩ := h
    obtain ⟨h1, h2, h3, h4, h5⟩ := hcond
    have hrows' : ∀ r ∈ rows.map BitVec.toNat, r ≤ 2 ^ 30 := by
      intro r hr
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
      have := List.all_eq_true.mp h3 x hx
      simp only [decide_eq_true_eq, BitVec.le_def] at this
      simpa using this
    have hH := tableLogHeights_le _ hrows'
    rw [← tableLogHeightsRust_eq] at hH
    rw [columnKappasRust_eq] at hps
    have hb := columnKappas_le lm.toNat (logLength - 4) _ (by rw [BitVec.le_def] at h2; simpa using h2)
      (by omega) hH
    obtain ⟨⟨ps', hps', hpm⟩, -⟩ := stackRust_spec _ hb (by rw [columnKappas_length]; norm_num)
    rw [hps] at hps'
    cases hps'
    obtain ⟨p, hp⟩ := placementsOf_placed (columnKappas lm.toNat (logLength - 4)
      ((rows.zip tableLogFloorsRust).map fun x ↦ max (log2CeilRust x.1) x.2))
      (by rw [columnKappas_length]; exact hc) hs ho
    rw [← hpm, List.getD_eq_getElem?_getD, List.getElem?_map] at hp
    unfold LayoutRust.committed
    dsimp only
    rw [List.getD_eq_getElem?_getD]
    cases hq : ps[c]? with
    | none => rw [hq] at hp; cases hp
    | some o =>
      cases o with
      | none => rw [hq] at hp; cases hp
      | some q => exact ⟨q, rfl⟩

/-- `MEMORY_0` is committed, with `log_memory` variables. -/
theorem LayoutBuilt.memory0 {l : LayoutRust} (h : LayoutBuilt l) :
    ∃ p, l.committed 0 = some p ∧ p.variableCount = l.logMemory := by
  obtain ⟨p, hp⟩ := h.committed_of (c := 0) (by norm_num) (by decide +kernel) (by decide +kernel)
  obtain ⟨-, -, -, hvc, -⟩ := h.shape
  exact ⟨p, hp, hvc 0 p hp⟩

/-- **Step 5 is complete** on a built layout. -/
theorem publicInputComp_goal : PublicInputCompGoal := by
  intro l L hl hlb d
  obtain ⟨p, hp, hvc⟩ := hlb.memory0
  have hn : 0 < p.variableCount := by rw [hvc]; exact hlb.bounds.logMemory1
  unfold publicInputRust publicInputPhase
  refine Comp.bindEq Comp.sample Sim.sample fun c ↦ ?_
  refine Comp.ofOption_bind hp ?_
  rw [ite_eq_left hn]
  simp only [TM.ofOption, pure_bind]
  rw [multilinearEvalRust_eq _ _ (by simp), multilinearEvalRust_eq _ _ (by simp)]
  exact fun _ _ _ _ _ ↦ ⟨_, _, rfl⟩

/-- **Step 5's claims are sized.** -/
theorem publicReturns_goal : PublicReturnsGoal := by
  intro l publicInput hl
  obtain ⟨-, -, -, hvc, -⟩ := hl.shape
  unfold publicInputRust
  refine Returns.bindAll fun c ↦ Returns.bind (Returns.ofOption _) fun m0 hm0 ↦ ?_
  refine Returns.bind (Returns.ofOption _) fun pp hpp ↦ Returns.bindAll fun _ ↦
    Returns.bindAll fun _ ↦ Returns.pure ?_
  have hlen : pp.length = m0.variableCount := by
    split_ifs at hpp
    cases hpp
    simp
  have h0 := hvc 0 m0 hm0
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro c (rfl | rfl) q hq
  · rw [show q = m0 from Option.some.inj (hq.symm.trans hm0)]
    exact hlen
  · rw [hlen, h0, hvc 1 q hq]
    rfl

end

/-- info: 'Rv64mc.Model.publicInputComp_goal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms publicInputComp_goal

/-- info: 'Rv64mc.Model.publicReturns_goal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms publicReturns_goal

end Rv64mc.Model
