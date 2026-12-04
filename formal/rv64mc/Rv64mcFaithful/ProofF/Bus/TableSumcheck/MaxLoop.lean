/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.MaxLoop

  **`table_sumcheck`'s `n_rounds`** (labels 27 to 30, 69 to 77): the largest height, `maxHeight`, over
  `heights[1..]` from `heights[0]`; to label 31, or with no height to label 65.

  ## Main results

  * `maxHeight_take_succ`, `maxHeight_lt`, `max_step`, `mx_step`, `mx_loop`, `maxHeight_take_one`, `mx_all`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.WCut
import Rv64mcFaithful.ProofF.Bytecode.Evaluate.Cuts

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bytecode.Evaluate (At ptr_succ)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {heights : List Nat}

theorem maxHeight_take_succ {k : Nat} (hk : k < heights.length) :
    maxHeight (heights.take (k + 1)) = max (maxHeight (heights.take k)) heights[k] := by
  rw [maxHeight, List.take_succ_eq_append_getElem hk, List.foldl_append]; rfl

theorem maxHeight_lt {l : List Nat} {B : Nat} (h : ∀ x ∈ l, x < B) (hB : 0 < B) : maxHeight l < B := by
  unfold maxHeight
  suffices ∀ a, a < B → l.foldl max a < B from this 0 hB
  induction l with
  | nil => exact fun a ha => ha
  | cons x l ih =>
    intro a ha
    rw [List.foldl_cons]
    exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) _ (Nat.max_lt.2 ⟨ha, h x List.mem_cons_self⟩)

/-- The running maximum after one more height, either way the comparison goes. -/
theorem max_step {k : Nat} (hk : k < heights.length) (hlt : ∀ x ∈ heights, x < 2 ^ 64) :
    (BitVec.ofNat 64 heights[k] < BitVec.ofNat 64 (maxHeight (heights.take k)) →
      BitVec.ofNat 64 (maxHeight (heights.take k)) = BitVec.ofNat 64 (maxHeight (heights.take (k + 1)))) ∧
    (BitVec.ofNat 64 (maxHeight (heights.take k)) ≤ BitVec.ofNat 64 heights[k] →
      BitVec.ofNat 64 heights[k] = BitVec.ofNat 64 (maxHeight (heights.take (k + 1)))) := by
  have hlk := hlt _ (List.getElem_mem hk)
  have hmk : maxHeight (heights.take k) < 2 ^ 64 :=
    maxHeight_lt (fun x hx => hlt x (List.mem_of_mem_take hx)) (by decide)
  rw [maxHeight_take_succ hk]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [Nat.max_eq_left (by have := (ofNat_lt_ofNat hlk hmk).1 h; omega)]
  · rw [Nat.max_eq_right ((ofNat_le_ofNat hmk hlk).1 h)]

set_option maxHeartbeats 15000 in -- one short executor stretch, both comparisons
/-- **One height** (label 72 to 77): `heights[j + 1]` into the running maximum, or the last height done. -/
theorem mx_step (hp : p[i]? = some (tmpl L)) {M : MachineState} {hb : Word}
    (hrd : ∀ k, k < heights.length → inWindow (hb + BitVec.ofNat 64 (8 * k)) 8 = true ∧
      (hb + BitVec.ofNat 64 (8 * k)).toNat % 8 = 0)
    (hval : ∀ k (h : k < heights.length), M.getMem (hb + BitVec.ofNat 64 (8 * k)) = BitVec.ofNat 64 heights[k])
    (hlt : ∀ x ∈ heights, x < 2 ^ 64) (hHs : heights.length < 2 ^ 61) {j : Nat} (hj : j + 1 ≤ heights.length)
    {r : Reg → Word}
    (h10 : r .x10 = hb + BitVec.ofNat 64 (8 * j)) (h11 : r .x11 = hb + BitVec.ofNat 64 (8 * heights.length))
    (h16 : r .x16 = BitVec.ofNat 64 (maxHeight (heights.take (j + 1))))
    (hnx : ∀ r', r' .x10 = hb + BitVec.ofNat 64 (8 * (j + 1)) → r' .x11 = r .x11 →
      r' .x16 = BitVec.ofNat 64 (maxHeight (heights.take (j + 2))) → r' .x2 = r .x2 → r' .x8 = r .x8 →
      r' .x21 = r .x21 → r' .x22 = r .x22 → r' .x13 = r .x13 → j + 2 ≤ heights.length →
      At p i Q ret top rest 144 r' M)
    (hex : ∀ r', r' .x16 = BitVec.ofNat 64 (maxHeight heights) → r' .x2 = r .x2 → r' .x8 = r .x8 →
      r' .x21 = r .x21 → r' .x22 = r .x22 → r' .x13 = r .x13 → At p i Q ret top rest 62 r' M) :
    At p i Q ret top rest 144 r M := by
  have hR := And.intro h10 (And.intro h11 h16)
  by_cases hk : j + 1 < heights.length
  · have a1 := hrd (j + 1) hk
    have v1 := hval (j + 1) hk
    rw [← ptr_succ] at a1 v1
    have hne : ¬ hb + BitVec.ofNat 64 (8 * j) + 8#64 = hb + BitVec.ofNat 64 (8 * heights.length) := fun h => by
      rw [ptr_succ] at h
      have := congrArg BitVec.toNat ((BitVec.add_right_inj hb).1 h)
      simp only [BitVec.toNat_ofNat] at this; omega
    have hms := max_step hk hlt
    unfold At
    rv_introT hR
    rv_symTH hp stop [144, 62]
    · exact absurd hc hne
    all_goals try exact a1.1
    all_goals rw [v1] at hc
    all_goals refine hnx _ (ptr_succ _ _ _) (by rw [Tactic.rf_get_x11, h11]) ?_ rfl rfl rfl rfl rfl (by omega)
    · exact hms.1 hc
    · rw [Tactic.rf_get_x16, v1]; exact hms.2 hc
  · have e : j + 1 = heights.length := by omega
    have heq : hb + BitVec.ofNat 64 (8 * j) + 8#64 = hb + BitVec.ofNat 64 (8 * heights.length) := by
      rw [ptr_succ, e]
    unfold At
    rv_introT hR
    rv_symTH hp stop [144, 62]
    · refine hex _ ?_ rfl rfl rfl rfl rfl
      rw [Tactic.rf_get_x16, e, List.take_of_length_le le_rfl]
    all_goals first | exact absurd heq hc | exact absurd heq hc_1

/-- **The heights' loop** (label 72): from the first `j + 1` heights, the largest height to label 31. -/
theorem mx_loop (hp : p[i]? = some (tmpl L)) {M : MachineState} {hb : Word}
    (hrd : ∀ k, k < heights.length → inWindow (hb + BitVec.ofNat 64 (8 * k)) 8 = true ∧
      (hb + BitVec.ofNat 64 (8 * k)).toNat % 8 = 0)
    (hval : ∀ k (h : k < heights.length), M.getMem (hb + BitVec.ofNat 64 (8 * k)) = BitVec.ofNat 64 heights[k])
    (hlt : ∀ x ∈ heights, x < 2 ^ 64) (hHs : heights.length < 2 ^ 61) {a2 a8 a13 a21 a22 : Word}
    (hex : ∀ r', r' .x16 = BitVec.ofNat 64 (maxHeight heights) → r' .x2 = a2 → r' .x8 = a8 → r' .x21 = a21 →
      r' .x22 = a22 → r' .x13 = a13 → At p i Q ret top rest 62 r' M) :
    ∀ j r, j + 1 ≤ heights.length → r .x10 = hb + BitVec.ofNat 64 (8 * j) →
      r .x11 = hb + BitVec.ofNat 64 (8 * heights.length) →
      r .x16 = BitVec.ofNat 64 (maxHeight (heights.take (j + 1))) → r .x2 = a2 → r .x8 = a8 → r .x21 = a21 →
      r .x22 = a22 → r .x13 = a13 → At p i Q ret top rest 144 r M := by
  suffices h : ∀ d j r, heights.length - j = d → j + 1 ≤ heights.length →
      r .x10 = hb + BitVec.ofNat 64 (8 * j) → r .x11 = hb + BitVec.ofNat 64 (8 * heights.length) →
      r .x16 = BitVec.ofNat 64 (maxHeight (heights.take (j + 1))) → r .x2 = a2 → r .x8 = a8 → r .x21 = a21 →
      r .x22 = a22 → r .x13 = a13 → At p i Q ret top rest 144 r M from fun j r => h _ j r rfl
  intro d
  induction d with
  | zero => intro j r hd hj; omega
  | succ d ih =>
    intro j r hd hj h10 h11 h16 h2 h8 h21 h22 h13
    exact mx_step hp hrd hval hlt hHs hj h10 h11 h16
      (fun r' e10 e11 e16 e2 e8 e21 e22 e13 hj2 => ih (j + 1) r' (by omega) hj2 e10 (e11.trans h11) e16
        (e2.trans h2) (e8.trans h8) (e21.trans h21) (e22.trans h22) (e13.trans h13))
      (fun r' e16 e2 e8 e21 e22 e13 => hex r' e16 (e2.trans h2) (e8.trans h8) (e21.trans h21) (e22.trans h22)
        (e13.trans h13))

theorem maxHeight_take_one (h : 0 < heights.length) : maxHeight (heights.take 1) = heights[0] := by
  have := maxHeight_take_succ (heights := heights) h
  rw [this]; simp [maxHeight]

set_option maxHeartbeats 30000 in -- three short executor stretches
/-- **`n_rounds`** (label 27 to 31): no height to label 65; else the largest height in `a6` to label 31. -/
theorem mx_all (hp : p[i]? = some (tmpl L)) {M : MachineState} {hb : Word}
    (hrd : ∀ k, k < heights.length → inWindow (hb + BitVec.ofNat 64 (8 * k)) 8 = true ∧
      (hb + BitVec.ofNat 64 (8 * k)).toNat % 8 = 0)
    (hval : ∀ k (h : k < heights.length), M.getMem (hb + BitVec.ofNat 64 (8 * k)) = BitVec.ofNat 64 heights[k])
    (hlt : ∀ x ∈ heights, x < 2 ^ 64) (hHs : heights.length < 2 ^ 61) {r : Reg → Word}
    (h13 : r .x13 = hb) (h14 : r .x14 = BitVec.ofNat 64 heights.length)
    (h22 : r .x22 = BitVec.ofNat 64 heights.length) (h8 : r .x8 = BitVec.ofNat 64 (8 * heights.length))
    (h65 : heights = [] → ∀ r', r' .x2 = r .x2 → r' .x8 = r .x8 → r' .x21 = r .x21 → r' .x22 = r .x22 →
      r' .x13 = r .x13 → At p i Q ret top rest 130 r' M)
    (hex : ∀ r', r' .x16 = BitVec.ofNat 64 (maxHeight heights) → r' .x2 = r .x2 → r' .x8 = r .x8 →
      r' .x21 = r .x21 → r' .x22 = r .x22 → r' .x13 = r .x13 → At p i Q ret top rest 62 r' M) :
    At p i Q ret top rest 54 r M := by
  have hR := And.intro h13 (And.intro h14 (And.intro h22 h8))
  rcases Nat.eq_zero_or_pos heights.length with hz | hpos
  · have hnil := List.eq_nil_of_length_eq_zero hz
    have e0 : BitVec.ofNat 64 heights.length = 0#64 := by rw [hz]
    unfold At
    rv_introT hR
    rv_symTH hp stop [130]
    all_goals first
      | exact absurd e0 hc | exact absurd e0 hc_1
      | (refine h65 hnil _ rfl ?_ rfl ?_ ?_ <;> simp only [Tactic.rf_get_x8, Tactic.rf_get_x22, Tactic.rf_get_x13] <;>
          (first | exact h8.symm | exact h22.symm | exact h13.symm))
  · have a0 := hrd 0 hpos
    have v0 := hval 0 hpos
    simp only [Nat.mul_zero, BitVec.add_zero] at a0 v0
    have hm1 := maxHeight_take_one hpos
    have nz : ¬ BitVec.ofNat 64 heights.length = 0#64 := ofNat_ne (by omega) (by decide) (by omega)
    by_cases h1 : heights.length = 1
    · have e1 : BitVec.ofNat 64 heights.length = 1#64 := by rw [h1]
      unfold At
      rv_introT hR
      rv_symTH hp stop [130, 62]
      all_goals first
        | exact absurd hc nz | exact a0.1
        | exact absurd e1 hc | exact absurd e1 hc_2
        | (refine hex _ ?_ rfl ?_ rfl ?_ ?_ <;>
            simp only [Tactic.rf_get_x16, Tactic.rf_get_x8, Tactic.rf_get_x22, Tactic.rf_get_x13] <;>
            (first | exact h8.symm | exact h22.symm | exact h13.symm |
              rw [v0, ← hm1, ← h1, List.take_of_length_le le_rfl]))
    · have a1 := hrd 1 (by omega)
      have v1 := hval 1 (by omega)
      simp only [Nat.mul_one] at a1 v1
      have n1 : ¬ BitVec.ofNat 64 heights.length = 1#64 := ofNat_ne (by omega) (by decide) h1
      have hms := max_step (heights := heights) (k := 1) (by omega) hlt
      rw [hm1] at hms
      unfold At
      rv_introT hR
      rv_symTH hp stop [130, 62, 144]
      all_goals first
        | exact absurd hc nz | exact a0.1 | exact a1.1 | exact absurd hc n1
        | (rw [v0, v1] at hc
           refine mx_loop hp hrd hval hlt hHs hex 1 _ (by omega) ?_ rfl ?_ rfl ?_ rfl ?_ ?_ <;>
            simp only [Tactic.rf_get_x10, Tactic.rf_get_x16, Tactic.rf_get_x8, Tactic.rf_get_x22,
              Tactic.rf_get_x13] <;>
            (first | exact h8.symm | exact h22.symm | exact h13.symm |
              (rw [v0]; exact hms.1 hc) | (rw [v1]; exact hms.2 hc)))

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.mx_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.TableSumcheck.mx_all

end Rv64mc.ProofF.Bus.TableSumcheck
