/-
  LeanVM.Guest.B1.Whir.LanePin

  The head of `open_stacked` pins the level-0 lane count: `zeros` names the lanes the commitment
  leaves out of the placed words' stack.
-/

module

public import LeanVM.Guest.B1.Whir.Flat
import LeanVM.Guest.B1.Bits.Log2
public import LeanVM.Guest.CoreData
public import LeanVM.Guest.ExpTables
public import LeanVM.Guest.CoreLemmas
import LeanVM.Guest.Value.Bits
import Mathlib.Tactic.NormNum

/-!
# The lane count's pin

`open_stacked` takes `g_total = g^placed` and hints `lanes[0] = g^n`. With `L = 2^laneLog` the
words of a lane, its head (`osLanes`, `osLanesChk`) asserts

* `zeros = g^64 / lanes[0]` has `log(zeros) < ZERO_LANES_CAP`, so `n = 64 - z`, `z < 32`;
* `rest = g_total·g^(L - 1) / lanes[0]^L` and `over = lanes[0]^L / g_total` are small powers of `g`
  (`assert_small_g_power`), so `0 ≤ placed + L - 1 - n·L` and `0 ≤ n·L - placed`: every exponent is
  far below the order of `g`, and nothing wraps.

So `n = ⌈placed / L⌉`, the statement's `committedLanes` (`osLanes_pin`).
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.Verifier

@[expose] public section

/-- The head's squarings: value `osLanesV + i` is `lanes[0]^(2^i)`. -/
theorem osLanes_squares {C : CallRel} {rd : Reader} {σ : Val} {ll : ℕ}
    (h : AllOk C rd σ ((List.range ll).map fun i ↦ osMul (12 + i) (11 + i) (11 + i))) :
    ∀ i ≤ ll, σ (.n (11 + i)) = σ (.n osLanesV) ^ 2 ^ i
  | 0, _ => by rw [pow_zero, pow_one]
  | i + 1, hi => by
    have hm := (holds_mul _ _ _).mp ((stmtOk_atom _).mp
      (h _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)))
    rw [show 11 + (i + 1) = 12 + i by omega, hm, osLanes_squares h i (by omega), pow_succ, pow_mul,
      sq]

/-- **The lane count's divisors are nonzero** wherever its statements hold: `lanes[0]` divides
`g^LANES_0`, `spread` is its power, and `g_total` divides `spread`. -/
theorem osLanes_ne_zero {C : CallRel} {rd : Reader} {σ : Val} {c : OsCfg}
    (h1 : AllOk C rd σ (osLanes c)) (h2 : AllOk C rd σ (osLanesChk c)) :
    σ (.n osGTotal) ≠ 0 ∧ σ (.n (osSpread c)) ≠ 0 := by
  simp only [osLanes, allOk_append] at h1
  obtain ⟨⟨-, hsq⟩, hB⟩ := h1
  simp only [allOk_cons, allOk_nil, and_true, stmtOk_atom, osCst, osMul, Atom.Holds] at hB
  obtain ⟨-, -, -, c4, m5, -⟩ := hB
  simp only [osLanesChk, allOk_cons, allOk_nil, and_true, stmtOk_atom, stmtOk_call, holds_mul, osMul] at h2
  obtain ⟨-, m7, -⟩ := h2
  have hl : σ (.n osLanesV) ≠ 0 := fun h0 ↦ by
    rw [c4, gw_eq (by native_decide), h0, mul_zero] at m5
    exact gen_pow_ne_zero _ m5
  have hs : σ (.n (osSpread c)) ≠ 0 := by
    rw [osSpread, osLanes_squares hsq c.laneLog le_rfl]
    exact pow_ne_zero _ hl
  exact ⟨fun h0 ↦ hs (by rw [m7, h0, mul_zero]), hs⟩

/-- **The head pins the lane count**: on `g_total = g^placed`, `placed ≤ 2^μ`, at the size of
`μ ≤ 30` (a lane of `2^(μ - 6)` words), a memory image holding the exponent table at `g_squares`,
`zeros` is `g^z` for the `z < ZERO_LANES_CAP` lanes `committedLanes placed μ` leaves of the
`LANES_0`. -/
theorem osLanes_pin {κ : ℕ} (hκ : κ ≤ 32) (hκ6 : 6 ≤ κ) (L : MemoryImage κ) {rd : Reader}
    (hrd : rd = L.read) {C : CallRel}
    (hle : CallRel.Le C (coreProgram.Rel rd)) {σ : Val} {c : OsCfg} {μ placed : ℕ}
    (hll : c.laneLog = μ - Whir.initialFold) (hμ : μ ≤ 30) (hpl : placed ≤ 2 ^ μ)
    (hg : σ (.n osGTotal) = gen ^ placed) (hexp : ExpTables L.read (σ (.n osGSq)))
    (h1 : AllOk C rd σ (osLanes c)) (h2 : AllOk C rd σ (osLanesChk c)) :
    committedLanes placed μ ≤ lanes0 ∧ lanes0 - committedLanes placed μ < zeroLanesCap ∧
      σ (.n (osZeros c)) = gen ^ (lanes0 - committedLanes placed μ) := by
  have hl24 : c.laneLog ≤ 24 := by rw [hll, show Whir.initialFold = 6 from rfl]; omega
  have hL : 2 ^ c.laneLog ≤ 2 ^ 24 := Nat.pow_le_pow_right (by norm_num) hl24
  have hLpos : 0 < 2 ^ c.laneLog := Nat.two_pow_pos _
  have hp30 : placed ≤ 2 ^ 30 := hpl.trans (Nat.pow_le_pow_right (by norm_num) hμ)
  -- the head's statements
  simp only [osLanes, allOk_append] at h1
  obtain ⟨⟨-, hsq⟩, hB⟩ := h1
  simp only [allOk_cons, allOk_nil, and_true, stmtOk_atom, osCst, osMul, Atom.Holds] at hB
  obtain ⟨c1, m2, m3, c4, m5, c6, rc1, rc2, rc3⟩ := hB
  simp only [osLanesChk, allOk_cons, allOk_nil, and_true, stmtOk_atom, stmtOk_call, holds_mul, osMul,
    List.map_cons, List.map_nil] at h2
  obtain ⟨a1, m7, a2⟩ := h2
  -- `zeros = g^z`, `z < 32`, and `lanes[0] = g^(64 - z)`
  obtain ⟨z, hz, hzeros⟩ := (rangeCheck_gen_iff hκ L (σ (.n (osZeros c))) (K := zeroLanesCap)
    (by native_decide) (le_trans (by native_decide) (Nat.pow_le_pow_right (by norm_num) hκ6)) (by native_decide)).mp
    ⟨_, _, _, by rw [← hrd]; exact rc1, by rw [← rc2, c6, gw_eq (by native_decide)]; exact word_two_pow (by native_decide),
      by rw [← hrd]; exact rc3⟩
  have hz' : z < 32 := hz
  have hlan : σ (.n osLanesV) = gen ^ (64 - z) := by
    rw [c4, gw_eq (by native_decide), hzeros, show lanes0 = z + (64 - z) by simp only [lanes0]; omega,
      pow_add] at m5
    exact (mul_left_cancel₀ (gen_pow_ne_zero z) m5).symm
  -- `spread = g^(n·L)`
  have hsp : σ (.n (osSpread c)) = gen ^ ((64 - z) * 2 ^ c.laneLog) := by
    rw [osSpread, osLanes_squares hsq c.laneLog le_rfl, hlan, ← pow_mul]
  have hN : (64 - z) * 2 ^ c.laneLog ≤ 64 * 2 ^ 24 := Nat.mul_le_mul (by omega) hL
  -- the two small powers
  obtain ⟨⟨e, he, hrest⟩, -⟩ :=
    (assert_small_g_power_holds hκ hκ6 L _ _ hexp rd hrd []).mp (hle _ _ _ a1)
  obtain ⟨⟨e', he', hover⟩, -⟩ :=
    (assert_small_g_power_holds hκ hκ6 L _ _ hexp rd hrd []).mp (hle _ _ _ a2)
  have e1 : placed + 2 ^ c.laneLog - 1 = e + (64 - z) * 2 ^ c.laneLog := by
    rw [m2, c1, gw_eq (lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_le_of_lt hL (by native_decide))), hg,
      hrest, hsp, ← pow_add, ← pow_add] at m3
    have := gen_pow_inj (by omega) (by omega) m3
    omega
  have e2 : (64 - z) * 2 ^ c.laneLog = e' + placed := by
    rw [hsp, hover, hg, ← pow_add] at m7
    exact gen_pow_inj (by omega) (by omega) m7
  have hcl : committedLanes placed μ = 64 - z := by
    rw [committedLanes, ← hll]
    exact lanes_eq_div hLpos e1 e2
  rw [hcl, show lanes0 = 64 from rfl, show 64 - (64 - z) = z by omega]
  exact ⟨by omega, hz, hzeros⟩

end
end LeanVM.Guest.B1.Whir
