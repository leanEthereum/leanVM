/-
  Rv64mcFaithful.ProofF.Keccak.LaneWeights.PartA

  **Part A of `try_from_fn`'s loop**: from the head (label 29, `Hd`) past the bounds check of the lane, the two
  shifted lanes' indices and the first's bounds check, to label 53 (`Ix`). The code computes `j % 5` by a multiply
  high with `⌈2^64 / 5⌉` (`modX`), and `-(j % 5)` from the lane's low byte (`negX`); `along`'s two lanes are then
  `j + (j % 5 + 4) % 5 - j % 5` and `j + (j % 5 + 3) % 5 - j % 5`, each by one of two branches. For the 25 lanes these
  are checked by `decide` (`modX_eq`, `i4_ne`, `i4_zero`, `i3_lo`, `i3_hi`). The bounds checks fail nowhere: every
  index is below 25 and the slice has at least 25 elements.

  ## Main definitions

  * `modX`, `negX`

  ## Main results

  * `modX_eq`, `i4_ne`, `i4_zero`, `i3_lo`, `i3_hi`, `i4_lt`, `i3_lt`, `len_lt`, `slice_facts`, `partA`
-/

import Rv64mcFaithful.ProofF.Keccak.LaneWeights.State

namespace Rv64mc.ProofF.Keccak.LaneWeights

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Field LeanVM.Parameters
open Rv64mc.GenF.Core.Array.TryFromFnNeverShortCircuHc949fc7d (Link tmpl)

/-- `j % 5`, as the code computes it. -/
abbrev modX (j : Word) : Word := j - BinOp.mulhu.eval j magic - BinOp.mulhu.eval j magic <<< 2

/-- `-(j % 5)`, from the lane's low byte. -/
abbrev negX (j : Word) : Word :=
  BinOp.mulhu.eval (j &&& 255#64) magic <<< 2 + (BinOp.mulhu.eval (j &&& 255#64) magic - (j &&& 255#64))

theorem modX_eq : ∀ j < 25, modX (BitVec.ofNat 64 j) = BitVec.ofNat 64 (j % 5) := by decide

theorem i4_ne : ∀ j < 25, j % 5 ≠ 0 →
    modX (BitVec.ofNat 64 j) + 18446744073709551615#64 + BitVec.ofNat 64 j + negX (BitVec.ofNat 64 j) =
      BitVec.ofNat 64 (i4 j) := by decide

theorem i4_zero : ∀ j < 25, j % 5 = 0 →
    BitVec.ofNat 64 j + 4#64 + negX (BitVec.ofNat 64 j) = BitVec.ofNat 64 (i4 j) := by decide

theorem i3_lo : ∀ j < 25, j % 5 < 2 → BitVec.ofNat 64 j + 3#64 = BitVec.ofNat 64 (i3 j) := by decide

theorem i3_hi : ∀ j < 25, 2 ≤ j % 5 →
    BitVec.ofNat 64 j + 18446744073709551614#64 = BitVec.ofNat 64 (i3 j) := by decide

theorem i4_lt (j : Nat) (hj : j < 25) : i4 j < 25 := by unfold i4; omega

theorem i3_lt (j : Nat) (hj : j < 25) : i3 j < 25 := by unfold i3; omega

/-- A number below `2^64` and its word. -/
theorem ofNat_lt {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a < BitVec.ofNat 64 b ↔ a < b := by
  rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem ofNat_le {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a ≤ BitVec.ofNat 64 b ↔ a ≤ b := by
  rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro h; have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  · rintro rfl; rfl

/-- The slice's length is below `2^28`: its bytes are in a window. -/
theorem len_lt {env : EnvH} {top : Word} {m : MachineState} {regs : Reg → Word} {eqLane : List E}
    (h : Callees.ESliceH env top (regs .x11) (regs .x12) eqLane m) (hl : 25 ≤ eqLane.length) :
    eqLane.length < 2 ^ 28 := by
  rcases h.2.2 with h0 | ⟨hw, -⟩
  · subst h0; simp at hl
  · rw [inWindow_iff] at hw; omega

/-- **The slice's bytes as bounds**: in a window, and off the callee's stack. -/
theorem slice_facts {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need needC needM : Nat} {top : Word}
    {m : MachineState} {regs : Reg → Word} {eqLane : List E} {beta : E}
    (F : Fx env p i L need needC needM top m regs eqLane beta) :
    ((0x10000000 ≤ (regs .x11).toNat ∧ (regs .x11).toNat + 16 * eqLane.length ≤ 0x78000000) ∨
      (0xa0000000 ≤ (regs .x11).toNat ∧ (regs .x11).toNat + 16 * eqLane.length ≤ 0xc0000000)) ∧
    ((regs .x11).toNat + 16 * eqLane.length ≤ env.stackLimit.toNat ∨ top.toNat ≤ (regs .x11).toNat) := by
  rcases F.slice.2.2 with h0 | ⟨hw, ho⟩
  · have := F.len; rw [h0] at this; simp at this
  · exact ⟨inWindow_iff.1 hw, ho⟩

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need needC needM : Nat} {top ret : Word}
  {m : MachineState} {regs : Reg → Word} {eqLane : List E} {beta : E} {Q : State rvIsa → Prop} {rest : List Frame}

set_option rv_sym.heap true in
/-- **Part A**: from the head of lane `j` to label 53, its shifted lanes' indices computed. -/
theorem partA (F : Fx env p i L need needC needM top m regs eqLane beta) {j : Nat} {R : Reg → Word}
    {M : MachineState} (hH : Hd env m top ret regs eqLane beta j R M)
    (hk : ∀ R' M', Ix env m top ret regs eqLane beta j R' M' → At p i Q ret top rest 106 R' M') :
    At p i Q ret top rest 58 R M := by
  obtain ⟨hj, h2, h15, h16, h17, h18, h19, h20, hS⟩ := hH
  have hp := F.hp
  have hW := F.win
  have hstk := F.stk
  have hn := F.hn
  have hlen := F.len
  have hl28 := len_lt F.slice F.len
  have hcode := hS.2.2.2.2
  have hR := And.intro h2 (And.intro h15 (And.intro h16 (And.intro h17 h18)))
  unfold At
  rv_introT hR
  rv_symTH hp stop [106]
  all_goals
    have em := modX_eq j hj
    simp only [modX] at em
    have hst : env.stackLimit.toNat + 592 ≤ top.toNat := by omega
    have hx : (top + 18446744073709551096#64).toNat = top.toNat - 520 := Heap.toNat_neg rfl (by omega)
  -- the lane past the slice: none, the slice has at least 25 elements
  · exact absurd ((ofNat_inj (by omega) (by omega)).1 hc) (by omega)
  -- `j % 5 ≠ 0`: the first shifted lane `j - 1 + ...`
  · have hm : j % 5 ≠ 0 := fun h => hc_2 (by rw [h] at em; exact em)
    have e4 := i4_ne j hj hm
    simp only [modX, negX] at e4
    rw [e4] at hc
    exact absurd ((ofNat_le (by omega) (by have := i4_lt j hj; omega)).1 hc) (by have := i4_lt j hj; omega)
  · have hm : j % 5 ≠ 0 := fun h => hc_2 (by rw [h] at em; exact em)
    have e4 := i4_ne j hj hm
    simp only [modX, negX] at e4
    rw [em] at hc
    have hlo : j % 5 < 2 := (ofNat_lt (by omega) (by omega)).1 hc
    exact hk _ _ ⟨hj, rfl, e4, i3_lo j hj hlo, rfl, rfl, h19, h20, MachineState.getMem_setMem_eq,
      hS.scratch (by omega) hst (by omega) (by omega)⟩
  · have hm : j % 5 ≠ 0 := fun h => hc_2 (by rw [h] at em; exact em)
    have e4 := i4_ne j hj hm
    simp only [modX, negX] at e4
    rw [em] at hc
    have hlo : 2 ≤ j % 5 := (ofNat_le (by omega) (by omega)).1 hc
    exact hk _ _ ⟨hj, rfl, e4, i3_hi j hj hlo, rfl, rfl, h19, h20, MachineState.getMem_setMem_eq,
      hS.scratch (by omega) hst (by omega) (by omega)⟩
  -- `j % 5 = 0`: the first shifted lane `j + 4 + ...`
  · rw [em] at hc_2
    have hm : j % 5 = 0 := (ofNat_inj (by omega) (by omega)).1 hc_2
    have e4 := i4_zero j hj hm
    simp only [negX] at e4
    rw [e4] at hc
    exact absurd ((ofNat_le (by omega) (by have := i4_lt j hj; omega)).1 hc) (by have := i4_lt j hj; omega)
  · rw [em] at hc_2
    have hm : j % 5 = 0 := (ofNat_inj (by omega) (by omega)).1 hc_2
    have e4 := i4_zero j hj hm
    simp only [negX] at e4
    rw [em] at hc
    have hlo : j % 5 < 2 := (ofNat_lt (by omega) (by omega)).1 hc
    exact hk _ _ ⟨hj, rfl, e4, i3_lo j hj hlo, rfl, rfl, h19, h20, MachineState.getMem_setMem_eq,
      hS.scratch (by omega) hst (by omega) (by omega)⟩
  · rw [em] at hc_2 hc
    have hm : j % 5 = 0 := (ofNat_inj (by omega) (by omega)).1 hc_2
    have hlo : 2 ≤ j % 5 := (ofNat_le (by omega) (by omega)).1 hc
    omega

end Rv64mc.ProofF.Keccak.LaneWeights
