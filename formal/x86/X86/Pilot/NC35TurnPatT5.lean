module

public import X86.Pilot.NC35TurnPatT3
public import X86.Pilot.NC35TurnKit
public import X86.Pilot.NC35TurnWalks
import all X86.Pilot.NC35TurnPatTW

/-!
# `Terms::project`'s pool task (`New_call_35`): a pattern's turn, `dot_block`'s values

The accumulators' lanes (`v4_lane`, `spill_lane`), the folded halves (`hv_lo`, `hv_hi`), the reduction as 400 to 415
compute it (`redA_eval`), and `dot_block`'s two limbs from the accumulated sums (`r0_eval`, `r1_eval`).
-/

namespace X86.Pilot.NC35TurnPatT5

open X86.Sym X86.Pilot.NC35Model X86.Pilot.NC35Body X86.Pilot.NC35TurnDefs X86.Pilot.NC35TurnPatTM
open X86.Pilot.NC35TurnPatTW
open X86.Pilot.ReduceMap (red64 vS add_self_shl mul8_shl)

@[expose] public section

theorem v4_lane (a b c d : BitVec 64) (L : Nat) (hL : L < 4) :
    (v4 a b c d).extractLsb' (64 * L) 64 = [a, b, c, d].getD L 0 := by
  obtain rfl | rfl | rfl | rfl : L = 0 ∨ L = 1 ∨ L = 2 ∨ L = 3 := by omega
  all_goals simp only [v4, BitVec.zeroExtend_eq_setWidth]
  all_goals lane_simp
  all_goals rfl

theorem spill_lane [Labels] (E : Env) (r : RegMm) (L : Nat) (hL : L < 4) :
    (Sym.vlane (.un .low .W256 (.reg r)) L).eval E = (E.zmms r).extractLsb' (64 * L) 64 := by
  obtain rfl | rfl | rfl | rfl : L = 0 ∨ L = 1 ∨ L = 2 ∨ L = 3 := by omega
  all_goals simp only [Sym.eval, VSym.eval, VUn.apply]
  all_goals lane_simp

theorem hv_lo [Labels] (E : Env) (c : Nat → Sym) :
    (Sym.vlane (hv c) 0).eval E = (c 2).eval E ^^^ (c 0).eval E := by
  simp only [hv, Sym.eval, VSym.eval, VBin.apply, BitVec.zeroExtend_eq_setWidth]
  lane_simp

theorem hv_hi [Labels] (E : Env) (c : Nat → Sym) :
    (Sym.vlane (hv c) 1).eval E = (c 3).eval E ^^^ (c 1).eval E := by
  simp only [hv, Sym.eval, VSym.eval, VBin.apply, BitVec.zeroExtend_eq_setWidth]
  lane_simp

theorem redA_eval [Labels] (E : Env) (lo hi : Sym) : (redA lo hi).eval E = red64 (lo.eval E) (hi.eval E) := by
  have hu : ∀ (x : BitVec 64) (n : Nat), x.ushiftRight n = x >>> n := fun _ _ => rfl
  simp only [redA, vS, Sym.eval, BinOp.apply, low_W64, ext_W64,
    show shiftCount .W64 (BitVec.ofNat 64 60) = 60 from rfl, show shiftCount .W64 (BitVec.ofNat 64 61) = 61 from rfl,
    show shiftCount .W64 (BitVec.ofNat 64 63) = 63 from rfl, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl, hu]
  rw [add_self_shl, show BitVec.ofNat 64 8 = 8#64 from rfl, mul8_shl]
  simp only [red64]
  rw [show ∀ h : BitVec 64, h >>> 63 ^^^ h >>> 61 ^^^ h >>> 60 = h >>> 60 ^^^ (h >>> 61 ^^^ h >>> 63) from
    fun _ => by ac_rfl]
  ac_rfl

section
variable [XHostV]

/-- **`dot_block`'s limbs** from the accumulators' lanes, each the sum over the eight turns. -/
theorem r_eval [Labels] {E : Env} {m : MachineData} {t h p : Nat}
    (hx : ∀ u < 8, ∀ L < 4, (xu u L).eval E = dA m t h p 8 (4 * u + L)) :
    r0S.eval E = dotBlock (piW m p) (blk m t h) 0 ∧ r1S.eval E = dotBlock (piW m p) (blk m t h) 1 := by
  have e0 := fun q (hq : q < 2) => comb (m := m) (t := t) (h := h) (p := p) (c := 0) (q := q) (by decide) hq
  have e1 := fun q (hq : q < 2) => comb (m := m) (t := t) (h := h) (p := p) (c := 1) (q := q) (by decide) hq
  have a0 := e0 0 (by decide)
  have b0 := e0 1 (by decide)
  have a1 := e1 0 (by decide)
  have b1 := e1 1 (by decide)
  simp only [Nat.reduceAdd, Nat.reduceMul] at a0 b0 a1 b1
  refine ⟨?_, ?_⟩
  · rw [r0S, redA_eval, hv_lo, hv_hi]
    simp (disch := decide) only [c0, Sym.eval, hx, BinOp.apply, low_W64, ext_W64]
    rw [a0, b0]
    rfl
  · rw [r1S, redA_eval, hv_lo, hv_hi]
    simp (disch := decide) only [c1, Sym.eval, hx, BinOp.apply, low_W64, ext_W64]
    rw [a1, b1]
    rfl

end

end

end X86.Pilot.NC35TurnPatT5
