module

public import X86.Pilot.LayoutOfMid0
public import X86.Pilot.LayoutOfTurnPulled2
public import X86.Pilot.TableBlocks

/-!
# `cpu::layout::layout_of`: what `table_blocks`' precondition needs of the model

The sides' lengths (`oldB_len`, `css_len`), each coordinate's depth and validity on its table's row (`cssOk`,
from `TPre` for the flushes), `g_pow`'s powers as at the entry (`gpw_eq`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfTurnWalks (nCc ccE ccS)

@[expose] public section

mutual
theorem coord_depth (b : BitVec 64) : ∀ c : C, (c.coord b).depth = c.depth
  | .K _ => rfl
  | .Col _ => rfl
  | .G _ _ => rfl
  | .P _ _ _ => rfl
  | .S cs => by simp only [C.coord, Coord.depth, C.depth]; rw [coordL_depth b cs]
theorem coordL_depth (b : BitVec 64) : ∀ cs : List C, Coord.depthL (C.coordL b cs) = C.depthL cs
  | [] => rfl
  | c :: cs => by simp only [C.coordL, Coord.depthL, C.depthL]; rw [coord_depth b c, coordL_depth b cs]
end

theorem flN_le : ∀ t : Nat, flN.getD t 0 ≤ 28
  | 0 | 1 | 2 | 3 | 4 | 5 => by decide
  | _ + 6 => by simp [flN]

theorem cc_le : ∀ t : Nat, ccEnd.getD t 0 - ccStart.getD t 0 ≤ 27
  | 0 | 1 | 2 | 3 | 4 | 5 => by decide
  | _ + 6 => by simp [ccEnd, ccStart]

theorem pushM_len (g : Nat → BitVec 64) (rows : Nat → Nat) (fl : Nat → Nat → FlushM) (lb lm fpc : BitVec 64) :
    ∀ n, (pushM g rows fl lb lm fpc n).length ≤ 3 + 28 * n
  | 0 => by simp [pushM, boundary]
  | n + 1 => by
    rw [pushM_succ, List.length_append]
    have := pushM_len g rows fl lb lm fpc n
    have := flN_le n
    simp only [pushT, List.length_map, List.length_range]
    omega

theorem pullM_len (g : Nat → BitVec 64) (rows : Nat → Nat) (fl : Nat → Nat → FlushM) (lb lm fpc : BitVec 64) :
    ∀ n, (pullM g rows fl lb lm fpc n).length ≤ 3 + 28 * n
  | 0 => by simp [pullM, boundary]
  | n + 1 => by
    rw [pullM_succ, List.length_append]
    have := pullM_len g rows fl lb lm fpc n
    have := flN_le n
    simp only [pullT, List.length_map, List.length_range]
    omega

theorem countM_len (g : Nat → BitVec 64) (rows : Nat → Nat) : ∀ n, (countM g rows n).length ≤ 27 * n
  | 0 => by simp [countM]
  | n + 1 => by
    rw [countM_succ, List.length_append]
    have := countM_len g rows n
    have := cc_le n
    simp only [countT, List.length_map, List.length_range]
    omega

section
variable [XHostV]

theorem oldB_len (m : MachineData) {t : Nat} (ht : t < 6) (i : Nat) : (oldB m t i).length ≤ 171 := by
  unfold oldB
  split
  · have := pushM_len (LeafCoord.gpw m) (rowsOf m) (flOf m) (lbOf m) (lmOf m) (fpcOf m) t; unfold pushOf; omega
  · have := pullM_len (LeafCoord.gpw m) (rowsOf m) (flOf m) (lbOf m) (lmOf m) (fpcOf m) t; unfold pullOf; omega
  · have := countM_len (LeafCoord.gpw m) (rowsOf m) t; unfold countOf; omega

omit [XHostV] in
theorem cc_lt_width {t : Nat} (ht : t < 6) : ccE t ≤ widths.getD t 0 ∧ ccS t ≤ ccE t ∧ widths.getD t 0 < 1000 := by
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

variable [AllocModel]

/-- **`g_pow`'s powers** below `2^32` as at the entry, the tables kept. -/
theorem gpw_eq {m : MachineData} (hpre : Pre m) {md : MachineData} (hfr : SameOutside m.dmem md.dmem (Wr m)) :
    ∀ e < 2 ^ 32, LeafCoord.gpw md e = LeafCoord.gpw m e := by
  have hlo : ∀ i < 65536, GPow.gLo md i = GPow.gLo m i := fun i hi => by
    unfold GPow.gLo
    exact (word_congr fun j hj => by
      rw [off2]
      exact ob_get hpre hfr (hpre.obMap .gLo trivial) (hpre.obNw .gLo trivial) (hpre.obW .gLo trivial)
        (hpre.obG .gLo trivial) (hpre.obO .gLo trivial) _ (by show _ < 524288; omega))
  have hhi : ∀ i < 65536, GPow.gHi md i = GPow.gHi m i := fun i hi => by
    unfold GPow.gHi
    exact (word_congr fun j hj => by
      rw [off2]
      exact ob_get hpre hfr (hpre.obMap .gHi trivial) (hpre.obNw .gHi trivial) (hpre.obW .gHi trivial)
        (hpre.obG .gHi trivial) (hpre.obO .gHi trivial) _ (by show _ < 524288; omega))
  intro e he
  unfold LeafCoord.gpw
  split
  · exact hlo e (by omega)
  · rw [hlo _ (Nat.mod_lt _ (by decide)), hhi _ (by omega)]

end

end

end X86.Pilot.LayoutOf
