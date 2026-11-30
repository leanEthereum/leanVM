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
variable [XHost]

theorem oldB_len (m : MachineData) {t : Nat} (ht : t < 6) (i : Nat) : (oldB m t i).length ≤ 171 := by
  unfold oldB
  split
  · have := pushM_len (LeafCoord.gpw m) (rowsOf m) (flOf m) (lbOf m) (lmOf m) (fpcOf m) t; unfold pushOf; omega
  · have := pullM_len (LeafCoord.gpw m) (rowsOf m) (flOf m) (lbOf m) (lmOf m) (fpcOf m) t; unfold pullOf; omega
  · have := countM_len (LeafCoord.gpw m) (rowsOf m) t; unfold countOf; omega

theorem css_len (m : MachineData) {t : Nat} (ht : t < 6) (i : Nat) : (css m t i).length ≤ 28 := by
  unfold css
  split
  · rw [pushCs_len]; exact nFl_le ht
  · rw [pullCs_len]; exact nFl_le ht
  · rw [cntCs_len]; have := cc_le t; unfold nCc; omega

theorem css_pos (m : MachineData) {t : Nat} (ht : t < 6) (i : Nat) : 0 < (css m t i).length := by
  unfold css
  split
  · rw [pushCs_len]; exact nFl_pos ht
  · rw [pullCs_len]; exact nFl_pos ht
  · rw [cntCs_len]; exact (nCc_pos ht).1

omit [XHost] in
theorem cc_lt_width {t : Nat} (ht : t < 6) : ccE t ≤ widths.getD t 0 ∧ ccS t ≤ ccE t ∧ widths.getD t 0 < 1000 := by
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

variable [AllocModel]

/-- **Each coordinate of each side**: depth at most 8, valid for `coord_at` on its table's row. -/
theorem cssOk {m : MachineData} (hpre : Pre m) (htp : TPre m) {t : Nat} (ht : t < 6) {i : Nat} (hi : i < 3) {a : Nat}
    (ha : a < (css m t i).length) {j : Nat} (hj : j < ((css m t i)[a]).length) :
    ((css m t i)[a][j]).depth ≤ 8 ∧ TableOk (widths.getD t 0) (baseT t) (css m t i)[a][j] := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · have ha' : a < nFl t := by simpa [css, pushCs_len] using ha
    have e : (css m t 0)[a] = pushC m t a := by simp [css, pushCs, pushC]
    have hj' : j < (pushC m t a).length := by rw [← e]; exact hj
    rw [List.getElem_of_eq e hj]
    refine ⟨?_, (htp.2 t ht a ha').1 _ (List.getElem_mem hj')⟩
    have hl : j < ((flOf m t a).push.take (flOf m t a).len).length := by
      unfold pushC at hj'; rwa [C.coordL_length] at hj'
    unfold pushC
    rw [C.coordL_get _ _ j hl, coord_depth]
    exact Nat.le_trans (FI3.depth_le _ j hl) (Nat.le_trans (depthL_take _ _) (hpre.dep t ht a ha').1)
  · have ha' : a < nFl t := by simpa [css, pullCs_len] using ha
    have e : (css m t 1)[a] = pullC m t a := by simp [css, pullCs, pullC]
    have hj' : j < (pullC m t a).length := by rw [← e]; exact hj
    rw [List.getElem_of_eq e hj]
    refine ⟨?_, (htp.2 t ht a ha').2 _ (List.getElem_mem hj')⟩
    have hl : j < ((flOf m t a).pulled.take (flOf m t a).len).length := by
      unfold pullC at hj'; rwa [C.coordL_length] at hj'
    unfold pullC
    rw [C.coordL_get _ _ j hl, coord_depth]
    obtain ⟨-, -, -, -, hl2, -⟩ := hpre.fl t ht a ha'
    obtain ⟨hlen16, hcat⟩ := pulled_at hpre ht ha' 2 (Nat.le_refl _)
    rw [List.getElem_take]
    have hj16 : j < (pulledJ (flOf m t a) 2).length := by
      rw [hlen16]; rw [List.length_take, pulled_eq _ hl2, hlen16] at hl; omega
    have := (hcat j hj16).2
    have e2 : (flOf m t a).pulled = pulledJ (flOf m t a) 2 := pulled_eq _ hl2
    simp only [e2]
    exact this
  · have ha' : a < nCc t := by simpa [css, cntCs_len] using ha
    have e : (css m t 2)[a] = [colC t a] := by simp [css, cntCs]
    have hj0 : j = 0 := by rw [e] at hj; simp at hj; omega
    subst hj0
    rw [List.getElem_of_eq e hj]
    refine ⟨by simp [colC, Coord.depth], ?_⟩
    simp only [colC, List.getElem_cons_zero]
    refine .col ?_
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
    have := cc_lt_width ht
    unfold nCc at ha'
    have hb : ccS t + a < 2 ^ 64 := by unfold ccE ccS at *; omega
    rw [lt64 hb]
    unfold ccE ccS at *
    omega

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
