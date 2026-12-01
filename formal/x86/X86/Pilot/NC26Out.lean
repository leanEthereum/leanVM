module

public import X86.Pilot.NC26Pre

/-!
# `New_call_26`: `layers`' output at task `t`'s call as the entry's

At task `t`'s call, `layers`' model (`Lay.outW`) over the call's memory is the task's (`outW`) over the entry's: the
twiddles of the task's layers and the task's runs are the entry's (`out_eq`).
-/

namespace X86.Pilot.NC26

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Cfg

@[expose] public section

section
variable [AllocModel] [XHostV]

variable {m d : MachineData} {t : Nat}

/-- A twiddle row of the task's layers misses what tasks `[s, t)` write. -/
theorem row_notWr (hpre : Pre m) {i : Nat} (hi : i < g m) (ht : t ≤ eOf m) :
    ∀ j < 8 * (layN m + i), ¬Wr m t (TransformCache.rowAt m.dmem (selfP m) (layN m + i) + BitVec.ofNat 64 j) := by
  obtain ⟨-, -, rM, rN, rK, rG⟩ := hpre.rows i hi
  intro j hj hw
  rcases hw with ⟨k, h1, h2, hin⟩ | hK | hG | hn
  · have h2' : k < cs m * eOf m := Nat.lt_of_lt_of_le h2 (cs_mono ht)
    exact not_inRange_of_apart (hpre.rowsR i hi k h1 h2') rN (hpre.runs k h1 h2').nw hj hin
  · exact not_inRange_of_apart (rK.mono (Nat.le_refl _) (by omega)) rN (hpre.kNw.mono (by omega)) hj hK
  · exact not_inRange_of_apart rG rN base_nw hj hG
  · have := rM j hj
    rw [hn] at this
    exact absurd this (by decide)

/-- The twiddles of the task's layers at the call. -/
theorem Args.twE (hpre : Pre m) (h : Args m t d) {i : Nat} (hi : i < g m) (x : BitVec 64) :
    Lay.tw d (layN m + i) x = tw m (layN m + i) x := by
  unfold Lay.tw tw
  rw [show Lay.selfOf d = selfP m from h.di]
  exact TransformCache.twv_congr h.fr (ap_notWr hpre hpre.self h.tle) (row_notWr hpre hi h.tle) x

theorem Args.PE (hpre : Pre m) (h : Args m t d) : Lay.P d = P m t := by
  unfold Lay.P P
  rw [h.gOf, h.layOf, show Lay.idxOf d = idx m t from h.r8]
  exact preP_tw _ fun i hi x => h.twE hpre hi x

/-- Run `j` of task `t`'s word `w` at the call: the entry's. -/
theorem Args.v0E (hpre : Pre m) (h : Args m t d) {j w : Nat} (hj : j < cs m) (hw : w < rl m (cs m * t)) :
    Lay.v0 d j w = v0 m (cs m * t + j) w := by
  unfold Lay.v0 v0
  rw [h.rpD hpre hj]
  have hk := h.kIn hj
  have hl : rl m (cs m * t + j) = rl m (cs m * t) := hpre.lenEq t h.lo h.lt j hj
  refine h.fr.word fun i hi => ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact run_notWr hpre (by omega) hk.2 h.lo _ (by omega)

/-- **`layers`' output at the call is the task's.** -/
theorem out_eq (hpre : Pre m) (h : Args m t d) {j w : Nat} (hj : j < cs m) (hw : w < rl m (cs m * t)) :
    Lay.outW d j w = outW m t j w := by
  unfold Lay.outW outW
  rw [h.PE hpre]
  have hpw := hpre.pw
  refine Lay.colF_congr _ _ _ (cs m) (fun x hx => ?_) (fun k hk => h.v0E hpre hk hw) j hj
  have := Lay.preP_mem (g m) (Nat.le_refl _) x hx
  omega

end

end

end X86.Pilot.NC26
