module

public import X86.Pilot.NC26Kit

/-!
# `New_call_26`: `layers`' precondition at task `t`'s call

From the task's precondition, the call's registers (`self`, task `t`'s runs, `2^g` of them, `layer`), RSP at `B`,
and memory changed only where tasks `[s, t)` write (`Wr`): `layPre`. The runs' words and lengths as `layers` reads
them are the entry's (`rpD`, `rlD`).
-/

namespace X86.Pilot.NC26

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.RustAllocKit

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- The arguments `layers` gets at task `t`'s call. -/
structure Args (m : MachineData) (t : Nat) (d : MachineData) : Prop where
  lo : sOf m ≤ t
  lt : t < eOf m
  di : reg d .rdi = selfP m
  si : reg d .rsi = rsB m + BitVec.ofNat 64 (16 * (cs m * t))
  dx : reg d .rdx = BitVec.ofNat 64 (cs m)
  cx : reg d .rcx = word m.dmem (layP m)
  r8 : reg d .r8 = idx m t
  sp : rspOf d = B m
  df : d.df = false
  kept : Kept m.dmem d.dmem
  fr : SameOutside m.dmem d.dmem (Wr m t)

variable {m d : MachineData} {t : Nat}

omit [XHostV] in
theorem Args.tle (h : Args m t d) : t ≤ eOf m := Nat.le_of_lt h.lt

theorem Args.cst (hpre : Pre m) (h : Args m t d) : cs m * t + cs m ≤ tot m := by
  have := Nat.mul_le_mul_left (cs m) (show t + 1 ≤ eOf m from h.lt)
  have := hpre.full
  rw [Nat.mul_succ] at *
  omega

theorem cs_pos (hpre : Pre m) : 0 < cs m := by rw [hpre.pw]; exact Nat.two_pow_pos _

omit [XHostV] in
theorem Args.nOf (h : Args m t d) : Lay.nOf d = cs m := by
  unfold Lay.nOf; rw [h.dx, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (word m.dmem (ea m 32)).isLt

omit [XHostV] in
theorem Args.gOf (h : Args m t d) : Lay.gOf d = g m := by unfold Lay.gOf g; rw [h.nOf]

omit [XHostV] in
theorem Args.layOf (h : Args m t d) : Lay.layOf d = layN m := by unfold Lay.layOf layN; rw [h.cx]

theorem Args.rsNat (hpre : Pre m) (h : Args m t d) {o : Nat} (ho : o < 16 * cs m) :
    (Lay.rsOf d + BitVec.ofNat 64 o).toNat = (rsB m).toNat + 16 * (cs m * t) + o := by
  have hc := h.cst hpre
  have hn := hpre.rs.nw
  unfold NoWrap at hn
  unfold Lay.rsOf
  rw [h.si, BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega_only [hc, hn, ho])]
  omega

/-- A word of task `t`'s slice of the runs' array, as at the entry. -/
theorem Args.rsW (hpre : Pre m) (h : Args m t d) {o : Nat} (ho : o + 8 ≤ 16 * cs m) :
    word d.dmem (Lay.rsOf d + BitVec.ofNat 64 o) = word m.dmem (rsB m + BitVec.ofNat 64 (16 * (cs m * t) + o)) := by
  have hc := h.cst hpre
  unfold Lay.rsOf
  rw [h.si, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact ap_word hpre hpre.rs h.tle h.fr (by omega)

theorem Args.rpD (hpre : Pre m) (h : Args m t d) {j : Nat} (hj : j < cs m) : Lay.rp d j = rp m (cs m * t + j) := by
  unfold Lay.rp rp
  rw [h.rsW hpre (by omega)]
  congr 3
  omega

theorem Args.rlW (hpre : Pre m) (h : Args m t d) {j : Nat} (hj : j < cs m) :
    Lay.rl d j = word m.dmem (rsB m + BitVec.ofNat 64 (16 * (cs m * t + j) + 8)) := by
  unfold Lay.rl
  rw [h.rsW hpre (by omega)]
  congr 3
  omega

theorem Args.rlD (hpre : Pre m) (h : Args m t d) {j : Nat} (hj : j < cs m) :
    (Lay.rl d j).toNat = rl m (cs m * t + j) := by
  rw [h.rlW hpre hj]; rfl

theorem Args.LOf (hpre : Pre m) (h : Args m t d) : Lay.LOf d = rl m (cs m * t) := by
  unfold Lay.LOf; rw [h.rlD hpre (cs_pos hpre)]; rfl

/-- Run `j` of task `t`'s length is the task's. -/
theorem Args.len (hpre : Pre m) (h : Args m t d) {j : Nat} (hj : j < cs m) : rl m (cs m * t + j) = Lay.LOf d := by
  rw [h.LOf hpre]; exact hpre.lenEq t h.lo h.lt j hj

omit [XHostV] in
theorem Args.kIn (h : Args m t d) {j : Nat} (hj : j < cs m) :
    cs m * sOf m ≤ cs m * t + j ∧ cs m * t + j < cs m * eOf m := by
  have h1 := Nat.mul_le_mul_left (cs m) h.lo
  have h2 := Nat.mul_le_mul_left (cs m) (show t + 1 ≤ eOf m from h.lt)
  rw [Nat.mul_succ] at h2
  omega

/-- `layers`' stack window is the task's stack. -/
theorem Args.wK (hpre : Pre m) (h : Args m t d) : WR 160 d = K m := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  apply BitVec.eq_of_toNat_eq
  unfold WR
  rw [toNat_below (by rw [h.sp]; omega_only [g1, g2]), h.sp, g1, g0]
  omega

/-- A twiddle row: `layers`' precondition on it at the call. -/
theorem Args.row (hpre : Pre m) (h : Args m t d) {i : Nat} (hi : i < g m) :
    Lay.Row d.dmem (selfP m) (layN m + i) (K m) (stack + 200) base size := by
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hpre.rows i hi
  have hw : ∀ o, o + 8 ≤ 32 →
      word d.dmem (selfP m + BitVec.ofNat 64 o) = word m.dmem (selfP m + BitVec.ofNat 64 o) :=
    fun o ho => ap_word hpre hpre.self h.tle h.fr ho
  have hst : TransformCache.startAt d.dmem (selfP m) (layN m + i) =
      TransformCache.startAt m.dmem (selfP m) (layN m + i) := by
    unfold TransformCache.startAt; rw [hw 24 (by omega)]
  have hrow : TransformCache.rowAt d.dmem (selfP m) (layN m + i) =
      TransformCache.rowAt m.dmem (selfP m) (layN m + i) := by
    unfold TransformCache.rowAt; rw [hst, hw 8 (by omega)]
  exact ⟨by rw [hst, hw 16 (by omega)]; exact r1, by rw [hst, hw 16 (by omega)]; exact r2,
    by rw [hrow]; exact r3.of_kept h.kept, by rw [hrow]; exact r4,
    by rw [hrow]; exact r5.mono (Nat.le_refl _) (by omega),
    by rw [hrow]; exact r6⟩

/-- **`layers`' precondition** at task `t`'s call. -/
theorem layPre (hpre : Pre m) (h : Args m t d) : Lay.Pre d := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have hc := h.cst hpre
  have hc0 := cs_pos hpre
  have hn := h.nOf
  have hgg := h.gOf
  have hwK := h.wK hpre
  have hW : Lay.W d = K m := hwK
  have rsN := hpre.rs.nw
  have rsK := hpre.rs.ks
  have rsG := hpre.rs.g
  have kN := hpre.kNw
  unfold NoWrap at rsN kN
  unfold Apart at rsK rsG
  have e0 := h.rsNat hpre (o := 0) (by omega)
  rw [BitVec.add_zero] at e0
  have hsp : (rspOf d).toNat = (rspOf m).toNat - 80 := by rw [h.sp, g1]
  refine ⟨⟨by omega_only [hsp, g2], by rw [hwK]; exact (hpre.kMap.mono (by omega)).of_kept h.kept,
      by rw [hwK]; exact hpre.kNw.mono (by omega), by rw [hwK]; exact hpre.kG.mono (by omega) (Nat.le_refl _),
      h.df⟩, by rw [hn, hgg]; exact hpre.pw, by rw [hgg]; exact hpre.g32, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    by rw [show Lay.selfOf d = selfP m from h.di]; exact hpre.self.map.of_kept h.kept,
    by rw [show Lay.selfOf d = selfP m from h.di]; exact hpre.self.nw,
    by rw [show Lay.selfOf d = selfP m from h.di, hW]; exact hpre.self.ks.mono (Nat.le_refl _) (by omega),
    by rw [show Lay.selfOf d = selfP m from h.di]; exact hpre.self.g, ?_, hpre.tb.map.of_kept h.kept, hpre.tb.nw,
    by rw [ap_word0 hpre hpre.tb h.tle h.fr (by omega)]; exact hpre.g0,
    by rw [ap_word hpre hpre.tb h.tle h.fr (by omega)]; exact hpre.g1,
    by rw [hW]; exact hpre.tb.ks.mono (Nat.le_refl _) (by omega), hpre.tb.g⟩
  · -- rsMap
    rw [hn]
    unfold Lay.rsOf
    rw [h.si]
    exact (hpre.rs.map.of_kept h.kept).shift (by omega)
  · -- rsNw
    rw [hn]; unfold NoWrap; rw [e0]; omega
  · rw [hn, hW]; unfold Apart; rw [e0]; omega
  · rw [hn]; unfold Apart; rw [e0]; omega
  · -- lenEq
    intro k hk
    rw [hn] at hk
    apply BitVec.eq_of_toNat_eq
    rw [h.rlD hpre hk, h.rlD hpre hc0, Nat.add_zero]
    exact hpre.lenEq t h.lo h.lt k hk
  · rw [h.LOf hpre]; exact hpre.Llt t h.lo h.lt
  · -- runs
    intro k hk
    rw [hn] at hk
    obtain ⟨k1, k2⟩ := h.kIn hk
    have r := hpre.runs _ k1 k2
    have eL : Lay.LOf d = rl m (cs m * t + k) := (h.len hpre hk).symm
    have eP := h.rpD hpre hk
    have rs := (hpre.rs.r _ k1 k2).symm
    have tb := (hpre.tb.r _ k1 k2).symm
    have rn := r.nw
    unfold NoWrap at rn
    unfold Apart at rs
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [eL, eP]
    · exact r.map.of_kept h.kept
    · exact r.nw
    · rw [hW]; exact r.ks.mono (Nat.le_refl _) (by omega)
    · exact r.g
    · unfold Apart; rw [hn, e0]; omega
    · exact tb
  · -- disj
    intro k hk k' hk' hne
    rw [hn] at hk hk'
    obtain ⟨k1, k2⟩ := h.kIn hk
    obtain ⟨k1', k2'⟩ := h.kIn hk'
    rw [h.rpD hpre hk, h.rpD hpre hk']
    have := hpre.disj _ _ k1 k2 k1' k2' (by omega)
    rwa [h.len hpre hk, h.len hpre hk'] at this
  · -- rows
    intro i hi
    rw [hgg] at hi
    rw [show Lay.selfOf d = selfP m from h.di, h.layOf, hW]
    exact h.row hpre hi

end

end

end X86.Pilot.NC26
