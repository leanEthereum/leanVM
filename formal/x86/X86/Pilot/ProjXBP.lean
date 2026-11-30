module

public import X86.Pilot.ProjXFrame

/-!
# `Terms::project`'s task semantics from `New_call_35`: the body's precondition `BP` at a task's entry

The closure's objects lie in `project`'s frame (`cloAt`, `oAt_clo`); every other object is the canonical entry's
(`e_oAt`), its bytes inputs of the family. From `X`'s requirement, `BP` at every task's entry (`bp`).
-/

namespace X86.Pilot.ProjX

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DispatchKit X86.Pilot.DispatchAlloc
open X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.TransposeProg (inN)

@[expose] public section

/-- The closure's objects: offset from `B` and length. -/
def cloAt : Ob → Nat × Nat
  | .clo => (56, 56)
  | .cNr => (24, 8)
  | .cPer => (48, 8)
  | .cNb => (40, 8)
  | .cS => (32, 8)
  | _ => (0, 0)

theorem clo_in {o : Ob} (hf : far o = false) :
    24 ≤ (cloAt o).1 ∧ (cloAt o).1 + (cloAt o).2 ≤ 112 ∧ 0 < (cloAt o).2 := by
  cases o <;> simp [far, cloAt] at hf ⊢

theorem clo_disj {o o' : Ob} (hf : far o = false) (hf' : far o' = false) (hne : o ≠ o') :
    (cloAt o).1 + (cloAt o).2 ≤ (cloAt o').1 ∨ (cloAt o').1 + (cloAt o').2 ≤ (cloAt o).1 := by
  cases o <;> simp [far] at hf <;> cases o' <;> simp [far] at hf' <;> simp [cloAt] at hne ⊢

theorem cdiv_pred {a b : Nat} (ha : 0 < a) (hb : 0 < b) : (Proj.cdiv a b - 1) * b < a := by
  have h1 : Proj.cdiv a b * b ≤ a + b - 1 := Nat.div_mul_le_self _ _
  have h3 : b ≤ Proj.cdiv a b * b := Nat.le_mul_of_pos_left b (Proj.cdiv_pos ha hb)
  rw [Nat.sub_one_mul]
  omega

theorem cdiv_mul {a b : Nat} : Proj.cdiv a b * b ≤ a + b - 1 := Nat.div_mul_le_self _ _

variable [AllocModel] [XHost] {D : Nat} {m md m1 : MachineData} {p : BitVec 64} {s e : Nat}

omit [AllocModel] in
theorem oAt_clo (m : MachineData) {o : Ob} (hf : far o = false) :
    oAt (mC m) o = (Proj.B m + BitVec.ofNat 64 (cloAt o).1, (cloAt o).2) := by
  cases o <;> simp [far] at hf
  · show (clOf (mC m), 56) = _
    rw [mC_rdi]
    rfl
  · show (cw (mC m) 0, 8) = _
    rw [cw_at (mC_rdi m) (mC_cw m) (o := 0) (j := 4) (by omega) rfl]
    rfl
  · show (cw (mC m) 8, 8) = _
    rw [cw_at (mC_rdi m) (mC_cw m) (o := 8) (j := 5) (by omega) rfl]
    rfl
  · show (cw (mC m) 16, 8) = _
    rw [cw_at (mC_rdi m) (mC_cw m) (o := 16) (j := 6) (by omega) rfl]
    rfl
  · show (cw (mC m) 40, 8) = _
    rw [cw_at (mC_rdi m) (mC_cw m) (o := 40) (j := 9) (by omega) rfl]
    rfl

omit [AllocModel] in
theorem bytesOf_cg {c c0 : MachineData} (hc : Cg c c0) {o : Ob} (ho : Ob.ok c0 o) (hf : far o = true) :
    bytesOf c.dmem (oAt c0 o).1 (oAt c0 o).2 = bytesOf c0.dmem (oAt c0 o).1 (oAt c0 o).2 := by
  unfold bytesOf
  exact List.map_congr_left fun i hi => by rw [hc.ob o ho hf i (List.mem_range.mp hi)]

section
variable (h : Proj.Pre D X m)
include h

/-- A closure object: inside the family's closure range, in the frame. -/
theorem clo_rg {o : Ob} (hf : far o = false) :
    NoWrap (oAt (mC m) o).1 (oAt (mC m) o).2 ∧ Apart (oAt (mC m) o).1 (oAt (mC m) o).2 base size ∧
      ∀ q, InRange (oAt (mC m) o).1 (oAt (mC m) o).2 q → InRange (Proj.B m + BitVec.ofNat 64 24) 88 q := by
  rw [oAt_clo m hf]
  obtain ⟨h1, h2, h3⟩ := clo_in hf
  obtain ⟨-, nw, rg⟩ := frame_rg h (o := (cloAt o).1) (n := (cloAt o).2) h3 (by omega)
  obtain ⟨hn, e24⟩ := b24 h
  obtain ⟨-, b0n, -, -, -⟩ := Proj.reg0 h
  have eo := frame_nat b0n (o := (cloAt o).1) (by omega)
  refine ⟨nw, rg, fun q hq => ?_⟩
  have := inN nw hq
  exact (inRange_iff hn).mpr (by omega)

theorem ap_clo {o o' : Ob} (hf : far o = false) (hf' : far o' = false) (hne : o ≠ o') :
    Apart (oAt (mC m) o).1 (oAt (mC m) o).2 (oAt (mC m) o').1 (oAt (mC m) o').2 := by
  rw [oAt_clo m hf, oAt_clo m hf']
  obtain ⟨h1, h2, h3⟩ := clo_in hf
  obtain ⟨h1', h2', h3'⟩ := clo_in hf'
  have hd := clo_disj hf hf' hne
  obtain ⟨-, b0n, -, -, -⟩ := Proj.reg0 h
  have eo := frame_nat b0n (o := (cloAt o).1) (by omega)
  have eo' := frame_nat b0n (o := (cloAt o').1) (by omega)
  show (Proj.B m + BitVec.ofNat 64 (cloAt o).1).toNat + (cloAt o).2 ≤
      (Proj.B m + BitVec.ofNat 64 (cloAt o').1).toNat ∨
    (Proj.B m + BitVec.ofNat 64 (cloAt o').1).toNat + (cloAt o').2 ≤ (Proj.B m + BitVec.ofNat 64 (cloAt o).1).toNat
  omega

/-- A closure object and a far one: apart. -/
theorem ap_cf {o o' : Ob} (hf : far o = false) (ho' : Ob.ok (mC m) o') (hf' : far o' = true)
    (hn' : 0 < (oAt (mC m) o').2) :
    Apart (oAt (mC m) o).1 (oAt (mC m) o).2 (oAt (mC m) o').1 (oAt (mC m) o').2 := by
  have h3 := (clo_in hf).2.2
  obtain ⟨-, -, hin⟩ := clo_rg h hf
  have hl : (oAt (mC m) o).2 = (cloAt o).2 := by rw [oAt_clo m hf]
  exact apart_of_notIn (by omega) hn' fun q h1 h2 =>
    (h.ro q ⟨o', ho', hf', h2⟩).2.1 (inK h (inB h (hin q h1)))

end

section
variable (h : Proj.Pre D X m) (hD : Proj.DAt D X m p md) (hi : TaskInA (Proj.fam X m p) md s e m1)
  (hs : s < e) (he : e ≤ nOf md)
include h hD hi hs he

/-- **`BP` at a task's entry.** -/
theorem bp (hq : X.req m) : BP m1 := by
  obtain ⟨hR, hrc, hnb, hq16⟩ := hq
  have hc := cg h hD hi hR
  have hr := m1_rdi hD hi
  have hw := m1_cw h hD hi
  have he1 := m1_eOf h hD hi he
  have ht : e ≤ Proj.tot m := hD.n ▸ he
  have tC := h.totC
  have nRp := Proj.nR_pos m
  have pp := Proj.per_pos m
  have nRl := Proj.nR_le m
  have pl := Proj.per_le m
  have nBl := Proj.nB_lt m
  have nBp := Proj.nB_pos m
  have hpr := cdiv_pred (a := Proj.nB m) nBp pp
  have hml := cdiv_mul (a := Proj.nB m) (b := Proj.per m)
  have hnR : Proj.nR m = Proj.cdiv (Proj.nB m) (Proj.per m) := rfl
  have hnr : nr m1 = Proj.nR m := by
    unfold nr
    rw [c_nrW hr hw, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hper : (perW m1).toNat = Proj.per m := by
    rw [c_perW hr hw, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hnbw : (nbW m1).toNat = Proj.nB m := by
    rw [c_nbW hr hw, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt nBl
  have hk : ∀ t, kOf m1 t + 1 ≤ Proj.nR m := fun t => by
    unfold kOf
    rw [hnr]
    exact Nat.mod_lt _ nRp
  have hk1 : ∀ t, (kOf m1 t + 1) * Proj.per m ≤ Proj.cdiv (Proj.nB m) (Proj.per m) * Proj.per m := fun t =>
    Nat.mul_le_mul_right _ (hk t)
  have hk2 : ∀ t, kOf m1 t * Proj.per m ≤ (Proj.cdiv (Proj.nB m) (Proj.per m) - 1) * Proj.per m := fun t =>
    Nat.mul_le_mul_right _ (by have := hk t; omega)
  have hk3 : ∀ t, (kOf m1 t + 1) * Proj.per m = kOf m1 t * Proj.per m + Proj.per m := fun t => Nat.succ_mul _ _
  refine ⟨fun o ho hp => ?_, fun o o' ho ho' hp hp' hne => ?_, ?_, ?_, ?_, ?_, fun t _ _ => ?_, fun t _ _ => ?_,
    fun t _ _ => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hR.xcLo, hR.ftAl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have ho' := (e_ok hc o).mp ho
    rw [e_oAt hc ho'] at hp ⊢
    cases hf : far o
    · obtain ⟨nw, rg, hin⟩ := clo_rg h hf
      exact ro_of h hD hi hs he hp nw rg fun q hq => Or.inl (hin q hq)
    · exact ro_of h hD hi hs he hp (hR.nw o ho' hf hp) (hR.rg o ho' hf hp) fun q hq => Or.inr ⟨o, ho', hf, hq⟩
  · have h1 := (e_ok hc o).mp ho
    have h2 := (e_ok hc o').mp ho'
    rw [e_oAt hc h1] at hp
    rw [e_oAt hc h2] at hp'
    rw [e_oAt hc h1, e_oAt hc h2]
    cases hf : far o <;> cases hf' : far o'
    · exact ap_clo h hf hf' hne
    · exact ap_cf h hf h2 hf' hp'
    · exact (ap_cf h hf' h1 hf hp).symm
    · exact hR.ap o o' h1 h2 hf hf' hp hp' hne
  · rw [c_nrW hr hw]
    intro e0
    have := congrArg BitVec.toNat e0
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    simp at this
    omega
  · rw [c_sW hr hw]
    exact hrc
  · rw [he1]
    omega_only [ht, tC]
  · rw [hnbw]
    exact hnb
  · rw [hper]
    have := hk1 t
    omega_only [this, hml, pl, hnb, hnR]
  · unfold bS bE
    rw [hper, hnbw]
    have := hk2 t
    have := hk3 t
    omega_only [hpr, pp, hk2 t, hk3 t, hnR]
  · unfold nq bL bE bS
    rw [e_paN hc, hper, hnbw]
    have hb : min ((kOf m1 t + 1) * Proj.per m) (Proj.nB m) - kOf m1 t * Proj.per m ≤ Proj.nB m := by omega
    exact Nat.le_trans (Nat.mul_le_mul_left 16 (Nat.mul_le_mul_left _ hb)) hq16
  · rw [e_clN hc, e_rgN hc]
    exact hR.nt16
  · rw [e_rgN hc]
    exact hR.rg63
  · intro p' hp i hi'
    rw [e_paN hc] at hp
    rw [e_pcN hc hp] at hi'
    rw [e_pcl hc hp hi', e_clN hc]
    exact hR.pcl p' hp i hi'
  · intro cl hcl
    rw [e_clN hc] at hcl
    rw [e_cE hc hcl, e_gamN hc hcl]
    exact hR.gam cl hcl
  · intro b hb
    rw [e_rgN hc] at hb
    rw [e_tbN hc hb]
    exact hR.tb8 b hb
  · intro b hb
    rw [e_rgN hc] at hb
    rw [e_nbW hc, e_ehN hc hb]
    exact hR.eh b hb
  · intro b hb
    rw [e_rgN hc] at hb
    rw [e_fst hc hb, e_clN hc, e_rgN hc]
    exact hR.fst b hb
  · rw [e_sqT hc]
    exact hR.tag
  · refine ⟨fun h1 => ?_, fun h2 => ?_⟩
    · rw [e_sqT hc] at h1
      rw [e_sqA hc (o := 24) (by omega), e_sqA hc (o := 8) (by omega)]
      exact hR.xr.1 h1
    · rw [e_sqT hc] at h2
      rw [e_fd hc h2 (o := 16) (by omega), e_fd hc h2 (o := 32) (by omega)]
      exact hR.xr.2 h2
  · have := hc.wd (o := .gs) trivial rfl (k := 0) (by show 0 + 8 ≤ 16; omega)
    rw [BitVec.add_zero] at this
    exact this.trans hR.gs0
  · exact (hc.wd (o := .gs) trivial rfl (k := 8) (by show 8 + 8 ≤ 16; omega)).trans hR.gs1
  · exact (bytesOf_cg hc (o := .k4) trivial rfl).trans hR.k4
  · exact (bytesOf_cg hc (o := .k5) trivial rfl).trans hR.k5
  · exact (bytesOf_cg hc (o := .k6) trivial rfl).trans hR.k6
  · exact (bytesOf_cg hc (o := .k7) trivial rfl).trans hR.k7

end

end

end X86.Pilot.ProjX
