module

public import X86.Pilot.NewCall0CFc
public import X86.Pilot.NewCall0CLy
public import X86.Pilot.GrowNNReserve
public import X86.Pilot.PushLoopKit
public import X86.Code.F.Reserve_7affa5a9

/-!
# `New_call`: a child slot's `reserve` on the point's copy

`rv_call`: `reserve(&frame 1232, a)` from a walk's leaf, the vector empty with capacity at least `a`: nothing grows,
so back at the return with `CB`, the callee-saved registers, the registry as it was, every byte data memory kept and
every byte outside `reserve`'s window (below the return address's slot) as it was.
-/

namespace X86.Pilot.NewCall0CCuts

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.NewCall0Model X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XKit
  X86.Pilot.NewCall0CKit X86.Pilot.PushKit

@[expose] public section

variable [AllocModel] [XHostV] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- **A `reserve(&frame 1232, a)` call** that does not grow, from a walk's leaf. -/
theorem rv_call {k ret : Nat} {env : Env}
    (hrv : Spec (Labels.label X86.Code.F.Reserve_7affa5a9.sym) (Reserve.PreNN 8 16) (Reserve.Post 8 16))
    (hpre : Pre m) {st st1 : MachineState} (hB : CB m i d0 st) {lim : List (Nat × Nat × Nat)}
    (hl : xbLim lim = true)
    (hf1 : SameOutside st.data.dmem st1.data.dmem fun q =>
      ∃ p ∈ lim, (R m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (R m).toNat + p.2.2)
    (hk1 : Kept st.data.dmem st1.data.dmem) (hdf1 : st1.data.df = st.data.df)
    (hsp1 : rspOf st1.data = R m + BitVec.ofNat 64 8) (hrdi : reg st1.data .rdi = vA m 1232)
    {a : Nat} (hrsi : reg st1.data .rsi = BitVec.ofNat 64 a) (ha : a < 2 ^ 64)
    (hcap : capAt st1.data.dmem (vA m 1232) * 16 < 2 ^ 63) (hlen : lenAt st1.data.dmem (vA m 1232) = 0)
    (hle : a ≤ capAt st1.data.dmem (vA m 1232))
    (hown : capAt st1.data.dmem (vA m 1232) ≠ 0 →
      FB d0 st1.data.dmem (ptrAt st1.data.dmem (vA m 1232)) (capAt st1.data.dmem (vA m 1232) * 16) ∧
        ptrAt st1.data.dmem (vA m 1232) ≠ 0)
    (hpc : Stop.Ok env k st1 (.call X86.Code.F.Reserve_7affa5a9.sym ret)) {Rr : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + ret) → CB m i d0 st2 →
      (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) →
      live st2.data.dmem = live st1.data.dmem → Kept st1.data.dmem st2.data.dmem →
      SameOutside st1.data.dmem st2.data.dmem (fun q =>
        (R m).toNat + 8 - (stack + 216) ≤ q.toNat ∧ q.toNat < (R m).toNat + 8) →
      Eventually (stepX) Rr st2) :
    Eventually (stepX) Rr st1 := by
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hR8 : (R m + BitVec.ofNat 64 8).toNat = (R m).toNat + 8 := r_off hpre (by decide)
  have hvN : (vA m 1232).toNat = (R m).toNat + 1232 := r_off hpre (by decide)
  have kG := hpre.kG
  unfold Apart at kG
  have hbn := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hbn
  have hl' : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 3392 ∧ ∀ o ∈ xbO, q.2.2 ≤ o ∨ o + 8 ≤ q.2.1 := fun q hq => by
    have := List.all_eq_true.mp hl q hq
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  have hst : stack + 216 < 2 ^ 64 := by omega
  have hW : (Reserve.W st1.data).toNat = (R m).toNat + 8 - (stack + 216) := by
    unfold Reserve.W
    rw [hsp1, BitVec.toNat_sub, hR8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hst]
    omega
  have hk01 : Kept d0 st1.data.dmem := hB.kp.trans hk1
  have hkm1 : Kept m.dmem st1.data.dmem := hB.k0.trans hk01
  have hz0 : Mapped d0 (Z m) (stack + KS + 8) := hpre.kMap.of_kept hB.k0
  have hWd0 := part_ok hz0 hpre.kNw (Kept.refl _) (b := Reserve.W st1.data) (n := stack + 224)
    (by omega_only [hW, g0, g2, g3, hK]) (by omega_only [hW, g0, g2, g3, hK])
  have hvM := part_ok hpre.kMap hpre.kNw hkm1 (b := vA m 1232) (n := 24) (by rw [hvN]; omega_only [g0, g2, g3, hK])
    (by rw [hvN]; omega_only [g0, g2, g3, hK])
  have hvd0 : Mapped d0 (vA m 1232) 24 := (mapR hpre hB.k0).1.shift (by decide)
  have hng : ¬Reserve.grows st1.data := by
    unfold Reserve.grows Reserve.addOf Reserve.selfOf
    rw [hrdi, hrsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]
    have h0 : word st1.data.dmem (vA m 1232 + BitVec.ofNat 64 16) = 0#64 := BitVec.eq_of_toNat_eq hlen
    rw [h0, BitVec.sub_zero]
    exact Nat.not_lt.mpr hle
  have hpre1 : Reserve.PreNN 8 16 st1.data := by
    refine ⟨⟨?_, ?_, ?_, hWd0.1.of_kept hk01, hWd0.2, ?_, ?_, ?_, ?_, ?_, fun h0 => ?_,
      hdf1.trans (hB.cf.df.trans hpre.df)⟩, fun hg => absurd hg hng⟩
    · unfold Reserve.capOf Reserve.selfOf
      rw [hrdi]
      exact hcap
    · rw [hsp1, hR8]
      omega_only [g0, g3, hK]
    · rw [hsp1, hR8]
      omega_only [g5]
    · unfold Apart
      rw [hW]
      omega_only [kG, g0, g2, g3, hK]
    · unfold Reserve.selfOf
      rw [hrdi]
      exact hvM.1
    · unfold Reserve.selfOf
      rw [hrdi]
      exact hvM.2
    · unfold Reserve.selfOf
      rw [hrdi]
      unfold Apart
      rw [hvN]
      omega_only [kG, g0, g2, g3, hK]
    · unfold Reserve.selfOf
      rw [hrdi]
      unfold Apart
      rw [hvN, hW]
      omega_only [g0, g3, hK]
    · unfold Reserve.capOf Reserve.selfOf at h0
      unfold Reserve.capOf Reserve.ptrOf Reserve.selfOf
      rw [hrdi] at h0 ⊢
      obtain ⟨fb, nz⟩ := hown h0
      exact ⟨nz, fb.lv, fb.map, fb.nw, fb.rg, apart_fresh fb.pos (by omega_only []) fb.nw fb.fresh hWd0.1,
        apart_fresh fb.pos (by decide) fb.nw fb.fresh hvd0⟩
  refine call_leaf hpc hrv hpre1 fun st2 hpc2 hsp2 hQ => ?_
  obtain ⟨hno, -, hsv⟩ := hQ
  obtain ⟨hsame, hfr⟩ := hno hng
  have hWnw : NoWrap (Reserve.W st1.data) (stack + 216) := hWd0.2.mono (by omega)
  have hfr' : SameOutside st1.data.dmem st2.data.dmem (fun q =>
      (R m).toNat + 8 - (stack + 216) ≤ q.toNat ∧ q.toNat < (R m).toNat + 8) :=
    hfr.mono fun q hq => by
      rw [inRange_iff hWnw, hW] at hq
      omega
  have hlv2 : live st2.data.dmem = live st1.data.dmem := funext hsame
  have hk2 : Kept st1.data.dmem st2.data.dmem := fun q hq => by
    by_cases hw : InRange (Reserve.W st1.data) (stack + 216) q
    · refine hsv.2.1 q (fun hin => ?_) hq
      unfold Reserve.osz at hin
      split at hin
      · exact PushLoopKit.not_in0 hin
      · next h0 =>
        have hc0 : capAt st1.data.dmem (vA m 1232) ≠ 0 := by
          unfold Reserve.capOf Reserve.selfOf at h0
          rw [hrdi] at h0
          exact h0
        unfold Reserve.ptrOf Reserve.capOf Reserve.selfOf at hin
        rw [hrdi] at hin
        have hzq : (d0.get? q).isSome := STKAt.mapped_in hWd0.1 (by
          rw [inRange_iff hWnw] at hw
          rw [inRange_iff hWd0.2]
          omega)
        rw [fresh_at (hown hc0).1.fresh hin] at hzq
        exact absurd hzq (by decide)
    · rw [hfr q hw]
      exact hq
  have hwalk : ∀ q : BitVec 64, (∃ p ∈ lim, (R m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (R m).toNat + p.2.2) →
      (R m).toNat ≤ q.toNat ∧ q.toNat < (R m).toNat + 3392 ∧
        ∀ o ∈ xbO, q.toNat < (R m).toNat + o ∨ (R m).toNat + o + 8 ≤ q.toNat := fun q ⟨p, hp, h1, h2⟩ => by
    obtain ⟨-, a2, a3⟩ := hl' p hp
    exact ⟨by omega, by omega, fun o ho => by have := a3 o ho; omega⟩
  have hB2 : CB m i d0 st2 := by
    refine cb_move hpre hB (hf1.trans hfr') (fun q hq => ?_) (fun q hq o ho => ?_) (hk01.trans hk2)
      (hsv.2.2.trans hdf1) (by rw [hsp2, hsp1, BitVec.add_assoc]; rfl) fun q hq => ?_
    · rcases hq with h | h
      · have := hwalk q h
        exact .inl (r_in_Z hpre this.1 this.2.1)
      · exact .inl (by rw [inRange_iff g4]; omega_only [h, g0, g2, g3, g4, hK])
    · rcases hq with h | h
      · exact (hwalk q h).2.2 o ho
      · have : 832 ≤ o := by simp only [xbO, List.mem_cons, List.not_mem_nil, or_false] at ho; omega
        omega
    · rw [hlv2]
      exact congrFun (live_congr fun j hj => hf1 _ fun hw => by
        have := hwalk _ hw
        rw [toNat_add_ofNat _ _ (by omega)] at this
        omega) q
  exact cont st2 hpc2 hB2 hsv.1 hlv2 hk2 hfr'

end

end X86.Pilot.NewCall0CCuts
