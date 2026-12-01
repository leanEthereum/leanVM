module

public import X86.Pilot.DRdS139a

/-!
# `round`: `messages.reserve(2)`'s precondition and frame

At the call (`R1`): the first phase's frame, the sampled state, the challenge's words. `rs1_pre`: `reserve`'s
precondition. `rs1_frame`: every byte outside the messages' header and block, the registry, the stack below the call
and bytes not data memory at the entry kept.
-/

namespace X86.Pilot.DRd.F1

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.SampleVecModel X86.Pilot.GrowKit
open X86.Pilot.ADCallees.RoundAD (selfOf msOf csOf uOf mOf hdrs blks msg smp)

@[expose] public section

/-- `n` elements at `p'` with the bytes of those at `p`. -/
theorem elV_shift {d d' : DataMem} {p p' : BitVec 64} {n : Nat}
    (h : ∀ i < 16 * n, d'.get? (p' + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) :
    elV d' p' n = elV d p n := by
  unfold elV
  refine List.map_congr_left fun t ht => ?_
  rw [List.mem_range] at ht
  unfold word128
  have hw : ∀ o, o + 8 ≤ 16 → word d' (p' + BitVec.ofNat 64 (16 * t) + BitVec.ofNat 64 o) =
      word d (p + BitVec.ofNat 64 (16 * t) + BitVec.ofNat 64 o) := fun o ho => word_shift fun i hi => by
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h _ (by omega)
  have h0 := hw 0 (by decide)
  rw [BitVec.add_zero, BitVec.add_zero] at h0
  rw [hw 8 (by decide), h0]

/-- A word of a range whose bytes are kept. -/
theorem wordR {d d' : DataMem} {a : BitVec 64} {n o : Nat} (hn : NoWrap a n) (ho : o + 8 ≤ n)
    (h : ∀ q, InRange a n q → d'.get? q = d.get? q) :
    word d' (a + BitVec.ofNat 64 o) = word d (a + BitVec.ofNat 64 o) :=
  word_congr fun i hi => h _ (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact inR_self hn (by omega))

section
variable [XHostV] [AllocModel] {K : Nat} {m : MachineData}

/-- At `messages.reserve(2)`'s call. -/
structure R1 (K : Nat) (m d : MachineData) : Prop where
  rsp : rspOf d = B m + BitVec.ofNat 64 8
  rdi : reg d .rdi = msOf m
  rsi : reg d .rsi = BitVec.ofNat 64 2
  cf : CallFrame m (B m) (ws m) d
  p1 : P1 K m d.dmem
  fs : fsOf d.dmem (selfOf m) = (smp m).1
  r13 : reg d .r13 = ADModel.lo (smp m).2
  cw : word d.dmem (B m + BitVec.ofNat 64 24) = ADModel.hi (smp m).2
  rbp : reg d .rbp = msOf m
  msgr : MsgR m d
  g0 : word d.dmem (selfOf m) = 0

/-- A byte of the entry's layout but the state and the stack, through the first phase. -/
theorem p1_ix (hpre : Pre K m) {d : DataMem} (hP : P1 K m d) {i : Nat} (h0 : i ≠ 0) (h5 : i ≠ 5)
    {a : BitVec 64 × Nat} (ha : (LL K m (blks m))[i]? = some a) {q : BitVec 64} (hq : InRange a.1 a.2 q) :
    d.get? q = m.dmem.get? q :=
  p1_get hP (layOut (lay0 hpre) h0 ha rfl hq) (layOut (lay0 hpre) h5 ha rfl hq)

theorem ms_nw (hpre : Pre K m) : NoWrap (msOf m) 24 := (hpre.rd.hMap _ (by simp [hdrs])).2

theorem msB_nw (hpre : Pre K m) : NoWrap (blkR m.dmem (msOf m) 16).1 (blkR m.dmem (msOf m) 16).2 :=
  layNw (lay0 hpre) _ (by simp [blks, hdrs])

/-- The messages' header through the first phase. -/
theorem r1_hdr (hpre : Pre K m) {d : MachineData} (h : R1 K m d) {o : Nat} (ho : o + 8 ≤ 24) :
    word d.dmem (msOf m + BitVec.ofNat 64 o) = word m.dmem (msOf m + BitVec.ofNat 64 o) :=
  wordR (ms_nw hpre) ho fun _ hq => p1_ix hpre h.p1 (i := 1) (by decide) (by decide) rfl hq

theorem r1_vals (hpre : Pre K m) {d : MachineData} (h : R1 K m d) :
    Reserve.selfOf d = msOf m ∧ Reserve.capOf d = capAt m.dmem (msOf m) ∧
      Reserve.ptrOf d = ptrAt m.dmem (msOf m) ∧ Reserve.lenOf d = lenAt m.dmem (msOf m) ∧
      Reserve.osz 16 d = blkAt m.dmem (msOf m) 16 ∧ Reserve.addOf d = 2 := by
  have hs : Reserve.selfOf d = msOf m := h.rdi
  have h0 := r1_hdr hpre h (o := 0) (by decide)
  rw [BitVec.add_zero] at h0
  have hc : Reserve.capOf d = capAt m.dmem (msOf m) := by unfold Reserve.capOf capAt; rw [hs, h0]
  refine ⟨hs, hc, by unfold Reserve.ptrOf ptrAt; rw [hs, r1_hdr hpre h (by decide)], by
    unfold Reserve.lenOf lenAt; rw [hs, r1_hdr hpre h (by decide)], by unfold Reserve.osz blkAt; rw [hc], ?_⟩
  unfold Reserve.addOf; rw [h.rsi]; rfl

theorem r1_geo (hpre : Pre K m) {d : MachineData} (h : R1 K m d) :
    (rspOf d).toNat = (B m).toNat + 8 ∧ (Reserve.W d).toNat = (B m).toNat + 8 - (stack + 216) := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  have hs : (rspOf d).toNat = (B m).toNat + 8 := by rw [h.rsp, toNat_add_ofNat _ _ (by omega)]
  refine ⟨hs, ?_⟩
  unfold Reserve.W
  rw [toNat_below (by omega), hs]

/-- Out of the stack window, out of `reserve`'s. -/
theorem r1_notRW (hpre : Pre K m) {d : MachineData} (h : R1 K m d) {q : BitVec 64}
    (hq : q.toNat < (W K m).toNat ∨ (B m).toNat + 8 ≤ q.toNat) : ¬InRange (Reserve.W d) (stack + 216) q := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨r1, r2⟩ := r1_geo hpre h
  rw [inRange_iff (by omega), r2]
  omega

theorem r1_outW (hpre : Pre K m) {q : BitVec 64} (hq : ¬InRange (W K m) (stack + K + 8) q) :
    q.toNat < (W K m).toNat ∨ (B m).toNat + 8 ≤ q.toNat := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  have hW := hpre.rd.stk.wNw
  unfold NoWrap at hW
  rw [inRange_iff hW] at hq
  omega

/-- A range apart from the stack window is apart from `reserve`'s. -/
theorem r1_apW (hpre : Pre K m) {d : MachineData} (h : R1 K m d) {x : BitVec 64} {n : Nat}
    (ha : Apart x n (W K m) (stack + K + 8)) : Apart x n (Reserve.W d) (stack + 224) := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨r1, r2⟩ := r1_geo hpre h
  unfold Apart at ha ⊢
  rw [r2]
  omega

/-- The vectors' headers apart from the registry (`Pre`'s `Sep` says it only for a nonempty registry). -/
def HdrG (K : Nat) : Prop := ∀ m, Pre K m → ∀ v ∈ hdrs m, Apart v 24 base size

/-- **`reserve(2)`'s precondition.** -/
theorem rs1_pre (hG : HdrG K) (hpre : Pre K m) {d : MachineData} (h : R1 K m d) : Reserve.PreNN 8 16 d := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨r1, r2⟩ := r1_geo hpre h
  obtain ⟨vs, vc, vp, vl, vo, va⟩ := r1_vals hpre h
  have hv := hpre.rd.vec (msOf m) (by simp [hdrs])
  have hfit := hpre.rd.fit
  have hk := h.cf.kept
  have hL := lay0 hpre
  lay_ap hL 1 5 as a15
  lay_ap hL 5 7 as a57
  have hW := hpre.rd.stk.wNw
  have hwnw : NoWrap (Reserve.W d) (stack + 224) := by unfold NoWrap at hW ⊢; rw [r2]; omega
  have hal := hpre.rd.al
  refine ⟨⟨?_, by omega, by omega, ?_, hwnw, ?_, ?_, vs ▸ ms_nw hpre, ?_, ?_, fun h0 => ?_, ?_⟩, fun hg => ?_⟩
  · rw [vc]; exact hv.capOk
  · refine (part_ok hpre.rd.stk.wMap hW hk (by rw [r2]; omega) (by rw [r2]; omega)).1
  · have := hpre.rd.stk.wG
    unfold Apart at this ⊢
    rw [r2]
    omega
  · rw [vs]; exact ((hpre.rd.hMap _ (by simp [hdrs])).1).of_kept hk
  · rw [vs]; exact hG m hpre _ (by simp [hdrs])
  · rw [vs]; exact r1_apW hpre h (a15 (by decide) (by omega))
  · rw [vc] at h0 ⊢
    rw [vp, vs]
    obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hv.own h0
    have hb : blkR m.dmem (msOf m) 16 = (ptrAt m.dmem (msOf m), capAt m.dmem (msOf m) * 16) := by
      unfold blkR blkAt; rw [ite_eq_right (show ¬capAt m.dmem (msOf m) = 0 from h0)]
    rw [hb] at a57
    exact ⟨o1, by rw [p1_live hpre h.p1]; exact o2, o3.of_kept hk, o4, o5,
      r1_apW hpre h ((a57 (by omega) (by omega)).symm), o6⟩
  · exact h.cf.df.trans hpre.rd.stk.df
  · unfold Reserve.grows at hg
    rw [va] at hg
    have hle := hv.le
    have hc0 : (word d.dmem (Reserve.selfOf d + BitVec.ofNat 64 16)).toNat ≤
        (word d.dmem (Reserve.selfOf d)).toNat := by
      have e1 : (word d.dmem (Reserve.selfOf d)).toNat = Reserve.capOf d := rfl
      have e2 : (word d.dmem (Reserve.selfOf d + BitVec.ofNat 64 16)).toNat = Reserve.lenOf d := rfl
      rw [e1, e2, vc, vl]; exact hle
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hc0)] at hg
    have e1 : (word d.dmem (Reserve.selfOf d)).toNat = capAt m.dmem (msOf m) := vc
    have e2 : (word d.dmem (Reserve.selfOf d + BitVec.ofNat 64 16)).toNat = lenAt m.dmem (msOf m) := vl
    rw [e1, e2] at hg
    refine ⟨by rw [vl, va]; omega, ?_⟩
    have : Reserve.newCap 16 d ≤ 2 ^ 58 := by
      unfold Reserve.newCap
      rw [vc, vl, va]
      exact Nat.max_le.mpr ⟨by decide, Nat.max_le.mpr ⟨by omega, by omega⟩⟩
    omega

/-- The bytes `reserve` may change, seen from the entry. -/
def Y1 (K : Nat) (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (msOf m) 24 q ∨ InRange (blkR m.dmem (msOf m) 16).1 (blkR m.dmem (msOf m) 16).2 q ∨ InRange base size q ∨
    ((W K m).toNat ≤ q.toNat ∧ q.toNat < (B m).toNat + 8) ∨ m.dmem.get? q = none

/-- **`reserve(2)`'s frame.** -/
theorem rs1_frame (hpre : Pre K m) {d d' : MachineData} (h : R1 K m d) (hq : Reserve.Post 8 16 d d') :
    SameOutside d.dmem d'.dmem (Y1 K m) := by
  obtain ⟨vs, vc, vp, vl, vo, va⟩ := r1_vals hpre h
  intro q hy
  simp only [Y1, not_or, not_and, Nat.not_lt] at hy
  obtain ⟨n1, n2, n3, n4, n5⟩ := hy
  have hRW : ¬InRange (Reserve.W d) (stack + 216) q := r1_notRW hpre h (by omega)
  by_cases hg : Reserve.grows d
  · obtain ⟨-, hM, hF⟩ := hq.2.1 hg
    refine hF q ?_
    rintro (h1 | h1 | h1 | h1 | h1)
    · rw [vs] at h1; exact n1 (inR_mono h1 (by omega))
    · rw [vp, vo] at h1; exact n2 h1
    · refine hM.not_new (h.cf.kept q ?_) (by rw [vp, vo]; exact n2) h1
      cases e : m.dmem.get? q with
      | none => exact absurd e n5
      | some _ => rfl
    · exact n3 h1
    · exact hRW h1
  · exact (hq.1 hg).2 q hRW

end

end

end X86.Pilot.DRd.F1
