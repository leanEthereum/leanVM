module

public import X86.Pilot.DRdS139b

/-!
# `round`: back from `messages.reserve(2)`

The bytes `reserve` keeps (`rs1_ix`, `rs1_self`, `rs1_fr`, `rs1_hdrB`), the new layout (`rs1_lay`), the messages
grown (`rs1_grown`).
-/

namespace X86.Pilot.DRd.F1

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.SampleVecModel X86.Pilot.GrowKit
open X86.Pilot.ADCallees.RoundAD (selfOf msOf csOf uOf mOf hdrs blks msg smp)

@[expose] public section

section
variable [XHostV] [AllocModel] {K : Nat} {m : MachineData}

omit [XHostV] [AllocModel] in
theorem notNone {d : DataMem} {q : BitVec 64} (h : (d.get? q).isSome) : ¬d.get? q = none := by
  intro e; rw [e] at h; exact absurd h (by decide)

/-- A range of the entry's layout but the state, the messages' header and block, the stack, the registry. -/
theorem rs1_ix (hpre : Pre K m) {d d' : MachineData} (h : R1 K m d) (hq : Reserve.Post 8 16 d d') {i : Nat}
    (h0 : i ≠ 0) (h1 : i ≠ 1) (h5 : i ≠ 5) (h6 : i ≠ 6) (h7 : i ≠ 7) {a : BitVec 64 × Nat}
    (ha : (LL K m (blks m))[i]? = some a) (hm : a ∈ Fx K m ++ blks m) {q : BitVec 64} (hqa : InRange a.1 a.2 q) :
    d'.dmem.get? q = m.dmem.get? q := by
  have hL := lay0 hpre
  refine (rs1_frame hpre h hq q ?_).trans (p1_ix hpre h.p1 h0 h5 ha hqa)
  have o5 := r1_outW hpre (layOut hL h5 ha rfl hqa)
  simp only [Y1, not_or, not_and, Nat.not_lt]
  exact ⟨layOut hL h1 ha rfl hqa, layOut hL h7 ha rfl hqa, layOut hL h6 ha rfl hqa, fun hw => by omega,
    notNone (inRange_get (hL.mem_map hm).1 hqa)⟩

/-- The state's bytes. -/
theorem rs1_self (hpre : Pre K m) {d d' : MachineData} (h : R1 K m d) (hq : Reserve.Post 8 16 d d') {q : BitVec 64}
    (hqa : InRange (selfOf m) 232 q) : d'.dmem.get? q = d.dmem.get? q := by
  have hL := lay0 hpre
  refine rs1_frame hpre h hq q ?_
  have o5 := r1_outW hpre (layOut hL (i := 0) (j := 5) (by decide) rfl rfl hqa)
  simp only [Y1, not_or, not_and, Nat.not_lt]
  exact ⟨layOut hL (i := 0) (j := 1) (by decide) rfl rfl hqa, layOut hL (i := 0) (j := 7) (by decide) rfl rfl hqa,
    layOut hL (i := 0) (j := 6) (by decide) rfl rfl hqa, fun hw => by omega,
    notNone (inRange_get hpre.rd.sMap hqa)⟩

/-- The frame's bytes from 24. -/
theorem rs1_fr (hpre : Pre K m) {d d' : MachineData} (h : R1 K m d) (hq : Reserve.Post 8 16 d d') {q : BitVec 64}
    (h1 : (B m).toNat + 24 ≤ q.toNat) (h2 : q.toNat < (B m).toNat + 160) : d'.dmem.get? q = d.dmem.get? q := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨hBm, hBn⟩ := frameB hpre
  have hL := lay0 hpre
  have hW := hpre.rd.stk.wNw
  unfold NoWrap at hW hBn
  have hq5 : InRange (W K m) (stack + K + 8) q := by rw [inRange_iff hW]; omega
  have hqB : InRange (B m) 160 q := by rw [inRange_iff hBn]; omega
  refine rs1_frame hpre h hq q ?_
  simp only [Y1, not_or, not_and, Nat.not_lt]
  exact ⟨layOut hL (i := 5) (j := 1) (by decide) rfl rfl hq5, layOut hL (i := 5) (j := 7) (by decide) rfl rfl hq5,
    layOut hL (i := 5) (j := 6) (by decide) rfl rfl hq5, fun _ => by omega, notNone (inRange_get hBm hqB)⟩

/-- The messages' length word. -/
theorem rs1_hdrB (hG : HdrG K) (hpre : Pre K m) {d d' : MachineData} (h : R1 K m d) (hq : Reserve.Post 8 16 d d')
    {i : Nat} (hi1 : 16 ≤ i) (hi2 : i < 24) :
    d'.dmem.get? (msOf m + BitVec.ofNat 64 i) = d.dmem.get? (msOf m + BitVec.ofNat 64 i) := by
  obtain ⟨vs, vc, vp, vl, vo, va⟩ := r1_vals hpre h
  have hL := lay0 hpre
  have hn := ms_nw hpre
  have hin : InRange (msOf m) 24 (msOf m + BitVec.ofNat 64 i) := inR_self hn hi2
  have hRW := r1_notRW hpre h (r1_outW hpre (layOut hL (i := 1) (j := 5) (by decide) rfl rfl hin))
  have hold : ¬InRange (ptrAt m.dmem (msOf m)) (blkAt m.dmem (msOf m) 16) (msOf m + BitVec.ofNat 64 i) :=
    layOut hL (i := 1) (j := 7) (by decide) rfl rfl hin
  by_cases hg : Reserve.grows d
  · obtain ⟨-, hM, hF⟩ := hq.2.1 hg
    rw [vp, vo, vs] at hM
    rw [vp, vo, vs] at hF
    refine hF _ ?_
    rintro (h1 | h1 | h1 | h1 | h1)
    · unfold NoWrap at hn
      unfold InRange at h1
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at h1
      omega
    · exact hold h1
    · exact hM.not_new (h.cf.kept _ (((hpre.rd.hMap _ (by simp [hdrs])).1) i hi2)) hold h1
    · exact not_inRange_of_apart (hG m hpre _ (by simp [hdrs])) hn base_nw hi2 h1
    · exact hRW h1
  · exact (hq.1 hg).2 _ hRW

theorem rs1_len (hG : HdrG K) (hpre : Pre K m) {d d' : MachineData} (h : R1 K m d) (hq : Reserve.Post 8 16 d d') :
    lenAt d'.dmem (msOf m) = lenAt m.dmem (msOf m) := by
  unfold lenAt
  rw [← r1_hdr hpre h (by decide)]
  congr 1
  exact word_congr fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact rs1_hdrB hG hpre h hq (by omega) (by omega)

/-- No growth: the header as at the entry. -/
theorem rs1_hdrN (hpre : Pre K m) {d d' : MachineData} (h : R1 K m d) (hq : Reserve.Post 8 16 d d')
    (hg : ¬Reserve.grows d) {o : Nat} (ho : o + 8 ≤ 24) :
    word d'.dmem (msOf m + BitVec.ofNat 64 o) = word m.dmem (msOf m + BitVec.ofNat 64 o) := by
  rw [← r1_hdr hpre h ho]
  refine wordR (ms_nw hpre) ho fun q hin => (hq.1 hg).2 q ?_
  exact r1_notRW hpre h (r1_outW hpre (layOut (lay0 hpre) (i := 1) (j := 5) (by decide) rfl rfl hin))

/-- No growth: data memory kept. -/
theorem rs1_keptN (hpre : Pre K m) {d d' : MachineData} (h : R1 K m d) (hq : Reserve.Post 8 16 d d')
    (hg : ¬Reserve.grows d) : Kept d.dmem d'.dmem := by
  obtain ⟨vs, vc, vp, vl, vo, va⟩ := r1_vals hpre h
  intro q hq0
  by_cases hb : InRange (ptrAt m.dmem (msOf m)) (blkAt m.dmem (msOf m) 16) q
  · rw [(hq.1 hg).2 q (r1_notRW hpre h (r1_outW hpre (layOut (lay0 hpre) (i := 7) (j := 5) (by decide) rfl rfl
      hb)))]
    exact hq0
  · exact hq.2.2.2.1 q (by rw [vp, vo]; exact hb) hq0

theorem newCap_ok (hG : HdrG K) (hpre : Pre K m) {d : MachineData} (h : R1 K m d) (hg : Reserve.grows d) :
    lenAt m.dmem (msOf m) + 2 ≤ Reserve.newCap 16 d ∧ Reserve.newCap 16 d * 16 ≤ 2 ^ 63 - 8 := by
  obtain ⟨vs, vc, vp, vl, vo, va⟩ := r1_vals hpre h
  refine ⟨?_, ((rs1_pre hG hpre h).fit hg).2⟩
  unfold Reserve.newCap
  rw [← vl, ← va]
  exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)

/-- **The layout after `reserve(2)`.** -/
theorem rs1_lay (hG : HdrG K) (hpre : Pre K m) {d d' : MachineData} (h : R1 K m d) (hq : Reserve.Post 8 16 d d') :
    Lay K m d'.dmem [blkR m.dmem (csOf m) 16, blkR m.dmem (uOf m) 16, blkR m.dmem (mOf m) 16,
      blkR d'.dmem (msOf m) 16] := by
  obtain ⟨vs, vc, vp, vl, vo, va⟩ := r1_vals hpre h
  have hL1 : Lay K m d.dmem (blkR m.dmem (msOf m) 16 :: [blkR m.dmem (csOf m) 16, blkR m.dmem (uOf m) 16,
      blkR m.dmem (mOf m) 16]) := (lay0 hpre).keep h.cf.kept (p1_live hpre h.p1)
  have hS := hq.2.2
  rw [vp, vo] at hS
  by_cases hg : Reserve.grows d
  · obtain ⟨hc, hM, -⟩ := hq.2.1 hg
    rw [vp, vo, vs] at hM
    rw [vs] at hc
    obtain ⟨n1, n2⟩ := newCap_ok hG hpre h hg
    have hcap : capAt d'.dmem (msOf m) = Reserve.newCap 16 d := by
      unfold capAt; rw [hc, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have hr : blkR d'.dmem (msOf m) 16 = (word d'.dmem (msOf m + BitVec.ofNat 64 8), Reserve.newCap 16 d * 16) := by
      unfold blkR blkAt ptrAt; rw [hcap, ite_eq_right (by omega)]
    rw [hr]
    refine hL1.swap (KeptOut.of_kept h.cf.kept _) (by omega) hM.2.1 hM.2.2.1 hM.2.2.2.1 (fun i hi => ?_) hS.2.1
      (fun q a b => hM.2.2.2.2.2.2.2.2.2.2 q a b) hM.2.2.2.2.2.2.2.2.1
    by_cases hin : InRange (ptrAt m.dmem (msOf m)) (blkAt m.dmem (msOf m) 16)
      (word d'.dmem (msOf m + BitVec.ofNat 64 8) + BitVec.ofNat 64 i)
    · exact .inl hin
    · exact .inr (hM.2.2.2.2.2.2.1 i hi hin)
  · have hL2 := (hL1.keep (rs1_keptN hpre h hq hg) (hq.1 hg).1).perm
      (List.perm_append_comm (l₁ := [blkR m.dmem (msOf m) 16]) (l₂ := [blkR m.dmem (csOf m) 16,
        blkR m.dmem (uOf m) 16, blkR m.dmem (mOf m) 16]))
    have h0 := rs1_hdrN hpre h hq hg (o := 0) (by decide)
    rw [BitVec.add_zero] at h0
    have hb : blkR d'.dmem (msOf m) 16 = blkR m.dmem (msOf m) 16 := by
      unfold blkR blkAt capAt ptrAt; rw [h0, rs1_hdrN hpre h hq hg (by decide)]
    rw [hb]
    exact hL2

end

end

end X86.Pilot.DRd.F1
