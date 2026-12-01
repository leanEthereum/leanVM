module

public import X86.Pilot.RegVPadTail

/-!
# `Table::padding` with the registry kept: `from_elem` and `memcpy`

`kStep2V` (by `from_elem`'s `PostLv`) and `kStep3V`: `kStep2` and `kStep3` with `LvP`.
-/

namespace X86.Pilot.Padding

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Model.Keccak X86.Pilot.ExtKit X86.Code.F.Padding_979ccbd7
open X86.Pilot.KeccakF (rcL rcBytes tbl lanesAt)

@[expose] public section

variable [AllocModel] [XHostV]

theorem kStep2V {k : Nat} (hp : Placed code k) (hfe : Spec (Labels.label feL) FromElemF64.Pre FromElemF64.PostLv)
    {m : MachineData} (hpre : Pre m) {st : MachineState} (hK : K23 k m st) :
    Eventually (stepX) (fun st' => ∃ p c, K27 k m p c st' ∧ LvP m p st'.data.dmem) st := by
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  have hFm : Mapped m.dmem (F m) 520 ∧ NoWrap (F m) 520 :=
    part_ok hpre.wMap hpre.wNw (Kept.refl _) (by omega_only [g1, g2, g3]) (by omega_only [g1, g2, g3, g4])
  have hk0 : Kept m.dmem st.data.dmem := hK.cf.kept
  let E := Env.ofMachine st.data [(F m, 520)] (fun _ => 0) (Host.addrOf (k + 27)).toBitVec
  have hwf : E.WF := by env_with [⟨hFm.1.of_kept hk0, hFm.2⟩] []
  have hm : Match E S23 st.data := by match_with using [S23] [hK.rsp, hK.r14] []
  ok_split w23_ok with hkp hsi hdi hsp h14 h15 hr0 hww hrg
  walk_open hp w23 hwf hK.pc hm [] [] as st1 hm1 hc1 hpc1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (F m) 8) :=
    (frR hm1 hwf hww (r := 0) rfl rfl).mono fun q ⟨p, hp, h1, h2⟩ => by
      rw [inRange_iff (hFm.2.mono (by decide))]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp; dsimp only at h1 h2; omega
  have hsp1 : rspOf st1.data = F m := by reg_fast [] []
  have hdi1 : st1.data.regs.get64 .rdi = F m + BitVec.ofNat 64 16 := by reg_fast [] []
  have hsi1 : st1.data.regs.get64 .rsi = BitVec.ofNat 64 92 := by reg_fast [] []
  have hcf1 : CallFrame m (F m) (ws m) st1.data := CallFrame.walk1 hK.cf hm1 hwf hww (r := 0) rfl rfl (by decide)
  have hk01 : Kept m.dmem st1.data.dmem := hk0.trans hk1
  have hW' : (rspOf st1.data - BitVec.ofNat 64 (stack + 296)).toNat = (F m).toNat - (stack + 296) := by
    rw [hsp1]; exact toNat_below (by omega_only [g2, g3])
  have e16 : (F m + BitVec.ofNat 64 16).toNat = (F m).toNat + 16 := toNat_add_ofNat _ _ (by omega_only [g1, g2, g3, g4])
  have hG := hpre.wG
  unfold Apart at hG
  have ho : FromElemF64.outOf st1.data = F m + BitVec.ofNat 64 16 := hdi1
  have hWd : FromElemF64.W st1.data = rspOf st1.data - BitVec.ofNat 64 (stack + 296) := rfl
  have hnd : FromElemF64.nOf st1.data = 92 := by show (st1.data.regs.get64 .rsi).toNat = _; rw [hsi1]; rfl
  have hP : FromElemF64.Pre st1.data := by
    refine ⟨by rw [hsp1]; omega_only [g2, g3], by rw [hsp1, g2]; have := hpre.al; omega_only [this, g3], ?_,
      by rw [hWd]; unfold NoWrap; omega_only [hW', g1, g2, g3, g4],
      by rw [hWd]; unfold Apart; omega_only [hW', g1, g2, g3, hG],
      by rw [ho]; exact (mapped_sub hFm.1 hFm.2 (by omega_only [e16]) (by omega_only [e16])).of_kept hk01,
      by rw [ho]; unfold NoWrap; omega_only [e16, g1, g2, g3, g4],
      by rw [ho, hWd]; unfold Apart; omega_only [e16, hW', g2, g3],
      by rw [ho]; unfold Apart; omega_only [e16, g1, g2, g3, hG], by rw [hnd]; decide, hcf1.df.trans hpre.df⟩
    rw [hWd]
    exact (mapped_sub hpre.wMap hpre.wNw (by omega_only [hW', g1, g2, g3]) (by omega_only [hW', g1, g2, g3])).of_kept
      hk01
  have nX := nX27 hpre hsp1 hdi1 (hFm.1.of_kept hk01)
  refine CallFrame.step hcf1 hpc1 hfe hP (X := fun q => InRange (FromElemF64.outOf st1.data) 24 q ∨
      InRange base size q ∨ InRange (FromElemF64.W st1.data) (stack + 296) q ∨ st1.data.dmem.get? q = none)
    (fun d' hq => ⟨hq.1.2.2.2.2.2.2.1, hq.1.2.2.2.2.2.2.2⟩) (fun p hp j hj hx => ?_)
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  · have hp1 : 472 ≤ p.1 ∧ p.1 ≤ 512 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    exact nX _ (by omega) (by omega) hx
  have hkp' : ∀ q ∈ [Reg64.rbx, .rbp], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> reg_fast [] []
  obtain ⟨p, c, hK2⟩ := post27 hpre hK hk1 hf1 hsp1 hdi1 hsi1 hkp' (by reg_fast [] []) (by reg_fast [] []) hpc2 hsp2
    hq.1 hcf2 hcs2
  have hfm : SameOutside m.dmem st1.data.dmem (fun q => InRange (W m) (stack + 1192) q ∨ InRange (F m) 8 q) :=
    hK.fr.trans hf1
  have hFW : ∀ q, InRange (F m) 8 q → InRange (W m) (stack + 1192) q := fun q hq => by
    revert hq
    rw [inRange_iff (hFm.2.mono (by decide)), inRange_iff (show NoWrap (W m) (stack + 1192) by
      unfold NoWrap; omega_only [g4])]
    omega_only [g1, g2, g3]
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at b0
  have hl1 : ∀ q, live st1.data.dmem q = live m.dmem q := MallocKit.live_eq hfm fun i hi h => by
    have hW := hpre.wNw
    unfold NoWrap at hW
    have h' : InRange (W m) (stack + 1192) (base + BitVec.ofNat 64 i) := by rcases h with h | h; exact h; exact hFW _ h
    revert h'
    rw [inRange_iff (show NoWrap (W m) (stack + 1192) by unfold NoWrap; omega_only [g4]),
      toNat_add_ofNat _ _ (by omega_only [b0, hi])]
    omega_only [hG, hi]
  have hpo : FromElemF64.ptrO st1.data st2.data = p := by
    unfold FromElemF64.ptrO ptrW
    rw [ho, ← hK2.vp, show (24 : Nat) = 16 + 8 from rfl, BitVec.ofNat_add, ← BitVec.add_assoc]
  exact ⟨p, c, hK2, fun q h1 hs => (hq.2 q (fun _ => by rw [hpo]; exact h1) (hk01 q hs)).trans (hl1 q)⟩

/-- `post32`, every registry entry kept but `p`'s. -/
theorem post32V {k : Nat} {m : MachineData} (hpre : Pre m) {p : BitVec 64} {c : Nat} {st st1 st2 : MachineState}
    (hK : K27 k m p c st) (hS : LvP m p st.data.dmem) (hk1 : Kept st.data.dmem st1.data.dmem)
    (hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (F m) 8)) (hsp1 : rspOf st1.data = F m)
    (hdi1 : st1.data.regs.get64 .rdi = F m + BitVec.ofNat 64 56)
    (hsi1 : st1.data.regs.get64 .rsi = F m + BitVec.ofNat 64 264) (hdx1 : st1.data.regs.get64 .rdx = 200#64)
    (hkp : ∀ q ∈ [Reg64.rbx, .rbp], st1.data.regs.get64 q = st.data.regs.get64 q)
    (h12 : st1.data.regs.get64 .r12 = F m + BitVec.ofNat 64 56)
    (h14 : st1.data.regs.get64 .r14 = F m + BitVec.ofNat 64 264)
    (h15 : st1.data.regs.get64 .r15 = F m + BitVec.ofNat 64 16) (hpc2 : st2.pc = Host.addrOf (k + 32))
    (hsp2 : rspOf st2.data = rspOf st1.data + 8#64) (hq : Memcpy.Post st1.data st2.data)
    (hcf2 : CallFrame m (F m) (ws m) st2.data)
    (hcs2 : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r) :
    K32 k m p c st2 ∧ LvP m p st2.data.dmem := by
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  have hFm : Mapped m.dmem (F m) 520 ∧ NoWrap (F m) 520 :=
    part_ok hpre.wMap hpre.wNw (Kept.refl _) (by omega_only [g1, g2, g3]) (by omega_only [g1, g2, g3, g4])
  have hk01 : Kept m.dmem st1.data.dmem := hK.cf.kept.trans hk1
  have hFx : ∀ o, o < 520 → (F m + BitVec.ofNat 64 o).toNat = (F m).toNat + o := fun o ho =>
    toNat_add_ofNat _ _ (by omega_only [g1, g2, g3, g4, ho])
  obtain ⟨hcp, -, hsame, hsv⟩ := hq
  have hd : Memcpy.dst st1.data = F m + BitVec.ofNat 64 56 := hdi1
  have hs : Memcpy.src st1.data = F m + BitVec.ofNat 64 264 := hsi1
  have hl : Memcpy.len st1.data = 200 := by show (st1.data.regs.get64 .rdx).toNat = _; rw [hdx1]; rfl
  have hz : Memcpy.zone st1.data = F m - BitVec.ofNat 64 40 := by unfold Memcpy.zone; rw [hsp1]
  rw [hd, hs, hl] at hcp
  rw [hd, hl, hz] at hsame
  have hc0 : 0 < c * 8 := by have := hK.c92; omega
  obtain ⟨e40, apF, aFG⟩ := lowF hpre hK.fresh hc0
  unfold Apart at apF aFG
  have hpn := hK.fresh.1
  unfold NoWrap at hpn
  have n56 : NoWrap (F m + BitVec.ofNat 64 56) 200 := by
    unfold NoWrap; rw [hFx _ (by decide)]; omega_only [g1, g2, g3, g4]
  have n40 : NoWrap (F m - BitVec.ofNat 64 40) 40 := by unfold NoWrap; omega_only [e40, g1, g2, g3, g4]
  -- the bytes the walk and `memcpy` write: the stack from `F - 40` to `F + 256`
  have hlo : SameOutside st.data.dmem st2.data.dmem (fun q => (F m).toNat - 40 ≤ q.toNat ∧
      q.toNat < (F m).toNat + 256) := (hf1.trans hsame).mono fun q hq => by
    rcases hq with hq | hq | hq
    · rw [inRange_iff (hFm.2.mono (by decide))] at hq; omega
    · rw [inRange_iff n56, hFx _ (by decide)] at hq
      omega
    · rw [inRange_iff n40, e40] at hq
      omega
  have hpb : ∀ i < c * 8, ¬((F m).toNat - 40 ≤ (p + BitVec.ofNat 64 i).toNat ∧
      (p + BitVec.ofNat 64 i).toNat < (F m).toNat + 256) := fun i hi h => by
    rw [toNat_add_ofNat _ _ (by omega)] at h
    omega_only [h, apF, e40, hi]
  have hpw : ∀ o, o + 8 ≤ c * 8 → word st2.data.dmem (p + BitVec.ofNat 64 o) =
      word st.data.dmem (p + BitVec.ofNat 64 o) :=
    fun o ho => hlo.word fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hpb _ (by omega)
  have hfw : ∀ o, o + 8 ≤ 56 → 8 ≤ o → word st2.data.dmem (F m + BitVec.ofNat 64 o) =
      word st.data.dmem (F m + BitVec.ofNat 64 o) := fun o h1 h2 => by
    refine (hsame.word fun i hi h => ?_).trans (hf1.word fun i hi h => ?_)
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
      rcases h with h | h
      · rw [inRange_iff n56, hFx _ (by decide), hFx _ (by omega)] at h
        omega
      · rw [inRange_iff n40, e40, hFx _ (by omega)] at h
        omega
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (hFm.2.mono (by decide)), hFx _ (by omega)] at h
      omega
  have hl2 : ∀ q, live st2.data.dmem q = live st.data.dmem q := MallocKit.live_eq hlo fun i hi h => by
    have b0 := base_nw (self := ‹AllocModel›)
    unfold NoWrap at b0
    rw [toNat_add_ofNat _ _ (by omega_only [b0, hi])] at h
    omega_only [h, aFG, e40, hi]
  have hk2 : Kept st.data.dmem st2.data.dmem := hk1.trans hsv.2.1
  refine ⟨⟨hpc2, by rw [hsp2, hsp1], ?_, ?_, ?_, ?_, ?_, hcf2, fun j hj => ?_,
    (hfw 16 (by decide) (by decide)).trans hK.vc,
    (hfw 24 (by decide) (by decide)).trans hK.vp, (hfw 32 (by decide) (by decide)).trans hK.vl, hK.c92, hK.c8, hK.p0,
    ⟨hK.fresh.1, hK.fresh.2.1, hK.fresh.2.2.1.of_kept hk2, hK.fresh.2.2.2⟩, by rw [hl2]; exact hK.plive,
    fun i hi => (hpw _ (by have := hK.c92; omega)).trans (hK.zero i hi),
    fun q h1 h2 hs => (hl2 q).trans (hK.lv q h1 h2 hs), (hK.fr.trans hlo).mono fun q hq => ?_⟩,
    fun q h1 hs => (hl2 q).trans (hS q h1 hs)⟩
  · show st2.data.regs.get64 _ = _
    rw [hcs2 .rbx rfl, hkp .rbx (by simp)]; exact hK.rbx
  · show st2.data.regs.get64 _ = _
    rw [hcs2 .rbp rfl, hkp .rbp (by simp)]; exact hK.rbp
  · show st2.data.regs.get64 _ = _
    rw [hcs2 .r12 rfl]; exact h12
  · show st2.data.regs.get64 _ = _
    rw [hcs2 .r14 rfl]; exact h14
  · show st2.data.regs.get64 _ = _
    rw [hcs2 .r15 rfl]; exact h15
  · have e264 := hFx 264 (by decide)
    have e56 := hFx 56 (by decide)
    have hs1 : Mapped st1.data.dmem (F m + BitVec.ofNat 64 264) 200 :=
      (mapped_sub hFm.1 hFm.2 (by omega_only [e264]) (by omega_only [e264])).of_kept hk01
    have hd2 : Mapped st2.data.dmem (F m + BitVec.ofNat 64 56) 200 :=
      (mapped_sub hFm.1 hFm.2 (by omega_only [e56]) (by omega_only [e56])).of_kept (hk01.trans hsv.2.1)
    have h := word_of_bytesOf hcp hs1 hd2 (o := 8 * j) (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add] at h
    rw [h, hf1.word fun i hi h => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (hFm.2.mono (by decide)), hFx _ (by omega)] at h
      omega]
    exact hK.lanes j hj
  · rcases hq with hq | hq
    · exact hq
    · left
      rw [inRange_iff (show NoWrap (W m) (stack + 1192) by unfold NoWrap; omega_only [g4])]
      omega_only [hq, g1, g2, g3]

theorem kStep3V {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    {m : MachineData} (hpre : Pre m) {p : BitVec 64} {c : Nat} {st : MachineState} (hK : K27 k m p c st)
    (hS : LvP m p st.data.dmem) :
    Eventually (stepX) (fun st' => K32 k m p c st' ∧ LvP m p st'.data.dmem) st := by
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  have hFm : Mapped m.dmem (F m) 520 ∧ NoWrap (F m) 520 :=
    part_ok hpre.wMap hpre.wNw (Kept.refl _) (by omega_only [g1, g2, g3]) (by omega_only [g1, g2, g3, g4])
  have hk0 : Kept m.dmem st.data.dmem := hK.cf.kept
  let E := Env.ofMachine st.data [(F m, 520)] (fun _ => 0) (Host.addrOf (k + 32)).toBitVec
  have hwf : E.WF := by env_with [⟨hFm.1.of_kept hk0, hFm.2⟩] []
  have hm : Match E S27 st.data := by match_with using [S27] [hK.rsp, hK.r14, hK.r15] []
  ok_split w27_ok with hkp hdx hsi hdi hsp h12 h14 h15 hr0 hww hrg
  walk_open hp w27 hwf hK.pc hm [] [] as st1 hm1 hc1 hpc1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (F m) 8) :=
    (frR hm1 hwf hww (r := 0) rfl rfl).mono fun q ⟨p, hp, h1, h2⟩ => by
      rw [inRange_iff (hFm.2.mono (by decide))]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp; dsimp only at h1 h2; omega
  have hsp1 : rspOf st1.data = F m := by reg_fast [] []
  have hdi1 : st1.data.regs.get64 .rdi = F m + BitVec.ofNat 64 56 := by reg_fast [] []
  have hsi1 : st1.data.regs.get64 .rsi = F m + BitVec.ofNat 64 264 := by reg_fast [] []
  have hdx1 : st1.data.regs.get64 .rdx = 200#64 := by reg_fast [] []
  have hcf1 : CallFrame m (F m) (ws m) st1.data := CallFrame.walk1 hK.cf hm1 hwf hww (r := 0) rfl rfl (by decide)
  have hk01 : Kept m.dmem st1.data.dmem := hk0.trans hk1
  have hFx : ∀ o, o < 520 → (F m + BitVec.ofNat 64 o).toNat = (F m).toNat + o := fun o ho =>
    toNat_add_ofNat _ _ (by omega_only [g1, g2, g3, g4, ho])
  have e40 : (F m - BitVec.ofNat 64 40).toNat = (F m).toNat - 40 := toNat_below (by omega_only [g2, g3])
  have e56 := hFx 56 (by decide)
  have e264 := hFx 264 (by decide)
  have hd : Memcpy.dst st1.data = F m + BitVec.ofNat 64 56 := hdi1
  have hs : Memcpy.src st1.data = F m + BitVec.ofNat 64 264 := hsi1
  have hl : Memcpy.len st1.data = 200 := by show (st1.data.regs.get64 .rdx).toNat = _; rw [hdx1]; rfl
  have hz : Memcpy.zone st1.data = F m - BitVec.ofNat 64 40 := by unfold Memcpy.zone; rw [hsp1]
  have hP : Memcpy.Pre st1.data :=
    ⟨by rw [hd, hl]; exact (mapped_sub hFm.1 hFm.2 (by omega_only [e56]) (by omega_only [e56])).of_kept hk01,
      by rw [hd, hl]; unfold NoWrap; omega_only [e56, g1, g2, g3, g4],
      by rw [hs, hl]; exact (mapped_sub hFm.1 hFm.2 (by omega_only [e264]) (by omega_only [e264])).of_kept hk01,
      by rw [hs, hl]; unfold NoWrap; omega_only [e264, g1, g2, g3, g4],
      by rw [hd, hs, hl]; unfold Apart; omega_only [e56, e264],
      by rw [hz]; exact (mapped_sub hpre.wMap hpre.wNw (by omega_only [e40, g1, g2, g3])
        (by omega_only [e40, g1, g2, g3])).of_kept hk01,
      by rw [hz]; unfold NoWrap; omega_only [e40, g1, g2, g3, g4],
      by rw [hd, hl, hz]; unfold Apart; omega_only [e56, e40, g2, g3],
      by rw [hs, hl, hz]; unfold Apart; omega_only [e264, e40, g2, g3],
      by rw [hsp1, g2]; have := hpre.al; omega_only [this, g3], hcf1.df.trans hpre.df⟩
  have hkp' : ∀ q ∈ [Reg64.rbx, .rbp], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> reg_fast [] []
  refine CallFrame.step hcf1 hpc1 hmc hP
    (X := fun p => InRange (Memcpy.dst st1.data) (Memcpy.len st1.data) p ∨ InRange (Memcpy.zone st1.data) 40 p)
    (fun d' hq => ⟨hq.2.2.1, hq.2.2.2⟩) (fun p hp j hj hx => ?_) fun st2 hpc2 hsp2 hq hcf2 hcs2 =>
      .done _ (post32V hpre hK hS hk1 hf1 hsp1 hdi1 hsi1 hdx1 hkp' (by reg_fast [] []) (by reg_fast [] [])
        (by reg_fast [] []) hpc2 hsp2 hq hcf2 hcs2)
  have hp1 : 472 ≤ p.1 ∧ p.1 ≤ 512 := by
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, hd, hl, hz] at hx
  have hq := hFx (p.1 + j) (by omega)
  rcases hx with hx | hx
  · revert hx
    rw [inRange_iff (show NoWrap (F m + BitVec.ofNat 64 56) 200 by unfold NoWrap; omega_only [e56, g1, g2, g3, g4])]
    omega_only [hq, e56, hp1, hj]
  · revert hx
    rw [inRange_iff (show NoWrap (F m - BitVec.ofNat 64 40) 40 by unfold NoWrap; omega_only [e40, g1, g2, g3, g4])]
    omega_only [hq, e40, hp1, hj, g2, g3]

end

end X86.Pilot.Padding
