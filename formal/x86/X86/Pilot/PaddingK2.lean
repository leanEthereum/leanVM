module

public import X86.Pilot.PaddingK1

/-!
# `Table::padding`: `KECCAK` through `vec![F64::ZERO; 92]`

`w23` calls `from_elem` with the vector at `F + 16`; `K27` is the point after it returns: the vector's capacity `c`
and buffer `p`, fresh, its first 92 words zero.
-/

namespace X86.Pilot.Padding

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Model.Keccak X86.Pilot.ExtKit X86.Code.F.Padding_979ccbd7

@[expose] public section

theorem none_of {d0 d : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d0 d X) (hk : Kept d0 d)
    (hX : ∀ q, X q → (d0.get? q).isSome) {q : BitVec 64} (h : d.get? q = none) : d0.get? q = none := by
  by_cases hq : X q
  · have := hk q (hX q hq); rw [h] at this; exact absurd this (by decide)
  · rw [← hf q hq]; exact h

variable [AllocModel] [XHostV]

theorem wMapped {m : MachineData} (hpre : Pre m) {q : BitVec 64} (hq : InRange (W m) (stack + 1192) q) :
    (m.dmem.get? q).isSome := by
  have w := hpre.wNw
  rw [inRange_iff (hpre.wNw.mono (by omega) : NoWrap (W m) (stack + 1192))] at hq
  unfold NoWrap at w
  have e : W m + BitVec.ofNat 64 (q.toNat - (W m).toNat) = q := by
    apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega
  rw [← e]
  exact hpre.wMap _ (by omega)

/-- Back from `from_elem`: the vector at `F + 16`, capacity `c`, buffer `p`. -/
structure K27 (k : Nat) (m : MachineData) (p : BitVec 64) (c : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 27)
  rsp : rspOf st.data = F m + BitVec.ofNat 64 8
  rbx : reg st.data .rbx = outOf m
  rbp : reg st.data .rbp = reg m .rbp
  r14 : reg st.data .r14 = F m + BitVec.ofNat 64 264
  r15 : reg st.data .r15 = F m + BitVec.ofNat 64 16
  cf : CallFrame m (F m) (ws m) st.data
  lanes : LanesAt m st.data.dmem 264
  vc : word st.data.dmem (F m + BitVec.ofNat 64 16) = BitVec.ofNat 64 c
  vp : word st.data.dmem (F m + BitVec.ofNat 64 24) = p
  vl : word st.data.dmem (F m + BitVec.ofNat 64 32) = BitVec.ofNat 64 92
  c92 : 92 ≤ c
  c8 : c * 8 < 2 ^ 63
  p0 : p ≠ 0
  fresh : Fresh m.dmem st.data.dmem p (c * 8)
  plive : live st.data.dmem p = some (c * 8)
  zero : ∀ i < 92, word st.data.dmem (p + BitVec.ofNat 64 (8 * i)) = 0
  lv : ∀ q, q ≠ p → q ≠ 8#64 → (m.dmem.get? q).isSome → live st.data.dmem q = live m.dmem q
  fr : SameOutside m.dmem st.data.dmem (fun q => InRange (W m) (stack + 1192) q ∨ InRange base size q ∨
    m.dmem.get? q = none)

theorem nX27 {m : MachineData} (hpre : Pre m) {d : MachineData} (hsp1 : rspOf d = F m)
    (hdi1 : d.regs.get64 .rdi = F m + BitVec.ofNat 64 16) (hmF : Mapped d.dmem (F m) 520) (o : Nat) (h1 : 40 ≤ o)
    (h2 : o < 520) : ¬(InRange (FromElemF64.outOf d) 24 (F m + BitVec.ofNat 64 o) ∨
      InRange base size (F m + BitVec.ofNat 64 o) ∨ InRange (FromElemF64.W d) (stack + 296) (F m + BitVec.ofNat 64 o) ∨
      d.dmem.get? (F m + BitVec.ofNat 64 o) = none) := by
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  have hW' : (rspOf d - BitVec.ofNat 64 (stack + 296)).toNat = (F m).toNat - (stack + 296) := by
    rw [hsp1]; exact toNat_below (by omega_only [g2, g3])
  have e16 : (F m + BitVec.ofNat 64 16).toNat = (F m).toNat + 16 := toNat_add_ofNat _ _ (by omega_only [g1, g2, g3, g4])
  have hG := hpre.wG
  unfold Apart at hG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at b0
  have ho : FromElemF64.outOf d = F m + BitVec.ofNat 64 16 := hdi1
  have hWd : FromElemF64.W d = rspOf d - BitVec.ofNat 64 (stack + 296) := rfl
  have hq : (F m + BitVec.ofNat 64 o).toNat = (F m).toNat + o :=
    toNat_add_ofNat _ _ (by omega_only [g1, g2, g3, g4, h2])
  intro hx
  rcases hx with hx | hx | hx | hx
  · revert hx
    rw [ho, inRange_iff (show NoWrap (F m + BitVec.ofNat 64 16) 24 by unfold NoWrap; omega_only [e16, g1, g2, g3, g4])]
    omega_only [hq, e16, h1]
  · revert hx; rw [inRange_iff b0]; omega_only [hq, hG, g1, g2, g3, h2]
  · revert hx
    rw [hWd, inRange_iff (show NoWrap (rspOf d - BitVec.ofNat 64 (stack + 296)) (stack + 296) by
      unfold NoWrap; omega_only [hW', g1, g2, g3, g4])]
    omega_only [hq, hW', g2, g3]
  · have := hmF o h2
    rw [hx] at this
    exact absurd this (by decide)

theorem post27 {k : Nat} {m : MachineData} (hpre : Pre m) {st st1 st2 : MachineState} (hK : K23 k m st)
    (hk1 : Kept st.data.dmem st1.data.dmem) (hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (F m) 8))
    (hsp1 : rspOf st1.data = F m) (hdi1 : st1.data.regs.get64 .rdi = F m + BitVec.ofNat 64 16)
    (hsi1 : st1.data.regs.get64 .rsi = BitVec.ofNat 64 92)
    (hkp : ∀ q ∈ [Reg64.rbx, .rbp], st1.data.regs.get64 q = st.data.regs.get64 q)
    (h14 : st1.data.regs.get64 .r14 = F m + BitVec.ofNat 64 264)
    (h15 : st1.data.regs.get64 .r15 = F m + BitVec.ofNat 64 16) (hpc2 : st2.pc = Host.addrOf (k + 27))
    (hsp2 : rspOf st2.data = rspOf st1.data + 8#64) (hq : FromElemF64.Post st1.data st2.data)
    (hcf2 : CallFrame m (F m) (ws m) st2.data)
    (hcs2 : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r) :
    ∃ p c, K27 k m p c st2 := by
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  have hFm : Mapped m.dmem (F m) 520 ∧ NoWrap (F m) 520 :=
    part_ok hpre.wMap hpre.wNw (Kept.refl _) (by omega_only [g1, g2, g3]) (by omega_only [g1, g2, g3, g4])
  have hk01 : Kept m.dmem st1.data.dmem := hK.cf.kept.trans hk1
  have hW' : (rspOf st1.data - BitVec.ofNat 64 (stack + 296)).toNat = (F m).toNat - (stack + 296) := by
    rw [hsp1]; exact toNat_below (by omega_only [g2, g3])
  have e16 : (F m + BitVec.ofNat 64 16).toNat = (F m).toNat + 16 := toNat_add_ofNat _ _ (by omega_only [g1, g2, g3, g4])
  have hG := hpre.wG
  unfold Apart at hG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at b0
  have ho : FromElemF64.outOf st1.data = F m + BitVec.ofNat 64 16 := hdi1
  have hWd : FromElemF64.W st1.data = rspOf st1.data - BitVec.ofNat 64 (stack + 296) := rfl
  have hnd : FromElemF64.nOf st1.data = 92 := by show (st1.data.regs.get64 .rsi).toNat = _; rw [hsi1]; rfl
  have hFx : ∀ o, o < 520 → (F m + BitVec.ofNat 64 o).toNat = (F m).toNat + o := fun o ho =>
    toNat_add_ofNat _ _ (by omega_only [g1, g2, g3, g4, ho])
  have nX := nX27 hpre hsp1 hdi1 (hFm.1.of_kept hk01)
  obtain ⟨hlen, hcap, hcap8, hfr, hz, hlive, hsame, hsv⟩ := hq
  simp only [FromElemF64.capO, FromElemF64.ptrO] at hcap hcap8 hfr hz hlive
  rw [ho] at hlen hcap hcap8 hfr hz hlive
  rw [hnd] at hcap hz
  have hc0 : capW st2.data.dmem (F m + BitVec.ofNat 64 16) ≠ 0 := by omega
  obtain ⟨hp0, ⟨hnw, hnn, hmp, hab⟩, hlv⟩ := hfr hc0
  have hfm : SameOutside m.dmem st1.data.dmem (fun q => InRange (W m) (stack + 1192) q ∨ InRange (F m) 8 q) :=
    hK.fr.trans hf1
  have hFW : ∀ q, InRange (F m) 8 q → InRange (W m) (stack + 1192) q := fun q hq => by
    revert hq
    rw [inRange_iff (hFm.2.mono (by decide)), inRange_iff (show NoWrap (W m) (stack + 1192) by
      unfold NoWrap; omega_only [g4])]
    omega_only [g1, g2, g3]
  have hn1 : ∀ q, st1.data.dmem.get? q = none → m.dmem.get? q = none := fun q h =>
    none_of hfm hk01 (fun q hq => by rcases hq with hq | hq; exact wMapped hpre hq; exact wMapped hpre (hFW q hq)) h
  have hl1 : ∀ q, live st1.data.dmem q = live m.dmem q := MallocKit.live_eq hfm fun i hi h => by
    have hW := hpre.wNw
    unfold NoWrap at hW
    have h' : InRange (W m) (stack + 1192) (base + BitVec.ofNat 64 i) := by rcases h with h | h; exact h; exact hFW _ h
    revert h'
    rw [inRange_iff (show NoWrap (W m) (stack + 1192) by unfold NoWrap; omega_only [g4]),
      toNat_add_ofNat _ _ (by omega_only [b0, hi])]
    omega_only [hG, hi]
  have hwk : ∀ o, 40 ≤ o → o + 8 ≤ 520 → word st2.data.dmem (F m + BitVec.ofNat 64 o) =
      word st.data.dmem (F m + BitVec.ofNat 64 o) := fun o h1 h2 => by
    rw [hsame.word fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact nX _ (by omega) (by omega),
      hf1.word fun i hi h => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (hFm.2.mono (by decide)), hFx _ (by omega)] at h
        omega]
  refine ⟨_, _, hpc2, by rw [hsp2, hsp1], ?_, ?_, ?_, ?_, hcf2, fun j hj => ?_, ?_, ?_, ?_, hcap, hcap8, hp0,
    ⟨hnw, fun i hi => hn1 _ (hnn i hi), hmp, hab⟩, hlv, hz, fun q h1 h2 hs => (hlive q h1 h2 (hk01 q hs)).trans (hl1 q),
    (hfm.trans hsame).mono fun q hq => ?_⟩
  · show st2.data.regs.get64 _ = _
    rw [hcs2 .rbx rfl, hkp .rbx (by simp)]; exact hK.rbx
  · show st2.data.regs.get64 _ = _
    rw [hcs2 .rbp rfl, hkp .rbp (by simp)]; exact hK.rbp
  · show st2.data.regs.get64 _ = _
    rw [hcs2 .r14 rfl]; exact h14
  · show st2.data.regs.get64 _ = _
    rw [hcs2 .r15 rfl]; exact h15
  · rw [hwk _ (by omega) (by omega)]; exact hK.lanes j hj
  · unfold capW; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [show (24 : Nat) = 16 + 8 from rfl, BitVec.ofNat_add, ← BitVec.add_assoc]; rfl
  · rw [show (32 : Nat) = 16 + 16 from rfl, BitVec.ofNat_add, ← BitVec.add_assoc, hlen]
    exact hsi1
  · rcases hq with (hq | hq) | (hq | hq | hq | hq)
    · exact .inl hq
    · exact .inl (hFW q hq)
    · left
      revert hq
      rw [ho, inRange_iff (show NoWrap (F m + BitVec.ofNat 64 16) 24 by
          unfold NoWrap; omega_only [e16, g1, g2, g3, g4]),
        inRange_iff (show NoWrap (W m) (stack + 1192) by unfold NoWrap; omega_only [g4])]
      omega_only [e16, g1, g2, g3]
    · exact .inr (.inl hq)
    · left
      revert hq
      rw [hWd, inRange_iff (show NoWrap (rspOf st1.data - BitVec.ofNat 64 (stack + 296)) (stack + 296) by
          unfold NoWrap; omega_only [hW', g1, g2, g3, g4]),
        inRange_iff (show NoWrap (W m) (stack + 1192) by unfold NoWrap; omega_only [g4])]
      omega_only [hW', g1, g2, g3]
    · exact .inr (.inr (hn1 q hq))


theorem kStep2 {k : Nat} (hp : Placed code k) (hfe : Spec (Labels.label feL) FromElemF64.Pre FromElemF64.Post)
    {m : MachineData} (hpre : Pre m) {st : MachineState} (hK : K23 k m st) :
    Eventually (stepX) (fun st' => ∃ p c, K27 k m p c st') st := by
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
    (fun d' hq => ⟨hq.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2⟩) (fun p hp j hj hx => ?_)
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  · have hp1 : 472 ≤ p.1 ∧ p.1 ≤ 512 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    exact nX _ (by omega) (by omega) hx
  have hkp' : ∀ q ∈ [Reg64.rbx, .rbp], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> reg_fast [] []
  exact post27 hpre hK hk1 hf1 hsp1 hdi1 hsi1 hkp' (by reg_fast [] []) (by reg_fast [] []) hpc2 hsp2 hq hcf2 hcs2

end

end X86.Pilot.Padding
