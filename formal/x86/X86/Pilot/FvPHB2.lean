module

public import X86.Pilot.FvPHB1
public import X86.Pilot.FvPHMvF

/-!
# `leanvm_fv_prove`'s guest: back from `grow_one` on the last group's full vector (to 239)

`C4`: at `w213`'s call from the push point `st` (the walk's frame writes, the loop's facts, the record's registers
saved). `post239`: `grow_one`'s contract (`growPost`, `Mv`, `hs_move`, `ops_move`) gives `G239`.
-/

namespace X86.Pilot.FvPH

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees
open X86.Pilot.DropCoord (bufB szOf capOf ptrOf lenOf SameB)
open X86.Pilot.Drop4 (eAt vv rAt)
open X86.Pilot.NodeAggModel X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn
open X86.Pilot.FvPG (FW)

@[expose] public section

/-- `w213`'s writes before the call, region 0. -/
def lim213 : List (Nat × Nat × Nat) := [(0, 8, 16), (0, 32, 40), (0, 56, 64), (0, 96, 100)]

section
variable [XHost] [AllocModel] (m : MachineData)

/-- **At `w213`'s call** (`n' + 1` groups, the last full) from the push point `st`, the record's tag `t`. -/
structure C4 (j : Nat) (hd : List Nat) (ops : List (List Nat)) (l : Nat) (hs : List (Nat × List HintV))
    (rest : List UInt8) (pc t : Nat) (rest2 : List UInt8) (n' : Nat) (st : MachineState) (d1 : MachineData) :
    Prop where
  fw : SameOutside st.data.dmem d1.dmem (FW m lim213)
  kp : Kept st.data.dmem d1.dmem
  sp : rspOf d1 = G m - 8#64
  di : reg d1 .rdi = lastV m d1.dmem n'
  df : d1.df = st.data.df
  hl : HL m j hd ops l hs rest d1.dmem
  vec : ∃ cap ptr, VR st.data t cap ptr ∧ HS m d1.dmem (vb st.data.dmem cap ptr)
  full : lenAt d1.dmem (lastV m d1.dmem n') = capAt d1.dmem (lastV m d1.dmem n')
  c32 : capAt d1.dmem (lastV m d1.dmem n') < 2 ^ 32
  p24 : word d1.dmem (fa m 24) = word d1.dmem (fa m 6392)
  rd : RdAt m d1.dmem rest2
  w16 : word d1.dmem (fa m 16) = reg st.data .rbx
  w40 : word d1.dmem (fa m 40) = reg st.data .r13
  w56 : wordN d1.dmem (fa m 56) 4 = BitVec.ofNat 64 j
  w80 : wordN d1.dmem (fa m 80) 4 = BitVec.ofNat 64 pc
  w96 : wordN d1.dmem (fa m 96) 4 = BitVec.ofNat 64 t
  rbx : reg d1 .rbx = reg st.data .r9
  rbp : lo32 (reg d1 .rbp) = lo32 (reg st.data .r10)
  r12 : reg d1 .r12 = reg st.data .r8
  r13 : reg d1 .r13 = reg st.data .r11
  r14 : reg d1 .r14 = BitVec.ofNat 64 (lenAt d1.dmem (lastV m d1.dmem n'))
  r15 : reg d1 .r15 = eAt (ptrAt d1.dmem (fa m 6384)) n' + BitVec.ofNat 64 32

end

section
variable [XHost] [AllocModel] {k K Kn : Nat} {M : Ms} {m : MachineData}

/-- **Back from `grow_one`** on the last group's full vector. -/
theorem post239 (hpre : Pre K Kn M m) {j : Nat} {hd : List Nat} {ops : List (List Nat)} {l : Nat}
    {hs : List (Nat × List HintV)} {rest : List UInt8} {pc : Nat} {h : HintV} {rest2 : List UInt8} {n' : Nat}
    {st : MachineState} (hP : P213 k K m j hd ops l hs rest pc h rest2 st) (hn : hs.length = n' + 1)
    (hpc : (hs.getLast (List.ne_nil_of_length_eq_add_one hn)).1 = pc) {d1 : MachineData}
    (c : C4 m j hd ops l hs rest pc (h.w.getD 0 0) rest2 n' st d1) {st2 : MachineState}
    (hpc2 : st2.pc = Host.addrOf (k + 239)) (hsp2 : rspOf st2.data = rspOf d1 + 8#64)
    (hpost : GrowOne.Post 8 40 d1 st2.data) : G239 k K m j hd ops l hs rest pc h rest2 n' st.data st2 := by
  have hB := hP.bd
  have hk1' : Kept m.dmem d1.dmem := hB.kept.trans c.kp
  obtain ⟨cap, ptr, hvr, hS1⟩ := c.vec
  have hh1 := c.hl.hints
  obtain ⟨hfit, -, -, -, hwN, -, hvM, hvN, hvG, hvW, -⟩ := gH hpre hS1 hh1 hn hk1' c.sp c.c32
  have hV1 : VecAt d1.dmem (lastV m d1.dmem n') 40 := (hh1.inner n' (by omega)).1
  obtain ⟨hV2, hcap2, hlen2, -, hMv, hso, hsv⟩ := growPost c.di hV1 c.full hfit (by decide)
    (show (40 : Nat) = 8 * 5 from rfl) (by decide) hvM hvN hvG hvW hwN hpost
  have hso' : SameOutside d1.dmem st2.data.dmem (gxH m d1 st2.data n') := hso
  have hk2 : Kept m.dmem st2.data.dmem := fun q hq => hsv.2.1 q (fun hin => by
    rw [gxH_fresh hS1 hh1 hn hk1' hMv (.inr (.inl hin))] at hq; cases hq) (hk1' q hq)
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, -⟩ := nums hpre
  have hkl := hpre.kLo
  unfold frame at hkl
  have hw1 := FvPG.w1_nat hpre c.sp
  have hwin : ∀ q, InRange (GrowOne.W d1) (stack + 216) q → (m.dmem.get? q).isSome := fun q hq => by
    rw [inRange_iff (by rw [hw1]; omega), hw1] at hq
    exact win_data hpre ⟨by rw [n4]; omega, by omega⟩
  have gf : ∀ o, o < 19608 → ¬gxH m d1 st2.data n' (fa m o) := fun o ho =>
    gxH_frame hpre hS1 hh1 hn hk1' c.sp hMv ho
  have wk : ∀ o, o + 8 ≤ 19608 → word st2.data.dmem (fa m o) = word d1.dmem (fa m o) := fun o ho =>
    hso'.word fun j hj => by rw [FvPNode.fa_add]; exact gf _ (by omega)
  have wkN : ∀ o n, o + n ≤ 19608 → wordN st2.data.dmem (fa m o) n = wordN d1.dmem (fa m o) n := fun o n ho =>
    wordN_congr fun j hj => hso' _ (by rw [FvPNode.fa_add]; exact gf _ (by omega))
  have hgt : capAt d1.dmem (lastV m d1.dmem n') < capAt st2.data.dmem (lastV m d1.dmem n') := by
    rw [hcap2]; unfold ncap; omega
  have hM : Mv m d1.dmem st2.data.dmem n' := ⟨hV2, hlen2, c.full, hgt, by rw [hcap2]; exact hMv,
    hso.mono fun q hq => by
      rcases hq with h | h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl (by rw [hcap2]; exact h)))
      · exact .inr (.inr (.inr (.inl h)))
      · exact .inr (.inr (.inr (.inr (hwin q h)))),
    wk 6384 (by decide), wk 6392 (by decide), wk 6400 (by decide), wk 480 (by decide), wk 488 (by decide),
    hsv.2.1, hk1'⟩
  obtain ⟨hS2, hh2⟩ := hs_move hS1 hh1 hn hM
  have hp6384 : ptrAt st2.data.dmem (fa m 6384) = ptrAt d1.dmem (fa m 6384) := by
    rw [ptr_fa, ptr_fa]; exact hM.w6392
  have hlv2 : lastV m st2.data.dmem n' = lastV m d1.dmem n' := by unfold lastV; rw [hp6384]
  have hsp2' : rspOf st2.data = G m := by rw [hsp2, c.sp]; exact BitVec.sub_add_cancel _ _
  have g := FvPG.g16_nat hpre
  have hl213 : ∀ p ∈ lim213, 8 ≤ p.2.1 ∧ p.2.2 ≤ 19624 := by decide
  have hB2 := FvPG.bodyX' hB st2.pc hsp2' (hsv.2.2.trans c.df) (c.fw.trans hso') (fun q hq => by
    rcases hq with ⟨p, hp, a, b⟩ | hq
    · have := hl213 p hp
      exact FvPG.win_q hpre (by omega) (by omega)
    · exact gxH_wr hpre hS1 hh1 hn hk1' c.sp hMv hq) hk2
  obtain ⟨hw, h112, h104⟩ := c.hl.hd
  have hd2 : HdAt m st2.data.dmem hd := by
    refine ⟨hw.keep hso' fun p hp j hj hq => ?_, (wkN 112 4 (by decide)).trans h112,
      (wkN 104 4 (by decide)).trans h104⟩
    have hp1 : p.1 ≤ 264 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl
    exact gf (p.1 + j) (by omega) (by rw [← FvPG.fa_eq]; exact hq)
  have hrd : RdAt m st2.data.dmem rest2 := by
    refine ⟨c.rd.ws.keep hso' fun p hp j hj hq => ?_, c.rd.le, c.rd.sfx⟩
    have hp1 : p.1 ≤ 10616 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl
    exact gf (p.1 + j) (by omega) (by rw [← FvPG.fa_eq]; exact hq)
  have hL := hgt
  refine ⟨hpc2, hB2, ⟨c.hl.run, c.hl.lt, hd2, ops_move hS1 hh1 hn hM (wk 496 (by decide)) c.hl.ops, hh2⟩,
    hP.step, hrd, by rw [wk 24 (by decide), wk 6392 (by decide)]; exact c.p24,
    (wkN 56 4 (by decide)).trans c.w56, (wkN 96 4 (by decide)).trans c.w96, hP.t16, hn, hpc,
    by rw [hlv2, hlen2, c.full]; exact hgt, ⟨cap, ptr, hvr, by rw [vb_self hS2]; exact hS2⟩,
    (wk 16 (by decide)).trans c.w16, (wk 40 (by decide)).trans c.w40, (wkN 80 4 (by decide)).trans c.w80,
    by rw [hsv.1 .rbx rfl]; exact c.rbx, by rw [hsv.1 .rbp rfl]; exact c.rbp,
    by rw [hsv.1 .r12 rfl]; exact c.r12, by rw [hsv.1 .r13 rfl]; exact c.r13,
    by rw [hsv.1 .r14 rfl, c.r14, hlv2, hlen2], by rw [hsv.1 .r15 rfl, c.r15, hp6384], ?_⟩
  -- the record: the frame's `u32`s and the vector's block kept
  have hK : KeepF m st.data.dmem d1.dmem := keepF_fw hpre c.fw (by decide) c.kp
  have hF : ∀ b ∈ vb st.data.dmem cap ptr, SameB st.data.dmem st2.data.dmem b.1 b.2 ∧
      live st2.data.dmem b.1 = live st.data.dmem b.1 := fun b hb => by
    have ho := hS1.own b (List.mem_append_right _ hb)
    obtain ⟨s2, l2⟩ := mv_F hS1 hh1 hn hM b hb
    exact ⟨fun i hi => (s2 i hi).trans (hK.fr _ (ho.2.2.2.2.2.2 i hi)), l2.trans (hK.lv _)⟩
  have f64 : wordN st2.data.dmem (fa m 64) 4 = wordN st.data.dmem (fa m 64) 4 :=
    (wkN 64 4 (by decide)).trans (FvPG.fw_wordN hpre c.fw (ps := [(80, 92)]) (by decide)
      (List.mem_singleton_self _) (o := 64) (by decide) (by decide) (by decide))
  have f72 : wordN st2.data.dmem (fa m 72) 4 = wordN st.data.dmem (fa m 72) 4 :=
    (wkN 72 4 (by decide)).trans (FvPG.fw_wordN hpre c.fw (ps := [(80, 92)]) (by decide)
      (List.mem_singleton_self _) (o := 72) (by decide) (by decide) (by decide))
  have e : rvOf m st2.data.dmem st.data (h.w.getD 0 0) = rvOf m st.data.dmem st.data (h.w.getD 0 0) :=
    rvOf_congr f64 f72 rfl rfl rfl rfl rfl rfl
  rw [e]
  exact rec_keep hP.rcd (hb_of_vb hvr hF)

end

end

end X86.Pilot.FvPH
