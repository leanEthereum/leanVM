module

public import X86.Pilot.FvPHB2

/-!
# `leanvm_fv_prove`'s guest: `w213`'s call leaf (the last group's vector full)

`wN213`: a frame `u32` or word at a leaf of a walk from 213. `c4_of`: the call point's facts `C4` from `w213`'s call
leaf.
-/

namespace X86.Pilot.FvPH

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.Drop4 (eAt vv rAt)
open X86.Pilot.NodeAggModel X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn
open X86.Pilot.FvPHSWalks
open X86.Pilot.FvPGOpWalks (tr)

@[expose] public section

section
variable [XHost] [AllocModel] {K Kn : Nat} {M : Ms} {m : MachineData}

omit [AllocModel] in
/-- A frame `u32` or word at a leaf of a walk from 213. -/
theorem wN213 {d d' : MachineData} {ret : BitVec 64} {S : SState} {n' : Nat} (hm : Match (E213 m d n' ret) S d')
    (hwf : (E213 m d n' ret).WF) {o o' n : Nat} (he : o + 16 = o') (ho : o' + n ≤ 19680) (hn : n ≤ 8) :
    wordN d'.dmem (fa m o) n = (loadSym S.mem 0 o' n).eval (E213 m d n' ret) := by
  rw [← FvPOut.fa_ptr, he]; exact FvPG.wN_of hm hwf rfl ho hn

/-- **The call point's facts** from `w213`'s call leaf. -/
theorem c4_of (hpre : Pre K Kn M m) {k : Nat} {j : Nat} {hd : List Nat} {ops : List (List Nat)} {l : Nat}
    {hs : List (Nat × List HintV)} {rest : List UInt8} {pc : Nat} {h : HintV} {rest2 : List UInt8} {n' : Nat}
    {st : MachineState} (hP : P213 k K m j hd ops l hs rest pc h rest2 st) (hn : hs.length = n' + 1)
    (hfull : lenAt st.data.dmem (lastV m st.data.dmem n') = capAt st.data.dmem (lastV m st.data.dmem n'))
    {ret : BitVec 64} {d1 : MachineData} (hm1 : Match (E213 m st.data n' ret) w213.S4 d1) :
    C4 m j hd ops l hs rest pc (h.w.getD 0 0) rest2 n' st d1 := by
  have hB := hP.bd
  have hk := hB.kept
  obtain ⟨cap, ptr, hvr, hS⟩ := hP.vec
  have hh := hP.hl.hints
  obtain ⟨hE, hle, -⟩ := last_g hS hh hn
  have hwf := E213_wf hpre hk hS hh hn ret
  have h6400 : word st.data.dmem (fa m 6400) = BitVec.ofNat 64 (n' + 1) := by
    have e := hh.len
    rw [len_fa, hn] at e
    apply BitVec.eq_of_toNat_eq
    rw [e, BitVec.toNat_ofNat]
    have hcap := hh.vec.capOk
    omega
  have h24 : word st.data.dmem (fa m 24) = ptrAt st.data.dmem (fa m 6384) := hP.p24.trans (ptr_fa 6384).symm
  have l1 : (E213 m st.data n' ret).load 0 6416 8 = BitVec.ofNat 64 (n' + 1) :=
    (ldW hpre hk _ _ (o := 6400) (by decide)).trans h6400
  have l2 : (E213 m st.data n' ret).load 0 40 8 = ptrAt st.data.dmem (fa m 6384) :=
    (ldW hpre hk _ _ (o := 24) (by decide)).trans h24
  ok_split f213c with csp crg cdi cww c32 c56 c96 cbx cbp c12 c13 c14 c15
  have hs01 : SameOutside st.data.dmem d1.dmem (FvPG.FW m lim213) := FvPG.fw_of hm1 hwf cww rfl (by decide) rfl
  have hk1 : Kept st.data.dmem d1.dmem := hm1.kept hwf
  have hsp1 : rspOf d1 = G m - 8#64 := (hm1.regs .rsp _ csp).trans ((E213_base _ _ _ _ 8).trans (by bv_omega))
  obtain ⟨hl1, hS1, h24'⟩ := hl_fw hpre hP.hl hS hs01 (by decide) hk1
  have hK := keepF_fw hpre hs01 (by decide) hk1
  have hp1 : ptrAt d1.dmem (fa m 6384) = ptrAt st.data.dmem (fa m 6384) := by
    rw [ptr_fa, ptr_fa]; exact hK.w6392
  have hlv1 : lastV m d1.dmem n' = lastV m st.data.dmem n' := by unfold lastV; rw [hp1]
  have hv := own_sub hE (o := 32 * n' + 8) (w := 24) (by dsimp only; omega) (by decide)
  rw [← lastV_eq] at hv
  have hhw : ∀ o, o + 8 ≤ 24 → word d1.dmem (lastV m st.data.dmem n' + BitVec.ofNat 64 o) =
      word st.data.dmem (lastV m st.data.dmem n' + BitVec.ofNat 64 o) := fun o ho =>
    wordN_congr fun i hi => hK.fr _ (by rw [← add_ofNat_add]; exact hv.2.2.1 _ (by omega))
  have hlen1 : lenAt d1.dmem (lastV m d1.dmem n') = lenAt st.data.dmem (lastV m st.data.dmem n') := by
    rw [hlv1]; unfold lenAt; rw [hhw 16 (by decide)]
  have hcap1 : capAt d1.dmem (lastV m d1.dmem n') = capAt st.data.dmem (lastV m st.data.dmem n') := by
    have e0 := hhw 0 (by decide)
    rw [BitVec.add_zero] at e0
    rw [hlv1]; unfold capAt; rw [e0]
  have hc32 : lenAt st.data.dmem (lastV m st.data.dmem n') < 2 ^ 32 := by
    have e := (hh.inner n' (by omega)).2
    have := len_le_tot hs n' (by omega)
    have ht := tot_pre hP.hl.run
    have hlt := hP.hl.lt
    obtain ⟨g1, hg1⟩ := FvPHd.hd_run hP.hl.run
    have h32 := FvPHd.getD_lt (FvPHd.wordsR_lt hg1) 2
    dsimp only at h32
    unfold lastV
    omega
  have hdi1 : reg d1 .rdi = lastV m d1.dmem n' := by
    rw [show reg d1 .rdi = _ from hm1.regs .rdi _ cdi, hlv1]
    show BinOp.apply .add .W64 (eR.eval (E213 m st.data n' ret)) (BitVec.ofNat 64 18446744073709551592) = _
    rw [eR_eval l1 l2]
    simp only [BinOp.apply, low_W64, ext_W64]
    unfold lastV vv
    rw [BitVec.add_assoc]
    congr 1
  have hlenW : word st.data.dmem (eAt (ptrAt st.data.dmem (fa m 6384)) n' + BitVec.ofNat 64 24) =
      BitVec.ofNat 64 (lenAt st.data.dmem (lastV m st.data.dmem n')) := by
    unfold lenAt lastV vv
    rw [← add_ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨em, -, -, -⟩ := el_ok hS hh hn
  have ew : wordN d1.dmem (fa m 16) 8 = (loadSym w213.S4.mem 0 32 8).eval (E213 m st.data n' ret) :=
    wN213 hm1 hwf rfl (by decide) (by decide)
  have e10 : wordN d1.dmem (fa m 80) 4 = (loadSym w213.S4.mem 0 96 4).eval (E213 m st.data n' ret) :=
    wN213 hm1 hwf rfl (by decide) (by decide)
  have e40 : wordN d1.dmem (fa m 40) 8 = (loadSym w213.S4.mem 0 56 8).eval (E213 m st.data n' ret) :=
    wN213 hm1 hwf rfl (by decide) (by decide)
  refine ⟨hs01, hk1, hsp1, hdi1, hm1.df, hl1, ⟨cap, ptr, hvr, hS1⟩, by rw [hlen1, hcap1]; exact hfull,
    by rw [hcap1, ← hfull]; exact hc32, by rw [h24', hK.w6392]; exact hP.p24,
    FvPG.RdAt.keep hpre hP.rd hs01 (by decide),
    by rw [show word d1.dmem (fa m 16) = _ from ew, c32]; rfl,
    by rw [show word d1.dmem (fa m 40) = _ from e40, c56]; rfl,
    (FvPG.fw_wordN hpre hs01 (ps := [(72, 76)]) (by decide) (List.mem_singleton_self _) (o := 56) (by decide)
      (by decide) (by decide)).trans hP.s56, ?_,
    (FvPG.fw_wordN hpre hs01 (ps := [(112, 116)]) (by decide) (List.mem_singleton_self _) (o := 96) (by decide)
      (by decide) (by decide)).trans hP.s96,
    hm1.regs .rbx _ cbx, ?_, hm1.regs .r12 _ c12, hm1.regs .r13 _ c13, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [e10, c96, tr, FvPG.ev_tr, BitVec.toNat_ofNat]
    have := hP.edi
    unfold lo32 at this
    show (reg st.data .rdi).toNat % 2 ^ 32 = pc % 2 ^ 64
    omega
  · unfold lo32
    rw [show reg d1 .rbp = _ from hm1.regs .rbp _ cbp, tr, FvPG.ev_tr]
    show (reg st.data .r10).toNat % 2 ^ 32 % 2 ^ 32 = _
    omega
  · rw [show reg d1 .r14 = _ from hm1.regs .r14 _ c14, hlen1]
    show (E213 m st.data n' ret).load 1 24 8 = _
    rw [show (E213 m st.data n' ret).load 1 24 8 =
      word st.data.dmem (eAt (ptrAt st.data.dmem (fa m 6384)) n' + BitVec.ofNat 64 24) from
      load_eq rfl em (by decide), hlenW]
  · rw [show reg d1 .r15 = _ from hm1.regs .r15 _ c15, eR_eval l1 l2, hp1]
    rfl

end

end

end X86.Pilot.FvPH
