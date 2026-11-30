module

public import X86.Pilot.FvPHC3

/-!
# `leanvm_fv_prove`'s guest: a new group's block (264 to 274)

`C264`: at `w264`'s `malloc(40)` from the point `st` at 264 (the record's registers saved at 16, 24, 40, 80 of the
frame and moved to callee-saved ones). `A274`: back from `malloc`, the block at RAX pending with the loop's blocks.
`c264_of`, `post274`, `s264`.
-/

namespace X86.Pilot.FvPH

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.DropCoord (bufB szOf)
open X86.Pilot.NodeAggModel X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn
open X86.Pilot.FvPG (FW)
open X86.Pilot.FvPGOpWalks (tr)
open X86.Pilot.FvPHCWalks
open X86.Code.F.Leanvm_fv_prove (code jumps)

@[expose] public section

/-- `w264`'s writes before the call, region 0. -/
def lim264 : List (Nat × Nat × Nat) := [(0, 8, 16), (0, 32, 40), (0, 40, 48), (0, 56, 64), (0, 96, 100)]

section
variable [XHost] [AllocModel] (k K : Nat) (m : MachineData)

/-- **At `w264`'s call** from the point `st` at 264, the record's tag `t`. -/
structure C264 (j : Nat) (hd : List Nat) (ops : List (List Nat)) (l : Nat) (hs : List (Nat × List HintV))
    (rest : List UInt8) (pc t : Nat) (rest2 : List UInt8) (st : MachineState) (d1 : MachineData) : Prop where
  fw : SameOutside st.data.dmem d1.dmem (FW m lim264)
  kp : Kept st.data.dmem d1.dmem
  sp : rspOf d1 = G m - 8#64
  df : d1.df = st.data.df
  hl : HL m j hd ops l hs rest d1.dmem
  vec : ∃ cap ptr, VR st.data t cap ptr ∧ HS m d1.dmem (vb st.data.dmem cap ptr)
  rd : RdAt m d1.dmem rest2
  w16 : word d1.dmem (fa m 16) = reg st.data .rbx
  w24 : word d1.dmem (fa m 24) = reg st.data .r11
  w40 : word d1.dmem (fa m 40) = reg st.data .r8
  w56 : wordN d1.dmem (fa m 56) 4 = BitVec.ofNat 64 j
  w80 : wordN d1.dmem (fa m 80) 4 = BitVec.ofNat 64 pc
  w96 : wordN d1.dmem (fa m 96) 4 = BitVec.ofNat 64 t
  rdi : reg d1 .rdi = BitVec.ofNat 64 40
  rbx : reg d1 .rbx = reg st.data .r9
  r12 : reg d1 .r12 = reg st.data .r13
  r13 : lo32 (reg d1 .r13) = lo32 (reg st.data .r10)
  rbp : reg d1 .rbp = BitVec.ofNat 64 hs.length
  r15 : reg d1 .r15 = BitVec.ofNat 64 (32 * hs.length)

/-- **Back from `malloc`** at 274, from the registers `d0` at 264: the block at RAX pending with the loop's blocks. -/
structure A274 (j : Nat) (hd : List Nat) (ops : List (List Nat)) (l : Nat) (hs : List (Nat × List HintV))
    (rest : List UInt8) (pc : Nat) (h : HintV) (rest2 : List UInt8) (d0 : MachineData) (st : MachineState) :
    Prop where
  pc' : st.pc = Host.addrOf (k + 274)
  bd : Body K m st
  hl : HL m j hd ops l hs rest st.data.dmem
  step : (hStep (hd.getD 1 0) l hs).run rest = some ((pc, pushHint hs pc h), rest2)
  rd : RdAt m st.data.dmem rest2
  s56 : wordN st.data.dmem (fa m 56) 4 = BitVec.ofNat 64 j
  s96 : wordN st.data.dmem (fa m 96) 4 = BitVec.ofNat 64 (h.w.getD 0 0)
  t16 : h.w.getD 0 0 < 16
  nw : ∀ hne : hs ≠ [], (hs.getLast hne).1 ≠ pc
  vec : ∃ cap ptr, VR d0 (h.w.getD 0 0) cap ptr ∧
    HS m st.data.dmem (vb st.data.dmem cap ptr ++ [(reg st.data .rax, 40)])
  s16 : word st.data.dmem (fa m 16) = reg d0 .rbx
  s24 : word st.data.dmem (fa m 24) = reg d0 .r11
  s40 : word st.data.dmem (fa m 40) = reg d0 .r8
  s80 : wordN st.data.dmem (fa m 80) 4 = BitVec.ofNat 64 pc
  rbx : reg st.data .rbx = reg d0 .r9
  r12 : reg st.data .r12 = reg d0 .r13
  r13 : lo32 (reg st.data .r13) = lo32 (reg d0 .r10)
  rbp : reg st.data .rbp = BitVec.ofNat 64 hs.length
  r15 : reg st.data .r15 = BitVec.ofNat 64 (32 * hs.length)
  pc32 : pc < 2 ^ 32
  rcd : RecOk st.data.dmem (rvOf m st.data.dmem d0 (h.w.getD 0 0)) h

end

section
variable [XHost] [AllocModel] {k K Kn Kc : Nat} {M : Ms} {m : MachineData}

/-- **The call point's facts** from `w264`'s call leaf. -/
theorem c264_of (hpre : Pre K Kn M m) {j : Nat} {hd : List Nat} {ops : List (List Nat)} {l : Nat}
    {hs : List (Nat × List HintV)} {rest : List UInt8} {pc : Nat} {h : HintV} {rest2 : List UInt8}
    {st : MachineState} (hA : A264 k K m j hd ops l hs rest pc h rest2 st) {ret : BitVec 64} {d1 : MachineData}
    (hm1 : Match (E m st.data ret) w264.S0 d1) : C264 m j hd ops l hs rest pc (h.w.getD 0 0) rest2 st d1 := by
  have hP := hA.p
  have hk := hP.bd.kept
  have hwf := E_wf hpre hk ret
  obtain ⟨cap, ptr, hvr, hS⟩ := hP.vec
  ok_split f264c with sp rg di kp ww l32 l40 l56 l96 bx r12 r13
  have hs01 : SameOutside st.data.dmem d1.dmem (FW m lim264) := FvPG.fw_of hm1 hwf ww rfl (by decide) rfl
  have hk1 : Kept st.data.dmem d1.dmem := hm1.kept hwf
  obtain ⟨hl1, hS1⟩ := hl_fw2 hpre hP.hl hS hs01 (by decide) hk1
  have wn : ∀ o o' n, o + 16 = o' → o' + n ≤ 19680 → n ≤ 8 →
      wordN d1.dmem (fa m o) n = (loadSym w264.S0.mem 0 o' n).eval (E m st.data ret) := fun o o' n he ho hn => by
    rw [← FvPOut.fa_ptr, he]; exact FvPG.wN_of hm1 hwf rfl ho hn
  have kr : ∀ r ∈ [Reg64.rbp, .r15], reg d1 r = reg st.data r := fun r hr => FvPG.keepR_reg hm1 kp hr
  refine ⟨hs01, hk1, (hm1.regs .rsp _ sp).trans ((E_base _ _ _ 8).trans (by bv_omega)), hm1.df, hl1,
    ⟨cap, ptr, hvr, hS1⟩, FvPG.RdAt.keep hpre hP.rd hs01 (by decide),
    by rw [show word d1.dmem (fa m 16) = _ from wn 16 32 8 rfl (by decide) (by decide), l32]; rfl,
    by rw [show word d1.dmem (fa m 24) = _ from wn 24 40 8 rfl (by decide) (by decide), l40]; rfl,
    by rw [show word d1.dmem (fa m 40) = _ from wn 40 56 8 rfl (by decide) (by decide), l56]; rfl,
    (FvPG.fw_wordN hpre hs01 (ps := [(72, 76)]) (by decide) (List.mem_singleton_self _) (o := 56) (by decide)
      (by decide) (by decide)).trans hP.s56, ?_,
    (FvPG.fw_wordN hpre hs01 (ps := [(112, 116)]) (by decide) (List.mem_singleton_self _) (o := 96) (by decide)
      (by decide) (by decide)).trans hP.s96,
    hm1.regs .rdi _ di, hm1.regs .rbx _ bx, hm1.regs .r12 _ r12, ?_,
    (kr .rbp (.head _)).trans hA.rbp, (kr .r15 (.tail _ (.head _))).trans hA.r15⟩
  · apply BitVec.eq_of_toNat_eq
    rw [wn 80 96 4 rfl (by decide) (by decide), l96, tr, FvPG.ev_tr, BitVec.toNat_ofNat]
    have := hP.edi
    unfold lo32 at this
    dsimp only at this
    show (reg st.data .rdi).toNat % 2 ^ 32 = pc % 2 ^ 64
    omega
  · unfold lo32
    rw [show reg d1 .r13 = _ from hm1.regs .r13 _ r13, tr, FvPG.ev_tr]
    show (reg st.data .r10).toNat % 2 ^ 32 % 2 ^ 32 = _
    omega

end

end

end X86.Pilot.FvPH
