module

public import X86.Pilot.FvPHG1
public import X86.Pilot.FvPHSWalks2

/-!
# `leanvm_fv_prove`'s guest: back from `grow_one` on the last group's vector (239 to 250)

`G239`: back from `grow_one` at 239, the push point's facts with the last group's buffer moved (room now), the
record's registers saved at 16, 40 and 80 of the frame and in callee-saved registers (from the push point's `d0`).
`s239`: `w239`'s restores, to `A250`.
-/

namespace X86.Pilot.FvPH

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.Drop4 (eAt vv rAt)
open X86.Pilot.NodeAggModel X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn
open X86.Pilot.FvPHSWalks
open X86.Pilot.FvPGOpWalks (tr)
open X86.Code.F.Leanvm_fv_prove (code jumps)

@[expose] public section

/-- `VR` through the low halves of the registers it reads. -/
theorem VR.congr32 {d d1 : MachineData} {t : Nat} {cap ptr : BitVec 64} (h9 : lo32 (reg d1 .r9) = lo32 (reg d .r9))
    (h10 : lo32 (reg d1 .r10) = lo32 (reg d .r10)) (h11 : lo32 (reg d1 .r11) = lo32 (reg d .r11))
    (h13 : lo32 (reg d1 .r13) = lo32 (reg d .r13)) (hbx : reg d1 .rbx = reg d .rbx) (hv : VR d t cap ptr) :
    VR d1 t cap ptr := by
  unfold VR at hv ⊢
  rw [h9, h10, h11, h13, hbx]
  exact hv

section
variable [XHost] [AllocModel] (k K : Nat) (m : MachineData)

/-- **Back from `grow_one`** at 239 (`n' + 1` groups), from the push point's registers `d0`. -/
structure G239 (j : Nat) (hd : List Nat) (ops : List (List Nat)) (l : Nat) (hs : List (Nat × List HintV))
    (rest : List UInt8) (pc : Nat) (h : HintV) (rest2 : List UInt8) (n' : Nat) (d0 : MachineData) (st : MachineState) :
    Prop where
  pc' : st.pc = Host.addrOf (k + 239)
  bd : Body K m st
  hl : HL m j hd ops l hs rest st.data.dmem
  step : (hStep (hd.getD 1 0) l hs).run rest = some ((pc, pushHint hs pc h), rest2)
  rd : RdAt m st.data.dmem rest2
  p24 : word st.data.dmem (fa m 24) = word st.data.dmem (fa m 6392)
  s56 : wordN st.data.dmem (fa m 56) 4 = BitVec.ofNat 64 j
  s96 : wordN st.data.dmem (fa m 96) 4 = BitVec.ofNat 64 (h.w.getD 0 0)
  t16 : h.w.getD 0 0 < 16
  hn : hs.length = n' + 1
  hpc : (hs.getLast (List.ne_nil_of_length_eq_add_one hn)).1 = pc
  room : lenAt st.data.dmem (lastV m st.data.dmem n') < capAt st.data.dmem (lastV m st.data.dmem n')
  vec : ∃ cap ptr, VR d0 (h.w.getD 0 0) cap ptr ∧ HS m st.data.dmem (vb st.data.dmem cap ptr)
  s16 : word st.data.dmem (fa m 16) = reg d0 .rbx
  s40 : word st.data.dmem (fa m 40) = reg d0 .r13
  s80 : wordN st.data.dmem (fa m 80) 4 = BitVec.ofNat 64 pc
  rbx : reg st.data .rbx = reg d0 .r9
  rbp : lo32 (reg st.data .rbp) = lo32 (reg d0 .r10)
  r12 : reg st.data .r12 = reg d0 .r8
  r13 : reg st.data .r13 = reg d0 .r11
  r14 : reg st.data .r14 = BitVec.ofNat 64 (lenAt st.data.dmem (lastV m st.data.dmem n'))
  r15 : reg st.data .r15 = eAt (ptrAt st.data.dmem (fa m 6384)) n' + BitVec.ofNat 64 32
  rcd : RecOk st.data.dmem (rvOf m st.data.dmem d0 (h.w.getD 0 0)) h

end

section
variable [XHost] [AllocModel] {k K Kn : Nat} {M : Ms} {m : MachineData}

/-- **The restores** (239 to 250). -/
theorem s239 (hp : Placed code k) (hpre : Pre K Kn M m) {j : Nat} {hd : List Nat} {ops : List (List Nat)} {l : Nat}
    {hs : List (Nat × List HintV)} {rest : List UInt8} {pc : Nat} {h : HintV} {rest2 : List UInt8} {n' : Nat}
    {d0 : MachineData} {st : MachineState} (hG : G239 k K m j hd ops l hs rest pc h rest2 n' d0 st) :
    Eventually stepX (A250 k K m j hd ops l hs rest pc h rest2 n') st := by
  have hB := hG.bd
  have hk := hB.kept
  obtain ⟨cap, ptr, hvr, hS⟩ := hG.vec
  have hh := hG.hl.hints
  have hn := hG.hn
  obtain ⟨em, -, -, -⟩ := el_ok hS hh hn
  have hwf := E213_wf hpre hk hS hh hn 0
  have hm : Match (E213 m st.data n' 0) S239 st.data := by
    have h0 : Match (E213 m st.data n' 0) (init [19680, 32] [(.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hB.rsp.trans ((BitVec.sub_add_cancel _ _).symm.trans
        (E213_base m st.data n' 0 16).symm), trivial⟩ trivial trivial trivial
    refine h0.withAlias ?_
    show reg st.data .r15 = eAt (ptrAt st.data.dmem (fa m 6384)) n' + BitVec.ofInt 64 32
    rw [hG.r15]
    rfl
  have L8 : ∀ o, o + 8 ≤ 32 → (E213 m st.data n' 0).load 1 o 8 =
      word st.data.dmem (eAt (ptrAt st.data.dmem (fa m 6384)) n' + BitVec.ofNat 64 o) :=
    fun o hw => load_eq rfl em hw
  have hpc32 : pc < 2 ^ 32 := by
    have := hh.pcLt n' (by omega)
    have hlast : hs[n']'(by omega) = hs.getLast (List.ne_nil_of_length_eq_add_one hn) := by
      rw [List.getLast_eq_getElem]; simp [hn]
    rw [hlast, hG.hpc] at this
    exact this
  ok_split f239 with sp mm rg kp ax cx dx di bx r8 r9 r10 r11 r13
  refine walk_then hp w239 hwf (by walk_ret) hG.pc' hm ⟨fun st1 hh1 => ?_, trivial⟩
  obtain ⟨hm1, -, hpc1⟩ := hh1
  have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mm
  have hsp1 : rspOf st1.data = G m := (hm1.regs .rsp _ sp).trans ((E213_base _ _ _ _ 16).trans (by bv_omega))
  have kr : ∀ r ∈ [Reg64.r14, .r15], reg st1.data r = reg st.data r := fun r hr => FvPG.keepR_reg hm1 kp hr
  have lw : ∀ o, o + 24 ≤ 19680 → (Sym.load 0 (o + 16) 8).eval (E213 m st.data n' 0) = word st.data.dmem (fa m o) :=
    fun o ho => ldW hpre hk _ _ ho
  have ln : ∀ o, o + 20 ≤ 19680 → (Sym.load 0 (o + 16) 4).eval (E213 m st.data n' 0) = wordN st.data.dmem (fa m o) 4 :=
    fun o ho => ldN hpre hk _ _ (by omega)
  have e9 : reg st1.data .r9 = reg d0 .r9 := (hm1.regs .r9 _ r9).trans hG.rbx
  have e10 : lo32 (reg st1.data .r10) = lo32 (reg d0 .r10) := by
    rw [show reg st1.data .r10 = _ from hm1.regs .r10 _ r10, ← hG.rbp]
    unfold lo32
    rw [tr, FvPG.ev_tr]
    show (reg st.data .rbp).toNat % 2 ^ 32 % 2 ^ 32 = _
    omega
  have e11 : reg st1.data .r11 = reg d0 .r11 := (hm1.regs .r11 _ r11).trans hG.r13
  have e13 : reg st1.data .r13 = reg d0 .r13 := (hm1.regs .r13 _ r13).trans ((lw 40 (by decide)).trans hG.s40)
  have ebx : reg st1.data .rbx = reg d0 .rbx := (hm1.regs .rbx _ bx).trans ((lw 16 (by decide)).trans hG.s16)
  have hL := hG.room
  refine .done _ ⟨hpc1, FvPG.body_same hB st1.pc hd1 hsp1 hm1.df, by rw [hd1]; exact hG.hl, hG.step,
    by rw [hd1]; exact hG.rd, by rw [hd1]; exact hG.p24, ?_, by rw [hd1]; exact hG.s56, hG.t16,
    ⟨cap, ptr, VR.congr32 (by rw [e9]) e10 (by rw [e11]) (by rw [e13]) ebx hvr, by rw [hd1]; exact hS⟩, hn,
    hG.hpc, by rw [hd1]; exact hG.room, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show reg st1.data .rdi = _ from hm1.regs .rdi _ di, ln 80 (by decide), hG.s80]
    unfold lo32
    rw [BitVec.toNat_ofNat]
    omega
  · rw [show reg st1.data .rax = _ from hm1.regs .rax _ ax, hd1]
    show (E213 m st.data n' 0).load 1 16 8 = _
    rw [L8 16 (by decide)]
    show _ = word st.data.dmem (vv (eAt (ptrAt st.data.dmem (fa m 6384)) n') + BitVec.ofNat 64 8)
    have e16 : ∀ x : BitVec 64, x + BitVec.ofNat 64 16 = x + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 :=
      fun x => add_ofNat_add x 8 8
    unfold vv
    rw [e16]
  · rw [show reg st1.data .rcx = _ from hm1.regs .rcx _ cx, hd1]
    show BinOp.apply .add .W64 (reg st.data .r14) (BinOp.apply .mul .W64 (reg st.data .r14) (BitVec.ofNat 64 4)) = _
    rw [hG.r14]
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits]
    omega
  · rw [kr .r14 (.head _), hd1]; exact hG.r14
  · rw [kr .r15 (.tail _ (.head _)), hd1]; exact hG.r15
  · rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ dx]
    exact (ln 96 (by decide)).trans hG.s96
  · have e8 : reg st1.data .r8 = reg d0 .r8 := (hm1.regs .r8 _ r8).trans hG.r12
    have e : rvOf m st1.data.dmem st1.data (h.w.getD 0 0) = rvOf m st.data.dmem d0 (h.w.getD 0 0) :=
      rvOf_congr (by rw [hd1]) (by rw [hd1]) (by rw [e8]) (by rw [e9]) e10 (by rw [e11]) (by rw [e13]) ebx
    rw [e, hd1]
    exact hG.rcd

end

end

end X86.Pilot.FvPH
