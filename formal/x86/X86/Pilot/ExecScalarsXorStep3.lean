module

public import X86.Pilot.ExecScalarsXorStep1

/-!
# `cpu::execute::execute_scalars`: the `XOR` arm's `put`

`wX3` from the second read's return: the tag's test (`MUL`'s product) refuted by the tag 0, the XOR of the two words,
then `Mem::put(fp + c, va ^ vb)` by `PutSpec`.
-/

namespace X86.Pilot.ExecScalarsXorStep3

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsXorDefs X86.Pilot.ExecScalarsXor X86.Pilot.ExecScalarsHeadStep
open X86.Pilot.ExecScalarsXorKit X86.Pilot.ExecScalarsXorStep1 X86.Pilot.ExecScalarsPutLink
open X86.Code.F.Execute_execute_scalars

@[expose] public section

theorem xor64 (x y : BitVec 64) : BinOp.apply .xor .W64 x y = x ^^^ y := by
  simp only [BinOp.apply, low_W64, ext_W64]

variable [AllocModel] [XHost]

theorem x3 {S : Sem} (GR : GRep S) {k : Nat} (hp : Placed code k) (hput : PutSpec) {m : MachineData}
    {s : StW S.G} {st : MachineState} {ca cb cc : Nat} {m2 mw : MemW} {va vb : W2}
    (hX : XB GR k m s ca cb cc 0 m2 va vb st) (hpt : m2.putS cc (xorW va vb) = .ok mw) :
    Eventually stepX (XC GR k m s ca cb cc 0 mw) st := by
  have bd := hX.bd
  have hs := bd.stk
  have hc' : cc < 268435456 := hX.kp.c28
  have hF8 := f8_map hs bd
  let E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (k + 756)).toBitVec
  have hwf : E.WF := by env_with [hF8] []
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have h15 : CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (st.data.regs.get64 .r15) (st.data.regs.get64 .r15))
      (BitVec.ofNat 64 0) = true := by
    rw [tst8 _ _ hX.r15]
    rfl
  have hl16 : E.load 0 16 8 = BitVec.ofNat 64 cc := by
    rw [load_eq (r := 0) rfl hF8.1 (by decide), f8_at hs 8, hX.w8]
  have hm : Match E SF st.data := by
    match_with using [SF] [hrsp8] []
  walk_open hp wX3 hwf hX.pc hm [h15] [] as st1 hm1 hc1 hpc1
  rotate_left
  · exfalso
    have h : SBool.eval E (.cmp .eq .W8 (.bin .and .W8 (.reg .r15) (.reg .r15)) (.lit 0)) = false := hc1.1
    have e : SBool.eval E (.cmp .eq .W8 (.bin .and .W8 (.reg .r15) (.reg .r15)) (.lit 0)) =
      CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (st.data.regs.get64 .r15) (st.data.regs.get64 .r15))
        (BitVec.ofNat 64 0) := rfl
    rw [e, h15] at h
    exact absurd h (by decide)
  ok_split wX3_f0 with g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11
  have hf1 := frR hm1 hwf g3 (r := 0) rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hscr : SameOutside st.data.dmem st1.data.dmem (Scr m) := hf1.mono fun q hq => scr_of8 hs (by decide) hq
  obtain ⟨bF, dF⟩ := keep_scr (st' := frSt st st1.data) bd hX.dec hscr hk1 hm1.df rfl
  have hrsp1 : rspOf st1.data = F8 m := (reg_of hm1 g1).trans (ptr0 rfl)
  have hMC := memCallAt_of hs bF (d1 := st1.data) rfl rfl hrsp1
  have hkp : ∀ q ∈ [Reg64.r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    reg_of hm1 (beq_iff_eq.mp (List.all_eq_true.mp g11 q hq))
  have hrdi : st1.data.regs.get64 .rdi = at' (Fr m) 272 :=
    (reg_of hm1 g7).trans ((eval_ptr rfl 280).trans (f8_at hs 272))
  have hrsi : st1.data.regs.get64 .rsi = BitVec.ofNat 64 cc := by
    rw [reg_of hm1 g9]
    show UnOp.apply .trunc .W32 (E.load 0 16 8) = _
    rw [hl16, trunc_ofNat (by omega)]
  have hsi : (st1.data.regs.get64 .rsi).toNat = cc := by
    rw [hrsi, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (show cc < 2 ^ 64 by omega_only [hc'])
  have hvk : (st1.data.regs.get64 .rdx, st1.data.regs.get64 .rcx) = xorW va vb := by
    rw [reg_of hm1 g5, reg_of hm1 g6]
    show (BinOp.apply .xor .W64 (st.data.regs.get64 .rax) (st.data.regs.get64 .rbp),
      BinOp.apply .xor .W64 (st.data.regs.get64 .rdx) (st.data.regs.get64 .r13)) = _
    have e1 : st.data.regs.get64 .rax = vb.1 := hX.rax
    have e2 : st.data.regs.get64 .rbp = va.1 := hX.rbp
    have e3 : st.data.regs.get64 .rdx = vb.2 := hX.rdx
    have e4 : st.data.regs.get64 .r13 = va.2 := hX.r13
    rw [e1, e2, e3, e4, xor64, xor64, BitVec.xor_comm vb.1, BitVec.xor_comm vb.2]
    rfl
  have hmem : memOf st1.data.dmem (at' (Fr m) 272) = m2 := dF.1
  have hpo := putS_ok hpt
  have hPre : PutPre st1.data := by
    refine ⟨by rw [reg, hrdi]; exact hMC, by rw [reg, hsi]; omega, ?_⟩
    rw [reg, reg, reg, reg, hrdi, hsi, hvk, hmem, hpo.1]
    simp
  refine call_leaf hpc1 hput hPre fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨hrax2, he⟩ := hq.1 mw (by rw [reg, reg, reg, reg, hrdi, hsi, hvk, hmem]; exact hpo.2)
  rw [reg, hrdi, win_eq hs hrsp1] at he
  obtain ⟨hcs, hdf2⟩ := hq.2
  have hrsp2 : rspOf st2.data = Fr m := hsp2.trans (by rw [hrsp1]; exact f8_add hs)
  obtain ⟨b2, d2⟩ := ret_body bF dF he (fun _ h => .inr h) hdf2 hrsp2
  have both : ∀ o' n', o' + n' ≤ 1744 → (o' + n' ≤ 272 ∨ 416 ≤ o') →
      offL [(0, 0, 8), (0, 424, 432)] o' n' = true →
      Agree st.data.dmem st2.data.dmem (at' (Fr m) o') n' := fun o' n' h0 h1 h2 =>
    agree_trans (walk_agree hs hf1 h0 h2) (fr_call bF he h0 h1 fun i hi => winM_fr hs h0 hi)
  have kp := hX.kp
  refine ⟨hpc2, b2, d2, ⟨?_, ?_, ?_, ⟨?_, ?_⟩, kp.ok, kp.a28, kp.b28, kp.c28, kp.pc1⟩, hrax2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [reg, hcs .r14 rfl, hkp .r14 (by simp)]
    exact kp.r14
  · rw [(both 48 8 (by decide) (.inl (by decide)) (by decide)).wd (by decide)]
    exact kp.w48
  · unfold u32
    rw [(both 60 4 (by decide) (.inl (by decide)) (by decide)).wdN (by decide)]
    exact kp.w60
  · exact ((both 424 8 (by decide) (.inr (by decide)) (by decide)).wd (by decide)).trans kp.sv.1
  · exact ((both 504 8 (by decide) (.inr (by decide)) (by decide)).wd (by decide)).trans kp.sv.2
  · rw [reg, hcs .rbp rfl]
    exact (reg_of hm1 g8).trans ((eval_ptr rfl 280).trans (f8_at hs 272))
  · rw [reg, hcs .r12 rfl, reg_of hm1 g10]
    exact hl16
  · rw [reg, hcs .r15 rfl, hkp .r15 (by simp)]
    exact hX.r15
  · rw [(both 16 8 (by decide) (.inl (by decide)) (by decide)).wd (by decide)]
    exact hX.w16
  · have ha := fr_call bF he (o := 416) (n := 8) (by decide) (.inr (by decide)) fun i hi => winM_fr hs (by decide) hi
    rw [ha.wd (by decide)]
    show word st1.data.dmem (at' (Fr m) 416) = _
    rw [← f8_at hs 416, Match.word hm1 hwf (r := 0) (sz := 1752) (by rw [g2]; rfl) rfl (by decide), g4]
    exact hX.r12

end

end X86.Pilot.ExecScalarsXorStep3
