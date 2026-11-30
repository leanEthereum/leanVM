module

public import X86.Pilot.ExecScalarsMulStep1
public import X86.Pilot.ExecScalarsFetchEnv

/-!
# `cpu::execute::execute_scalars`: the `MUL` arm's product

`wM3` from the second read's return (431): `XOR`'s path refuted by the tag 1, then `field::mul` of the two words by
its contract, `G_SPILL` from `JtOk` (data memory at the entry, kept outside the window): to `MQ`.
-/

namespace X86.Pilot.ExecScalarsMulStep3

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsXorDefs X86.Pilot.ExecScalarsXor X86.Pilot.ExecScalarsHeadStep
open X86.Pilot.ExecScalarsXorKit X86.Pilot.ExecScalarsMulDefs X86.Pilot.ExecScalarsLiveKit X86.Model
open X86.Code.F.Execute_execute_scalars

@[expose] public section

variable [AllocModel] [XHost]

theorem m3 {S : Sem} (GR : GRep S) {k : Nat} (hp : Placed code k) (hfm : FMulSpec) {m : MachineData}
    {s : StW S.G} {st : MachineState} {ca cb cc : Nat} {m2 : MemW} {va vb : W2} (hj : JtOk m)
    (hX : XB GR k m s ca cb cc 1 m2 va vb st) :
    Eventually stepX (MQ GR k m s ca cb cc m2 (mulW va vb)) st := by
  have bd := hX.bd
  have hs := bd.stk
  have hF8 := f8_map hs bd
  let E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (k + 439)).toBitVec
  have hwf : E.WF := by env_with [hF8] []
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have h15 : CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (st.data.regs.get64 .r15) (st.data.regs.get64 .r15))
      (BitVec.ofNat 64 0) = false := by
    rw [tst8 _ _ hX.r15]
    rfl
  have hm : Match E SF st.data := by
    match_with using [SF] [hrsp8] []
  walk_open hp wM3 hwf hX.pc hm [h15] [] as st1 hm1 hc1 hpc1
  · exfalso
    have h : SBool.eval E (.cmp .eq .W8 (.bin .and .W8 (.reg .r15) (.reg .r15)) (.lit 0)) = true := hc1.1
    have e : SBool.eval E (.cmp .eq .W8 (.bin .and .W8 (.reg .r15) (.reg .r15)) (.lit 0)) =
      CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (st.data.regs.get64 .r15) (st.data.regs.get64 .r15))
        (BitVec.ofNat 64 0) := rfl
    rw [e, h15] at h
    exact absurd h (by decide)
  ok_split wM3_f1 with g1 g2 g3 g4 g5 g6 g7 g8 g9
  have hf1 := frR hm1 hwf g3 (r := 0) rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hscr : SameOutside st.data.dmem st1.data.dmem (Scr m) := hf1.mono fun q hq => scr_of8 hs (by decide) hq
  obtain ⟨bF, -⟩ := keep_scr (st' := frSt st st1.data) bd hX.dec hscr hk1 hm1.df rfl
  have hrsp1 : rspOf st1.data = F8 m := (reg_of hm1 g1).trans (ptr0 rfl)
  have hkp : ∀ q ∈ [Reg64.r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    reg_of hm1 (beq_iff_eq.mp (List.all_eq_true.mp g9 q hq))
  have aT : Agree m.dmem st1.data.dmem mulT 16 := ExecScalarsFetch.agree_m bF hj.mul hj.mulNw hj.mulW hj.mulG
  have e3 := f8_nat hs
  have e2 := wn_nat hs
  have hsp := hs.sp
  have hc : cStk = 4096 := rfl
  have hFn := hF8.2
  unfold NoWrap at hFn
  have hPre : FieldMul.Pre st1.data := by
    refine ⟨Agree.mapped aT hj.mul, hj.mulNw, hj.mulAl, ?_, ?_, ?_⟩
    · rw [hrsp1]
      exact (hF8.1.mono (by decide)).of_kept hk1
    · rw [hrsp1]
      unfold NoWrap
      omega
    · rw [hrsp1]
      exact ExecScalarsFetch.apart_sub hj.mulW (Nat.le_refl _) (Nat.le_refl _) (by omega_only [e3, e2, hsp, hc])
        (by unfold nWn; omega_only [e3, e2, hsp, hc])
  refine call_leaf hpc1 hfm hPre fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨hrax2, hrdx2, hd2, hcs, -, hdf2⟩ := hq
  have hscr2 : SameOutside st.data.dmem st2.data.dmem (Scr m) := fun q hq => by rw [hd2]; exact hscr q hq
  have hk2 : Kept st.data.dmem st2.data.dmem := fun q h => by rw [hd2]; exact hk1 q h
  have hrsp2 : rspOf st2.data = rspOf st.data := by
    rw [hsp2, hrsp1, f8_add hs]
    exact bd.rsp.symm
  obtain ⟨b2, d2⟩ := keep_scr bd hX.dec hscr2 hk2 (hdf2.trans hm1.df) hrsp2
  have wa : ∀ o n, o + n ≤ 1744 → offL [(0, 0, 8), (0, 424, 432)] o n = true →
      Agree st.data.dmem st2.data.dmem (at' (Fr m) o) n := fun o n h0 h1 i hi => by
    rw [hd2]
    exact walk_agree hs hf1 h0 h1 i hi
  have hg : word128 st1.data.dmem FieldMul.tableAddr = gSpillW := by
    rw [← hj.mulB]
    show word st1.data.dmem (mulT + BitVec.ofNat 64 8) ++ word st1.data.dmem mulT =
      word m.dmem (mulT + BitVec.ofNat 64 8) ++ word m.dmem mulT
    have h8 := (aT.sub (o := 8) (k := 8) (by decide)).wd (by decide)
    unfold at' at h8
    rw [aT.wd (by decide), h8]
  have hab : FieldMul.prod st1.data = mulF128 gSpillW (pair va.2 va.1) (pair vb.2 vb.1) := by
    unfold FieldMul.prod FieldMul.a FieldMul.b
    rw [hg, reg, reg, reg, reg, reg_of hm1 g5, reg_of hm1 g6, reg_of hm1 g7, reg_of hm1 g8]
    show mulF128 gSpillW (pair (st.data.regs.get64 .r13) (st.data.regs.get64 .rbp))
      (pair (st.data.regs.get64 .rdx) (st.data.regs.get64 .rax)) = _
    have e1 : st.data.regs.get64 .rax = vb.1 := hX.rax
    have e2 : st.data.regs.get64 .rbp = va.1 := hX.rbp
    have e3 : st.data.regs.get64 .rdx = vb.2 := hX.rdx
    have e4 : st.data.regs.get64 .r13 = va.2 := hX.r13
    rw [e1, e2, e3, e4]
  have kp := hX.kp
  refine ⟨hpc2, b2, d2, ⟨?_, ?_, ?_, ⟨?_, ?_⟩, kp.ok, kp.a28, kp.b28, kp.c28, kp.pc1⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [reg, hcs .r14 rfl, hkp .r14 (by simp)]
    exact kp.r14
  · rw [(wa 48 8 (by decide) (by decide)).wd (by decide)]
    exact kp.w48
  · unfold u32
    rw [(wa 60 4 (by decide) (by decide)).wdN (by decide)]
    exact kp.w60
  · exact ((wa 424 8 (by decide) (by decide)).wd (by decide)).trans kp.sv.1
  · exact ((wa 504 8 (by decide) (by decide)).wd (by decide)).trans kp.sv.2
  · rw [hrax2, hab]
    rfl
  · rw [hrdx2, hab]
    rfl
  · rw [reg, hcs .r15 rfl, hkp .r15 (by simp)]
    exact hX.r15
  · rw [(wa 16 8 (by decide) (by decide)).wd (by decide)]
    exact hX.w16
  · rw [(wa 8 8 (by decide) (by decide)).wd (by decide)]
    exact hX.w8
  · rw [hd2, ← f8_at hs 416, Match.word hm1 hwf (r := 0) (sz := 1752) (by rw [g2]; rfl) rfl (by decide), g4]
    exact hX.r12

end

end X86.Pilot.ExecScalarsMulStep3
