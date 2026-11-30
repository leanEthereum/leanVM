module

public import X86.Pilot.ExecScalarsJumpStep1

/-!
# `cpu::execute::execute_scalars`: the `JUMP` arm's second and third reads

`wJ2` from the first read's return: `NotInK` (1007) refuted by the word's high half zero, its low half in RBP, then
`Mem::read(fp + d)`. `wJ3` from the second's: 1012 refuted likewise, its low half at frame word 8, then
`Mem::read(fp + f)`.
-/

namespace X86.Pilot.ExecScalarsJumpStep2

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsXorDefs X86.Pilot.ExecScalarsXor X86.Pilot.ExecScalarsHeadStep
open X86.Pilot.ExecScalarsXorKit X86.Pilot.ExecScalarsRead X86.Pilot.ExecScalarsXorStep1
open X86.Pilot.ExecScalarsJumpDefs X86.Pilot.ExecScalarsJumpCuts
open X86.Code.F.Execute_execute_scalars

@[expose] public section

variable [AllocModel] [XHost]

theorem j2 {S : Sem} (GR : GRep S) {k : Nat} (hp : Placed code k) (hrd : ReadSpec) {m : MachineData}
    {s : StW S.G} {st : MachineState} {ca cb cc : Nat} {m1 : MemW} {va : W2}
    (hX : JA GR k m s ca cb cc m1 va st) (hz : va.2 = 0) (hfit : UFit st.data.dmem (Fr m)) :
    Eventually stepX (JB GR k m s ca cb cc (m1.read cb).2 va (m1.read cb).1) st := by
  have bd := hX.bd
  have hs := bd.stk
  have hb' : cb < 268435456 := hX.kp.b28
  have hF8 := f8_map hs bd
  let E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (k + 682)).toBitVec
  have hwf : E.WF := by env_with [hF8] []
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hm : Match E SF st.data := by
    match_with using [SF] [hrsp8] []
  have hrdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 0 := hX.rdx.trans hz
  walk_open hp wJ2 hwf hX.pc hm [hrdx] [] as st1 hm1 hc1 hpc1
  · exfalso
    have h := hc1.1
    have hEr : E.regs .rdx = BitVec.ofNat 64 0 := hrdx
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, hEr] at h
    first | done | exact absurd h (by decide)
  ok_split wJ2_f1 with g1 g2 g3 g4 g5 g6 g7
  have hf1 := frR hm1 hwf g3 (r := 0) rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hscr : SameOutside st.data.dmem st1.data.dmem (Scr m) := hf1.mono fun q hq => scr_of8 hs (by decide) hq
  obtain ⟨bF, dF⟩ := keep_scr (st' := frSt st st1.data) bd hX.dec hscr hk1 hm1.df rfl
  have hrsp1 : rspOf st1.data = F8 m := (reg_of hm1 g1).trans (ptr0 rfl)
  have hMC := memCallAt_of hs bF (d1 := st1.data) rfl rfl hrsp1
  have hkp : ∀ q ∈ [Reg64.rbx, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => reg_of hm1 (beq_iff_eq.mp (List.all_eq_true.mp g7 q hq))
  have hrdi : st1.data.regs.get64 .rdi = at' (Fr m) 272 := (reg_of hm1 g5).trans hX.rbx
  have hrsi : st1.data.regs.get64 .rsi = BitVec.ofNat 64 cb := by
    rw [reg_of hm1 g4]
    show UnOp.apply .trunc .W32 (st.data.regs.get64 .r12) = _
    have h12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 cb := hX.r12
    rw [h12, trunc_ofNat (by omega)]
  have hsi : (st1.data.regs.get64 .rsi).toNat = cb := by
    rw [hrsi, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (show cb < 2 ^ 64 by omega_only [hb'])
  have hmem : memOf st1.data.dmem (at' (Fr m) 272) = m1 := dF.1
  have hfit1 : UFit st1.data.dmem (Fr m) :=
    ufit_congr (walk_agree hs hf1 (by decide) (by decide)) (walk_agree hs hf1 (by decide) (by decide)) hfit
  have hPre : ReadPre st1.data := by
    refine ⟨by rw [reg, hrdi]; exact hMC, by rw [reg, hsi]; omega, ?_⟩
    rw [reg, hrdi]
    exact hfit1
  refine call_leaf hpc1 hrd hPre fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨hrax2, hrdx2, he, hcs, hdf2⟩ := hq
  simp only [reg] at hrax2 hrdx2 he
  rw [hrdi, hsi, hmem] at hrax2 hrdx2 he
  rw [win_eq hs hrsp1] at he
  have hrsp2 : rspOf st2.data = Fr m := hsp2.trans (by rw [hrsp1]; exact f8_add hs)
  obtain ⟨b2, d2⟩ := ret_body bF dF he (fun _ h => .inr h) hdf2 hrsp2
  have both : ∀ o' n', o' + n' ≤ 1744 → (o' + n' ≤ 272 ∨ 416 ≤ o') → offL [(0, 0, 8)] o' n' = true →
      Agree st.data.dmem st2.data.dmem (at' (Fr m) o') n' := fun o' n' h0 h1 h2 =>
    agree_trans (walk_agree hs hf1 h0 h2) (fr_call bF he h0 h1 fun i hi => winM_fr hs h0 hi)
  have kp := hX.kp
  refine ⟨hpc2, b2, d2, ⟨?_, ?_, ?_, ⟨?_, ?_⟩, kp.ok, kp.a28, kp.b28, kp.c28, kp.pc1⟩, ?_, hrax2, hrdx2, ?_, ?_, ?_,
    ?_⟩
  · rw [reg, hcs .r14 rfl, hkp .r14 (by simp)]
    exact kp.r14
  · rw [(both 48 8 (by decide) (.inl (by decide)) (by decide)).wd (by decide)]
    exact kp.w48
  · unfold u32
    rw [(both 60 4 (by decide) (.inl (by decide)) (by decide)).wdN (by decide)]
    exact kp.w60
  · exact ((both 424 8 (by decide) (.inr (by decide)) (by decide)).wd (by decide)).trans kp.sv.1
  · exact ((both 504 8 (by decide) (.inr (by decide)) (by decide)).wd (by decide)).trans kp.sv.2
  · rw [reg, hcs .rbp rfl, reg_of hm1 g6]
    exact hX.rax
  · rw [reg, hcs .rbx rfl, hkp .rbx (by simp)]
    exact hX.rbx
  · rw [reg, hcs .r13 rfl, hkp .r13 (by simp)]
    exact hX.r13
  · rw [reg, hcs .r12 rfl, hkp .r12 (by simp)]
    exact hX.r12
  · rw [reg, hcs .r15 rfl, hkp .r15 (by simp)]
    exact hX.r15

theorem j3 {S : Sem} (GR : GRep S) {k : Nat} (hp : Placed code k) (hrd : ReadSpec) {m : MachineData}
    {s : StW S.G} {st : MachineState} {ca cb cc : Nat} {m2 : MemW} {va vb : W2}
    (hX : JB GR k m s ca cb cc m2 va vb st) (hz : vb.2 = 0) (hfit : UFit st.data.dmem (Fr m)) :
    Eventually stepX (JC GR k m s ca cb cc (m2.read cc).2 va vb (m2.read cc).1) st := by
  have bd := hX.bd
  have hs := bd.stk
  have hc' : cc < 268435456 := hX.kp.c28
  have hF8 := f8_map hs bd
  let E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (k + 688)).toBitVec
  have hwf : E.WF := by env_with [hF8] []
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hm : Match E SF st.data := by
    match_with using [SF] [hrsp8] []
  have hrdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 0 := hX.rdx.trans hz
  walk_open hp wJ3 hwf hX.pc hm [hrdx] [] as st1 hm1 hc1 hpc1
  · exfalso
    have h := hc1.1
    have hEr : E.regs .rdx = BitVec.ofNat 64 0 := hrdx
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, hEr] at h
    first | done | exact absurd h (by decide)
  ok_split wJ3_f1 with g1 g2 g3 g4 g5 g6 g7
  have hf1 := frR hm1 hwf g3 (r := 0) rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hscr : SameOutside st.data.dmem st1.data.dmem (Scr m) := hf1.mono fun q hq => scr_of8 hs (by decide) hq
  obtain ⟨bF, dF⟩ := keep_scr (st' := frSt st st1.data) bd hX.dec hscr hk1 hm1.df rfl
  have hrsp1 : rspOf st1.data = F8 m := (reg_of hm1 g1).trans (ptr0 rfl)
  have hMC := memCallAt_of hs bF (d1 := st1.data) rfl rfl hrsp1
  have hkp : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => reg_of hm1 (beq_iff_eq.mp (List.all_eq_true.mp g7 q hq))
  have hrdi : st1.data.regs.get64 .rdi = at' (Fr m) 272 := (reg_of hm1 g6).trans hX.rbx
  have hrsi : st1.data.regs.get64 .rsi = BitVec.ofNat 64 cc := by
    rw [reg_of hm1 g5]
    show UnOp.apply .trunc .W32 (st.data.regs.get64 .r15) = _
    have h15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 cc := hX.r15
    rw [h15, trunc_ofNat (by omega)]
  have hsi : (st1.data.regs.get64 .rsi).toNat = cc := by
    rw [hrsi, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (show cc < 2 ^ 64 by omega_only [hc'])
  have hmem : memOf st1.data.dmem (at' (Fr m) 272) = m2 := dF.1
  have hfit1 : UFit st1.data.dmem (Fr m) :=
    ufit_congr (walk_agree hs hf1 (by decide) (by decide)) (walk_agree hs hf1 (by decide) (by decide)) hfit
  have hPre : ReadPre st1.data := by
    refine ⟨by rw [reg, hrdi]; exact hMC, by rw [reg, hsi]; omega, ?_⟩
    rw [reg, hrdi]
    exact hfit1
  refine call_leaf hpc1 hrd hPre fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨hrax2, hrdx2, he, hcs, hdf2⟩ := hq
  simp only [reg] at hrax2 hrdx2 he
  rw [hrdi, hsi, hmem] at hrax2 hrdx2 he
  rw [win_eq hs hrsp1] at he
  have hrsp2 : rspOf st2.data = Fr m := hsp2.trans (by rw [hrsp1]; exact f8_add hs)
  obtain ⟨b2, d2⟩ := ret_body bF dF he (fun _ h => .inr h) hdf2 hrsp2
  have both : ∀ o' n', o' + n' ≤ 1744 → (o' + n' ≤ 272 ∨ 416 ≤ o') → offL [(0, 0, 8), (0, 16, 24)] o' n' = true →
      Agree st.data.dmem st2.data.dmem (at' (Fr m) o') n' := fun o' n' h0 h1 h2 =>
    agree_trans (walk_agree hs hf1 h0 h2) (fr_call bF he h0 h1 fun i hi => winM_fr hs h0 hi)
  have cw : ∀ o', o' + 8 ≤ 272 → word st2.data.dmem (at' (Fr m) o') = word st1.data.dmem (at' (Fr m) o') :=
    fun o' h0 => (fr_call bF he (o := o') (n := 8) (by omega) (.inl h0)
      fun i hi => winM_fr hs (by omega) hi).wd (by decide)
  have kp := hX.kp
  refine ⟨hpc2, b2, d2, ⟨?_, ?_, ?_, ⟨?_, ?_⟩, kp.ok, kp.a28, kp.b28, kp.c28, kp.pc1⟩, ?_, hrax2, hrdx2, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [reg, hcs .r14 rfl, hkp .r14 (by simp)]
    exact kp.r14
  · rw [(both 48 8 (by decide) (.inl (by decide)) (by decide)).wd (by decide)]
    exact kp.w48
  · unfold u32
    rw [(both 60 4 (by decide) (.inl (by decide)) (by decide)).wdN (by decide)]
    exact kp.w60
  · exact ((both 424 8 (by decide) (.inr (by decide)) (by decide)).wd (by decide)).trans kp.sv.1
  · exact ((both 504 8 (by decide) (.inr (by decide)) (by decide)).wd (by decide)).trans kp.sv.2
  · rw [reg, hcs .rbp rfl, hkp .rbp (by simp)]
    exact hX.rbp
  · rw [reg, hcs .rbx rfl, hkp .rbx (by simp)]
    exact hX.rbx
  · rw [reg, hcs .r13 rfl, hkp .r13 (by simp)]
    exact hX.r13
  · rw [reg, hcs .r12 rfl, hkp .r12 (by simp)]
    exact hX.r12
  · rw [reg, hcs .r15 rfl, hkp .r15 (by simp)]
    exact hX.r15
  · rw [cw 8 (by decide), ← f8_at hs 8, Match.word hm1 hwf (r := 0) (sz := 1752) (by rw [g2]; rfl) rfl (by decide),
      g4]
    exact hX.rax

end

end X86.Pilot.ExecScalarsJumpStep2
