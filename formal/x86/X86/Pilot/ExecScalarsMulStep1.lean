module

public import X86.Pilot.ExecScalarsMulStep0

/-!
# `cpu::execute::execute_scalars`: the `MUL` arm's first read

`wM1` from the back-solve's end (420): `Mem::read(fp + a)` by `ReadSpec`, to `XA` with the table 1.
-/

namespace X86.Pilot.ExecScalarsMulStep1

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsXorDefs X86.Pilot.ExecScalarsXor X86.Pilot.ExecScalarsHeadStep
open X86.Pilot.ExecScalarsXorKit X86.Pilot.ExecScalarsRead X86.Pilot.ExecScalarsXorStep1
open X86.Pilot.ExecScalarsMulDefs
open X86.Code.F.Execute_execute_scalars

@[expose] public section

variable [AllocModel] [XHost]

theorem m1 {S : Sem} (GR : GRep S) {k : Nat} (hp : Placed code k) (hrd : ReadSpec) {m : MachineData}
    {s : StW S.G} {st : MachineState} {ca cb cc : Nat} {mb : MemW} (hX : MAt GR k m s ca cb cc 420 mb st)
    (hfit : UFit st.data.dmem (Fr m)) :
    Eventually stepX (XA GR k m s ca cb cc 1 (mb.read ca).2 (mb.read ca).1) st := by
  have bd := hX.bd
  have hs := bd.stk
  have ha' : ca < 268435456 := hX.kp.a28
  have hF8 := f8_map hs bd
  let E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (k + 426)).toBitVec
  have hwf : E.WF := by env_with [hF8] []
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hl24 : E.load 0 24 8 = BitVec.ofNat 64 ca := by
    rw [load_eq (r := 0) rfl hF8.1 (by decide), f8_at hs 16, hX.w16]
  have hm : Match E SF st.data := by
    match_with using [SF] [hrsp8] []
  walk_open hp wM1 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  ok_split wM1_f0 with g1 g2 g3 g4 g5 g6 g7
  have hf1 := frR hm1 hwf g3 (r := 0) rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hscr : SameOutside st.data.dmem st1.data.dmem (Scr m) := hf1.mono fun q hq => scr_of8 hs (by decide) hq
  obtain ⟨bF, dF⟩ := keep_scr (st' := frSt st st1.data) bd hX.dec hscr hk1 hm1.df rfl
  have hrsp1 : rspOf st1.data = F8 m := (reg_of hm1 g1).trans (ptr0 rfl)
  have hMC := memCallAt_of hs bF (d1 := st1.data) rfl rfl hrsp1
  have hkp : ∀ q ∈ [Reg64.r12, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    reg_of hm1 (beq_iff_eq.mp (List.all_eq_true.mp g7 q hq))
  have hrdi : st1.data.regs.get64 .rdi = at' (Fr m) 272 :=
    (reg_of hm1 g4).trans ((eval_ptr rfl 280).trans (f8_at hs 272))
  have hrsi : st1.data.regs.get64 .rsi = BitVec.ofNat 64 ca := (reg_of hm1 g6).trans hl24
  have hsi : (st1.data.regs.get64 .rsi).toNat = ca := by
    rw [hrsi, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (show ca < 2 ^ 64 by omega_only [ha'])
  have hmem : memOf st1.data.dmem (at' (Fr m) 272) = mb := dF.1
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
  refine ⟨hpc2, b2, d2, ⟨?_, ?_, ?_, ⟨?_, ?_⟩, kp.ok, kp.a28, kp.b28, kp.c28, kp.pc1⟩, hrax2, hrdx2, ?_, ?_, ?_, ?_,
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
  · rw [reg, hcs .rbx rfl]
    exact (reg_of hm1 g5).trans ((eval_ptr rfl 280).trans (f8_at hs 272))
  · rw [reg, hcs .r12 rfl, hkp .r12 (by simp)]
    exact hX.r12
  · rw [reg, hcs .r15 rfl, hkp .r15 (by simp)]
    exact hX.r15
  · rw [(both 16 8 (by decide) (.inl (by decide)) (by decide)).wd (by decide)]
    exact hX.w16
  · rw [(both 8 8 (by decide) (.inl (by decide)) (by decide)).wd (by decide)]
    exact hX.w8

end

end X86.Pilot.ExecScalarsMulStep1
