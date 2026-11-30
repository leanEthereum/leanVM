module

public import X86.Pilot.ExecScalarsSetDefs
public import X86.Pilot.ExecScalarsSetWalks
public import X86.Pilot.ExecScalarsHead
public meta import X86.Code.F.Execute_execute_scalars
public meta import X86.Sym

/-!
# `cpu::execute::execute_scalars`: the `SET` arm to `put`'s return

`wS1` from the arm: the cell's bound check (`OutOfMemory`) refuted by the model's success, then `Mem::put(fp + o, k)`
by `PutSpec`; `Body` after it by `keep_scr` (the walk's writes) and `ret_body` (the callee's).
-/

namespace X86.Pilot.ExecScalarsSetStep1

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsSetDefs X86.Pilot.ExecScalarsSet X86.Pilot.ExecScalarsHeadStep
open X86.Pilot.ExecScalarsPutLink X86.Code.F.Execute_execute_scalars

@[expose] public section

theorem add_ofNat (a b : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (b + a) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [← BitVec.ofNat_add, Nat.add_comm]

variable [AllocModel] [XHost]

theorem set1 {S : Sem} (GR : GRep S) {k : Nat} (hp : Placed code k) (hput : PutSpec) {m : MachineData}
    {s : StW S.G} {st : MachineState} {o : Nat} {kv : W2} {mw : MemW} (hop : (ctx m).op s.pc = .set o kv)
    (hA : ArmAt GR k m s st) (hc : s.fp + o < maxCells) (hpt : s.mem.putS (s.fp + o) kv = .ok mw) :
    Eventually stepX (SetP GR k m s (s.fp + o) mw) st := by
  have bd := hA.bd
  have hs := bd.stk
  obtain ⟨ho, hkv⟩ := opOf_set (d := m.dmem) (a := opA m s.pc) hop
  have hpc : st.pc = Host.addrOf (k + 517) := by rw [hA.pc, hop]; rfl
  have hfp := hA.ok.fp
  have hc' : s.fp + o < 268435456 := hc
  have hrax : st.data.regs.get64 .rax = BitVec.ofNat 64 o := hA.rax.trans (by rw [ho])
  have hrbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 s.fp := hA.rbp
  have hF8 := f8_map hs bd
  let E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (k + 528)).toBitVec
  have hwf : E.WF := by env_with [hF8] []
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hm : Match E SF st.data := by
    match_with using [SF] [hrsp8] []
  walk_open hp wS1 hwf hpc hm [hrax, hrbp] [hc', hfp] as st1 hm1 hc1 hpc1
  ok_split wS1_f1 with g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11
  have hf1 := frR hm1 hwf g3 (r := 0) rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hscr : SameOutside st.data.dmem st1.data.dmem (Scr m) := hf1.mono fun q hq => scr_of8 hs (by decide) hq
  obtain ⟨bF, dF⟩ := keep_scr (st' := frSt st st1.data) bd hA.dec hscr hk1 hm1.df rfl
  have hrsp1 : rspOf st1.data = F8 m := (reg_of hm1 g1).trans (ptr0 rfl)
  have hMC := memCallAt_of hs bF (d1 := st1.data) rfl rfl hrsp1
  have hcS : cS.eval E = BitVec.ofNat 64 (s.fp + o) := by
    show BinOp.apply .add .W64 (st.data.regs.get64 .rax) (st.data.regs.get64 .rbp) = _
    rw [hrax, hrbp, add_ofNat]
  have hrdi : st1.data.regs.get64 .rdi = at' (Fr m) 272 :=
    (reg_of hm1 g5).trans ((eval_ptr rfl 280).trans (f8_at hs 272))
  have hrsi : st1.data.regs.get64 .rsi = BitVec.ofNat 64 (s.fp + o) := by
    rw [reg_of hm1 g8]
    show UnOp.apply .trunc .W32 (cS.eval E) = _
    rw [hcS, trunc_ofNat (by omega)]
  have hrdx : st1.data.regs.get64 .rdx = kv.1 := (reg_of hm1 g7).trans (hA.r12.trans (by rw [hkv]))
  have hrcx : st1.data.regs.get64 .rcx = kv.2 := (reg_of hm1 g10).trans (hA.rcx.trans (by rw [hkv]))
  have hmem : memOf st1.data.dmem (at' (Fr m) 272) = s.mem := dF.1
  have hpo := putS_ok hpt
  have hvk : (st1.data.regs.get64 .rdx, st1.data.regs.get64 .rcx) = kv := by rw [hrdx, hrcx]
  have hsi : (st1.data.regs.get64 .rsi).toNat = s.fp + o := by
    rw [hrsi, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (show s.fp + o < 2 ^ 64 by omega_only [hc'])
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
  have hfm1 : Mapped st1.data.dmem (Fr m) 1744 := (fr_map hs).1.of_kept bF.cf.kept
  have both : ∀ o' n', o' + n' ≤ 1744 → (o' + n' ≤ 272 ∨ 416 ≤ o') →
      offL [(0, 0, 8), (0, 56, 64)] o' n' = true →
      Agree st.data.dmem st2.data.dmem (at' (Fr m) o') n' := fun o' n' h0 h1 h2 =>
    agree_trans (walk_agree hs hf1 h0 h2) (fr_call bF he h0 h1 fun i hi => winM_fr hs h0 hi)
  have hr14 : (wS1.S1.reg .r14 == some (.reg .r14)) = true := List.all_eq_true.mp g11 .r14 (by simp)
  have hw48 : word st1.data.dmem (at' (Fr m) 48) = BitVec.ofNat 64 (s.tr.bc s.pc) := by
    rw [← f8_at hs 48, Match.word hm1 hwf (r := 0) (sz := 1752) (by rw [g2]; rfl) rfl (by decide), g4]
    exact hA.r11
  have hp60 : s.pc + 1 < 2 ^ 32 := by
    rw [← hA.w60]
    exact wordN4_lt ((fr_map hs).1.of_kept bd.cf.kept |>.shift (o := 60) (n' := 4) (by decide))
  refine ⟨hpc2, b2, d2, hrax2, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, hA.ok, hc, hp60⟩
  · rw [reg, hcs .rbx rfl]
    exact (reg_of hm1 g6).trans ((eval_ptr rfl 280).trans (f8_at hs 272))
  · rw [reg, hcs .rbp rfl, reg_of hm1 g9]
    exact hcS
  · rw [reg, hcs .r14 rfl, reg_of hm1 (beq_iff_eq.mp hr14)]
    exact hA.r14
  · have ha := fr_call bF he (o := 48) (n := 8) (by decide) (.inl (by decide)) fun i hi => winM_fr hs (by decide) hi
    unfold u32
    rw [ha.wdN (by decide)]
    exact u32_of_word (hfm1.shift (by decide)) hA.bc32 hw48
  · unfold u32
    rw [(both 60 4 (by decide) (.inl (by decide)) (by decide)).wdN (by decide)]
    exact hA.w60
  · exact ((both 424 8 (by decide) (.inr (by decide)) (by decide)).wd (by decide)).trans hA.sv.1
  · exact ((both 504 8 (by decide) (.inr (by decide)) (by decide)).wd (by decide)).trans hA.sv.2

end

end X86.Pilot.ExecScalarsSetStep1
