module

public import X86.Pilot.ExecScalarsBackStep4
public import X86.Pilot.ExecScalarsPutLink
public meta import X86.Code.F.Execute_execute_scalars
public meta import X86.Sym

/-!
# `cpu::execute::execute_scalars`: the `MUL` back-solve's `put`

`b9`: `put(target, product)`, the product the model's by `MulLaw` and `InvLaw`, the `Mem` the model's back-solve's
(`ret_body`), to `C418`. `b10`: the fault (812) refuted by RAX zero, to the back-solve's end (420).
-/

namespace X86.Pilot.ExecScalarsBack

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsXorDefs X86.Pilot.ExecScalarsMulDefs
open X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsPutLink
open X86.Pilot.ExecScalarsCellCall X86.Pilot.ExecScalarsXor
open X86.Code.F.Execute_execute_scalars

@[expose] public section

variable [AllocModel] [XHost] {S : Sem} {GR : GRep S}

theorem b9 {k : Nat} (hp : Placed code k) (hput : PutSpec) (hlaw : MulLaw S) (hinv : InvLaw S)
    {m : MachineData} {s : StW S.G} {ca cb cc : Nat} {kn : W2} {tg : Nat} {mb : MemW} {st : MachineState}
    {Q : MachineState → Prop} (hok : backSolve S ca cb cc s.mem = .ok mb) (hA : C413 GR k m s ca cb cc kn tg st)
    (hc : ∀ st', C418 GR k m s ca cb cc mb st' → Eventually stepX Q st') : Eventually stepX Q st := by
  have hpt : s.mem.putS tg (mulW (s.mem.get cc) (F128Inv.invF128 kn.1 kn.2)) = .ok mb := by
    rw [← hok, hA.hbs, hlaw, hinv]
  have hB := hA.bk
  have bd := hB.bd
  have hs := bd.stk
  have htg : tg < 2 ^ 32 := Nat.lt_trans hA.tg28 (by decide)
  have hF8 := f8_map hs bd
  let E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (k + 418)).toBitVec
  have hwf : E.WF := by env_with [hF8] []
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hm : Match E SF st.data := by
    match_with using [SF] [hrsp8] []
  walk_open hp wB10 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  ok_split wB10_f0 with g1 g2 g3 g4 g5 g6 g7 g8
  have hf1 := frR hm1 hwf g3 (r := 0) rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hscr : SameOutside st.data.dmem st1.data.dmem (Scr m) := hf1.mono fun q hq => scr_of8 hs (by decide) hq
  obtain ⟨bF, dF⟩ := keep_scr (st' := frSt st st1.data) bd hB.dec hscr hk1 hm1.df rfl
  have hrsp1 : rspOf st1.data = F8 m := (reg_of hm1 g1).trans (ptr0 rfl)
  have hMC := memCallAt_of hs bF (d1 := st1.data) rfl rfl hrsp1
  have hkp : ∀ q ∈ [Reg64.r12, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    reg_of hm1 (beq_iff_eq.mp (List.all_eq_true.mp g8 q hq))
  have hrdi : st1.data.regs.get64 .rdi = at' (Fr m) 272 :=
    (reg_of hm1 g4).trans ((eval_ptr rfl 280).trans (f8_at hs 272))
  have hsi : (st1.data.regs.get64 .rsi).toNat = tg := by
    rw [reg_of hm1 g5]
    show (E.load 0 444 4).toNat = tg
    rw [load_eqN (r := 0) rfl hF8.1 (by decide), f8_at hs 436]
    exact hA.w436
  have hvk : (st1.data.regs.get64 .rdx, st1.data.regs.get64 .rcx) =
      mulW (s.mem.get cc) (F128Inv.invF128 kn.1 kn.2) := by
    rw [reg_of hm1 g6, reg_of hm1 g7]
    show (st.data.regs.get64 .rax, st.data.regs.get64 .rdx) = _
    have e1 : st.data.regs.get64 .rax = _ := hA.rax
    have e2 : st.data.regs.get64 .rdx = _ := hA.rdx
    rw [e1, e2]
  have hmem : memOf st1.data.dmem (at' (Fr m) 272) = s.mem := dF.1
  have hpo := putS_ok hpt
  have hPre : PutPre st1.data := by
    refine ⟨by rw [reg, hrdi]; exact hMC, by rw [reg, hsi]; exact htg, ?_⟩
    rw [reg, reg, reg, reg, hrdi, hsi, hvk, hmem, hpo.1]
    simp
  refine call_leaf hpc1 hput hPre fun st2 hpc2 hsp2 hq => hc st2 ?_
  obtain ⟨hrax2, he⟩ := hq.1 mb (by rw [reg, reg, reg, reg, hrdi, hsi, hvk, hmem]; exact hpo.2)
  rw [reg, hrdi, win_eq hs hrsp1] at he
  obtain ⟨hcs, hdf2⟩ := hq.2
  have hrsp2 : rspOf st2.data = Fr m := hsp2.trans (by rw [hrsp1]; exact f8_add hs)
  obtain ⟨b2, d2⟩ := ret_body bF dF he (fun _ h => .inr h) hdf2 hrsp2
  have both : ∀ o' n', o' + n' ≤ 1744 → (o' + n' ≤ 272 ∨ 416 ≤ o') → offL [(0, 0, 8)] o' n' = true →
      Agree st.data.dmem st2.data.dmem (at' (Fr m) o') n' := fun o' n' h0 h1 h2 =>
    agree_trans (walk_agree hs hf1 h0 h2) (fr_call bF he h0 h1 fun i hi => winM_fr hs h0 hi)
  have kp := hB.kp
  refine ⟨hpc2, ⟨b2, d2, ⟨?_, ?_, ?_, ⟨?_, ?_⟩, kp.ok, kp.a28, kp.b28, kp.c28, kp.pc1⟩, ?_, ?_, ?_, ?_⟩, hrax2⟩
  · rw [reg, hcs .r14 rfl, hkp .r14 (by simp)]
    exact kp.r14
  · rw [(both 48 8 (by decide) (.inl (by decide)) (by decide)).wd (by decide)]
    exact kp.w48
  · unfold u32
    rw [(both 60 4 (by decide) (.inl (by decide)) (by decide)).wdN (by decide)]
    exact kp.w60
  · exact ((both 424 8 (by decide) (.inr (by decide)) (by decide)).wd (by decide)).trans kp.sv.1
  · exact ((both 504 8 (by decide) (.inr (by decide)) (by decide)).wd (by decide)).trans kp.sv.2
  · rw [reg, hcs .r12 rfl, hkp .r12 (by simp)]
    exact hB.r12
  · rw [reg, hcs .r15 rfl, hkp .r15 (by simp)]
    exact hB.r15
  · rw [(both 16 8 (by decide) (.inl (by decide)) (by decide)).wd (by decide)]
    exact hB.w16
  · rw [(both 8 8 (by decide) (.inl (by decide)) (by decide)).wd (by decide)]
    exact hB.w8

theorem b10 {k : Nat} (hp : Placed code k) {m : MachineData} {s : StW S.G} {ca cb cc : Nat} {mb : MemW}
    {st : MachineState} (hA : C418 GR k m s ca cb cc mb st) :
    Eventually stepX (MAt GR k m s ca cb cc 420 mb) st := by
  have hB := hA.bk
  have bd := hB.bd
  have hs := bd.stk
  have hrax : st.data.regs.get64 .rax = BitVec.ofNat 64 0 := hA.rax
  have hF8 := f8_map hs bd
  let E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [hF8] []
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hm : Match E SF st.data := by
    match_with using [SF] [hrsp8] []
  walk_open hp wB11 hwf hA.pc hm [hrax] [] as st1 hm1 hc1 hpc1
  · exfalso
    have h := hc1.1
    have hEr : E.regs .rax = BitVec.ofNat 64 0 := hrax
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, hEr] at h
    first | done | exact absurd h (by decide)
  ok_split wB11_f0 with g1 g2 g3 g4
  exact .done _ (BK.mat (bk_walk hB (lim := []) (by decide) (by decide) (frR hm1 hwf g3 (r := 0) rfl (by decide))
    (hm1.kept hwf) hm1.df ((reg_of hm1 g1).trans ((eval_ptr rfl 8).trans (f8_add hs))) fun q hq =>
      reg_of hm1 (beq_iff_eq.mp (List.all_eq_true.mp g4 q hq))) hpc1)

end

end X86.Pilot.ExecScalarsBack
