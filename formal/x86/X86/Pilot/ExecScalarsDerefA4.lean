module

public import X86.Pilot.ExecScalarsDerefA2
public import X86.Pilot.ExecScalarsBackStep4

/-!
# `cpu::execute::execute_scalars`: `derefAddr`'s slow cell

`d4`: `wD4`, `field::g_pow(o2)` by `GPowSpec` (its tables from `JtOk`, its stack below the return slot, scratch; the
power `gpT o2`), to `DH`. `d5`: `wD5`, the inline product of `p` by the power (`XmulXAt.redT`), `log_below` of it by
`LogSpec`, to `DI`. `d6`: `wD6`, the log defined (1027 refuted), the cell in R12, to the mode's dispatch (`DM`).
-/

namespace X86.Pilot.ExecScalarsDerefA

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsXorDefs X86.Pilot.ExecScalarsXor X86.Pilot.ExecScalarsHeadStep
open X86.Pilot.ExecScalarsXorKit X86.Pilot.ExecScalarsXorStep1 X86.Pilot.ExecScalarsJumpDefs
open X86.Pilot.ExecScalarsFetch X86.Pilot.ExecScalarsGSpec X86.Pilot.ExecScalarsGKeep X86.Pilot.ExecScalarsDerefDefs
open X86.Pilot.ExecScalarsDerefStep1 X86.Pilot.ExecScalarsBack
open X86.Code.F.Execute_execute_scalars

@[expose] public section

theorem gLow_len : X86.Tables.gLow.data.toList.length = 524288 :=
  Array.length_toList.trans (ByteArray.size_data.trans X86.Tables.gLow_size)

theorem gHigh_len : X86.Tables.gHigh.data.toList.length = 524288 :=
  Array.length_toList.trans (ByteArray.size_data.trans X86.Tables.gHigh_size)

variable [AllocModel] [XHost]

omit [XHost] in
/-- A table of `JtOk` through a scratch change: data memory, its bytes kept. -/
theorem tab_of {S : Sem} {GR : GRep S} {m : MachineData} {st : MachineState} (bd : Body GR m st) {d : DataMem}
    (hf : SameOutside st.data.dmem d (Scr m)) {a : BitVec 64} {bs : List UInt8} (hb : BytesAt m.dmem a bs)
    (hnw : NoWrap a bs.length) (hW : Apart a bs.length (Wn m) nWn) (hG : Apart a bs.length base size) :
    BytesAt d a bs ∧ Mapped d a bs.length :=
  have aT := agree_tab bd hf (F64Inv.mapped_of_bytes hb) hnw hW hG
  ⟨bytesAt_of hb aT, fun i hi => by rw [aT i hi]; exact F64Inv.mapped_of_bytes hb i hi⟩

theorem d4 {S : Sem} (GR : GRep S) {k : Nat} (hp : Placed code k) (hgp : GPowSpec) {m : MachineData}
    {s : StW S.G} {st : MachineState} {a1 o2 o3 md : Nat} {m1 : MemW} {p : W2} {g : S.G}
    (hX : DG GR k m s a1 o3 md m1 p o2 g st) : Eventually stepX (DH GR k m s a1 o3 md m1 p o2 g) st := by
  have kp := hX.kp
  have hj := kp.jt
  have bd := kp.bd
  have hs := bd.stk
  have hF8 := f8_map hs bd
  let E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (k + 468)).toBitVec
  have hwf : E.WF := by env_with [hF8] []
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hm : Match E ExecScalarsXor.SF st.data := by
    match_with using [ExecScalarsXor.SF] [hrsp8] []
  walk_open hp wD4 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  ok_split wD4_f0 with g1 g2 g3 g4
  have hf1 := frR hm1 hwf g3 (r := 0) rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hscr : SameOutside st.data.dmem st1.data.dmem (Scr m) := hf1.mono fun q hq => scr_of8 hs (by decide) hq
  have hrsp1 : rspOf st1.data = F8 m := (reg_of hm1 g1).trans (ptr0 rfl)
  obtain ⟨-, wS, wF, wA, wM, wN⟩ := gp_win hs hrsp1
  have e1 := f8_nat hs
  have hsp := hs.sp
  have hcs : cStk = 4096 := rfl
  have hal := bd.al
  obtain ⟨lB, lM⟩ := tab_of bd hscr hj.pLo (by rw [gLow_len]; exact hj.pLoNw) (by rw [gLow_len]; exact hj.pLoW)
    (by rw [gLow_len]; exact hj.pLoG)
  obtain ⟨hB, hM⟩ := tab_of bd hscr hj.pHi (by rw [gHigh_len]; exact hj.pHiNw) (by rw [gHigh_len]; exact hj.pHiW)
    (by rw [gHigh_len]; exact hj.pHiG)
  obtain ⟨mB, -⟩ := tab_of bd hscr hj.pM hj.pMNw hj.pMW hj.pMG
  rw [gLow_len] at lM
  rw [gHigh_len] at hM
  have hPre : GPow.Pre st1.data := by
    refine ⟨?_, ?_, (wM.of_kept bd.cf.kept).of_kept hk1, wN, lM, hj.pLoNw, hM, hj.pHiNw, mB, hj.pMNw, wA hj.pLoW,
      wA hj.pHiW, wA hj.pMW, hj.pLH⟩
    · rw [hrsp1, e1]
      omega_only [hsp, hcs]
    · rw [hrsp1, e1]
      omega_only [hal, hsp, hcs]
  refine call_leaf hpc1 hgp hPre fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨hax, hf2, hcs2, hk2, hdf2⟩ := hq
  have hrsp2 : rspOf st2.data = Fr m := hsp2.trans (by rw [hrsp1]; exact f8_add hs)
  have hscr2 : SameOutside st.data.dmem st2.data.dmem (Scr m) := fun q hq =>
    (hf2 q fun h => hq (wS q h)).trans (hscr q hq)
  obtain ⟨b2, d2⟩ := keep_scr bd kp.dec hscr2 (fun q h => hk2 q (hk1 q h)) (hdf2.trans hm1.df)
    (hrsp2.trans bd.rsp.symm)
  have both : ∀ o, o + 8 ≤ 1744 → offL [(0, 0, 8)] o 8 = true →
      Agree st.data.dmem st2.data.dmem (at' (Fr m) o) 8 := fun o h0 h2 =>
    agree_trans (walk_agree hs hf1 h0 h2) fun i hi => hf2 _ (wF o 8 h0 i hi)
  have hkp : ∀ q ∈ [Reg64.rdi, .rbx, .rbp, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => reg_of hm1 (beq_iff_eq.mp (List.all_eq_true.mp g4 q hq))
  have he : GPow.eOf st1.data = o2 := by
    unfold GPow.eOf
    rw [hkp .rdi (by simp)]
    have h := hX.rdi
    simp only [reg] at h
    rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show o2 < 2 ^ 64 by have := hX.o32; omega)]
    exact Nat.mod_eq_of_lt hX.o32
  refine ⟨hpc2, kp.mv b2 d2 (fun o ho => ?_) (fun q hq => ?_), ?_, ?_, ?_, hX.o32⟩
  · simp only [dkW, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;> exact both _ (by decide) (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> rw [reg, reg, hcs2 _ rfl, hkp _ (by simp)]
  · rw [reg, hcs2 .r13 rfl, hkp .r13 (by simp)]
    exact hX.r13
  · rw [reg, hax, gpowM_eq lB hB, he]
  · exact ((both 416 (by decide) (by decide)).wd (by decide)).trans hX.w416

theorem d5 {S : Sem} (GR : GRep S) {k : Nat} (hp : Placed code k) (hlog : LogSpec GR) {m : MachineData}
    {s : StW S.G} {st : MachineState} {a1 o2 o3 md : Nat} {m1 : MemW} {p : W2} {g : S.G}
    (hX : DH GR k m s a1 o3 md m1 p o2 g st) :
    Eventually stepX (DI GR k m s a1 o3 md m1 (S.logBelow g (XmulXAt.mulF64 p.1 (gpT o2)) maxCells).1
      (S.logBelow g (XmulXAt.mulF64 p.1 (gpT o2)) maxCells).2) st := by
  have kp := hX.kp
  have bd := kp.bd
  have hs := bd.stk
  have hF8 := f8_map hs bd
  let E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (k + 492)).toBitVec
  have hwf : E.WF := by env_with [hF8] []
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hm : Match E ExecScalarsXor.SF st.data := by
    match_with using [ExecScalarsXor.SF] [hrsp8] []
  walk_open hp wD5 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  ok_split wD5_f0 with g1 g2 g3 g4 g5 g6 g7
  have hf1 := frR hm1 hwf g3 (r := 0) rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hscr : SameOutside st.data.dmem st1.data.dmem (Scr m) := hf1.mono fun q hq => scr_of8 hs (by decide) hq
  obtain ⟨bF, dF⟩ := keep_scr (st' := frSt st st1.data) bd kp.dec hscr hk1 hm1.df rfl
  have hrsp1 : rspOf st1.data = F8 m := (reg_of hm1 g1).trans (ptr0 rfl)
  have hGC := gCallAt_of bF (d1 := st1.data) rfl rfl hrsp1
  have hrdi : st1.data.regs.get64 .rdi = at' (Fr m) 640 :=
    (reg_of hm1 g4).trans ((eval_ptr rfl 648).trans (f8_at hs 640))
  have hrsi : st1.data.regs.get64 .rsi = XmulXAt.mulF64 p.1 (gpT o2) := by
    rw [reg_of hm1 g5, XmulXAt.redT_eval]
    have h13 : E.regs .r13 = p.1 := hX.r13
    have hax : E.regs .rax = gpT o2 := hX.rax
    simp only [Sym.eval, h13, hax]
  have hrdx1 : (st1.data.regs.get64 .rdx).toNat = maxCells := by
    rw [reg_of hm1 g6]
    rfl
  have hPre : LogPre GR st1.data := by
    show GCallAt GR st1.data (reg st1.data .rdi)
    rw [reg, hrdi]
    exact hGC
  refine call_leaf hpc1 hlog hPre fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨hrax2, hrdx2, he, hcs, hdf2⟩ := hq
  simp only [reg] at hrax2 hrdx2 he
  have eg : GR.dec st1.data.dmem (at' (Fr m) 640) = g := dF.2.1
  simp only [hrdi, hrsi, hrdx1, eg] at hrax2 hrdx2 he
  rw [win_eq hs hrsp1] at he
  have hrsp2 : rspOf st2.data = Fr m := hsp2.trans (by rw [hrsp1]; exact f8_add hs)
  obtain ⟨b2, d2⟩ := keep_g bF (gEff_mono he fun _ h => .inr h) dF hdf2 (hrsp2.trans bd.rsp.symm)
  have both : ∀ o, o + 8 ≤ 640 → offL [(0, 0, 8)] o 8 = true →
      Agree st.data.dmem st2.data.dmem (at' (Fr m) o) 8 := fun o h0 h2 =>
    agree_trans (walk_agree hs hf1 (by omega) h2) (fr_callG bF he (by omega) (.inl h0))
  have hkp : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => reg_of hm1 (beq_iff_eq.mp (List.all_eq_true.mp g7 q hq))
  refine ⟨hpc2, kp.mv b2 d2 (fun o ho => ?_) (fun q hq => ?_), hrax2, hrdx2, ?_⟩
  · simp only [dkW, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;> exact both _ (by decide) (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> rw [reg, reg, hcs _ rfl, hkp _ (by simp)]
  · exact ((both 416 (by decide) (by decide)).wd (by decide)).trans hX.w416

theorem d6 {S : Sem} (GR : GRep S) {k : Nat} (hp : Placed code k) {m : MachineData}
    {s : StW S.G} {st : MachineState} {a1 o3 md c : Nat} {m1 : MemW} {g : S.G}
    (hX : DI GR k m s a1 o3 md m1 (some c) g st) (hc : c < maxCells) :
    Eventually stepX (DM GR k m s a1 c o3 md m1 g) st := by
  have kp := hX.kp
  have bd := kp.bd
  have hs := bd.stk
  have hF8 := f8_map hs bd
  let E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [hF8] []
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hm : Match E ExecScalarsXor.SF st.data := by
    match_with using [ExecScalarsXor.SF] [hrsp8] []
  have hrax : st.data.regs.get64 .rax = 1 := hX.rax
  have hrdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 c := hX.rdx c rfl
  walk_open hp wD6 hwf hX.pc hm [hrax] [] as st1 hm1 hc1 hpc1
  · exfalso
    have h := hc1.1
    have hEr : E.regs .rax = 1 := hrax
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, hEr] at h
    first | done | exact absurd h (by decide)
  ok_split wD6_f1 with f1 f2 f3 f4 f5
  have hf1 := frR hm1 hwf f3 (r := 0) rfl (by decide)
  have hall : ∀ q, st1.data.dmem.get? q = st.data.dmem.get? q := fun q => hf1 q fun ⟨_, hp', _⟩ => by simp at hp'
  have hrsp1 : rspOf st1.data = rspOf st.data :=
    ((reg_of hm1 f1).trans ((eval_ptr rfl 8).trans (f8_add hs))).trans bd.rsp.symm
  obtain ⟨b1, d1⟩ := keep_scr bd kp.dec (fun q _ => hall q) (hm1.kept hwf) hm1.df hrsp1
  have hag : ∀ a n, Agree st.data.dmem st1.data.dmem a n := fun _ _ _ _ => hall _
  have hkp : ∀ q ∈ [Reg64.rbx, .rbp, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => reg_of hm1 (beq_iff_eq.mp (List.all_eq_true.mp f5 q hq))
  refine .done _ ((kp.mv b1 d1 (fun _ _ => hag _ _) (fun q hq => ?_)).dm hpc1 ?_ hc
    (((hag _ 8).wd (Nat.le_refl 8)).trans hX.w416))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> rw [reg, reg, hkp _ (by simp)]
  · refine (reg_of hm1 f4).trans ?_
    show UnOp.apply .trunc .W32 (st.data.regs.get64 .rdx) = _
    rw [hrdx, trunc_ofNat (Nat.lt_trans hc (by decide))]

end

end X86.Pilot.ExecScalarsDerefA
