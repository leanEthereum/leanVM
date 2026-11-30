module

public import X86.Pilot.ExecScalarsDerefMPut

/-!
# `cpu::execute::execute_scalars`: the `Pc` and `Fp` modes' `put`

`p2`: `wP2` (the powers `pow[pc .. pc + 3]` a region), the bound (227) refuted by `NoteLaw`, `put(a2, (g^(pc + 2),
0))` by `put_call`, the power by `PowLaw` (to `MQ`). `f2`: `wF2` (`pow[fp]` a region), `put(a2, (g^fp, 0))` likewise.
-/

namespace X86.Pilot.ExecScalarsDerefM

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsXorDefs X86.Pilot.ExecScalarsXor X86.Pilot.ExecScalarsHeadStep
open X86.Pilot.ExecScalarsFetch X86.Pilot.ExecScalarsDerefDefs X86.Pilot.ExecScalarsXorStep1
open X86.Code.F.Execute_execute_scalars

@[expose] public section

/-- `8 * x` as the binary scales an index. -/
theorem mul8 (x : Nat) : BinOp.apply .mul .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 8) = BitVec.ofNat 64 (8 * x) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mul_mod 8 x, Nat.mul_comm]

variable [AllocModel] [XHost]

theorem p2 {S : Sem} (GR : GRep S) {k : Nat} (hp : Placed code k) (hput : PutSpec) (hnl : NoteLaw GR)
    (hpl : PowLaw GR) {m : MachineData} {s : StW S.G} {st : MachineState} {a1 a2 a3 : Nat} {mw mq : MemW}
    {g0 : S.G} (hX : MPn GR k m s a1 a2 a3 mw (S.note g0 (s.pc + 2)) st)
    (hpt : mw.putS a2 (wOfK (S.pow (S.note g0 (s.pc + 2)) (s.pc + 2))) = .ok mq) :
    Eventually stepX (MQ GR k m s a1 a2 a3 mq (S.note g0 (s.pc + 2))) st := by
  have kk := hX.kk
  have bd := kk.bd
  have hs := bd.stk
  have hF8 := f8_map hs bd
  have hdec : GR.dec st.data.dmem (at' (Fr m) 640) = S.note g0 (s.pc + 2) := kk.dec.2.1
  have hlen := hnl _ _ _ _ bd.rep.g hdec
  have hpw := (hpl _ _ bd.rep.g).2 (s.pc + 2) hlen
  rw [hdec] at hpw
  obtain ⟨rM, rN, rA⟩ := pow_reg hpl bd (i := s.pc) (w := 24) (by omega) (by decide)
  generalize hP : ptrG st.data.dmem (at' (Fr m) 640) = P at rM rN rA hpw
  have hwf0 : (Env.ofMachine st.data [(F8 m, 1752), (P + BitVec.ofNat 64 (8 * s.pc), 24)] (fun _ => 0)
      (Host.addrOf (k + 849)).toBitVec).WF := by
    refine Env.wf_of ?_ ?_
    · simp only [Env.ofMachine_regions, Env.ofMachine_mem0, AllOf]
      exact ⟨hF8, ⟨rM, rN⟩, trivial⟩
    · simp only [Env.ofMachine_regions, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
      exact rA
  let E := Env.ofMachine st.data [(F8 m, 1752), (P + BitVec.ofNat 64 (8 * s.pc), 24)] (fun _ => 0)
    (Host.addrOf (k + 849)).toBitVec
  have hwf : E.WF := hwf0
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hrbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 s.pc := hX.rbx
  have hl656 : E.load 0 656 8 = P := by
    rw [load_eq (r := 0) rfl hF8.1 (by decide), f8_at hs 648, ← hP]
    unfold ptrG
    rw [at_at]
  have hm : Match E SP2 st.data := by
    match_with using [SP2] [hrsp8] []
    rw [Env.base_eq (r := 1) rfl]
    simp only [Sym.eval]
    have hE : E.regs .rbx = BitVec.ofNat 64 s.pc := hrbx
    rw [hl656, hE, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, mul8]
    simp only [BinOp.apply, low_W64, ext_W64, ofInt_natLit, add_ofNat_zero]
  have hpc32 := kk.kp.ok.pc
  walk_open hp wP2 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    have h : (SBool.not (.cmp .ult .W64 (.reg .r13) (.load 0 664 8))).eval E = true := hc1.1
    have e : (SBool.not (.cmp .ult .W64 (.reg .r13) (.load 0 664 8))).eval E =
      !CmpOp.apply .ult .W64 (st.data.regs.get64 .r13) (E.load 0 664 8) := rfl
    have h13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (s.pc + 2) := hX.r13
    have hl664 : E.load 0 664 8 = word st.data.dmem (at' (Fr m) 656) := by
      rw [load_eq (r := 0) rfl hF8.1 (by decide), f8_at hs 656]
    rw [e, h13, hl664] at h
    unfold lenG at hlen
    rw [at_at] at hlen
    simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Width.bits, Bool.not_eq_true',
      decide_eq_false_iff_not] at h
    rw [Nat.mod_eq_of_lt (show s.pc + 2 < 2 ^ 64 by omega)] at h
    exact h hlen
  ok_split wP2_f1 with g1 g2 g3 g4 g5 g6 g7 g8 g9
  have hf1 := frR hm1 hwf g3 (r := 0) rfl (by decide)
  have hkp : ∀ q ∈ [Reg64.rbx, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => reg_of hm1 (beq_iff_eq.mp (List.all_eq_true.mp g9 q hq))
  have hb : a2 < 268435456 := kk.kp.b28
  have h12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 a2 := kk.r12
  have hsi : (st1.data.regs.get64 .rsi).toNat = a2 := by
    rw [reg_of hm1 g6]
    show (UnOp.apply .trunc .W32 (st.data.regs.get64 .r12)).toNat = _
    rw [h12, trunc_ofNat (by omega), BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (show a2 < 2 ^ 64 by omega)
  have hv : (st1.data.regs.get64 .rdx, st1.data.regs.get64 .rcx) =
      wOfK (S.pow (S.note g0 (s.pc + 2)) (s.pc + 2)) := by
    rw [reg_of hm1 g7, reg_of hm1 g8]
    show (E.load 1 16 8, BitVec.ofNat 64 0) = _
    rw [load_eq (r := 1) rfl rM (by decide), BitVec.add_assoc, ← BitVec.ofNat_add,
      show 8 * s.pc + 16 = 8 * (s.pc + 2) by omega, hpw]
    rfl
  refine put_call hput kk hf1 (hm1.kept hwf) hm1.df ((reg_of hm1 g1).trans (ptr0 rfl)) hpc1
    ((reg_of hm1 g4).trans ((eval_ptr rfl 280).trans (f8_at hs 272))) hsi (by omega) hv hpt
    (fun q hq => hkp q (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> simp))
    fun st2 hpc2 kk2 hrax2 hcs => .done _ ⟨hpc2, kk2, hrax2, ?_⟩
  rw [reg, hcs .rbp rfl, reg_of hm1 g5]
  exact (eval_ptr rfl 280).trans (f8_at hs 272)

theorem f2 {S : Sem} (GR : GRep S) {k : Nat} (hp : Placed code k) (hput : PutSpec) (hnl : NoteLaw GR)
    (hpl : PowLaw GR) {m : MachineData} {s : StW S.G} {st : MachineState} {a1 a2 a3 : Nat} {mw mq : MemW}
    {g0 : S.G} (hX : MFn GR k m s a1 a2 a3 mw (S.note g0 s.fp) st)
    (hpt : mw.putS a2 (wOfK (S.pow (S.note g0 s.fp) s.fp)) = .ok mq) :
    Eventually stepX (MQ GR k m s a1 a2 a3 mq (S.note g0 s.fp)) st := by
  have kk := hX.kk
  have bd := kk.bd
  have hs := bd.stk
  have hF8 := f8_map hs bd
  have hdec : GR.dec st.data.dmem (at' (Fr m) 640) = S.note g0 s.fp := kk.dec.2.1
  have hlen := hnl _ _ _ _ bd.rep.g hdec
  have hpw := (hpl _ _ bd.rep.g).2 s.fp hlen
  rw [hdec] at hpw
  obtain ⟨rM, rN, rA⟩ := pow_reg hpl bd (i := s.fp) (w := 8) (by omega) (by decide)
  generalize hP : ptrG st.data.dmem (at' (Fr m) 640) = P at rM rN rA hpw
  have hwf0 : (Env.ofMachine st.data [(F8 m, 1752), (P + BitVec.ofNat 64 (8 * s.fp), 8)] (fun _ => 0)
      (Host.addrOf (k + 849)).toBitVec).WF := by
    refine Env.wf_of ?_ ?_
    · simp only [Env.ofMachine_regions, Env.ofMachine_mem0, AllOf]
      exact ⟨hF8, ⟨rM, rN⟩, trivial⟩
    · simp only [Env.ofMachine_regions, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
      exact rA
  let E := Env.ofMachine st.data [(F8 m, 1752), (P + BitVec.ofNat 64 (8 * s.fp), 8)] (fun _ => 0)
    (Host.addrOf (k + 849)).toBitVec
  have hwf : E.WF := hwf0
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hrbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 s.fp := hX.rbp
  have hl656 : E.load 0 656 8 = P := by
    rw [load_eq (r := 0) rfl hF8.1 (by decide), f8_at hs 648, ← hP]
    unfold ptrG
    rw [at_at]
  have hm : Match E SF2 st.data := by
    match_with using [SF2] [hrsp8] []
    rw [Env.base_eq (r := 1) rfl]
    simp only [Sym.eval]
    have hE : E.regs .rbp = BitVec.ofNat 64 s.fp := hrbp
    rw [hl656, hE, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, mul8]
    simp only [BinOp.apply, low_W64, ext_W64, ofInt_natLit, add_ofNat_zero]
  have hfp := kk.kp.ok.fpc
  walk_open hp wF2 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    have h : (SBool.or (.cmp .ult .W64 (.load 0 664 8) (.reg .rbp)) (.cmp .eq .W64 (.load 0 664 8) (.reg .rbp))).eval
      E = true := hc1.1
    have e : (SBool.or (.cmp .ult .W64 (.load 0 664 8) (.reg .rbp)) (.cmp .eq .W64 (.load 0 664 8) (.reg .rbp))).eval
      E = (CmpOp.apply .ult .W64 (E.load 0 664 8) (st.data.regs.get64 .rbp) ||
        CmpOp.apply .eq .W64 (E.load 0 664 8) (st.data.regs.get64 .rbp)) := rfl
    have hl664 : E.load 0 664 8 = word st.data.dmem (at' (Fr m) 656) := by
      rw [load_eq (r := 0) rfl hF8.1 (by decide), f8_at hs 656]
    rw [e, hl664, hrbp] at h
    unfold lenG at hlen
    rw [at_at, show (640 + 16 : Nat) = 656 from rfl] at hlen
    have hf' : s.fp < 268435456 := hfp
    simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Width.bits, Bool.or_eq_true,
      decide_eq_true_eq, beq_iff_eq] at h
    rcases h with h | h
    · rw [Nat.mod_eq_of_lt (show s.fp < 2 ^ 64 by omega)] at h
      omega
    · have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show s.fp < 2 ^ 64 by omega)] at this
      omega
  ok_split wF2_f1 with g1 g2 g3 g4 g5 g6 g7 g8 g9
  have hf1 := frR hm1 hwf g3 (r := 0) rfl (by decide)
  have hkp : ∀ q ∈ [Reg64.rbx, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => reg_of hm1 (beq_iff_eq.mp (List.all_eq_true.mp g9 q hq))
  have hb : a2 < 268435456 := kk.kp.b28
  have h12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 a2 := kk.r12
  have hsi : (st1.data.regs.get64 .rsi).toNat = a2 := by
    rw [reg_of hm1 g6]
    show (UnOp.apply .trunc .W32 (st.data.regs.get64 .r12)).toNat = _
    rw [h12, trunc_ofNat (by omega), BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (show a2 < 2 ^ 64 by omega)
  have hv : (st1.data.regs.get64 .rdx, st1.data.regs.get64 .rcx) = wOfK (S.pow (S.note g0 s.fp) s.fp) := by
    rw [reg_of hm1 g7, reg_of hm1 g8]
    show (E.load 1 0 8, BitVec.ofNat 64 0) = _
    rw [load_eq (r := 1) rfl rM (by decide), add_ofNat_zero, hpw]
    rfl
  refine put_call hput kk hf1 (hm1.kept hwf) hm1.df ((reg_of hm1 g1).trans (ptr0 rfl)) hpc1
    ((reg_of hm1 g4).trans ((eval_ptr rfl 280).trans (f8_at hs 272))) hsi (by omega) hv hpt
    (fun q hq => hkp q (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> simp))
    fun st2 hpc2 kk2 hrax2 hcs => .done _ ⟨hpc2, kk2, hrax2, ?_⟩
  rw [reg, hcs .rbp rfl, reg_of hm1 g5]
  exact (eval_ptr rfl 280).trans (f8_at hs 272)

end

end X86.Pilot.ExecScalarsDerefM
