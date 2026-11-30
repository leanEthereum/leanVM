module

public import X86.Pilot.ExecScalarsDerefM0
public import X86.Pilot.ExecScalarsGKeep2

/-!
# `cpu::execute::execute_scalars`: the `Pc` and `Fp` modes' `note`

`p1`: `wP1`, `GPow::note(&mut g, pc + 2)` by `NoteSpec`, `Body` after it by `keep_g` (to `MPn`). `f1`: `wF1`,
`note(&mut g, fp)` likewise (to `MFn`).
-/

namespace X86.Pilot.ExecScalarsDerefM

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsXorDefs X86.Pilot.ExecScalarsXor X86.Pilot.ExecScalarsHeadStep
open X86.Pilot.ExecScalarsFetch X86.Pilot.ExecScalarsGSpec X86.Pilot.ExecScalarsGKeep X86.Pilot.ExecScalarsDerefDefs
open X86.Code.F.Execute_execute_scalars

@[expose] public section

variable [AllocModel] [XHost]

/-- **A `note` call from the loop**: from a call leaf whose walk wrote the return slot only, with `n` in RSI, the
`GPow` noted at `n`, `Body` and `MK` after it. -/
theorem note_call {S : Sem} {GR : GRep S} (hnote : NoteSpec GR) {m : MachineData} {s : StW S.G}
    {st st1 : MachineState} {a1 a2 a3 n : Nat} {mw : MemW} {g : S.G} {k i0 : Nat} {E : Env}
    (kk : MK GR m s a1 a2 a3 mw g st)
    (hf1 : SameOutside st.data.dmem st1.data.dmem fun q => ∃ p ∈ [((0 : Nat), (0 : Nat), (8 : Nat))],
      (F8 m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (F8 m).toNat + p.2.2)
    (hk1 : Kept st.data.dmem st1.data.dmem) (hdf1 : st1.data.df = st.data.df) (hrsp1 : rspOf st1.data = F8 m)
    (hpc1 : Stop.Ok E k st1 (.call noteL i0)) (hrdi : st1.data.regs.get64 .rdi = at' (Fr m) 640)
    (hsi : (st1.data.regs.get64 .rsi).toNat = n) (hn : n < 2 ^ 30)
    (hkp : ∀ q ∈ [Reg64.r12, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q)
    {Q : MachineState → Prop}
    (hc : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + i0) → MK GR m s a1 a2 a3 mw (S.note g n) st2 →
      (∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r) → Eventually stepX Q st2) :
    Eventually stepX Q st1 := by
  have bd := kk.bd
  have hs := bd.stk
  have hscr : SameOutside st.data.dmem st1.data.dmem (Scr m) := hf1.mono fun q hq => scr_of8 hs (by decide) hq
  obtain ⟨bF, dF⟩ := keep_scr (st' := frSt st st1.data) bd kk.dec hscr hk1 hdf1 rfl
  have hGC := gCallAt_of bF (d1 := st1.data) rfl rfl hrsp1
  have hPre : NotePre GR st1.data := by
    refine ⟨?_, by rw [reg, hsi]; exact hn⟩
    show GCallAt GR st1.data (reg st1.data .rdi)
    rw [reg, hrdi]
    exact hGC
  refine call_leaf hpc1 hnote hPre fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨he, hcs, hdf2⟩ := hq
  simp only [reg] at he
  have eg : GR.dec st1.data.dmem (at' (Fr m) 640) = g := dF.2.1
  simp only [hrdi, hsi, eg] at he
  rw [win_eq hs hrsp1] at he
  have hrsp2 : rspOf st2.data = Fr m := hsp2.trans (by rw [hrsp1]; exact f8_add hs)
  obtain ⟨b2, d2⟩ := keep_g bF (gEff_mono he fun _ h => .inr h) dF hdf2 (hrsp2.trans bd.rsp.symm)
  refine hc st2 hpc2 (kk.mv b2 d2 (fun o ho => ?_)
    (agree_trans (walk_agree hs hf1 (by decide) (by decide)) (fr_callG bF he (by decide) (.inl (by decide))))
    fun q hq => ?_) hcs
  · simp only [mkW, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl <;>
      exact agree_trans (walk_agree hs hf1 (by decide) (by decide)) (fr_callG bF he (by decide) (.inl (by decide)))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> rw [reg, reg, hcs _ rfl, hkp _ (by simp)]

theorem p1 {S : Sem} (GR : GRep S) {k : Nat} (hp : Placed code k) (hnote : NoteSpec GR) {m : MachineData}
    {s : StW S.G} {st : MachineState} {a1 a2 a3 : Nat} {mw : MemW} {g : S.G} (hX : MP GR k m s a1 a2 a3 mw g st) :
    Eventually stepX (MPn GR k m s a1 a2 a3 mw (S.note g (s.pc + 2))) st := by
  have kk := hX.kk
  have bd := kk.bd
  have hs := bd.stk
  have hF8 := f8_map hs bd
  let E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (k + 511)).toBitVec
  have hwf : E.WF := by env_with [hF8] []
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hm : Match E ExecScalarsXor.SF st.data := by
    match_with using [ExecScalarsXor.SF] [hrsp8] []
  have hsm := bd.prog.small
  have hlt := hX.lt
  have hrbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 s.pc := hX.rbx
  have hadd : (Sym.bin .add .W64 (.reg .rbx) (.lit 2)).eval E = BitVec.ofNat 64 (s.pc + 2) := by
    show BinOp.apply .add .W64 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 2) = _
    rw [hrbx, ExecScalarsSetStep1.add_ofNat, Nat.add_comm]
  walk_open hp wP1 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  ok_split wP1_f0 with g1 g2 g3 g4 g5 g6 g7
  have hf1 := frR hm1 hwf g3 (r := 0) rfl (by decide)
  have hkp : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => reg_of hm1 (beq_iff_eq.mp (List.all_eq_true.mp g7 q hq))
  have hsi : (st1.data.regs.get64 .rsi).toNat = s.pc + 2 := by
    rw [reg_of hm1 g5, hadd, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (show s.pc + 2 < 2 ^ 64 by omega)
  have hn : s.pc + 2 < 2 ^ 30 := by omega
  refine note_call hnote kk hf1 (hm1.kept hwf) hm1.df ((reg_of hm1 g1).trans (ptr0 rfl)) hpc1
    ((reg_of hm1 g4).trans ((eval_ptr rfl 648).trans (f8_at hs 640))) hsi hn
    (fun q hq => hkp q (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> simp)) fun st2 hpc2 kk2 hcs => .done _ ⟨hpc2, kk2, ?_, ?_⟩
  · rw [reg, hcs .rbx rfl, hkp .rbx (by simp)]
    exact hX.rbx
  · rw [reg, hcs .r13 rfl, reg_of hm1 g6]
    exact hadd

theorem f1 {S : Sem} (GR : GRep S) {k : Nat} (hp : Placed code k) (hnote : NoteSpec GR) {m : MachineData}
    {s : StW S.G} {st : MachineState} {a1 a2 a3 : Nat} {mw : MemW} {g : S.G} (hX : MF GR k m s a1 a2 a3 mw g st) :
    Eventually stepX (MFn GR k m s a1 a2 a3 mw (S.note g s.fp)) st := by
  have kk := hX.kk
  have bd := kk.bd
  have hs := bd.stk
  have hF8 := f8_map hs bd
  let E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (k + 774)).toBitVec
  have hwf : E.WF := by env_with [hF8] []
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hm : Match E ExecScalarsXor.SF st.data := by
    match_with using [ExecScalarsXor.SF] [hrsp8] []
  have hfp : s.fp < 268435456 := kk.kp.ok.fpc
  have hrbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 s.fp := hX.rbp
  walk_open hp wF1 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  ok_split wF1_f0 with g1 g2 g3 g4 g5 g6
  have hf1 := frR hm1 hwf g3 (r := 0) rfl (by decide)
  have hkp : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => reg_of hm1 (beq_iff_eq.mp (List.all_eq_true.mp g6 q hq))
  have hsi : (st1.data.regs.get64 .rsi).toNat = s.fp := by
    rw [reg_of hm1 g5]
    show (st.data.regs.get64 .rbp).toNat = _
    rw [hrbp, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (show s.fp < 2 ^ 64 by omega)
  have hn : s.fp < 2 ^ 30 := by omega
  refine note_call hnote kk hf1 (hm1.kept hwf) hm1.df ((reg_of hm1 g1).trans (ptr0 rfl)) hpc1
    ((reg_of hm1 g4).trans ((eval_ptr rfl 648).trans (f8_at hs 640))) hsi hn
    (fun q hq => hkp q (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> simp)) fun st2 hpc2 kk2 hcs => .done _ ⟨hpc2, kk2, ?_⟩
  rw [reg, hcs .rbp rfl, hkp .rbp (by simp)]
  exact hX.rbp

end

end X86.Pilot.ExecScalarsDerefM
