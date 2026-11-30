module

public import X86.Pilot.ExecScalarsDerefC1

/-!
# `cpu::execute::execute_scalars`: the `Cell` mode's steps

`c1`: `wC1`, `Mem::cell(a2)` (to `MC1`). `c2`: `wC2`, `a2` not written (829, `MC4`) or its cell again (`MC2`). `c4`:
`wC4`, `cell(a3)` (to `MC5`). `c5`: `wC5`, `a3` not written (927, `ML`) or its cell again (`MC6`). `c3`: `wC3`,
`put(a3, a2's word)`; `c6`: `wC6`, `put(a2, a3's word)` (to `MQ`).
-/

namespace X86.Pilot.ExecScalarsDerefM

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsXorDefs X86.Pilot.ExecScalarsXor X86.Pilot.ExecScalarsHeadStep
open X86.Pilot.ExecScalarsFetch X86.Pilot.ExecScalarsDerefDefs X86.Pilot.ExecScalarsCellCall
open X86.Pilot.ExecScalarsXorStep1
open X86.Code.F.Execute_execute_scalars

@[expose] public section

variable [AllocModel] [XHost] {S : Sem} (GR : GRep S)

/-- `MK` through a walk that writes nothing. -/
theorem mk_idle {GR : GRep S} {m : MachineData} {s : StW S.G} {a1 a2 a3 : Nat} {mw : MemW} {g : S.G}
    {st st1 : MachineState} (kk : MK GR m s a1 a2 a3 mw g st) (hall : ∀ q, st1.data.dmem.get? q = st.data.dmem.get? q)
    (hk : Kept st.data.dmem st1.data.dmem) (hdf : st1.data.df = st.data.df) (hrsp : rspOf st1.data = rspOf st.data)
    (hr : ∀ q ∈ [Reg64.r12, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q) :
    MK GR m s a1 a2 a3 mw g st1 :=
  have bd := keep_scr kk.bd kk.dec (fun q _ => hall q) hk hdf hrsp
  kk.mv bd.1 bd.2 (fun _ _ _ _ => hall _) (fun _ _ => hall _) fun q hq => hr q hq

theorem c1 {k : Nat} (hp : Placed code k) (hcell : Spec (Labels.label cellL) MemCell.Pre MemCell.Post)
    {m : MachineData} {s : StW S.G} {st : MachineState} {a1 a2 a3 : Nat} {mw : MemW} {g : S.G}
    (hX : MC GR k m s a1 a2 a3 mw g st) : Eventually stepX (MC1 GR k m s a1 a2 a3 mw g) st := by
  have kk := hX.kk
  have bd := kk.bd
  have hs := bd.stk
  have hF8 := f8_map hs bd
  let E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (k + 791)).toBitVec
  have hwf : E.WF := by env_with [hF8] []
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hm : Match E ExecScalarsXor.SF st.data := by
    match_with using [ExecScalarsXor.SF] [hrsp8] []
  have ld : ∀ o, o + 8 ≤ 1744 → E.load 0 (8 + o) 8 = word st.data.dmem (at' (Fr m) o) := fun o ho => by
    rw [load_eq (r := 0) rfl hF8.1 (by omega_only [ho]), f8_at hs o]
  have hb : a2 < 268435456 := kk.kp.b28
  have h12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 a2 := kk.r12
  walk_open hp wC1 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  ok_split wC1_f0 with g1 g2 g3 g4 g5 g6 g7 g8 g9
  have hf1 := frR hm1 hwf g3 (r := 0) rfl (by decide)
  have hkp : ∀ q ∈ [Reg64.rbx, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => reg_of hm1 (beq_iff_eq.mp (List.all_eq_true.mp g9 q hq))
  have hcx : st1.data.regs.get64 .rcx = BitVec.ofNat 64 a2 := by
    rw [reg_of hm1 g7]
    show UnOp.apply .trunc .W32 (st.data.regs.get64 .r12) = _
    rw [h12, trunc_ofNat (by omega)]
  refine cell_mk hcell kk hf1 (hm1.kept hwf) hm1.df ((reg_of hm1 g1).trans (ptr0 rfl)) hpc1
    ((reg_of hm1 g4).trans kk.r15) ((reg_of hm1 g5).trans (ld 280 (by decide)))
    ((reg_of hm1 g6).trans (ld 288 (by decide))) (by omega) hcx (fun q hq => hkp q (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> simp)) fun st2 hpc2 kk2 hcl hcs => .done _ ⟨hpc2, kk2, ?_, hcl⟩
  rw [reg, hcs .rbp rfl, reg_of hm1 g8]
  exact (eval_ptr rfl 280).trans (f8_at hs 272)

theorem c2 {k : Nat} (hp : Placed code k) (hcell : Spec (Labels.label cellL) MemCell.Pre MemCell.Post)
    {m : MachineData} {s : StW S.G} {st : MachineState} {a1 a2 a3 : Nat} {mw : MemW} {g : S.G}
    (hX : MC1 GR k m s a1 a2 a3 mw g st) {Q : MachineState → Prop}
    (hw : mw.written a2 = true → ∀ st', MC2 GR k m s a1 a2 a3 mw g st' → Eventually stepX Q st')
    (hn : mw.written a2 = false → ∀ st', MC4 GR k m s a1 a2 a3 mw g st' → Eventually stepX Q st') :
    Eventually stepX Q st := by
  have kk := hX.kk
  have bd := kk.bd
  have hs := bd.stk
  have hF8 := f8_map hs bd
  let E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (k + 798)).toBitVec
  have hwf : E.WF := by env_with [hF8] []
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hm : Match E ExecScalarsXor.SF st.data := by
    match_with using [ExecScalarsXor.SF] [hrsp8] []
  have ld : ∀ o, o + 8 ≤ 1744 → E.load 0 (8 + o) 8 = word st.data.dmem (at' (Fr m) o) := fun o ho => by
    rw [load_eq (r := 0) rfl hF8.1 (by omega_only [ho]), f8_at hs o]
  have hcmp := st_test hs hF8.1 (vars := fun _ => 0) (ret := (Host.addrOf (k + 798)).toBitVec) hX.cl
  have e : SBool.eval E (.not (.cmp .eq .W8 (.load 0 92 1) (.lit 2))) =
    !SBool.eval E (.cmp .eq .W8 (.load 0 92 1) (.lit 2)) := rfl
  have hb : a2 < 268435456 := kk.kp.b28
  have h12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 a2 := kk.r12
  walk_open hp wC2 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  · have h : SBool.eval E (.not (.cmp .eq .W8 (.load 0 92 1) (.lit 2))) = true := hc1.1
    rw [e, hcmp] at h
    have hw' : mw.written a2 = false := by simpa using h
    ok_split wC2_f0 with g1 g2 g3 g4
    have hf1 := frR hm1 hwf g3 (r := 0) rfl (by decide)
    have hall : ∀ q, st1.data.dmem.get? q = st.data.dmem.get? q :=
      fun q => hf1 q fun ⟨_, hp', _⟩ => by simp at hp'
    have hkp : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => reg_of hm1 (beq_iff_eq.mp (List.all_eq_true.mp g4 q hq))
    refine hn hw' st1 ⟨hpc1, mk_idle kk hall (hm1.kept hwf) hm1.df
      (((reg_of hm1 g1).trans ((eval_ptr rfl 8).trans (f8_add hs))).trans bd.rsp.symm) fun q hq => hkp q (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> simp), ?_, hw'⟩
    rw [reg, hkp .rbp (by simp)]
    exact hX.rbp
  have h : SBool.eval E (.not (.cmp .eq .W8 (.load 0 92 1) (.lit 2))) = false := hc1.1
  rw [e, hcmp] at h
  have hw' : mw.written a2 = true := by simpa using h
  ok_split wC2_f1 with g1 g2 g3 g4 g5 g6 g7 g8
  have hf1 := frR hm1 hwf g3 (r := 0) rfl (by decide)
  have hkp : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => reg_of hm1 (beq_iff_eq.mp (List.all_eq_true.mp g8 q hq))
  have hcx : st1.data.regs.get64 .rcx = BitVec.ofNat 64 a2 := by
    rw [reg_of hm1 g7]
    show UnOp.apply .trunc .W32 (st.data.regs.get64 .r12) = _
    rw [h12, trunc_ofNat (by omega)]
  refine cell_mk hcell kk hf1 (hm1.kept hwf) hm1.df ((reg_of hm1 g1).trans (ptr0 rfl)) hpc1
    ((reg_of hm1 g4).trans kk.r15) ((reg_of hm1 g5).trans (ld 280 (by decide)))
    ((reg_of hm1 g6).trans (ld 288 (by decide))) (by omega) hcx (fun q hq => hkp q (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> simp)) fun st2 hpc2 kk2 hcl hcs => hw hw' st2 ⟨hpc2, kk2, ?_, hcl, hw'⟩
  rw [reg, hcs .rbp rfl, hkp .rbp (by simp)]
  exact hX.rbp

theorem c4 {k : Nat} (hp : Placed code k) (hcell : Spec (Labels.label cellL) MemCell.Pre MemCell.Post)
    {m : MachineData} {s : StW S.G} {st : MachineState} {a1 a2 a3 : Nat} {mw : MemW} {g : S.G}
    (hX : MC4 GR k m s a1 a2 a3 mw g st) : Eventually stepX (MC5 GR k m s a1 a2 a3 mw g) st := by
  have kk := hX.kk
  have bd := kk.bd
  have hs := bd.stk
  have hF8 := f8_map hs bd
  let E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (k + 836)).toBitVec
  have hwf : E.WF := by env_with [hF8] []
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hm : Match E ExecScalarsXor.SF st.data := by
    match_with using [ExecScalarsXor.SF] [hrsp8] []
  have ld : ∀ o, o + 8 ≤ 1744 → E.load 0 (8 + o) 8 = word st.data.dmem (at' (Fr m) o) := fun o ho => by
    rw [load_eq (r := 0) rfl hF8.1 (by omega_only [ho]), f8_at hs o]
  have hc : a3 < 268435456 := kk.kp.c28
  have l16 : E.load 0 16 8 = BitVec.ofNat 64 a3 := (ld 8 (by decide)).trans kk.w8
  walk_open hp wC4 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  ok_split wC4_f0 with g1 g2 g3 g4 g5 g6 g7 g8 g9
  have hf1 := frR hm1 hwf g3 (r := 0) rfl (by decide)
  have hkp : ∀ q ∈ [Reg64.rbp, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => reg_of hm1 (beq_iff_eq.mp (List.all_eq_true.mp g9 q hq))
  have hcx : st1.data.regs.get64 .rcx = BitVec.ofNat 64 a3 := by
    rw [reg_of hm1 g7]
    show UnOp.apply .trunc .W32 (E.load 0 16 8) = _
    rw [l16, trunc_ofNat (by omega)]
  refine cell_mk hcell kk hf1 (hm1.kept hwf) hm1.df ((reg_of hm1 g1).trans (ptr0 rfl)) hpc1
    ((reg_of hm1 g4).trans kk.r15) ((reg_of hm1 g5).trans (ld 280 (by decide)))
    ((reg_of hm1 g6).trans (ld 288 (by decide))) (by omega) hcx (fun q hq => hkp q (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> simp))
    fun st2 hpc2 kk2 hcl hcs => .done _ ⟨hpc2, kk2, ?_, ?_, hcl, hX.wa⟩
  · rw [reg, hcs .rbp rfl, hkp .rbp (by simp)]
    exact hX.rbp
  · rw [reg, hcs .rbx rfl, reg_of hm1 g8]
    exact l16

theorem c5 {k : Nat} (hp : Placed code k) (hcell : Spec (Labels.label cellL) MemCell.Pre MemCell.Post)
    {m : MachineData} {s : StW S.G} {st : MachineState} {a1 a2 a3 : Nat} {mw : MemW} {g : S.G}
    (hX : MC5 GR k m s a1 a2 a3 mw g st) {Q : MachineState → Prop}
    (hw : mw.written a3 = true → ∀ st', MC6 GR k m s a1 a2 a3 mw g st' → Eventually stepX Q st')
    (hn : mw.written a3 = false → ∀ st', ML GR k m s a1 a2 a3 mw g st' → Eventually stepX Q st') :
    Eventually stepX Q st := by
  have kk := hX.kk
  have bd := kk.bd
  have hs := bd.stk
  have hF8 := f8_map hs bd
  let E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (k + 843)).toBitVec
  have hwf : E.WF := by env_with [hF8] []
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hm : Match E ExecScalarsXor.SF st.data := by
    match_with using [ExecScalarsXor.SF] [hrsp8] []
  have ld : ∀ o, o + 8 ≤ 1744 → E.load 0 (8 + o) 8 = word st.data.dmem (at' (Fr m) o) := fun o ho => by
    rw [load_eq (r := 0) rfl hF8.1 (by omega_only [ho]), f8_at hs o]
  have hcmp := st_test hs hF8.1 (vars := fun _ => 0) (ret := (Host.addrOf (k + 843)).toBitVec) hX.cl
  have e : SBool.eval E (.not (.cmp .eq .W8 (.load 0 92 1) (.lit 2))) =
    !SBool.eval E (.cmp .eq .W8 (.load 0 92 1) (.lit 2)) := rfl
  have hc : a3 < 268435456 := kk.kp.c28
  have hbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 a3 := hX.rbx
  walk_open hp wC5 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  · have h : SBool.eval E (.not (.cmp .eq .W8 (.load 0 92 1) (.lit 2))) = true := hc1.1
    rw [e, hcmp] at h
    have hw' : mw.written a3 = false := by simpa using h
    ok_split wC5_f0 with g1 g2 g3 g4
    have hf1 := frR hm1 hwf g3 (r := 0) rfl (by decide)
    have hall : ∀ q, st1.data.dmem.get? q = st.data.dmem.get? q :=
      fun q => hf1 q fun ⟨_, hp', _⟩ => by simp at hp'
    have hkp : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => reg_of hm1 (beq_iff_eq.mp (List.all_eq_true.mp g4 q hq))
    refine hn hw' st1 ⟨hpc1, mk_idle kk hall (hm1.kept hwf) hm1.df
      (((reg_of hm1 g1).trans ((eval_ptr rfl 8).trans (f8_add hs))).trans bd.rsp.symm) fun q hq => hkp q (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> simp), ?_, ?_, hX.wa, hw'⟩
    · rw [reg, hkp .rbp (by simp)]
      exact hX.rbp
    · rw [reg, hkp .rbx (by simp)]
      exact hX.rbx
  have h : SBool.eval E (.not (.cmp .eq .W8 (.load 0 92 1) (.lit 2))) = false := hc1.1
  rw [e, hcmp] at h
  have hw' : mw.written a3 = true := by simpa using h
  ok_split wC5_f1 with g1 g2 g3 g4 g5 g6 g7 g8
  have hf1 := frR hm1 hwf g3 (r := 0) rfl (by decide)
  have hkp : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => reg_of hm1 (beq_iff_eq.mp (List.all_eq_true.mp g8 q hq))
  have hcx : st1.data.regs.get64 .rcx = BitVec.ofNat 64 a3 := by
    rw [reg_of hm1 g7]
    show UnOp.apply .trunc .W32 (st.data.regs.get64 .rbx) = _
    rw [hbx, trunc_ofNat (by omega)]
  refine cell_mk hcell kk hf1 (hm1.kept hwf) hm1.df ((reg_of hm1 g1).trans (ptr0 rfl)) hpc1
    ((reg_of hm1 g4).trans kk.r15) ((reg_of hm1 g5).trans (ld 280 (by decide)))
    ((reg_of hm1 g6).trans (ld 288 (by decide))) (by omega) hcx (fun q hq => hkp q (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> simp))
    fun st2 hpc2 kk2 hcl hcs => hw hw' st2 ⟨hpc2, kk2, ?_, hcl, hX.wa, hw'⟩
  rw [reg, hcs .rbp rfl, hkp .rbp (by simp)]
  exact hX.rbp

end

end X86.Pilot.ExecScalarsDerefM
