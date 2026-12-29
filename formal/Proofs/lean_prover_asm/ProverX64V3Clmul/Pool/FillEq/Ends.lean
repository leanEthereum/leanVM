module

public import ProverX64V3Clmul.Pool.FillEq.Place
public import ProverX64V3Clmul.Pool.GPowers.Ends

/-!
# The trampoline's prologue, epilogue and task-loop steps (x86-64)

- `prologue_spec`: from the entry (`b0`, then `b1`'s scalar part), `start < stop`: the three
  pushes (RBX, R14, R15, `Saves`) in the 24 bytes below RSP, then `stop` in RCX and the
  environment's word `e` in R9, at `b1`'s load of the constant;
- `jump_spec`: `b1`'s jump to the task loop (`L2`);
- `next_spec`: the loop's end (`L21`, `b3`), the next task or the epilogue (`L22`);
- `pops_spec`: `L22`'s pops of the saved registers, up to `vzeroupper`;
- `ret_spec`: the epilogue's `ret`.

Each runs in any `Host`, the trampoline's blocks placed by `ScalarAt`.
-/

namespace ProverX64V3Clmul.Pool.FillEq

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool ProverX64V3Clmul.Pool.Closure0Closure02
open ProverX64V3Clmul.Calib (frameEnv frame_rsp frame_noWrap load_ret)
open ProverX64V3Clmul.Pool.GPowers (noneS keepsAll reg_of_keepsAll noneS_reg run_noneAcc
  wordAt_of_bytesAt ofNat_wordOf)
open ProverAsm.Runtime (WordAt)

open ProverAsm.Runtime (EnvIn exec_atIn roIn rwIn)

@[expose] public section

/-- The prologue's saved registers in `d`: RBX, R14 and R15 of `m`, in the words 0 to 2 of the 24
bytes below `m`'s RSP. -/
def Saves (m : MachineData) (d : DataMem) : Prop :=
  WordAt d (stackBelow m 24) 8 (reg m .rbx).toNat ∧
    WordAt d (stackBelow m 24 + 8#64) 8 (reg m .r14).toNat ∧
    WordAt d (stackBelow m 24 + 16#64) 8 (reg m .r15).toNat

/-- What the prologue leaves: `stop` in RCX, `e` in R9, RSP 24 below, RSI, RBP, R12 and R13
kept, memory the same but for the pushes, which `Saves` gives. -/
def ProOut (e : BitVec 64) (m m' : MachineData) : Prop :=
  reg m' .rcx = reg m .rdx ∧ reg m' .r9 = e ∧ rspOf m' = stackBelow m 24 ∧
    (∀ r ∈ [Reg64.rsi, .rbp, .r12, .r13], reg m' r = reg m r) ∧
    SameOutside m.dmem m'.dmem (InRange (stackBelow m 24) 24) ∧ Kept m.dmem m'.dmem ∧
    Saves m m'.dmem

end

public section

variable [Host] {k : Nat} {Rd Wr : BitVec 64 → Prop}

/-- **The prologue.** -/
theorem prologue_spec (hS : ScalarAt k) {m : MachineData} {data e : BitVec 64} (hst : StackOk m 24)
    (hdata : reg m .rdi = data) (he : WordAt m.dmem data 8 e.toNat)
    (hnw : data.toNat + 8 ≤ 2 ^ 64) (hap : Apart (stackBelow m 24) 32 data 8)
    (hlt : (reg m .rsi).toNat < (reg m .rdx).toNat) (hRd : ∀ i < 8, Rd (data + BitVec.ofNat 64 i))
    (hfr : ∀ i < 32, Rd (stackBelow m 24 + BitVec.ofNat 64 i) ∧ Wr (stackBelow m 24 + BitVec.ofNat 64 i)) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st ↦ st.pc = Host.addrOf (k + b1Offset + 2) ∧ ProOut e m st.data)
      ⟨m, Host.addrOf (k + b0Offset)⟩ := by
  let env : Env := { frameEnv m m 24 [(data, 8)] with roRegions := [1] }
  have hwf : env.WFRo := (Env.wf_of (env := frameEnv m m 24 [(data, 8)])
    ⟨⟨hst.2.2, frame_noWrap hst⟩, ⟨he.1, hnw⟩, trivial⟩ (List.pairwise_pair.mpr hap)).toWFRo.withRo
      fun _ h ↦ absurd h List.not_mem_nil
  have hin : EnvIn Rd Wr env := EnvIn.of ⟨rwIn hfr, roIn (ro := [1]) (by decide) hRd, trivial⟩
  have hm0 : Match env entryS m := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial trivial
    · exact ((frame_rsp (m := m) 24 0).trans (BitVec.add_zero _)).symm
    · show reg m .rdi = data + BitVec.ofInt 64 0
      rw [hdata]
      exact (BitVec.add_zero _).symm
  refine exec_atIn hS.b0 e0.run hwf hin (fun _ h ↦ by rw [e0_exit] at h; cases h) rfl hm0
    fun st1 hm1 hp1 ↦ ?_
  rw [e0_exit] at hp1
  have hp1' := pc_cond_false hp1 (by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, BitVec.ult, Bool.not_eq_false']
    exact decide_eq_true hlt)
  rw [Nat.add_assoc, b0_next] at hp1'
  refine exec_atIn hS.b1a e1.run hwf hin (fun _ h ↦ by rw [e1_out.1] at h; cases h) hp1' hm1
    fun st2 hm2 hp2 ↦ .done _ ⟨?_, ?_⟩
  · rw [e1_out.1] at hp2
    exact hp2
  obtain ⟨-, hrcx, hr9, hrsp, hkeep, hmem⟩ := e1_out
  have hb0 : env.regions[0]? = some (stackBelow m 24, 32) := rfl
  have hsave : ∀ (j : Nat) (r : Reg64), j < 3 →
      (∀ i < 8, findWrite 0 (8 * j + i) e1.out.mem = some (.reg r, i)) →
      WordAt st2.data.dmem (stackBelow m 24 + BitVec.ofNat 64 (8 * j)) 8 (reg m r).toNat :=
    fun j r hj hw ↦ wordAt_of_bytesAt (hm2.bytesAt_write hb0 (by omega) hw)
  refine ⟨hm2.regs .rcx _ hrcx, ?_, ?_, ?_, ?_, hm2.kept_ro hwf, ?_⟩
  · refine (hm2.regs .r9 _ hr9).trans ?_
    simp only [Sym.eval]
    rw [load_eq_wordOf]
    exact ofNat_wordOf (by
      rw [show env.base 1 + BitVec.ofNat 64 0 = data from BitVec.add_zero _]
      exact he)
  · show reg st2.data .rsp = _
    exact (hm2.regs .rsp _ hrsp).trans (BitVec.add_zero _)
  · intro r hr
    exact reg_of_keepsAll (fun r v h ↦ hm2.regs r v h) hkeep (by
      revert hr; cases r <;> simp)
  · intro q hq
    refine hm2.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hbs, h1, h2⟩ ↦ hq ?_
    rw [hmem] at hw
    have hnw0 := frame_noWrap hst
    unfold NoWrap at hnw0
    simp only [pushes, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> cases hbs <;>
      · rw [inRange_iff (by omega)]
        simp only at h1 h2
        omega
  · refine ⟨?_, ?_, ?_⟩
    · have := hsave 0 .rbx (by decide) (by rw [hmem]; decide)
      rwa [show 8 * 0 = 0 from rfl, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    · exact hsave 1 .r14 (by decide) (by rw [hmem]; decide)
    · exact hsave 2 .r15 (by decide) (by rw [hmem]; decide)

/-- **`b1`'s jump** to the task loop. -/
theorem jump_spec (hS : ScalarAt k) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b1Offset + 3)) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + b4Offset) ∧
      (∀ r, reg st'.data r = reg st.data r) ∧ st'.data.dmem = st.data.dmem) st :=
  run_noneAcc hS.b1j e1j.run (fun _ h ↦ by rw [e1j_out.1] at h; cases h) (by rw [e1j_out.2]; rfl) hpc
    fun st' hr hd hp ↦ .done _ ⟨by rw [e1j_out.1] at hp; exact hp.trans hS.l2,
      fun r ↦ hr r (.reg r) (by rw [e1j_out.2]; exact noneS_reg r), hd⟩

/-- **The loop's end** (`L21`): the next task, `L2`, or the epilogue, `L22`, when it is `stop`. -/
theorem next_spec (hS : ScalarAt k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + b3Offset)) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦
      reg st'.data .rsi = reg st.data .rsi + 1#64 ∧
      st'.pc = (if reg st.data .rsi + 1#64 = reg st.data .rcx then Host.addrOf (k + b24Offset)
        else Host.addrOf (k + b4Offset)) ∧
      (∀ r ∈ [Reg64.rcx, .r9, .rbx, .rbp, .r12, .r13, .r14, .r15, .rsp],
        reg st'.data r = reg st.data r) ∧ st'.data.dmem = st.data.dmem) st := by
  refine run_noneAcc hS.b3 n3.run (fun _ h ↦ by rw [n3_out.1] at h; cases h) n3_out.2.2.2 hpc
    fun st' hr hd hp ↦ ?_
  obtain ⟨hx, hrsi, hkeep, -⟩ := n3_out
  rw [hx] at hp
  have hadd : (Sym.bin .add .W64 (.reg .rsi) (.lit 1)).eval (Env.ofMachine st.data []) =
      reg st.data .rsi + 1#64 := by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
  refine .done _ ⟨(hr _ _ hrsi).trans hadd, ?_, fun r h ↦ reg_of_keepsAll hr hkeep h, hd⟩
  simp only [PcOk, SBool.eval, CmpOp.apply, low_W64, hadd] at hp
  rw [hp, hS.l22, Nat.add_assoc, b3_next]
  by_cases h : reg st.data .rsi + 1#64 = reg st.data .rcx
  · rw [ite_eq_left (by simpa [Sym.eval] using h), ite_eq_left h]
  · rw [ite_eq_right (by simpa [Sym.eval] using h), ite_eq_right h]

/-- **The pops** (`L22`): from RSP 24 below `m0`'s, the saved registers in their words, RBX, R14 and
R15 back, RSP at `m0`'s, up to `vzeroupper`. -/
theorem pops_spec (hS : ScalarAt k) {m0 : MachineData} (hst : StackOk m0 24) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b24Offset)) (hrsp : rspOf st.data = stackBelow m0 24)
    (hsv : Saves m0 st.data.dmem) (hmap : Mapped st.data.dmem (stackBelow m0 24) 32)
    (hfr : ∀ i < 32, Rd (stackBelow m0 24 + BitVec.ofNat 64 i) ∧ Wr (stackBelow m0 24 + BitVec.ofNat 64 i)) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + b24Offset + 4) ∧
      rspOf st'.data = rspOf m0 ∧ st'.data.dmem = st.data.dmem ∧
      (∀ r ∈ [Reg64.rbx, .r14, .r15], reg st'.data r = reg m0 r) ∧
      (∀ r ∈ [Reg64.rbp, .r12, .r13], reg st'.data r = reg st.data r)) st := by
  let env := frameEnv m0 st.data 24 []
  have hwf : env.WF := Env.wf_of ⟨⟨hmap, frame_noWrap hst⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match env exitS st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨by
      show rspOf st.data = stackBelow m0 24 + BitVec.ofInt 64 0
      rw [hrsp]
      exact (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
  refine exec_atIn hS.b24a x24a.run hwf.toWFRo (EnvIn.of ⟨rwIn hfr, trivial⟩) (fun _ h ↦ by rw [x24a_out.1] at h; cases h) hpc hm
    fun st' hm' hp' ↦ .done _ ?_
  obtain ⟨hx, hrbx, hr14, hr15, hrsp', hkeep, hmem⟩ := x24a_out
  rw [hx] at hp'
  have hload : ∀ (o : Nat) (r : Reg64),
      WordAt st.data.dmem (stackBelow m0 24 + BitVec.ofNat 64 o) 8 (reg m0 r).toNat →
        (Sym.load 0 o 8).eval env = reg m0 r := fun o r h ↦ by
    simp only [Sym.eval]
    rw [load_eq_wordOf]
    exact ofNat_wordOf h
  refine ⟨hp', ?_, hm'.dmem_eq hwf hmem, ?_, ?_⟩
  · show reg st'.data .rsp = _
    exact (hm'.regs .rsp _ hrsp').trans (by
      have := frame_rsp (m0 := m0) (m := st.data) (rest := []) 24 0
      rw [BitVec.add_zero] at this
      exact this)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · refine (hm'.regs _ _ hrbx).trans (hload 0 _ ?_)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact hsv.1
    · exact (hm'.regs _ _ hr14).trans (hload 8 _ hsv.2.1)
    · exact (hm'.regs _ _ hr15).trans (hload 16 _ hsv.2.2)
  · intro r hr
    exact reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hkeep hr

/-- **The `ret`**: from RSP at `m0`'s, with `m0`'s return address there, back to it, RSP 8 above,
the registers and memory kept. -/
theorem ret_spec (hS : ScalarAt k) {m0 : MachineData} (hst : StackOk m0 24) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b24Offset + 5)) (hrsp : rspOf st.data = rspOf m0)
    (hmap : Mapped st.data.dmem (stackBelow m0 24) 32)
    (hret : ∀ j < 8, st.data.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) =
      m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j))
    (hfr : ∀ i < 32, Rd (stackBelow m0 24 + BitVec.ofNat 64 i) ∧ Wr (stackBelow m0 24 + BitVec.ofNat 64 i)) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
      st'.data.dmem = st.data.dmem ∧
      (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg st'.data r = reg st.data r)) st := by
  let env := frameEnv m0 st.data 24 []
  have hwf : env.WF := Env.wf_of ⟨⟨hmap, frame_noWrap hst⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match env retS st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨by
      show rspOf st.data = (Sym.ptr 0 ((24 + 0 : Nat) : Int)).eval env
      rw [frame_rsp, BitVec.add_zero, hrsp], trivial⟩ trivial trivial trivial
  refine exec_atIn hS.b24b x24b.run hwf.toWFRo (EnvIn.of ⟨rwIn hfr, trivial⟩) (fun _ h ↦ by rw [x24b_out.1] at h; cases h) hpc hm
    fun st' hm' hp' ↦ .done _ ?_
  obtain ⟨hx, hrsp', hkeep, hmem⟩ := x24b_out
  rw [hx] at hp'
  refine ⟨?_, ?_, hm'.dmem_eq hwf hmem, fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm'.regs r v h)
    hkeep hr⟩
  · simp only [PcOk, Sym.eval] at hp'
    rw [hp']
    exact load_ret hst hret
  · show reg st'.data .rsp = _
    exact (hm'.regs .rsp _ hrsp').trans (frame_rsp (m := st.data) 24 8)

end

end ProverX64V3Clmul.Pool.FillEq
