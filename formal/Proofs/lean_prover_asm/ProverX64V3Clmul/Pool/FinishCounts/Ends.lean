module

public import ProverX64V3Clmul.Pool.FinishCounts.Task
public import ProverX64V3Clmul.Calib.Run
public import ProverX64V3Clmul.Pool.GPowers.Ends

/-!
# The count pass's prologue, task loop's end and epilogue (x86-64)

- `prologue_spec`: from the entry (`b0`, `b1`), `start < stop`: the seven pushes (`stop` over the
  first, RBX, R12 to R15, RBP, `Saves`) in the 56 bytes below RSP, the environment's word `e` in R8,
  then the task loop (`L2`, `b4`);
- `next_spec`: the task loop's end (`L21`, `b3`): the next task, or the epilogue (`L22`) when it is
  `stop`, the word at RSP;
- `epilogue_spec`: `L22` (`b27`) pops the saved registers and returns.
-/

namespace ProverX64V3Clmul.Pool.FinishCounts

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool
open ProverX64V3Clmul.Execute.FinishClosure2Closure0
open ProverX64V3Clmul.Pool.GPowers (keepsAll reg_of_keepsAll wordAt_of_bytesAt ofNat_wordOf)
open ProverX64V3Clmul.Calib (frameEnv frame_rsp frame_noWrap load_ret stackBelow_toNat)
open ProverAsm.Runtime (WordAt)
open ProverAsm.Runtime (EnvIn exec_atIn roIn rwIn bytes_words inRange_add_ofNat)

@[expose] public section

/-- The prologue's words in `d`: `stop` (RDX), then RBX, R12 to R15 and RBP of `m`, in the 56 bytes
below `m`'s RSP. -/
def Saves (m : MachineData) (d : DataMem) : Prop :=
  WordAt d (stackBelow m 56) 8 (reg m .rdx).toNat ∧
    WordAt d (stackBelow m 56 + 8#64) 8 (reg m .rbx).toNat ∧
    WordAt d (stackBelow m 56 + 16#64) 8 (reg m .r12).toNat ∧
    WordAt d (stackBelow m 56 + 24#64) 8 (reg m .r13).toNat ∧
    WordAt d (stackBelow m 56 + 32#64) 8 (reg m .r14).toNat ∧
    WordAt d (stackBelow m 56 + 40#64) 8 (reg m .r15).toNat ∧
    WordAt d (stackBelow m 56 + 48#64) 8 (reg m .rbp).toNat

/-- What the prologue leaves: `e` in R8, RSP 56 below, RSI kept, memory the same but for the
pushes, which `Saves` gives. -/
def ProOut (e : BitVec 64) (m m' : MachineData) : Prop :=
  reg m' .r8 = e ∧ rspOf m' = stackBelow m 56 ∧ reg m' .rsi = reg m .rsi ∧
    SameOutside m.dmem m'.dmem (InRange (stackBelow m 56) 56) ∧ Kept m.dmem m'.dmem ∧
    Saves m m'.dmem ∧ m'.df = m.df

end

public section

variable [Host] {k : Nat} {Rd Wr : BitVec 64 → Prop}

/-- **The prologue.** -/
theorem prologue_spec (hp : Placed code k) {m : MachineData} {data e : BitVec 64}
    (hst : StackOk m 56) (hdata : reg m .rdi = data) (he : WordAt m.dmem data 8 e.toNat)
    (hnw : data.toNat + 8 ≤ 2 ^ 64) (hap : Apart (stackBelow m 56) 64 data 8)
    (hlt : (reg m .rsi).toNat < (reg m .rdx).toNat)
    (hfr : ∀ i < 64, Rd (stackBelow m 56 + BitVec.ofNat 64 i) ∧ Wr (stackBelow m 56 + BitVec.ofNat 64 i))
    (hrd : ∀ i < 8, Rd (data + BitVec.ofNat 64 i)) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st ↦ st.pc = Host.addrOf (k + b4Offset) ∧ ProOut e m st.data)
      ⟨m, Host.addrOf (k + b0Offset)⟩ := by
  let env : Env := { frameEnv m m 56 [(data, 8)] with roRegions := [1] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨hst.2.2, frame_noWrap hst⟩, ⟨he.1, hnw⟩, trivial⟩ ?_
    intro r r' b b' n n' hr hne h1 h2
    have hr2 : r < 2 := (List.getElem?_eq_some_iff.mp h1).1
    have hr2' : r' < 2 := (List.getElem?_eq_some_iff.mp h2).1
    have hr1 : r = 0 := by simp only [env, List.mem_singleton] at hr; omega
    have hr0 : r' = 1 := by omega
    subst hr1 hr0
    cases h1
    cases h2
    exact hap
  have hin : EnvIn Rd Wr env := EnvIn.of ⟨rwIn hfr, roIn (ro := [1]) (by decide) hrd, trivial⟩
  have hm0 : Match env entryS m := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial trivial
    · exact ((frame_rsp (m := m) 56 0).trans (BitVec.add_zero _)).symm
    · show reg m .rdi = data + BitVec.ofInt 64 0
      rw [hdata]
      exact (BitVec.add_zero _).symm
  refine exec_atIn (at_code hp b0_in_code (by decide)) e0.run hwf hin
    (fun _ h ↦ by rw [e0_exit] at h; cases h) rfl hm0 fun st1 hm1 hp1 ↦ ?_
  rw [e0_exit] at hp1
  have hp1' := pc_cond_false hp1 (by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, BitVec.ult, Bool.not_eq_false']
    exact decide_eq_true hlt)
  rw [Nat.add_assoc, b0_next] at hp1'
  refine exec_atIn (at_code hp b1_in_code (by decide)) e1.run hwf hin
    (fun _ h ↦ by rw [e1_out.1] at h; cases h) hp1' hm1 fun st2 hm2 hp2 ↦ .done _ ⟨?_, ?_⟩
  · rw [e1_out.1] at hp2
    simp only [PcOk] at hp2
    exact hp2.trans (hp.label label_2_at)
  obtain ⟨-, hr8, hrsp, hkeep, hmem⟩ := e1_out
  have hb0 : env.regions[0]? = some (stackBelow m 56, 64) := rfl
  have hsave : ∀ (j : Nat) (r : Reg64), j < 7 →
      (∀ i < 8, findWrite 0 (8 * j + i) e1.out.mem = some (.reg r, i)) →
      WordAt st2.data.dmem (stackBelow m 56 + BitVec.ofNat 64 (8 * j)) 8 (reg m r).toNat :=
    fun j r hj hw ↦ wordAt_of_bytesAt (hm2.bytesAt_write hb0 (by omega) hw)
  refine ⟨?_, ?_, reg_of_keepsAll (fun r v h ↦ hm2.regs r v h) hkeep (by simp), ?_,
    hm2.kept_ro hwf, ?_, hm2.df⟩
  · refine (hm2.regs .r8 _ hr8).trans ?_
    simp only [Sym.eval]
    rw [load_eq_wordOf]
    exact ofNat_wordOf (by
      rw [show env.base 1 + BitVec.ofNat 64 0 = data from BitVec.add_zero _]
      exact he)
  · show reg st2.data .rsp = _
    exact (hm2.regs .rsp _ hrsp).trans (BitVec.add_zero _)
  · intro q hq
    refine hm2.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hbs, h1, h2⟩ ↦ hq ?_
    rw [hmem] at hw
    have hnw0 := frame_noWrap hst
    unfold NoWrap at hnw0
    simp only [pushes, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hbs <;>
      · rw [inRange_iff (by omega)]
        simp only at h1 h2
        omega
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := hsave 0 .rdx (by decide) (by rw [hmem]; decide)
      rwa [show 8 * 0 = 0 from rfl, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    · exact hsave 1 .rbx (by decide) (by rw [hmem]; decide)
    · exact hsave 2 .r12 (by decide) (by rw [hmem]; decide)
    · exact hsave 3 .r13 (by decide) (by rw [hmem]; decide)
    · exact hsave 4 .r14 (by decide) (by rw [hmem]; decide)
    · exact hsave 5 .r15 (by decide) (by rw [hmem]; decide)
    · exact hsave 6 .rbp (by decide) (by rw [hmem]; decide)

/-- **The task loop's end** (`L21`): the next task, `L2`, or the epilogue, `L22`, when it is the
word `stop` at RSP. -/
theorem next_spec (hp : Placed code k) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b3Offset)) {stop : Nat}
    (hw : WordAt st.data.dmem (rspOf st.data) 8 stop) (hnw : (rspOf st.data).toNat + 8 ≤ 2 ^ 64)
    (hrd : ∀ i < 8, Rd (rspOf st.data + BitVec.ofNat 64 i)) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦
      reg st'.data .rsi = reg st.data .rsi + 1#64 ∧
      st'.pc = (if reg st.data .rsi + 1#64 = BitVec.ofNat 64 stop then Host.addrOf (k + b27Offset)
        else Host.addrOf (k + b4Offset)) ∧
      (∀ r ∈ [Reg64.r8, .rsp], reg st'.data r = reg st.data r) ∧ st'.data.dmem = st.data.dmem ∧
      st'.data.df = st.data.df) st := by
  let env : Env := { Env.ofMachine st.data [(rspOf st.data, 8)] with roRegions := [0] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨hw.1, hnw⟩, trivial⟩ ?_
    intro r r' b b' n n' hr _ h1 _
    have : r < 1 := (List.getElem?_eq_some_iff.mp h1).1
    exact absurd (show r ∈ [0] by simp; omega) hr
  have hm : Match env nextS st.data :=
    match_ofMachine_ro ⟨rfl, trivial⟩ ⟨(BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
  obtain ⟨hx, hrsi, hrsp, hkeep, hmem⟩ := f3_out
  refine exec_atIn (at_code hp b3_in_code (by decide)) f3.run hwf
    (EnvIn.of ⟨roIn (ro := [0]) (by decide) hrd, trivial⟩)
    (fun _ h ↦ by rw [hx] at h; cases h) hpc hm fun st' hm' hp' ↦ .done _ ⟨?_, ?_, ?_,
      hm'.dmem_eq_ro hwf hmem, hm'.df⟩
  · exact (hm'.regs .rsi _ hrsi).trans (by
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rfl)
  · rw [hx] at hp'
    simp only [PcOk] at hp'
    have hld : env.load 0 0 8 = BitVec.ofNat 64 stop := by
      rw [load_eq_wordOf, show env.base 0 + BitVec.ofNat 64 0 = rspOf st.data from
        BitVec.add_zero _]
      exact congrArg (BitVec.ofNat 64) hw.2
    have he : (SBool.cmp .eq .W64 (.bin .add .W64 (.reg .rsi) (.lit 1)) (.load 0 0 8)).eval env =
        (reg st.data .rsi + 1#64 == BitVec.ofNat 64 stop) := by
      simp only [SBool.eval, Sym.eval, hld, BinOp.apply, low_W64, ext_W64, CmpOp.apply]
      rfl
    rw [hp', he, show Kraken.label! label_22 = Host.addrOf (k + b27Offset) from
      hp.label label_22_at, Nat.add_assoc, b3_next]
    by_cases h : reg st.data .rsi + 1#64 = BitVec.ofNat 64 stop
    · rw [ite_eq_left (by simp [h]), ite_eq_left h]
    · rw [ite_eq_right (by simpa using h), ite_eq_right h]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hkeep (by simp)
    · exact (hm'.regs .rsp _ hrsp).trans (BitVec.add_zero _)

/-- **The epilogue**: from `L22`, RSP 56 below `m0`'s, the saved registers in their words and
`m0`'s return address at its RSP, `ret` to it, RBX, R12 to R15 and RBP back. -/
theorem epilogue_spec (hp : Placed code k) {m0 : MachineData} (hst : StackOk m0 56)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b27Offset))
    (hrsp : rspOf st.data = stackBelow m0 56) (hsv : Saves m0 st.data.dmem)
    (hmap : Mapped st.data.dmem (stackBelow m0 56) 64)
    (hret : ∀ j < 8, st.data.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) =
      m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j))
    (hfr : ∀ i < 64, Rd (stackBelow m0 56 + BitVec.ofNat 64 i) ∧ Wr (stackBelow m0 56 + BitVec.ofNat 64 i)) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
      st'.data.dmem = st.data.dmem ∧
      (∀ r ∈ [Reg64.rbx, .r12, .r13, .r14, .r15, .rbp], reg st'.data r = reg m0 r) ∧
      st'.data.df = st.data.df) st := by
  let env := frameEnv m0 st.data 56 []
  have hwf : env.WF := Env.wf_of ⟨⟨hmap, frame_noWrap hst⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match env exitS st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨by
      show rspOf st.data = stackBelow m0 56 + BitVec.ofInt 64 0
      rw [hrsp]
      exact (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
  refine exec_atIn (at_code hp b27_in_code (by decide)) x27.run hwf.toWFRo (EnvIn.of ⟨rwIn hfr, trivial⟩)
    (fun _ h ↦ by rw [x27_out.1] at h; cases h) hpc hm fun st' hm' hp' ↦ .done _ ?_
  obtain ⟨hx, hrbx, hr12, hr13, hr14, hr15, hrbp, hrsp', hmem⟩ := x27_out
  rw [hx] at hp'
  have hload : ∀ (o : Nat) (r : Reg64),
      WordAt st.data.dmem (stackBelow m0 56 + BitVec.ofNat 64 o) 8 (reg m0 r).toNat →
        (Sym.load 0 o 8).eval env = reg m0 r := fun o r h ↦ by
    simp only [Sym.eval]
    rw [load_eq_wordOf]
    exact ofNat_wordOf h
  refine ⟨?_, ?_, hm'.dmem_eq hwf hmem, ?_, hm'.df⟩
  · simp only [PcOk, Sym.eval] at hp'
    rw [hp']
    exact load_ret hst hret
  · show reg st'.data .rsp = _
    exact (hm'.regs .rsp _ hrsp').trans (frame_rsp (m := st.data) 56 8)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hm'.regs _ _ hrbx).trans (hload 8 _ hsv.2.1)
    · exact (hm'.regs _ _ hr12).trans (hload 16 _ hsv.2.2.1)
    · exact (hm'.regs _ _ hr13).trans (hload 24 _ hsv.2.2.2.1)
    · exact (hm'.regs _ _ hr14).trans (hload 32 _ hsv.2.2.2.2.1)
    · exact (hm'.regs _ _ hr15).trans (hload 40 _ hsv.2.2.2.2.2.1)
    · exact (hm'.regs _ _ hrbp).trans (hload 48 _ hsv.2.2.2.2.2.2)

end

end ProverX64V3Clmul.Pool.FinishCounts
