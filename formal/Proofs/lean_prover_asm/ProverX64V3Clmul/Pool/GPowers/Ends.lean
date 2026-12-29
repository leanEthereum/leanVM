module

public import ProverX64V3Clmul.Pool.GPowers.Place
public import ProverX64V3Clmul.Calib.Run
public import ProverAsm.Runtime.Bytes

/-!
# The trampoline's prologue, epilogue and task-loop steps (x86-64)

- `prologue_spec`: from the entry (`b0`, then `b1`'s scalar part), `start < stop`: the five pushes
  (RAX, RBX, R12, R14, R15, `Saves`) in the 40 bytes below RSP, then `stop` in RCX, the
  environment's word `e` in R8, `pdep`'s mask in R9 and `27` in RAX, at `b1`'s vector moves;
- `jump_spec`: `b1`'s jump to the task loop (`L2`);
- `seed0_spec`: `L11` (`b16`), the seed `1` of task `0`, then the fill (`L16`);
- `next_spec`: the loop's end (`L24`, `b3`), the next task or the epilogue (`L25`);
- `epilogue_spec`: `L25` (`b28`) pops the saved registers and returns.

Each runs in any `Host`, the trampoline's blocks placed by `ScalarAt`, and accesses only the frame and, in the prologue, the
word at RDI (`step1Acc`).
-/

namespace ProverX64V3Clmul.Pool.GPowers

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool ProverX64V3Clmul.Pool.Closure0Closure0
open ProverAsm.Runtime (EnvIn exec_atIn roIn rwIn)
open ProverX64V3Clmul.Calib (frameEnv frame_rsp frame_noWrap load_ret)

@[expose] public section

/-- The prologue's saved registers in `d`: RBX, R12, R14 and R15 of `m`, in the words 1 to 4 of
the 40 bytes below `m`'s RSP. -/
def Saves (m : MachineData) (d : DataMem) : Prop :=
  ProverAsm.Runtime.WordAt d (stackBelow m 40 + 8#64) 8 (reg m .rbx).toNat ∧
    ProverAsm.Runtime.WordAt d (stackBelow m 40 + 16#64) 8 (reg m .r12).toNat ∧
    ProverAsm.Runtime.WordAt d (stackBelow m 40 + 24#64) 8 (reg m .r14).toNat ∧
    ProverAsm.Runtime.WordAt d (stackBelow m 40 + 32#64) 8 (reg m .r15).toNat

/-- `pdep`'s mask, the even bits. -/
def evenMask : BitVec 64 := 6148914691236517205#64

/-- What the prologue leaves: `27` in RAX, `stop` in RCX, `e` in R8, the mask in R9, RSP 40 below,
RSI, RBP and R13 kept, memory the same but for the pushes, which `Saves` gives. -/
def ProOut (e : BitVec 64) (m m' : MachineData) : Prop :=
  reg m' .rax = 27#64 ∧ reg m' .rcx = reg m .rdx ∧ reg m' .r8 = e ∧ reg m' .r9 = evenMask ∧
    rspOf m' = stackBelow m 40 ∧ (∀ r ∈ [Reg64.rsi, .rbp, .r13], reg m' r = reg m r) ∧
    SameOutside m.dmem m'.dmem (InRange (stackBelow m 40) 40) ∧ Kept m.dmem m'.dmem ∧
    Saves m m'.dmem

end

public section

/-- `n` bytes that a write puts at offset `o` of region `r` are the value's little-endian word. -/
theorem wordAt_of_bytesAt {d : DataMem} {a x : BitVec 64}
    (h : BytesAt d a ((List.range 8).map (Sym.byteOf x))) :
    ProverAsm.Runtime.WordAt d a 8 x.toNat := by
  refine ProverAsm.Runtime.wordAt_of_digits x.isLt fun i hi ↦ ?_
  have := h i (by simp; exact hi)
  rw [this, List.getElem_map, List.getElem_range, Sym.byteOf, Nat.pow_mul]

theorem ofNat_wordOf {d : DataMem} {a x : BitVec 64} (h : ProverAsm.Runtime.WordAt d a 8 x.toNat) :
    BitVec.ofNat 64 (ProverAsm.Runtime.wordOf d a 8) = x := by
  rw [h.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]

variable [Host] {k : Nat} {Rd Wr : BitVec 64 → Prop}

/-- **The prologue.** -/
theorem prologue_spec (hS : ScalarAt k) {m : MachineData} {data e : BitVec 64} (hst : StackOk m 40)
    (hdata : reg m .rdi = data) (he : ProverAsm.Runtime.WordAt m.dmem data 8 e.toNat)
    (hnw : data.toNat + 8 ≤ 2 ^ 64) (hap : Apart (stackBelow m 40) 48 data 8)
    (hlt : (reg m .rsi).toNat < (reg m .rdx).toNat) (hRd : ∀ i < 8, Rd (data + BitVec.ofNat 64 i))
    (hfr : ∀ i < 48, Rd (stackBelow m 40 + BitVec.ofNat 64 i) ∧ Wr (stackBelow m 40 + BitVec.ofNat 64 i)) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st ↦ st.pc = Host.addrOf (k + b1Offset + 4) ∧ ProOut e m st.data)
      ⟨m, Host.addrOf (k + b0Offset)⟩ := by
  let env : Env := { frameEnv m m 40 [(data, 8)] with roRegions := [1] }
  have hwf : env.WFRo := (Env.wf_of (env := frameEnv m m 40 [(data, 8)])
    ⟨⟨hst.2.2, frame_noWrap hst⟩, ⟨he.1, hnw⟩, trivial⟩ (List.pairwise_pair.mpr hap)).toWFRo.withRo
      fun _ h ↦ absurd h List.not_mem_nil
  have hin : EnvIn Rd Wr env := EnvIn.of ⟨rwIn hfr, roIn (ro := [1]) (by decide) hRd, trivial⟩
  have hm0 : Match env entryS m := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial trivial
    · exact ((frame_rsp (m := m) 40 0).trans (BitVec.add_zero _)).symm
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
  obtain ⟨-, hrcx, hr8, hr9, hrax, hrsp, hkeep, hmem⟩ := e1_out
  have hb0 : env.regions[0]? = some (stackBelow m 40, 48) := rfl
  have hsave : ∀ (j : Nat) (r : Reg64), j < 5 →
      (∀ i < 8, findWrite 0 (8 * j + i) e1.out.mem = some (.reg r, i)) →
      ProverAsm.Runtime.WordAt st2.data.dmem (stackBelow m 40 + BitVec.ofNat 64 (8 * j)) 8
        (reg m r).toNat := fun j r hj hw ↦
    wordAt_of_bytesAt (hm2.bytesAt_write hb0 (by omega) hw)
  refine ⟨hm2.regs .rax _ hrax, hm2.regs .rcx _ hrcx, ?_, hm2.regs .r9 _ hr9, ?_, ?_, ?_,
    hm2.kept_ro hwf, ?_⟩
  · refine (hm2.regs .r8 _ hr8).trans ?_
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
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> cases hbs <;>
      · rw [inRange_iff (by omega)]
        simp only at h1 h2
        omega
  · refine ⟨?_, ?_, ?_, ?_⟩
    · exact hsave 1 .rbx (by decide) (by rw [hmem]; decide)
    · exact hsave 2 .r12 (by decide) (by rw [hmem]; decide)
    · exact hsave 3 .r14 (by decide) (by rw [hmem]; decide)
    · exact hsave 4 .r15 (by decide) (by rw [hmem]; decide)

/-- **`b1`'s jump** to the task loop. -/
theorem jump_spec (hS : ScalarAt k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + b1Offset + 6)) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + b4Offset) ∧
      (∀ r, reg st'.data r = reg st.data r) ∧ st'.data.dmem = st.data.dmem) st :=
  run_noneAcc hS.b1j e1j.run (fun _ h ↦ by rw [e1j_out.1] at h; cases h) (by rw [e1j_out.2]; rfl) hpc
    fun st' hr hd hp ↦ .done _ ⟨by rw [e1j_out.1] at hp; exact hp.trans hS.l2,
      fun r ↦ hr r (.reg r) (by rw [e1j_out.2]; exact noneS_reg r), hd⟩

/-- **`L11`**: task `0`'s seed `1`, then the fill. -/
theorem seed0_spec (hS : ScalarAt k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + b16Offset)) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + b17Offset) ∧
      reg st'.data .rax = 1#64 ∧ (∀ r, r ≠ .rax → reg st'.data r = reg st.data r) ∧
      st'.data.dmem = st.data.dmem) st :=
  run_noneAcc hS.b16 s16.run (fun _ h ↦ by rw [s16_out.1] at h; cases h) s16_out.2.2.2 hpc
    fun st' hr hd hp ↦ .done _ ⟨by
        rw [s16_out.1] at hp
        simp only [PcOk] at hp
        rw [hp, Nat.add_assoc, b16_next],
      hr .rax _ s16_out.2.1, fun r h ↦ reg_of_keepsAll hr s16_out.2.2.1 (by
        cases r <;> simp_all), hd⟩

/-- **The loop's end** (`L24`): the next task, `L2`, or the epilogue, `L25`, when it is `stop`. -/
theorem next_spec (hS : ScalarAt k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + b3Offset)) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦
      reg st'.data .rsi = reg st.data .rsi + 1#64 ∧
      st'.pc = (if reg st.data .rsi + 1#64 = reg st.data .rcx then Host.addrOf (k + b28Offset)
        else Host.addrOf (k + b4Offset)) ∧
      (∀ r ∈ [Reg64.rcx, .r8, .r9, .rbx, .rbp, .r12, .r13, .r14, .r15, .rsp],
        reg st'.data r = reg st.data r) ∧ st'.data.dmem = st.data.dmem) st := by
  refine run_noneAcc hS.b3 f3.run (fun _ h ↦ by rw [f3_out.1] at h; cases h) f3_out.2.2.2 hpc
    fun st' hr hd hp ↦ ?_
  obtain ⟨hx, hrsi, hkeep, -⟩ := f3_out
  rw [hx] at hp
  have hadd : (Sym.bin .add .W64 (.reg .rsi) (.lit 1)).eval (Env.ofMachine st.data []) =
      reg st.data .rsi + 1#64 := by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
  refine .done _ ⟨(hr _ _ hrsi).trans hadd, ?_, fun r h ↦ reg_of_keepsAll hr hkeep h, hd⟩
  simp only [PcOk, SBool.eval, CmpOp.apply, low_W64, hadd] at hp
  rw [hp, hS.l25, Nat.add_assoc, b3_next]
  by_cases h : reg st.data .rsi + 1#64 = reg st.data .rcx
  · rw [ite_eq_left (by simpa [Sym.eval] using h), ite_eq_left h]
  · rw [ite_eq_right (by simpa [Sym.eval] using h), ite_eq_right h]

/-- **The epilogue**: from `L25`, RSP 40 below `m0`'s, the saved registers in their words and
`m0`'s return address at its RSP, `ret` to it, RBX, R12, R14 and R15 back. -/
theorem epilogue_spec (hS : ScalarAt k) {m0 : MachineData} (hst : StackOk m0 40) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b28Offset)) (hrsp : rspOf st.data = stackBelow m0 40)
    (hsv : Saves m0 st.data.dmem) (hmap : Mapped st.data.dmem (stackBelow m0 40) 48)
    (hret : ∀ j < 8, st.data.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) =
      m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j))
    (hfr : ∀ i < 48, Rd (stackBelow m0 40 + BitVec.ofNat 64 i) ∧ Wr (stackBelow m0 40 + BitVec.ofNat 64 i)) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
      st'.data.dmem = st.data.dmem ∧
      (∀ r ∈ [Reg64.rbx, .r12, .r14, .r15], reg st'.data r = reg m0 r) ∧
      (∀ r ∈ [Reg64.rbp, .r13], reg st'.data r = reg st.data r)) st := by
  let env := frameEnv m0 st.data 40 []
  have hwf : env.WF := Env.wf_of ⟨⟨hmap, frame_noWrap hst⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match env exitS st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨by
      show rspOf st.data = stackBelow m0 40 + BitVec.ofInt 64 0
      rw [hrsp]
      exact (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
  refine exec_atIn hS.b28 x28.run hwf.toWFRo (EnvIn.of ⟨rwIn hfr, trivial⟩) (fun _ h ↦ by rw [x28_out.1] at h; cases h) hpc hm
    fun st' hm' hp' ↦ .done _ ?_
  obtain ⟨hx, hrbx, hr12, hr14, hr15, hrsp', hkeep, hmem⟩ := x28_out
  rw [hx] at hp'
  have hload : ∀ (o : Nat) (r : Reg64),
      ProverAsm.Runtime.WordAt st.data.dmem (stackBelow m0 40 + BitVec.ofNat 64 o) 8 (reg m0 r).toNat →
        (Sym.load 0 o 8).eval env = reg m0 r := fun o r h ↦ by
    simp only [Sym.eval]
    rw [load_eq_wordOf]
    exact ofNat_wordOf h
  refine ⟨?_, ?_, hm'.dmem_eq hwf hmem, ?_, ?_⟩
  · simp only [PcOk, Sym.eval] at hp'
    rw [hp']
    exact load_ret hst hret
  · show reg st'.data .rsp = _
    exact (hm'.regs .rsp _ hrsp').trans (frame_rsp (m := st.data) 40 8)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (hm'.regs _ _ hrbx).trans (hload 8 _ hsv.1)
    · exact (hm'.regs _ _ hr12).trans (hload 16 _ hsv.2.1)
    · exact (hm'.regs _ _ hr14).trans (hload 24 _ hsv.2.2.1)
    · exact (hm'.regs _ _ hr15).trans (hload 32 _ hsv.2.2.2)
  · intro r hr
    exact reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hkeep hr

end

end ProverX64V3Clmul.Pool.GPowers
