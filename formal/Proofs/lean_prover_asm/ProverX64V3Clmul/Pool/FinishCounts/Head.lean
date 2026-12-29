module

public import ProverX64V3Clmul.Pool.FinishCounts.Pc
public import ProverX64V3Clmul.Pool.GPowers.Head
public import Elf.X64.Sym.Div

/-!
# A task's head of the count pass (x86-64)

`head_spec`: from the task loop's head (`L2`, `b4`) at task `t` below the task count
`⌈P / 4096⌉`, with the environment's words in place (`FinishCountsEnvAt`), the trampoline reaches
the task loop's end (`L21`, `b3`) when there is no segment (`K = 0`), else the pc loop (`L14`,
`b14`) at the chunk's first pc `4096 t`: its total's address in RAX, the end of the chunk's totals
in RDI, the `Vec` in RDX, `t << 14` in R9, `0` in R10 and `K` in R11. Memory, the direction flag
and RSI, RSP, R8 are unchanged.

The words are read in the environment `headEnv` (`headS`'s regions, all read-only); the task count
by a 64- or a 32-bit `div` (`step_div`), as `P < 2 ^ 32` or not.
-/

namespace ProverX64V3Clmul.Pool.FinishCounts

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool
open ProverX64V3Clmul.Execute.FinishClosure2Closure0
open ProverX64V3Clmul.Pool.GPowers (keepsAll reg_of_keepsAll mapped24 ult_ofNat shr_or_eq_zero
  len_apply div64_apply div32_apply cnt_apply noneS_reg)
open ProverAsm.Runtime (WordAt wordOf countAddr CountsLayout CountsNoWrap FinishCountsEnvAt)
open ProverAsm.Runtime (EnvIn exec_atIn roIn rwIn bytes_words inRange_add_ofNat)

@[expose] public section

/-- The registers the head keeps. -/
def headKept : List Reg64 := [.rsi, .rsp, .r8]

/-- What the head leaves at `L14`, at task `t`: the chunk's first total's address, the end of its
totals, the `Vec`, `t << 14`, `0` and `K`. -/
def HeadOut (C : CountsLayout) (t : Nat) (m : MachineData) : Prop :=
  reg m .rax = countAddr C.tot C.seg (4096 * t) 0 ∧ reg m .rdx = C.vp ∧
    reg m .rdi = C.tot + BitVec.ofNat 64 (4 * (4096 * t + min (C.P - 4096 * t) 4096)) ∧
    reg m .r9 = BitVec.ofNat 64 (16384 * t) ∧ reg m .r10 = BitVec.ofNat 64 0 ∧
    reg m .r11 = BitVec.ofNat 64 C.K

end

public section

theorem mapped16 {d : DataMem} {a : BitVec 64} (h0 : Mapped d a 8) (h1 : Mapped d (a + 8#64) 8) :
    Mapped d a 16 := fun i hi ↦ by
  by_cases h8 : i < 8
  · exact h0 i h8
  · have := h1 (i - 8) (by omega)
    rwa [BitVec.add_assoc, show 8#64 + BitVec.ofNat 64 (i - 8) = BitVec.ofNat 64 i by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega] at this

theorem shl14_apply (t : Nat) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 t) (BitVec.ofNat 64 14) = BitVec.ofNat 64 (16384 * t) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 14) = 14 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Width.bits]
  omega

theorem shl2_apply (a : Nat) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 2) = BitVec.ofNat 64 (4 * a) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 2) = 2 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Width.bits]
  omega

theorem mul4096_apply (t : Nat) :
    BinOp.apply .mul .W64 4096#64 (BitVec.ofNat 64 t) = BitVec.ofNat 64 (4096 * t) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

theorem mul4_apply (l : Nat) :
    BinOp.apply .mul .W64 (BitVec.ofNat 64 l) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (4 * l) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

/-- The environment of the head's words: the closure's two words at `e`, the view, the references
at `r` and `cv`, the `Vec`'s buffer and length. -/
abbrev headEnv (C : CountsLayout) (m : MachineData) (vars : Nat → BitVec 64) : Env :=
  { Env.ofMachine m [(C.e, 16), (C.v, 24), (C.r, 8), (C.cv, 8), (C.vp + 8#64, 16)] vars with
    roRegions := [0, 1, 2, 3, 4] }

variable [Host] {k : Nat} {Rd Wr : BitVec 64 → Prop}

section
variable {C : CountsLayout} {t : Nat}

omit [Host] in
/-- Consecutive words of the environment are bytes that the count pass reads. -/
theorem reads_words (hrd : ∀ p, C.Reads p → Rd p) {a : BitVec 64} {w : Nat}
    (h : ∀ j < w, C.words (a + BitVec.ofNat 64 (8 * j))) : ∀ i < 8 * w, Rd (a + BitVec.ofNat 64 i) :=
  bytes_words fun j hj _ hi ↦ hrd _ ⟨_, h j hj, inRange_add_ofNat _ hi (by decide)⟩

omit [Host] in
/-- The `Vec`'s buffer's and length's words are read. -/
theorem reads_vec (hrd : ∀ p, C.Reads p → Rd p) : ∀ i < 16, Rd (C.vp + 8#64 + BitVec.ofNat 64 i) :=
  reads_words (w := 2) hrd fun j hj ↦ by
    interval_cases j
    · exact .inr (.inr (.inr (.inr (.inl (BitVec.add_zero _)))))
    · refine .inr (.inr (.inr (.inr (.inr (.inl ?_)))))
      show C.vp + 8#64 + 8#64 = C.vp + 16#64
      rw [BitVec.add_assoc]
      rfl

omit [Host] in
/-- **The head's words are read**: each region of `headEnv` is of the environment's words. -/
theorem headEnv_in (hrd : ∀ p, C.Reads p → Rd p) (m : MachineData) (vars : Nat → BitVec 64) :
    EnvIn Rd Wr (headEnv C m vars) := by
  refine EnvIn.of ⟨roIn (ro := [0, 1, 2, 3, 4]) (by decide) (reads_words (w := 2) hrd fun j hj ↦ ?_),
    roIn (ro := [0, 1, 2, 3, 4]) (by decide) (reads_words (w := 3) hrd fun j hj ↦ ?_),
    roIn (ro := [0, 1, 2, 3, 4]) (by decide) (reads_words (w := 1) hrd fun j hj ↦ ?_),
    roIn (ro := [0, 1, 2, 3, 4]) (by decide) (reads_words (w := 1) hrd fun j hj ↦ ?_),
    roIn (ro := [0, 1, 2, 3, 4]) (by decide) (reads_vec hrd), trivial⟩ <;> interval_cases j
  · exact .inr (.inl (BitVec.add_zero _))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (BitVec.add_zero _)))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))
  · exact .inr (.inr (.inl (BitVec.add_zero _)))
  · exact .inr (.inr (.inr (.inl (BitVec.add_zero _))))

/-- From `L7` (`b10`) on, whichever `div` the count came from. -/
private theorem tail (hp : Placed code k) (hrd : ∀ p, C.Reads p → Rd p) {m : MachineData} {vars : Nat → BitVec 64}
    (hwf : (headEnv C m vars).WFRo) {S10 S11 S12 S : SState} {x10 x11 x12 : Exit}
    (h10 : exec b10 S = some (S10, x10)) (h11 : exec b11 S10 = some (S11, x11))
    (h12 : exec b12 S11 = some (S12, x12)) (hT : HeadTail S10 S11 S12 x10 x11 x12)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b10Offset))
    (hm : Match (headEnv C m vars) S st.data) (hr8 : reg m .r8 = C.e)
    (hrsi : reg m .rsi = BitVec.ofNat 64 t)
    (hw : wS.eval (headEnv C m vars) = 4096#64)
    (hn : nS.eval (headEnv C m vars) = BitVec.ofNat 64 C.P)
    (htot : totS0.eval (headEnv C m vars) = C.tot)
    (hcv : (Sym.load 3 0 8).eval (headEnv C m vars) = C.vp)
    (hK : kS.eval (headEnv C m vars) = BitVec.ofNat 64 C.K)
    (hP64 : C.P < 2 ^ 64) (hK64 : C.K < 2 ^ 64) (ht : 4096 * t < C.P) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ st'.data.dmem = m.dmem ∧
      st'.data.df = m.df ∧ (∀ r ∈ headKept, reg st'.data r = reg m r) ∧
      ((C.K = 0 ∧ st'.pc = Host.addrOf (k + b3Offset)) ∨
        (C.K ≠ 0 ∧ st'.pc = Host.addrOf (k + b14Offset) ∧ HeadOut C t st'.data))) st := by
  unfold HeadTail at hT
  obtain ⟨hx10, hx11, hx12, hm10, hm11, hm12, hk11, hr811, hrax, hrdi, hrdx, hr8', hr9, hr10,
    hr11, hkeep⟩ := hT
  have hrsi' : m.regs.get64 .rsi = BitVec.ofNat 64 t := hrsi
  have hr8e : (Sym.ptr 0 0).eval (headEnv C m vars) = reg m .r8 := by
    show C.e + BitVec.ofInt 64 0 = _
    rw [hr8]
    exact BitVec.add_zero _
  -- `b10`: the chunk is not empty.
  refine exec_atIn (at_code hp b10_in_code (by decide)) h10 hwf (headEnv_in hrd m vars)
    (fun _ h ↦ by rw [hx10] at h; cases h) hpc hm fun st1 hm1 hp1 ↦ ?_
  rw [hx10] at hp1
  have hp1' := pc_cond_false hp1 (by
    simp only [SBool.eval, offS, Sym.eval, hn, hw, Env.ofMachine_regs, hrsi', mul4096_apply, CmpOp.apply, low_W64,
      beq_eq_false_iff_ne, ne_eq]
    intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at this
    omega)
  rw [Nat.add_assoc, b10_next] at hp1'
  -- `b11`: no segment, or the pc loop.
  refine exec_atIn (at_code hp b11_in_code (by decide)) h11 hwf (headEnv_in hrd m vars)
    (fun _ h ↦ by rw [hx11] at h; cases h) hp1' hm1 fun st2 hm2 hp2 ↦ ?_
  rw [hx11] at hp2
  have hc : (SBool.cmp .eq .W64 (.bin .and .W64 kS kS) (.lit 0)).eval (headEnv C m vars) =
      decide (C.K = 0) := by
    simp only [SBool.eval, Sym.eval, hK, BinOp.apply, low_W64, ext_W64, BitVec.and_self,
      CmpOp.apply]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      omega
    · intro h
      rw [h]
  by_cases hK0 : C.K = 0
  · have hp2' := pc_cond_true hp2 (by rw [hc]; exact decide_eq_true hK0)
    refine .done _ ⟨(hm2.dmem_eq_ro hwf hm11), hm2.df, fun r hr ↦ ?_,
      Or.inl ⟨hK0, hp2'.trans (hp.label label_21_at)⟩⟩
    simp only [headKept, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact reg_of_keepsAll (fun r v h ↦ hm2.regs r v h) hk11 (by simp)
    · exact reg_of_keepsAll (fun r v h ↦ hm2.regs r v h) hk11 (by simp)
    · exact (hm2.regs .r8 _ hr811).trans hr8e
  have hp2' := pc_cond_false hp2 (by rw [hc]; exact decide_eq_false hK0)
  rw [Nat.add_assoc, b11_next] at hp2'
  -- `b12`: the chunk's addresses.
  refine exec_atIn (at_code hp b12_in_code (by decide)) h12 hwf (headEnv_in hrd m vars)
    (fun _ h ↦ by rw [hx12] at h; cases h) hp2' hm2 fun st3 hm3 hp3 ↦ ?_
  rw [hx12] at hp3
  have hp3' := pc_cond_false hp3 (by rw [hc]; exact decide_eq_false hK0)
  rw [Nat.add_assoc, b12_next] at hp3'
  refine run_free (at_code hp b13_in_code (by decide)) p13.run
    (fun _ h ↦ by rw [p13_out.1] at h; cases h) (by rw [p13_out.2]; rfl) hp3'
    fun st4 hr4 hd4 hdf4 hp4 ↦ ?_
  have h4 : ∀ r, reg st4.data r = reg st3.data r :=
    fun r ↦ hr4 r (.reg r) (by rw [p13_out.2]; exact noneS_reg r)
  refine .done _ ⟨hd4.trans (hm3.dmem_eq_ro hwf hm12), hdf4.trans hm3.df,
      fun r hr ↦ ?_, Or.inr ⟨hK0, ?_, ?_⟩⟩
  · simp only [headKept, List.mem_cons, List.not_mem_nil, or_false] at hr
    rw [h4]
    rcases hr with rfl | rfl | rfl
    · exact reg_of_keepsAll (fun r v h ↦ hm3.regs r v h) hkeep (by simp)
    · exact reg_of_keepsAll (fun r v h ↦ hm3.regs r v h) hkeep (by simp)
    · exact (hm3.regs .r8 _ hr8').trans hr8e
  · rw [p13_out.1] at hp4
    simp only [PcOk] at hp4
    rw [hp4, Nat.add_assoc, b13_next]
  have hptr : ptrS.eval (headEnv C m vars) = C.tot + BitVec.ofNat 64 (4 * (4096 * t)) := by
    simp only [ptrS, offS, Sym.eval, htot, hw, Env.ofMachine_regs, hrsi', mul4096_apply, shl2_apply]
    simp only [BinOp.apply, low_W64, ext_W64]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h4]
    refine (hm3.regs .rax _ hrax).trans ?_
    rw [hptr]
    simp [countAddr]
  · rw [h4]
    refine (hm3.regs .rdx _ hrdx).trans ?_
    rw [hcv]
  · rw [h4]
    refine (hm3.regs .rdi _ hrdi).trans ?_
    simp only [endS, Sym.eval, hptr]
    simp only [lenS, offS, Sym.eval, SBool.eval, hn, hw, Env.ofMachine_regs, hrsi']
    rw [len_apply hP64 ht, mul4_apply]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]
  · rw [h4]
    refine (hm3.regs .r9 _ hr9).trans ?_
    show BinOp.apply .shl .W64 (m.regs.get64 .rsi) (BitVec.ofNat 64 14) = _
    rw [hrsi']
    exact shl14_apply t
  · rw [h4]
    refine (hm3.regs .r10 _ hr10).trans ?_
    rfl
  · rw [h4]
    refine (hm3.regs .r11 _ hr11).trans ?_
    rw [hK]

/-- **A task's head.** -/
theorem head_spec (hp : Placed code k) (hrd : ∀ p, C.Reads p → Rd p) (hnw : CountsNoWrap C) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b4Offset)) (henv : FinishCountsEnvAt C st.data.dmem)
    (hr8 : reg st.data .r8 = C.e) (hrsi : reg st.data .rsi = BitVec.ofNat 64 t)
    (ht : t < (C.P + 4096 - 1) / 4096) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ st'.data.dmem = st.data.dmem ∧
      st'.data.df = st.data.df ∧ (∀ r ∈ headKept, reg st'.data r = reg st.data r) ∧
      ((C.K = 0 ∧ st'.pc = Host.addrOf (k + b3Offset)) ∨
        (C.K ≠ 0 ∧ st'.pc = Host.addrOf (k + b14Offset) ∧ HeadOut C t st'.data))) st := by
  obtain ⟨m, pc⟩ := st
  simp only at hpc hr8 hrsi henv ⊢
  subst hpc
  have hP64 : C.P < 2 ^ 64 := by have := henv.count.2; have := GPowers.wordOf_lt m.dmem (C.v + 16#64) 8; omega
  have hK64 : C.K < 2 ^ 64 := by have := henv.len.2; have := GPowers.wordOf_lt m.dmem (C.vp + 16#64) 8; omega
  have ht' : 4096 * t < C.P := by omega
  let vars : Nat → BitVec 64 := fun i ↦
    if i = 0 then BitVec.ofNat 64 (C.P / 4096) else BitVec.ofNat 64 (C.P % 4096)
  let env := headEnv C m vars
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨mapped16 henv.ref.1 henv.view.1, hnw.e⟩,
      ⟨mapped24 henv.tot.1 henv.width.1 henv.count.1, hnw.view⟩, ⟨henv.ref2.1, hnw.r⟩,
      ⟨henv.vec.1, hnw.cv⟩,
      ⟨mapped16 henv.buf.1 (by rw [BitVec.add_assoc]; exact henv.len.1), hnw.vec⟩, trivial⟩ ?_
    intro r r' b b' n n' hr _ h1 _
    have : r < 5 := (List.getElem?_eq_some_iff.mp h1).1
    exact absurd (show r ∈ [0, 1, 2, 3, 4] by
      rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) with rfl | rfl | rfl | rfl | rfl <;>
        simp) hr
  have hword : ∀ (r off : Nat) (a : BitVec 64) (x : BitVec 64), env.base r + BitVec.ofNat 64 off = a →
      WordAt m.dmem a 8 x.toNat → (Sym.load r off 8).eval env = x := fun r off a x ha h ↦ by
    simp only [Sym.eval]
    rw [load_eq_wordOf, ha]
    show BitVec.ofNat 64 (wordOf m.dmem a 8) = x
    rw [h.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hwordN : ∀ (r off : Nat) (a : BitVec 64) (x : Nat), env.base r + BitVec.ofNat 64 off = a →
      WordAt m.dmem a 8 x → (Sym.load r off 8).eval env = BitVec.ofNat 64 x := fun r off a x ha h ↦ by
    simp only [Sym.eval]
    rw [load_eq_wordOf, ha]
    exact congrArg (BitVec.ofNat 64) h.2
  have hr : (Sym.load 0 0 8).eval env = C.r := hword 0 0 _ _ (BitVec.add_zero _) henv.ref
  have hv : (Sym.load 0 8 8).eval env = C.v := hword 0 8 _ _ rfl henv.view
  have htot : totS0.eval env = C.tot := hword 1 0 _ _ (BitVec.add_zero _) henv.tot
  have hw : wS.eval env = 4096#64 := hwordN 1 8 _ _ rfl henv.width
  have hn : nS.eval env = BitVec.ofNat 64 C.P := hwordN 1 16 _ _ rfl henv.count
  have hcv : (Sym.load 2 0 8).eval env = C.cv := hword 2 0 _ _ (BitVec.add_zero _) henv.ref2
  have hvp : (Sym.load 3 0 8).eval env = C.vp := hword 3 0 _ _ (BitVec.add_zero _) henv.vec
  have hK : kS.eval env = BitVec.ofNat 64 C.K :=
    hwordN 4 8 _ _ (by show C.vp + 8#64 + 8#64 = C.vp + 16#64; rw [BitVec.add_assoc]; rfl) henv.len
  have hm : Match env headS m := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial
      ⟨?_, ?_, ?_, ?_, trivial⟩
    · show reg m .r8 = C.e + BitVec.ofInt 64 0
      rw [hr8]
      exact (BitVec.add_zero _).symm
    · show (Sym.load 0 8 8).eval env = C.v + BitVec.ofInt 64 0
      rw [hv]
      exact (BitVec.add_zero _).symm
    · show (Sym.load 0 0 8).eval env = C.r + BitVec.ofInt 64 0
      rw [hr]
      exact (BitVec.add_zero _).symm
    · show (Sym.load 2 0 8).eval env = C.cv + BitVec.ofInt 64 0
      rw [hcv]
      exact (BitVec.add_zero _).symm
    · show (Sym.load 3 0 8).eval env = C.vp + 8#64 + BitVec.ofInt 64 (-8)
      rw [hvp, BitVec.add_assoc, show 8#64 + BitVec.ofInt 64 (-8) = 0#64 by decide, BitVec.add_zero]
  have hrsi' : env.regs .rsi = BitVec.ofNat 64 t := hrsi
  -- `b4`: the width is not zero.
  refine exec_atIn (at_code hp b4_in_code (by decide)) h4.run hwf (headEnv_in hrd m vars)
    (fun _ h ↦ by rw [h4_exit] at h; cases h) rfl hm fun s4 hm4 hp4 ↦ ?_
  rw [h4_exit] at hp4
  have hp4' := pc_cond_false hp4 (by simp only [SBool.eval, Sym.eval, hw]; decide)
  rw [Nat.add_assoc, b4_next] at hp4'
  -- `b5`: `P` below `2 ^ 32` or not.
  refine exec_atIn (at_code hp b5_in_code (by decide)) h5.run hwf (headEnv_in hrd m vars)
    (fun _ h ↦ by rw [h5_exit] at h; cases h) hp4' hm4 fun s5 hm5 hp5 ↦ ?_
  rw [h5_exit] at hp5
  have hc5 : (SBool.cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 nS wS) (.lit 32)) (.lit 0)).eval
      env = decide (C.P < 2 ^ 32) := by
    simp only [SBool.eval, Sym.eval, hn, hw]
    exact shr_or_eq_zero hP64
  have hv0 : env.vars 0 = BitVec.ofNat 64 (C.P / 4096) := rfl
  have hv1 : env.vars 1 = BitVec.ofNat 64 (C.P % 4096) := rfl
  have hlt : (SBool.cmp .ult .W64 (.reg .rsi) cntS).eval env = true := by
    simp only [SBool.eval, Sym.eval, cntS, hrsi', hv0, hv1]
    rw [cnt_apply hP64, ult_ofNat (by omega) (by omega)]
    exact decide_eq_true ht
  have hnlt : (SBool.not (.cmp .ult .W64 (.reg .rsi) cntS)).eval env = false := by
    simp only [SBool.eval] at hlt ⊢
    rw [hlt]
    rfl
  have l7 : Kraken.label! label_7 = Host.addrOf (k + b10Offset) := hp.label label_7_at
  by_cases h32 : C.P < 2 ^ 32
  · -- The 32-bit `div` (`L4`, `b9`).
    have hp5' := pc_cond_true hp5 (by rw [hc5]; exact decide_eq_true h32)
    rw [show Kraken.label! label_4 = Host.addrOf (k + b9Offset) from hp.label label_4_at] at hp5'
    refine exec_atIn ((at_code hp b9_in_code (by decide)).slice' 0 3 (by decide)) h9a.run hwf (headEnv_in hrd m vars)
      (fun _ h ↦ by rw [h9a_regs.1] at h; cases h) (by rw [hp5', Nat.add_zero]) hm5
      fun s9 hm9 hp9 ↦ ?_
    rw [h9a_regs.1] at hp9
    simp only [PcOk, show (slice b9 0 3).length = 3 by decide, Nat.add_zero] at hp9
    obtain ⟨d9, pc9⟩ := s9
    simp only at hp9 hm9
    subst hp9
    obtain ⟨-, hrax, hrdx, hr11⟩ := h9a_regs
    have hrax' := hm9.regs .rax _ hrax
    have hr11' := hm9.regs .r11 _ hr11
    simp only [Sym.eval, hn, hw] at hrax' hr11'
    obtain ⟨hq, hrm⟩ := div32_apply C.P h32
    refine Eventually.bindR (step_divAcc (Or.inl rfl) (r := .r11) (i := 0) (j := 1)
      (by have h := (at_code hp b9_in_code (by decide)).slice' 3 1 (by decide)
          rwa [show slice b9 3 1 = [divDir .W32 .r11] by decide +kernel] at h)
      hm9 (by rw [hm9.regs .rdx _ hrdx]; rfl) (by rw [hr11']; decide)
      (by rw [hv0, hrax', hr11', hq]) (by rw [hv1, hrax', hr11', hrm])) fun s hs ↦ ?_
    obtain ⟨hps, hms⟩ := hs
    refine exec_atIn ((at_code hp b9_in_code (by decide)).slice' 4 4 (by decide)) h9b.run hwf (headEnv_in hrd m vars)
      (fun _ h ↦ by rw [h9b_exit] at h; cases h) (by rw [hps]) hms fun s' hm' hp' ↦ ?_
    rw [h9b_exit] at hp'
    have hp10 := pc_cond_false hp' hnlt
    rw [show (slice b9 4 4).length = 4 by decide, Nat.add_assoc, Nat.add_assoc,
      show 4 + 4 = b9.length by decide, b9_next] at hp10
    exact tail hp hrd hwf h10b.run h11b.run h12b.run head_b hp10 hm' hr8 hrsi hw hn htot hvp hK hP64
      hK64 ht'
  · -- The 64-bit `div` (`b6`).
    have hp5' := pc_cond_false hp5 (by rw [hc5]; exact decide_eq_false h32)
    rw [Nat.add_assoc, b5_next] at hp5'
    refine exec_atIn ((at_code hp b6_in_code (by decide)).slice' 0 2 (by decide)) h6a.run hwf (headEnv_in hrd m vars)
      (fun _ h ↦ by rw [h6a_regs.1] at h; cases h) (by rw [hp5', Nat.add_zero]) hm5
      fun s6 hm6 hp6 ↦ ?_
    rw [h6a_regs.1] at hp6
    simp only [PcOk, show (slice b6 0 2).length = 2 by decide, Nat.add_zero] at hp6
    obtain ⟨d6, pc6⟩ := s6
    simp only at hp6 hm6
    subst hp6
    obtain ⟨-, hrax, hrdx, hr11⟩ := h6a_regs
    have hrax' := hm6.regs .rax _ hrax
    have hr11' := hm6.regs .r11 _ hr11
    simp only [hn, hw] at hrax' hr11'
    obtain ⟨hq, hrm⟩ := div64_apply C.P hP64
    refine Eventually.bindR (step_divAcc (Or.inr rfl) (r := .r11) (i := 0) (j := 1)
      (by have h := (at_code hp b6_in_code (by decide)).slice' 2 1 (by decide)
          rwa [show slice b6 2 1 = [divDir .W64 .r11] by decide +kernel] at h)
      hm6 (by rw [hm6.regs .rdx _ hrdx]; rfl) (by rw [hr11']; decide)
      (by rw [hv0, hrax', hr11', hq]) (by rw [hv1, hrax', hr11', hrm])) fun s hs ↦ ?_
    obtain ⟨hps, hms⟩ := hs
    refine exec_atIn ((at_code hp b6_in_code (by decide)).slice' 3 4 (by decide)) h6b.run hwf (headEnv_in hrd m vars)
      (fun _ h ↦ by rw [h6b_exit] at h; cases h) (by rw [hps]) hms fun s' hm' hp' ↦ ?_
    rw [h6b_exit] at hp'
    have hp7 := pc_cond_false hp' hnlt
    rw [show (slice b6 3 4).length = 4 by decide, Nat.add_assoc, Nat.add_assoc,
      show 3 + 4 = b6.length by decide, b6_next] at hp7
    refine exec_atIn (at_code hp b7_in_code (by decide)) h7.run hwf (headEnv_in hrd m vars)
      (fun _ h ↦ by rw [h7_out.1] at h; cases h) hp7 hm' fun s7 hm7 hp7' ↦ ?_
    rw [h7_out.1] at hp7'
    simp only [PcOk] at hp7'
    rw [l7] at hp7'
    exact tail hp hrd hwf h10a.run h11a.run h12a.run head_a hp7' hm7 hr8 hrsi hw hn htot hvp hK hP64
      hK64 ht'

end

end

end ProverX64V3Clmul.Pool.FinishCounts
