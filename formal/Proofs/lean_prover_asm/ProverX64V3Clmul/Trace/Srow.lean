module

public import ProverX64V3Clmul.Trace.Common
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Execute.TraceRowsClosure03
public meta import Bridge.ProverX64V3Clmul.Code.Execute.TraceRowsClosure03
public meta import Elf.X64.Sym.WalkCmd

/-!
# `Rows<Srow>::append`'s trampoline (x86-64)

The `SET` table's trampoline (`TraceRowsClosure03`), placed at `K`: seven pushes, then for each
task `t` of the claim its head (`L2`, directive 17: the task's entry and its source chunk, `t`
below the task count), the row loop (`L5`, directive 38: source row `j` copied to the table's row
`pos t + j`, 16 bytes, its `bytecode_read` at 12 advanced by the offset at its pc, both bounds
checks passing) and the loop's end (`L8`, directive 13); then the pops and `ret` (`L9`, directive
63). Each block runs by the symbolic executor's walk (`sym_walk`) in the environment of the words
and buffers it reads; the loops by `claim_loop`.

`trampoline_spec`: the trampoline meets the job's contract (`JobSpec`) of `RowSet::append`'s `SET`
dispatch, its effect the claim's rows (`appendEff`).
-/

namespace ProverX64V3Clmul.Trace.Srow

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Trace
open ProverX64V3Clmul.Execute.TraceRowsClosure03
open ProverX64V3Clmul.Calib (frameEnv frame_rsp frame_noWrap load_ret)

@[expose] public section

/-- At the entry: region 0 the 56 bytes of the frame (RSP at its end), region 1 the environment's
word at RDI. -/
def proS : SState := init [56, 8] [(.rsp, .ptr 0 56), (.rdi, .ptr 1 0)]

/-- Task `t`'s entry, from the tasks' buffer. -/
def teA : Sym := .bin .add .W64 (.load 1 0 8) (.bin .shl .W64 (.reg .rsi) (.lit 5))

/-- At a task's head: region 0 the words at `e` (R9), region 1 the tasks' `Vec`'s buffer and
length, region 2 task `t`'s entry, region 3 its source chunk's buffer and length; all read-only. -/
def headS : SState := initRo [0, 1, 2, 3] [16, 16, 32, 16] [(.r9, .ptr 0 0)] [] []
  [(.load 0 0 8, 1, -8), (teA, 2, 0), (.load 2 0 8, 3, -8)]

/-- The offset at the row's pc. -/
def offA : Sym := .bin .add .W64 (.reg .rbx) (.bin .mul .W64 (.load 0 0 4) (.lit 4))
/-- The row's chunk's word in the chunk addresses. -/
def dpA : Sym :=
  .bin .add .W64 (.load 1 0 8) (.bin .mul .W64 (.bin .shr .W64 (.reg .r15) (.lit 14)) (.lit 8))
/-- The row's index in its chunk. -/
def idxS : Sym := .bin .and .W32 (.un .trunc .W32 (.reg .r15)) (.lit 16383)
/-- The row. -/
def rowA : Sym := .bin .add .W64 (.load 3 0 8) (.bin .shl .W32 idxS (.lit 4))

/-- At a row: region 0 the source row (R14), region 1 the chunk addresses' `Vec`'s buffer and
length (R11), region 2 the offset at the row's pc, region 3 the row's chunk's address, all
read-only, and region 4 the row. -/
def rowS : SState := initRo [0, 1, 2, 3] [16, 16, 4, 8, 16] [(.r14, .ptr 0 0), (.r11, .ptr 1 (-8))]
  [] [] [(offA, 2, 0), (dpA, 3, 0), (rowA, 4, 0)]

/-- The loop's end: no region. -/
def nextS : SState := init []

/-- At the epilogue: region 0 the frame and the return address (RSP at its start). -/
def epiS : SState := init [64] [(.rsp, .ptr 0 0)]

/-- The pushed registers in the frame below `m0`'s RSP. -/
def saved : List (Nat × Reg64) :=
  [(8, .rbx), (16, .r12), (24, .r13), (32, .r14), (40, .r15), (48, .rbp)]

/-- The prologue's pushes in `d`. -/
def Saves (m0 : MachineData) (d : DataMem) : Prop :=
  ∀ x ∈ saved, WordAt d (stackBelow m0 56 + BitVec.ofNat 64 x.1) 8 (reg m0 x.2).toNat

/-- What the loops keep, at task `t` of a claim to `stop`: RSI is `t`, RDX `stop`, R9 the
environment's word, RSP the frame's base, the pushes, the mapped memory and the direction flag. -/
structure Ctx (m0 : MachineData) (L : AppendLayout) (stop t : Nat) (m : MachineData) : Prop where
  rsi : reg m .rsi = BitVec.ofNat 64 t
  rdx : reg m .rdx = BitVec.ofNat 64 stop
  r9 : reg m .r9 = L.e
  rsp : rspOf m = stackBelow m0 56
  saves : Saves m0 m.dmem
  kept : Kept m0.dmem m.dmem
  df : m.df = m0.df

section
variable [Host]

/-- Task `t`'s head, memory the claim's tasks before it. -/
def Outer (K : Nat) (m0 : MachineData) (L : AppendLayout) (S s stop t : Nat) (st : MachineState) :
    Prop :=
  st.pc = Host.addrOf (K + 17) ∧ Ctx m0 L stop t st.data ∧
    MemAt m0 S (doneTo .srow L s t 0 m0.dmem) st.data.dmem

/-- Row `j` of task `t`. -/
def Inner (K : Nat) (m0 : MachineData) (L : AppendLayout) (S s stop t j : Nat)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (K + 38) ∧ Ctx m0 L stop t st.data ∧ reg st.data .r11 = L.dv ∧
    reg st.data .rbx = L.offs t ∧ reg st.data .rax = BitVec.ofNat 64 (L.m t) ∧
    reg st.data .r14 = L.srcRow .srow t j ∧
    reg st.data .r10 = L.src t + BitVec.ofNat 64 (16 * L.len t) ∧
    reg st.data .r15 = BitVec.ofNat 64 (L.pos t + j) ∧
    MemAt m0 S (doneTo .srow L s t j m0.dmem) st.data.dmem

/-- Task `t`'s end. -/
def Next (K : Nat) (m0 : MachineData) (L : AppendLayout) (S s stop t : Nat) (st : MachineState) :
    Prop :=
  st.pc = Host.addrOf (K + 13) ∧ Ctx m0 L stop t st.data ∧
    MemAt m0 S (doneTo .srow L s (t + 1) 0 m0.dmem) st.data.dmem

/-- The epilogue, the claim's tasks done. -/
def Done (K : Nat) (m0 : MachineData) (L : AppendLayout) (S s stop : Nat) (st : MachineState) :
    Prop :=
  st.pc = Host.addrOf (K + 63) ∧ rspOf st.data = stackBelow m0 56 ∧ Saves m0 st.data.dmem ∧
    Kept m0.dmem st.data.dmem ∧ st.data.df = m0.df ∧
    MemAt m0 S (doneTo .srow L s stop 0 m0.dmem) st.data.dmem

end

end

set_option Elab.async false

sym_walk wPro := run code (jumpTable code) [17, 63] 0 proS
sym_walk wHead := run code (jumpTable code) [38, 13] 17 headS
sym_walk wRow := run code (jumpTable code) [38, 13] 38 rowS
sym_walk wNext := run code (jumpTable code) [17, 63] 13 nextS
sym_walk wEpi := run code (jumpTable code) [] 63 epiS

public section

variable [Host] {K : Nat} {m0 : MachineData} {L : AppendLayout} {S : Nat}

/-! ## The prologue -/

theorem pro_spec (hp : Placed code K) (hinv : AppendInv .srow L m0.dmem)
    (hJ : ∀ p, scratchRet m0 S p → ¬ L.J .srow p) (hS : 56 ≤ S) (hst : StackOk m0 S)
    {s stop : Nat} (hrdi : reg m0 .rdi = L.data) (hrsi : reg m0 .rsi = BitVec.ofNat 64 s)
    (hrdx : reg m0 .rdx = BitVec.ofNat 64 stop) (hlt : s < stop) (hstop : stop < 2 ^ 64) :
    Eventually (step1 Host.exe) (Outer K m0 L S s stop s) ⟨m0, Host.addrOf (K + 0)⟩ := by
  have hd := hinv.env
  have hst56 := stackOk_le hst hS
  let env : Env := Env.ofMachine m0 [(stackBelow m0 56, 56), (L.data, 8)]
  have hap : Apart (stackBelow m0 56) 56 L.data 8 :=
    apart_of_not_inRange (by decide) (by decide) fun i hi h ↦
      hJ _ (scratchRet_of_frame hst hS (by unfold InRange at h ⊢; omega))
        (.inl (AppendLayout.reads_word (.inl rfl) hi))
  have hfw : NoWrap (stackBelow m0 56) 56 := by
    have := frame_noWrap hst56
    unfold NoWrap at this ⊢
    omega
  have hwf : env.WF := Env.wf_of
    ⟨⟨fun i hi ↦ hst56.2.2 i (by omega), hfw⟩, ⟨hd.data.1, hinv.fits.data⟩, trivial⟩
    (List.pairwise_pair.mpr hap)
  have hm0 : Match env proS m0 := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial trivial
    · show reg m0 .rsp = stackBelow m0 56 + BitVec.ofInt 64 56
      rw [stackBelow, show BitVec.ofInt 64 56 = 56#64 by decide, BitVec.sub_add_cancel]
      rfl
    · show reg m0 .rdi = L.data + BitVec.ofInt 64 0
      rw [hrdi, add_ofInt_zero]
  refine walk_then hp wPro hwf.toWFRo ⟨trivial, trivial, trivial⟩ rfl hm0 ⟨?_, ?_, trivial⟩
  · rintro st ⟨-, ⟨hc, -⟩, -⟩
    exfalso
    simp only [SBool.eval, Sym.eval] at hc
    rw [show env.regs .rsi = _ from hrsi, show env.regs .rdx = _ from hrdx,
      ult_apply (by omega) hstop] at hc
    simp only [decide_eq_true hlt, Bool.not_true, Bool.false_eq_true] at hc
  · rintro ⟨d, pc⟩ ⟨hm, -, hpc⟩
    simp only [Stop.Ok] at hpc
    subst hpc
    have hb0 : env.regions[0]? = some (stackBelow m0 56, 56) := rfl
    have hsave : ∀ x ∈ saved, ∀ i < 8,
        findWrite 0 (x.1 + i) wPro.S1.mem = some (.reg x.2, i) := by decide
    refine .done _ ⟨rfl, ⟨?_, ?_, ?_, ?_, fun x hx ↦ ?_, hm.kept hwf, hm.df⟩, fun p hp ↦ ?_⟩
    · exact (hm.regs .rsi (.reg .rsi) rfl).trans hrsi
    · exact (hm.regs .rdx (.reg .rdx) rfl).trans hrdx
    · rw [show reg d .r9 = _ from hm.regs .r9 (.load 1 0 8) rfl]
      show env.load 1 0 8 = _
      rw [eval_load (v := L.e.toNat)
        (by rw [show env.base 1 = L.data from rfl, add_ofNat_zero]; exact hd.data),
        ofNat_toNat']
    · exact (hm.regs .rsp (.ptr 0 0) rfl).trans (add_ofInt_zero _)
    · have hx8 : x.1 + 8 ≤ 56 := by
        simp only [saved, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact wordAt_of_bytesAt (hm.bytesAt_write hb0 hx8 (hsave x hx))
    · -- Memory: the pushes are in the frame, in the scratch stack.
      show d.dmem.get? p = (doneTo .srow L s s 0 m0.dmem).get? p
      rw [show doneTo .srow L s s 0 m0.dmem = m0.dmem by simp [doneTo]]
      refine hm.get?_mem0 hwf fun hw ↦ hp ?_
      obtain ⟨r, hr, b, sz, hb, hin⟩ := written_in hm (rs := [0]) (by decide) hw
      simp only [List.mem_singleton] at hr
      subst hr
      cases hb
      exact scratch_of_frame hst hS hin

/-! ## A task's head -/

theorem head_spec (hp : Placed code K) (hc : Consecutive L.pos L.len)
    (hinv : AppendInv .srow L m0.dmem) (hJ : ∀ p, scratchRet m0 S p → ¬ L.J .srow p)
    {s stop t : Nat} (hs : s ≤ t) (ht : t < L.n) {st : MachineState}
    (h : Outer K m0 L S s stop t st) :
    Eventually (step1 Host.exe) (fun st' ↦ if L.len t = 0 then Next K m0 L S s stop t st'
      else Inner K m0 L S s stop t 0 st') st := by
  obtain ⟨hpc, hx, hm⟩ := h
  have hd := envAt_of_memAt hc hinv hJ hm
  have hf := hinv.fits
  let env : Env := { Env.ofMachine st.data [(L.e, 16), (L.tv + 8#64, 16), (L.te t, 32),
    (L.cv t + 8#64, 16)] with roRegions := [0, 1, 2, 3] }
  have e8 : ∀ a : BitVec 64, a + 8#64 + 8#64 = a + 16#64 := fun a ↦ by
    rw [BitVec.add_assoc]; rfl
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨mapped16 hd.tasks.1 hd.dst.1, hf.e⟩,
      ⟨mapped16 hd.tasksBuf.1 (by rw [e8]; exact hd.tasksLen.1), hf.tv⟩,
      ⟨mapped32 (hd.taskChunk t ht).1 (hd.taskOffs t ht).1 (hd.taskM t ht).1
        (hd.taskPos t ht).1, hf.te t ht⟩,
      ⟨mapped16 (hd.srcBuf t ht).1 (by rw [e8]; exact (hd.srcLen t ht).1), hf.cv t ht⟩,
      trivial⟩ ?_
    intro r r' b b' n n' hr _ h1 _
    have : r < 4 := (List.getElem?_eq_some_iff.mp h1).1
    exact absurd (by simp only [env, List.mem_cons, List.not_mem_nil]; omega) hr
  have hb0 : env.base 0 = L.e := rfl
  have hb1 : env.base 1 = L.tv + 8#64 := rfl
  have hb2 : env.base 2 = L.te t := rfl
  have hb3 : env.base 3 = L.cv t + 8#64 := rfl
  have htv : env.load 0 0 8 = L.tv := by
    rw [eval_load (v := L.tv.toNat) (by rw [hb0, add_ofNat_zero]; exact hd.tasks), ofNat_toNat']
  have hdv : env.load 0 8 8 = L.dv := by
    rw [eval_load (v := L.dv.toNat) (by rw [hb0]; exact hd.dst), ofNat_toNat']
  have htp : env.load 1 0 8 = L.tp := by
    rw [eval_load (v := L.tp.toNat) (by rw [hb1, add_ofNat_zero]; exact hd.tasksBuf),
      ofNat_toNat']
  have hn : env.load 1 8 8 = BitVec.ofNat 64 L.n :=
    eval_load (by rw [hb1, show BitVec.ofNat 64 8 = 8#64 from rfl, e8]; exact hd.tasksLen)
  have hcv : env.load 2 0 8 = L.cv t := by
    rw [eval_load (v := (L.cv t).toNat) (by rw [hb2, add_ofNat_zero]; exact hd.taskChunk t ht),
      ofNat_toNat']
  have hoffs : env.load 2 8 8 = L.offs t := by
    rw [eval_load (v := (L.offs t).toNat) (by rw [hb2]; exact hd.taskOffs t ht), ofNat_toNat']
  have hmm : env.load 2 16 8 = BitVec.ofNat 64 (L.m t) :=
    eval_load (by rw [hb2]; exact hd.taskM t ht)
  have hpos : env.load 2 24 8 = BitVec.ofNat 64 (L.pos t) :=
    eval_load (by rw [hb2]; exact hd.taskPos t ht)
  have hsrc : env.load 3 0 8 = L.src t := by
    rw [eval_load (v := (L.src t).toNat) (by rw [hb3, add_ofNat_zero]; exact hd.srcBuf t ht),
      ofNat_toNat']
  have hlen : env.load 3 8 8 = BitVec.ofNat 64 (L.len t) :=
    eval_load (by rw [hb3, show BitVec.ofNat 64 8 = 8#64 from rfl, e8]; exact hd.srcLen t ht)
  have hn64 : L.n < 2 ^ 64 := lt_of_wordAt hd.tasksLen
  have hlen64 : L.len t < 2 ^ 64 := lt_of_wordAt (hd.srcLen t ht)
  have hrsi : env.regs .rsi = BitVec.ofNat 64 t := hx.rsi
  have ht64 : t < 2 ^ 64 := by omega
  have hm0 : Match env headS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial
      ⟨?_, ?_, ?_, trivial⟩
    · show reg st.data .r9 = L.e + BitVec.ofInt 64 0
      rw [hx.r9, add_ofInt_zero]
    · show env.load 0 0 8 = L.tv + 8#64 + BitVec.ofInt 64 (-8)
      rw [htv, add_ofInt_neg8]
    · show teA.eval env = L.te t + BitVec.ofInt 64 0
      simp only [teA, Sym.eval]
      rw [htp, hrsi, shl_apply _ _ (by decide), add_apply, add_ofInt_zero]
      rfl
    · show env.load 2 0 8 = L.cv t + 8#64 + BitVec.ofInt 64 (-8)
      rw [hcv, add_ofInt_neg8]
  refine walk_then hp wHead hwf ⟨trivial, trivial, trivial, trivial⟩ hpc hm0
    ⟨?_, ?_, ?_, trivial⟩
  · -- `t` past the task count: the bounds check's panic, unreachable.
    rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    exfalso
    simp only [SBool.eval, Sym.eval] at hc1
    rw [hrsi, hn, ult_apply ht64 hn64, decide_eq_true ht] at hc1
    cases hc1
  · -- An empty task.
    rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    have h0 : L.len t = 0 := by
      simp only [SBool.eval, Sym.eval] at hc1
      rw [hlen] at hc1
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self, CmpOp.apply, beq_iff_eq] at hc1
      have := congrArg BitVec.toNat hc1
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64] at this
      exact this
    have hdm : d.dmem = st.data.dmem := hm'.dmem_eq_ro hwf rfl
    refine .done _ ?_
    simp only [h0, ↓reduceIte]
    refine ⟨rfl, ⟨(hm'.regs .rsi (.reg .rsi) rfl).trans hx.rsi,
      (hm'.regs .rdx (.reg .rdx) rfl).trans hx.rdx, ?_, (hm'.regs .rsp (.reg .rsp) rfl).trans hx.rsp,
      by rw [hdm]; exact hx.saves, by rw [hdm]; exact hx.kept, hm'.df.trans hx.df⟩, ?_⟩
    · rw [show reg d .r9 = _ from hm'.regs .r9 (.ptr 0 0) rfl]
      exact add_ofInt_zero _
    · rw [hdm, ← doneTo_next hs ht, h0]
      exact hm
  · -- A task with rows.
    rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    have h0 : L.len t ≠ 0 := by
      intro h0
      simp only [SBool.eval, Sym.eval] at hc1
      rw [hlen, h0] at hc1
      exact absurd hc1 (by decide)
    have hdm : d.dmem = st.data.dmem := hm'.dmem_eq_ro hwf rfl
    refine .done _ ?_
    simp only [h0, ↓reduceIte]
    refine ⟨rfl, ⟨(hm'.regs .rsi (.reg .rsi) rfl).trans hx.rsi,
      (hm'.regs .rdx (.reg .rdx) rfl).trans hx.rdx, ?_, (hm'.regs .rsp (.reg .rsp) rfl).trans hx.rsp,
      by rw [hdm]; exact hx.saves, by rw [hdm]; exact hx.kept, hm'.df.trans hx.df⟩,
      (hm'.regs .r11 (.load 0 8 8) rfl).trans hdv, (hm'.regs .rbx (.load 2 8 8) rfl).trans hoffs,
      (hm'.regs .rax (.load 2 16 8) rfl).trans hmm, ?_, ?_, ?_, by rw [hdm]; exact hm⟩
    · rw [show reg d .r9 = _ from hm'.regs .r9 (.ptr 0 0) rfl]
      exact add_ofInt_zero _
    · rw [show reg d .r14 = _ from hm'.regs .r14 (.load 3 0 8) rfl]
      show env.load 3 0 8 = _
      rw [hsrc]
      simp [AppendLayout.srcRow]
    · rw [show reg d .r10 = _ from hm'.regs .r10
        (.bin .add .W64 (.load 3 0 8) (.bin .shl .W64 (.load 3 8 8) (.lit 4))) rfl]
      simp only [Sym.eval]
      rw [hsrc, hlen, shl_apply _ _ (by decide), add_apply]
      rfl
    · rw [show reg d .r15 = _ from hm'.regs .r15 (.load 2 24 8) rfl]
      show env.load 2 24 8 = _
      rw [hpos, Nat.add_zero]

/-! ## The loop's end -/

theorem next_spec (hp : Placed code K) {s stop t : Nat} (hstop : stop < 2 ^ 64) (ht : t < stop)
    {st : MachineState} (h : Next K m0 L S s stop t st) :
    Eventually (step1 Host.exe) (fun st' ↦ if t + 1 = stop then Done K m0 L S s stop st'
      else Outer K m0 L S s stop (t + 1) st') st := by
  obtain ⟨hpc, hx, hm⟩ := h
  have hwf := (Env.wf_nil st.data).toWFRo
  have hrsi1 : (Sym.bin .add .W64 (.reg .rsi) (.lit 1)).eval (Env.ofMachine st.data [])
      = BitVec.ofNat 64 (t + 1) := by
    simp only [Sym.eval, Env.ofMachine_regs]
    rw [show st.data.regs.get64 .rsi = _ from hx.rsi, add_apply, BitVec.ofNat_add]
  have hc : (SBool.cmp .eq .W64 (.bin .add .W64 (.reg .rsi) (.lit 1)) (.reg .rdx)).eval
      (Env.ofMachine st.data []) = decide (t + 1 = stop) := by
    simp only [SBool.eval]
    rw [hrsi1]
    simp only [Sym.eval, Env.ofMachine_regs]
    rw [show st.data.regs.get64 .rdx = _ from hx.rdx, eq_apply (by omega) hstop]
  refine walk_then hp wNext hwf ⟨trivial, trivial, trivial⟩ hpc (match_nil st.data) ⟨?_, ?_, trivial⟩
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [hc] at hc1
    have he : t + 1 = stop := of_decide_eq_true hc1
    have hdm : d.dmem = st.data.dmem := hm'.dmem_eq_ro hwf rfl
    refine .done _ ?_
    simp only [he, ↓reduceIte]
    refine ⟨rfl, (hm'.regs .rsp (.reg .rsp) rfl).trans hx.rsp, by rw [hdm]; exact hx.saves,
      by rw [hdm]; exact hx.kept, hm'.df.trans hx.df, by rw [hdm, ← he]; exact hm⟩
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [hc] at hc1
    have he : ¬ t + 1 = stop := of_decide_eq_false hc1
    have hdm : d.dmem = st.data.dmem := hm'.dmem_eq_ro hwf rfl
    refine .done _ ?_
    simp only [he, ↓reduceIte]
    exact ⟨rfl, ⟨(hm'.regs .rsi _ rfl).trans hrsi1, (hm'.regs .rdx (.reg .rdx) rfl).trans hx.rdx,
      (hm'.regs .r9 (.reg .r9) rfl).trans hx.r9, (hm'.regs .rsp (.reg .rsp) rfl).trans hx.rsp,
      by rw [hdm]; exact hx.saves, by rw [hdm]; exact hx.kept, hm'.df.trans hx.df⟩,
      by rw [hdm]; exact hm⟩

/-! ## A row -/

theorem row_spec (hp : Placed code K) (hc : Consecutive L.pos L.len)
    (hinv : AppendInv .srow L m0.dmem) (hJ : ∀ p, scratchRet m0 S p → ¬ L.J .srow p)
    (hS : 56 ≤ S) (hst : StackOk m0 S) {s stop t j : Nat} (hs : s ≤ t) (ht : t < L.n)
    (hj : j < L.len t) {st : MachineState} (h : Inner K m0 L S s stop t j st) :
    Eventually (step1 Host.exe) (fun st' ↦ if j + 1 = L.len t then Next K m0 L S s stop t st'
      else Inner K m0 L S s stop t (j + 1) st') st := by
  obtain ⟨hpc, hx, hr11, hrbx, hrax, hr14, hr10, hr15, hm⟩ := h
  have hd := envAt_of_memAt hc hinv hJ hm
  have hf := hinv.fits
  obtain ⟨pc, br, off, hpcw, hbrw, hlt, hoffw, hbytes⟩ := hd.rows t ht j hj
  have hle : L.pos t + L.len t ≤ L.pos L.n := hc.le ht
  have he : L.pos t + j < L.pos L.n := by omega
  have he0 : L.pos 0 ≤ L.pos t + j := Nat.le_trans (hc.pos_zero_le t) (Nat.le_add_right _ _)
  have he64 : L.pos t + j < 2 ^ 64 := Nat.lt_trans he hf.pos
  have hcf := hf.chunk _ he0 he
  have hm64 : L.m t < 2 ^ 64 := lt_of_wordAt (hd.taskM t ht)
  have hch64 : L.chunks < 2 ^ 64 := lt_of_wordAt hd.dstLen
  have hpc32 : pc < 2 ^ 32 := by rw [← hpcw.2]; exact wordOf_lt' _ _ 4
  have hsrcNW : (L.src t).toNat + 16 * L.len t ≤ 2 ^ 64 := hf.src t ht
  have hsj : (L.srcRow .srow t j).toNat = (L.src t).toNat + 16 * j := by
    show (L.src t + BitVec.ofNat 64 (16 * j)).toNat = _
    rw [toNat_add_ofNat _ _ (by omega)]
  have hoffNW : (L.offs t).toNat + 4 * L.m t ≤ 2 ^ 64 := hf.offs t ht
  have e8 : ∀ a : BitVec 64, a + 8#64 + 8#64 = a + 16#64 := fun a ↦ by
    rw [BitVec.add_assoc]; rfl
  let e := L.pos t + j
  let c := e / 16384
  let env : Env := { Env.ofMachine st.data [(L.srcRow .srow t j, 16), (L.dv + 8#64, 16),
    (L.offs t + BitVec.ofNat 64 (4 * pc), 4), (L.dp + BitVec.ofNat 64 (8 * c), 8),
    (rowAddr .srow L.chunkPtr e, 16)] with roRegions := [0, 1, 2, 3] }
  -- The row is apart from the four regions the step reads.
  have hap : ∀ (b : BitVec 64) (n : Nat), 0 < n → (∀ i < n, L.Reads .srow (b + BitVec.ofNat 64 i)) →
      Apart (rowAddr .srow L.chunkPtr e) 16 b n := fun b n hn hr ↦
    apart_of_not_inRange (by decide) hn fun i hi hin ↦ hinv.apart _ (hr i hi) e he0 he hin
  have ha0 := hap (L.srcRow .srow t j) 16 (by decide) fun i hi ↦
    AppendLayout.reads_src ht hj hi (hinv.srcFit t ht)
  have ha1 := hap (L.dv + 8#64) 16 (by decide) fun i hi ↦ by
    rcases Nat.lt_or_ge i 8 with h8 | h8
    · exact AppendLayout.reads_word (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) h8
    · rw [show L.dv + 8#64 + BitVec.ofNat 64 i = L.dv + 16#64 + BitVec.ofNat 64 (i - 8) by
        rw [BitVec.add_assoc, BitVec.add_assoc]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega]
      exact AppendLayout.reads_word (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (by omega)
  have ha2 := hap (L.offs t + BitVec.ofNat 64 (4 * pc)) 4 (by decide) fun i hi ↦
    AppendLayout.reads_offs ht hlt hi (hinv.offsFit t ht)
  have ha3 := hap (L.dp + BitVec.ofNat 64 (8 * c)) 8 (by decide) fun i hi ↦
    AppendLayout.reads_word (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨c, hcf, rfl⟩)))))))) hi
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env)
      ⟨⟨mapped_sub' (a := 16 * j) (n := 16) (src_mapped hc hinv hJ hm ht) (by
          show 16 * j + 16 ≤ 16 * L.len t
          omega), by unfold NoWrap; rw [hsj]; omega⟩,
        ⟨mapped16 hd.dstBuf.1 (by rw [e8]; exact hd.dstLen.1), hf.dv⟩,
        ⟨hoffw.1, by
          unfold NoWrap
          rw [toNat_add_ofNat _ _ (by omega)]
          omega⟩,
        ⟨(hd.chunk c hcf).1, hf.dp c hcf⟩, ⟨rows_mapped hinv hJ hm he0 he, hf.rows e he0 he⟩,
        trivial⟩ ?_
    intro r r' b b' n n' hr hne h1 h2
    have hr5 : r < 5 := (List.getElem?_eq_some_iff.mp h1).1
    have hr4 : r = 4 := by
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    subst hr4
    simp only [env, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    rcases r' with _ | _ | _ | _ | _ | r'
    all_goals simp only [env, Env.ofMachine_regions, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq, List.getElem?_nil,
      reduceCtorEq] at h2
    · obtain ⟨rfl, rfl⟩ := h2; exact ha0
    · obtain ⟨rfl, rfl⟩ := h2; exact ha1
    · obtain ⟨rfl, rfl⟩ := h2; exact ha2
    · obtain ⟨rfl, rfl⟩ := h2; exact ha3
    · exact absurd rfl hne
  have hl0 : env.load 0 0 4 = BitVec.ofNat 64 pc := eval_load hpcw
  have hdp : env.load 1 0 8 = L.dp := by
    rw [eval_load (v := L.dp.toNat) (by
      show WordAt st.data.dmem (L.dv + 8#64 + BitVec.ofNat 64 0) 8 _
      rw [add_ofNat_zero]; exact hd.dstBuf), ofNat_toNat']
  have hchunks : env.load 1 8 8 = BitVec.ofNat 64 L.chunks := eval_load (by
    show WordAt st.data.dmem (L.dv + 8#64 + 8#64) 8 _
    rw [e8]; exact hd.dstLen)
  have hcp : env.load 3 0 8 = L.chunkPtr c := by
    rw [eval_load (v := (L.chunkPtr c).toNat) (by
      show WordAt st.data.dmem (L.dp + BitVec.ofNat 64 (8 * c) + BitVec.ofNat 64 0) 8 _
      rw [add_ofNat_zero]; exact hd.chunk c hcf), ofNat_toNat']
  have hrbx' : env.regs .rbx = L.offs t := hrbx
  have hrax' : env.regs .rax = BitVec.ofNat 64 (L.m t) := hrax
  have hr15' : env.regs .r15 = BitVec.ofNat 64 e := hr15
  have hr10' : env.regs .r10 = L.src t + BitVec.ofNat 64 (16 * L.len t) := hr10
  have hshr : BinOp.apply .shr .W64 (BitVec.ofNat 64 e) (BitVec.ofNat 64 14) = BitVec.ofNat 64 c :=
    shr_apply he64 14 (by decide)
  have hidx : (idxS.eval env) = BitVec.ofNat 64 (e % 16384) := by
    simp only [idxS, Sym.eval]
    rw [hr15']
    exact and32_eval he64
  have hm0 : Match env rowS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial
      ⟨?_, ?_, ?_, trivial⟩
    · show reg st.data .r14 = L.srcRow .srow t j + BitVec.ofInt 64 0
      rw [hr14, add_ofInt_zero]
    · show reg st.data .r11 = L.dv + 8#64 + BitVec.ofInt 64 (-8)
      rw [hr11, add_ofInt_neg8]
    · show offA.eval env = L.offs t + BitVec.ofNat 64 (4 * pc) + BitVec.ofInt 64 0
      simp only [offA, Sym.eval]
      rw [hrbx', hl0, mul_apply, add_apply, add_ofInt_zero, Nat.mul_comm]
    · show dpA.eval env = L.dp + BitVec.ofNat 64 (8 * c) + BitVec.ofInt 64 0
      simp only [dpA, Sym.eval]
      rw [hdp, hr15', hshr, mul_apply, add_apply, add_ofInt_zero, Nat.mul_comm]
    · show rowA.eval env = rowAddr .srow L.chunkPtr e + BitVec.ofInt 64 0
      simp only [rowA, Sym.eval]
      rw [hcp, hidx, shl32_4_apply (by omega), add_apply, add_ofInt_zero]
      rfl
  -- The step's writes: the row's bytes, nothing else outside the scratch stack.
  have post : ∀ (S' : SState) (st' : MachineState), Match env S' st'.data →
      rowOk .srow S'.mem = true → writesIn [4] S' = true →
      (∀ r ∈ [Reg64.rsi, .rdx, .r9, .rsp], S'.reg r = some (.reg r)) →
      Ctx m0 L stop t st'.data ∧
        MemAt m0 S (doneTo .srow L s t (j + 1) m0.dmem) st'.data.dmem := by
    intro S' st' hm' hok hwi hkeep
    have hnw : ∀ q, ¬ rowReg .srow L.chunkPtr e q → st'.data.dmem.get? q = st.data.dmem.get? q :=
      fun q hq ↦ hm'.get?_mem0_ro hwf fun hw ↦ by
        obtain ⟨r, hr, b, sz, hb, hin⟩ := written_in hm' hwi hw
        simp only [List.mem_singleton] at hr
        subst hr
        simp only [env, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact hq hin
    have hw0 : wordOf env.mem0 (env.base 0 + BitVec.ofNat 64 (RowKind.brOff .srow)) 4 = br := hbrw.2
    have hw2 : wordOf env.mem0 (env.base 2 + BitVec.ofNat 64 0) 4 = off := by
      rw [add_ofNat_zero]; exact hoffw.2
    have hrow := row_bytes (k := .srow) hm' hok (row := rowAddr .srow L.chunkPtr e) rfl
      (bytes := L.bytes e) (fun b hb hn ↦ by rw [hbytes b hb, ite_eq_right hn]; rfl) (fun i hi ↦ by
        rw [hbytes _ (by show 12 + i < 16; omega), ite_eq_left ⟨Nat.le_add_right _ _, by omega⟩,
          hw0, hw2, Nat.add_sub_cancel_left])
    have hk : ∀ r ∈ [Reg64.rsi, .rdx, .r9, .rsp], reg st'.data r = reg st.data r :=
      fun r hr ↦ hm'.regs r (.reg r) (hkeep r hr)
    refine ⟨⟨(hk .rsi (by simp)).trans hx.rsi, (hk .rdx (by simp)).trans hx.rdx,
      (hk .r9 (by simp)).trans hx.r9, (hk .rsp (by simp)).trans hx.rsp, fun x hx' ↦ ?_,
      fun p hp ↦ hm'.kept_ro hwf p (hx.kept p hp), hm'.df.trans hx.df⟩, ?_⟩
    · refine (hx.saves x hx').of_agree fun i hi ↦ hnw _ fun hr ↦
        offRows_of_scratch hJ (scratch_of_frame hst hS ?_) e he0 he hr
      have hx8 : x.1 + 8 ≤ 56 := by
        simp only [saved, List.mem_cons, List.not_mem_nil, or_false] at hx'
        rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      simp only [InRange]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat_sub _ (by omega)]
      omega
    · rw [doneTo_succ he]
      exact memAt_row hm hrow fun q hq _ ↦ hnw q hq
  have hsrc1 : L.srcRow .srow t j + BitVec.ofInt 64 16 = L.src t + BitVec.ofNat 64 (16 * (j + 1)) := by
    show L.src t + BitVec.ofNat 64 (16 * j) + BitVec.ofInt 64 16 = _
    rw [show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 by decide, BitVec.add_assoc,
      ← BitVec.ofNat_add, Nat.mul_succ]
  have hend : (SBool.cmp .eq .W64 (.ptr 0 16) (.reg .r10)).eval env = decide (j + 1 = L.len t) := by
    simp only [SBool.eval, Sym.eval]
    rw [show env.base 0 = L.srcRow .srow t j from rfl, hsrc1, hr10']
    simp only [CmpOp.apply, low_W64]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
      have := (L.src t).isLt
      omega
    · intro h
      rw [h]
  refine walk_then hp wRow hwf ⟨trivial, trivial, trivial, trivial, trivial⟩ hpc hm0
    ⟨?_, ?_, ?_, ?_, trivial⟩
  · -- The pc past the part's offsets: the bounds check's panic, unreachable.
    rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    exfalso
    simp only [SBool.eval, Sym.eval] at hc1
    rw [hrax', hl0, ult_apply hm64 (by omega), eq_apply hm64 (by omega)] at hc1
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hc1
    omega
  · -- The row's chunk past the table's chunks: the bounds check's panic, unreachable.
    rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    exfalso
    simp only [SBool.eval, Sym.eval] at hc1
    rw [hr15', hshr, hchunks, ult_apply (by omega) hch64, decide_eq_true hcf] at hc1
    cases hc1
  · -- The next row.
    rintro ⟨d, pc'⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [show (SBool.not (.cmp .eq .W64 (.ptr 0 16) (.reg .r10))).eval env =
      !decide (j + 1 = L.len t) by rw [SBool.eval, hend]] at hc1
    have hne : ¬ j + 1 = L.len t := by simpa using hc1
    obtain ⟨hx', hm''⟩ := post _ ⟨d, _⟩ hm' (by decide) (by decide) (by decide)
    refine .done _ ?_
    simp only [hne, ↓reduceIte]
    refine ⟨rfl, hx', (hm'.regs .r11 (.ptr 1 (-8)) rfl).trans (add_ofInt_neg8 _),
      (hm'.regs .rbx (.reg .rbx) rfl).trans hrbx, (hm'.regs .rax (.reg .rax) rfl).trans hrax, ?_,
      (hm'.regs .r10 (.reg .r10) rfl).trans hr10, ?_, hm''⟩
    · rw [show reg d .r14 = _ from hm'.regs .r14 (.ptr 0 16) rfl]
      exact hsrc1
    · rw [show reg d .r15 = _ from hm'.regs .r15 (.bin .add .W64 (.reg .r15) (.lit 1)) rfl]
      simp only [Sym.eval]
      rw [hr15', add_apply, ← BitVec.ofNat_add]
      rfl
  · -- The task's last row.
    rintro ⟨d, pc'⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [show (SBool.not (.cmp .eq .W64 (.ptr 0 16) (.reg .r10))).eval env =
      !decide (j + 1 = L.len t) by rw [SBool.eval, hend]] at hc1
    have he1 : j + 1 = L.len t := by simpa using hc1
    obtain ⟨hx', hm''⟩ := post _ ⟨d, _⟩ hm' (by decide) (by decide) (by decide)
    refine .done _ ?_
    simp only [he1, ↓reduceIte]
    refine ⟨rfl, hx', ?_⟩
    rw [← doneTo_next hs ht, ← he1]
    exact hm''

/-! ## The epilogue -/

theorem epi_spec (hp : Placed code K) (hc : Consecutive L.pos L.len)
    (hJ : ∀ p, scratchRet m0 S p → ¬ L.J .srow p) (hS : 56 ≤ S) (hst : StackOk m0 S)
    {s stop : Nat} {st : MachineState} (h : Done K m0 L S s stop st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m0 ∧
      rspOf st'.data = rspOf m0 + 8#64 ∧ st'.data.dmem = st.data.dmem ∧ st'.data.df = m0.df ∧
      ∀ r, calleeSaved r = true → reg st'.data r = reg m0 r) st := by
  obtain ⟨hpc, hrsp, hsv, hkept, hdf, hm⟩ := h
  have hst56 := stackOk_le hst hS
  let env : Env := frameEnv m0 st.data 56 []
  have hwf : env.WF := Env.wf_of
    ⟨⟨fun i hi ↦ hkept _ (hst56.2.2 i hi), frame_noWrap hst56⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match env epiS st.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show rspOf st.data = stackBelow m0 56 + BitVec.ofInt 64 0
    rw [hrsp, add_ofInt_zero]
  have hret : ∀ j < 8, st.data.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) =
      m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) := fun j hj ↦ by
    obtain ⟨h1, h2⟩ := ret_scratchRet hst hj
    rw [hm _ h2, doneTo_out hc (fun i h0 hi hr ↦ hJ _ h1 (.inr ⟨i, h0, hi, hr⟩))]
  have hload : ∀ x ∈ saved, env.load 0 x.1 8 = reg m0 x.2 := fun x hx ↦ by
    rw [eval_load (hsv x hx), ofNat_toNat']
  refine walk_then hp wEpi hwf.toWFRo ⟨trivial, trivial⟩ hpc hm0 ⟨?_, trivial⟩
  rintro ⟨d, pc⟩ ⟨hm', -, hpc'⟩
  simp only [Stop.Ok] at hpc'
  subst hpc'
  have hr : ∀ (o : Nat) (r : Reg64), (o, r) ∈ saved → wEpi.S0.reg r = some (.load 0 o 8) →
      reg d r = reg m0 r := fun o r hx h ↦ (hm'.regs r _ h).trans (hload (o, r) hx)
  refine .done _ ⟨load_ret hst56 hret, ?_, hm'.dmem_eq hwf rfl, hm'.df.trans hdf, fun r hr' ↦ ?_⟩
  · exact (hm'.regs .rsp (.ptr 0 64) rfl).trans (frame_rsp (m := st.data) 56 8)
  · cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr'
    · exact hr 8 .rbx (by simp [saved]) rfl
    · exact hr 48 .rbp (by simp [saved]) rfl
    · exact hr 16 .r12 (by simp [saved]) rfl
    · exact hr 24 .r13 (by simp [saved]) rfl
    · exact hr 32 .r14 (by simp [saved]) rfl
    · exact hr 40 .r15 (by simp [saved]) rfl

/-! ## The trampoline -/

/-- **`Rows<Srow>::append`'s trampoline meets the job's contract**: placed at `K`, with a stack of
`S ≥ 56` bytes (its seven pushes), on every claim of the `SET` table's dispatch its effect is the
claim's rows (`appendEff`), the tasks' ranges consecutive. It needs no readiness of the claims. It
writes only the rows and its stack, off the runtime's state (`OffRt`), so the runtime's state and
the workers' scratches stay as they were. -/
theorem trampoline_spec (hp : Placed code K) (rt : Runtime) {S T : Nat} (tbs : Nat → BitVec 64)
    (off : Nat) (hS : 56 ≤ S) (L : AppendLayout) (hc : Consecutive L.pos L.len)
    (vt cell : BitVec 64) (Ready : Claim → DataMem → Prop) :
    JobSpec rt S T tbs off (appendJob .srow L.data vt L.n) cell (AppendInv .srow L) (L.J .srow)
      Ready (appendEff .srow L.chunkPtr L.bytes L.pos L.len L.n) Eq := by
  intro c ⟨hc0, hcn, _⟩ σ lines m ⟨⟨hrdi, hrsi, hrdx, hst, _, hJ, _, hinv, _, hdf⟩, hrt, htls, hoff⟩
  have hentry : Kraken.label! RowKind.srow.trampoline = Host.addrOf (K + 0) := hp.label rfl
  have hn64 : L.n < 2 ^ 64 := lt_of_wordAt hinv.env.tasksLen
  have hcn' : c.stop ≤ L.n := hcn
  have hrsi' : reg m .rsi = BitVec.ofNat 64 c.start := by rw [← hrsi, ofNat_toNat']
  have hrdx' : reg m .rdx = BitVec.ofNat 64 c.stop := by rw [← hrdx, ofNat_toNat']
  show Eventually _ _ (⟨m, Kraken.label! RowKind.srow.trampoline⟩ : MachineState)
  rw [hentry]
  refine Eventually.bind (pro_spec hp hinv hJ hS hst hrdi hrsi' hrdx' hc0 (by omega))
    fun st1 h1 ↦ ?_
  refine Eventually.bind (claim_loop (len := L.len)
    (fun t hs ht st h ↦ head_spec hp hc hinv hJ hs (by omega) h)
    (fun t j hs ht hj st h ↦ row_spec hp hc hinv hJ hS hst hs (by omega) hj h)
    (fun t _ ht st h ↦ next_spec hp (by omega) ht h) c.start (Nat.le_refl _) hc0 st1 h1)
    fun st2 h2 ↦ ?_
  have hkept2 := h2.2.2.2.1
  have hm2 := h2.2.2.2.2.2
  refine Eventually.mono (epi_spec hp hc hJ hS hst h2) fun st3 h3 ↦ ?_
  obtain ⟨hpc3, hrsp3, hdm3, hdf3, hregs3⟩ := h3
  beta_reduce
  have hsv : Saved m st3.data := ⟨hregs3, by rw [hdm3]; exact hkept2⟩
  have hso : SameOutside (appendEff .srow L.chunkPtr L.bytes L.pos L.len L.n c m.dmem)
      st3.data.dmem (scratch m S) := fun p hp ↦ by rw [hdm3]; exact hm2 p hp
  refine ⟨hpc3, hrsp3, ⟨⟨_, rfl, hso⟩, hsv, hdf3.trans hdf⟩, drainRt_of_sameOutside hrt htls hoff hsv
    fun p hp ↦ ?_⟩
  rw [hso p fun h ↦ hp (.inr (scratchRet_of_scratch h))]
  show (doneTo .srow L c.start c.stop 0 m.dmem).get? p = _
  exact doneTo_out hc (fun i h0 hi hr ↦ hp (.inl (.inr ⟨i, h0, hi, hr⟩))) _ _ _ _

end

end ProverX64V3Clmul.Trace.Srow
