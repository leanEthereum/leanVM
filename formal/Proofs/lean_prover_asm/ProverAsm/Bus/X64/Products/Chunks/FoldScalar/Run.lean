module

public import ProverAsm.Bus.X64.Products.Chunks.FoldScalar.Exec
public import ProverAsm.Bus.X64.Products.Chunks.Facts
public import ProverAsm.Bus.X64.Products.Chunks.Arith
public import ProverAsm.Model.Gkr.Products.Runs
public import ProverX64V3Clmul.Calib.Run
public import ProverX64V3Clmul.Pool.GPowers.Ends

/-!
# `fold_scalar`'s trampoline: its values, its frame, its prologue and epilogue (x86-64)

- `size_foldedRows`, `fits`: a window's folded rows are `4` a row, so each task's values fill its
  chunk (`ChunksView.Fits`).
- The claim's context (`Ctx`): what `JobSpec`'s precondition gives at the entry, the trampoline's
  stack `S` holding its frame (24 bytes) and the window's call (`S' + 32 ≤ S`).
- The stack as intervals of addresses (`scratchRet_iff`, `scratch_iff`), and the job's bytes off it.
- `prologue`: the three pushes (`Saves`), `stop` in RBX, `w0` in R14, then the task loop (`L2`);
  `epilogue`: `L11`, the pops and `ret`.
- `LoopAt`: the task loop's head at task `t`, memory the claim's first tasks' effect but on the
  stack (`ChunksView.Done`); `EpiAt`: at `L11`, every task done.
-/

namespace ProverAsm.Bus.X64.Products.FoldScalarTramp

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverX64V3Clmul.Pool
open ProverX64V3Clmul.Bus.GkrQuaternaryLayerStateClosure0
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Bus ProverAsm.Model.Gkr
open ProverX64V3Clmul.Pool.GPowers (keepsAll reg_of_keepsAll wordAt_of_bytesAt ofNat_wordOf)
open ProverX64V3Clmul.Calib (frameEnv frame_rsp frame_noWrap load_ret stackBelow_toNat)

@[expose] public section

/-- The job's bytes: the words and the destination, the constants, the window's inputs. -/
abbrev JF [Kraken.Labels] (y : ChunksView) (inputs : BitVec 64 → Prop) (p : BitVec 64) : Prop :=
  y.J p ∨ RodataBytes p ∨ inputs p

/-- Task `t`'s values: its window's folded rows. -/
def vals (values : Array E) (r : E) (identity : List (Nat × Nat)) (R fullRows : Nat) (t : Nat) :
    List E :=
  (LayerState.foldedRows values r identity (t * R) (min R (fullRows - t * R))).toList

/-- The claim's context at the trampoline's entry. -/
structure Ctx [Kraken.Labels] (S S' : Nat) (y : ChunksView) (inputs : BitVec 64 → Prop)
    (cl : Claim) (m : MachineData) : Prop where
  hS : S' + 32 ≤ S
  st : StackOk m S
  al : (rspOf m).toNat % 16 = 8
  rdi : reg m .rdi = y.data
  rsi : (reg m .rsi).toNat = cl.start
  rdx : (reg m .rdx).toNat = cl.stop
  lt : cl.start < cl.stop
  le : cl.stop ≤ y.tasks
  inv : y.Inv m.dmem
  J : ∀ p, scratchRet m S p → ¬ JF y inputs p
  df : m.df = false

/-- The prologue's words in `d`: RBX, R14 and R15 of `m`, in the 24 bytes below `m`'s RSP. -/
def Saves (m : MachineData) (d : DataMem) : Prop :=
  WordAt d (stackBelow m 24) 8 (reg m .rbx).toNat ∧
    WordAt d (stackBelow m 24 + 8#64) 8 (reg m .r14).toNat ∧
    WordAt d (stackBelow m 24 + 16#64) 8 (reg m .r15).toNat

/-- The task loop's head (`L2`) at task `t` of the claim `cl` from `m`. -/
structure LoopAt [Host] (k S : Nat) (y : ChunksView) (vs : Nat → List E) (cl : Claim)
    (m : MachineData) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + b6Offset)
  sp : rspOf st.data = stackBelow m 24
  si : reg st.data .rsi = BitVec.ofNat 64 t
  bx : reg st.data .rbx = BitVec.ofNat 64 cl.stop
  r14 : reg st.data .r14 = y.w0
  kp : ∀ r ∈ [Reg64.rbp, .r12, .r13], reg st.data r = reg m r
  sv : Saves m st.data.dmem
  done : y.Done vs m.dmem cl (scratch m S) t st.data.dmem
  df : st.data.df = false
  ht : cl.start ≤ t ∧ t < cl.stop

/-- At the epilogue (`L11`), every task done. -/
structure EpiAt [Host] (k S : Nat) (y : ChunksView) (vs : Nat → List E) (cl : Claim)
    (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + b13Offset)
  sp : rspOf st.data = stackBelow m 24
  kp : ∀ r ∈ [Reg64.rbp, .r12, .r13], reg st.data r = reg m r
  sv : Saves m st.data.dmem
  done : y.Done vs m.dmem cl (scratch m S) cl.stop st.data.dmem
  df : st.data.df = false

end

public section

/-! ## The values -/

theorem size_foldl_append {f : Nat → Bool → Array E} (hf : ∀ row b, (f row b).size = 4) (b : Bool) :
    ∀ (l : List Nat) (a : Array E), (l.foldl (fun acc row ↦ acc ++ f row b) a).size = a.size + 4 * l.length
  | [], a => by simp
  | x :: l, a => by
    rw [List.foldl_cons, size_foldl_append hf b l, Array.size_append, hf, List.length_cons]
    omega

theorem size_foldl_runs {f : Nat → Bool → Array E} (hf : ∀ row b, (f row b).size = 4) :
    ∀ (L : List ((Nat × Nat) × Bool)) (a : Array E),
      (L.foldl (fun acc run ↦ (List.range' run.1.1 (run.1.2 - run.1.1)).foldl
        (fun acc row ↦ acc ++ f row run.2) acc) a).size = a.size + 4 * (runRows L).length
  | [], a => by simp [runRows]
  | run :: L, a => by
    rw [List.foldl_cons, size_foldl_runs hf L, size_foldl_append hf, runRows_cons, List.length_append,
      List.length_map]
    omega

/-- **A window's folded rows**: four values a row. -/
theorem size_foldedRows {identity : List (Nat × Nat)} (hs : Sorted identity) (v : Array E) (r : E)
    (base n : Nat) : (LayerState.foldedRows v r identity base n).size = 4 * n := by
  have hf : ∀ row b, (LayerState.foldRow v r row b).size = 4 := fun row b ↦ by
    unfold LayerState.foldRow; split <;> simp
  unfold LayerState.foldedRows LayerState.rowsOfRuns
  rw [size_foldl_runs hf, Array.size_empty, Nat.zero_add]
  have h := congrArg List.length (runs_rows hs base (base + n)).1
  rw [List.length_map, List.length_range'] at h
  rw [h]
  omega

/-- **Each task's values fill its chunk.** -/
theorem fits {y : ChunksView} {R fullRows : Nat} (hw : y.width = 4 * R) (hl : y.len = 4 * fullRows)
    {identity : List (Nat × Nat)} (hs : Sorted identity) (values : Array E) (r : E) :
    y.Fits (vals values r identity R fullRows) := by
  intro t
  rw [vals, Array.length_toList, size_foldedRows hs]
  simp only [ChunksView.chunk, hw, hl]
  have : 4 * R * t = 4 * (t * R) := by rw [Nat.mul_comm t R, Nat.mul_assoc]
  rw [this]
  omega

/-! ## The stack -/

theorem toNat_stack {m : MachineData} {S : Nat} (hst : StackOk m S) :
    (rspOf m - BitVec.ofNat 64 S).toNat = (rspOf m).toNat - S :=
  stackBelow_toNat hst.1

/-- The call's stack and return address as an interval. -/
theorem scratchRet_iff {m : MachineData} {S : Nat} (hst : StackOk m S) {p : BitVec 64} :
    scratchRet m S p ↔ (rspOf m).toNat - S ≤ p.toNat ∧ p.toNat < (rspOf m).toNat + 8 := by
  unfold scratchRet
  have := hst.1
  have := hst.2.1
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [toNat_stack hst]; omega), toNat_stack hst]
  omega

/-- The call's stack as an interval. -/
theorem scratch_iff {m : MachineData} {S : Nat} (hst : StackOk m S) {p : BitVec 64} :
    scratch m S p ↔ (rspOf m).toNat - S ≤ p.toNat ∧ p.toNat < (rspOf m).toNat := by
  unfold scratch
  have := hst.1
  have := hst.2.1
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [toNat_stack hst]; omega), toNat_stack hst]
  omega

/-- Two ranges, the first's bytes none of the second's, are apart. -/
theorem apart_of_bytes {a b : BitVec 64} {n n' : Nat} (ha : NoWrap a n) (hb : NoWrap b n')
    (hn : 0 < n) (hn' : 0 < n') (h : ∀ i < n, ¬ InRange b n' (a + BitVec.ofNat 64 i)) :
    Apart a n b n' := by
  unfold NoWrap at ha hb
  unfold Apart
  refine Classical.byContradiction fun hc ↦ ?_
  by_cases hab : b.toNat ≤ a.toNat
  · refine h 0 hn ?_
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
      ProverX64V3Clmul.Runtime.inRange_iff hb]
    omega
  · refine h (b.toNat - a.toNat) (by omega) ?_
    rw [ProverX64V3Clmul.Runtime.inRange_iff hb, toNat_add_ofNat _ _ (by omega)]
    omega

/-- Byte `i` of a range that does not wrap. -/
theorem inRange_add_nw {x : BitVec 64} {n i : Nat} (h : NoWrap x n) (hi : i < n) :
    InRange x n (x + BitVec.ofNat 64 i) := by
  unfold NoWrap at h
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hi

/-- A word's bytes are the job's. -/
theorem word_J [Kraken.Labels] {y : ChunksView} {inputs : BitVec 64 → Prop} {w : BitVec 64 × Nat}
    (hw : w ∈ y.words) {i : Nat} (hi : i < 8) : JF y inputs (w.1 + BitVec.ofNat 64 i) :=
  .inl (.inr ⟨w, hw, ProverX64V3Clmul.Runtime.inRange_add (by decide) hi⟩)

section
variable [Kraken.Labels] {S S' : Nat} {y : ChunksView} {inputs : BitVec 64 → Prop} {cl : Claim}
  {m : MachineData}

/-- A byte of the job's is off the stack. -/
theorem Ctx.off (hx : Ctx S S' y inputs cl m) {p : BitVec 64} (hp : JF y inputs p) :
    p.toNat < (rspOf m).toNat - S ∨ (rspOf m).toNat + 8 ≤ p.toNat := by
  have := (scratchRet_iff hx.st).not.mp fun h ↦ hx.J p h hp
  omega

/-- A word's bytes are off the stack. -/
theorem Ctx.word_off (hx : Ctx S S' y inputs cl m) {w : BitVec 64 × Nat} (hw : w ∈ y.words)
    {i : Nat} (hi : i < 8) : ¬ scratch m S (w.1 + BitVec.ofNat 64 i) := fun h ↦
  hx.J _ (by unfold scratchRet; unfold scratch at h; unfold InRange at h ⊢; omega) (word_J hw hi)

end

/-! ## The prologue and the epilogue -/

variable [Host] {k : Nat}

/-- A block of the trampoline placed at `k`. -/
theorem at_code (hp : Placed code k) {b : List Directive} {j : Nat} (hb : b.IsInfixAt code j)
    (hne : b ≠ []) : b.IsInfixAt Host.prog (k + j) :=
  hb.trans hp.1 hne

/-- **The prologue**: from the entry, `start < stop`, the three pushes (`Saves`) in the 24 bytes
below RSP, `stop` in RBX, the environment's word `w0` in R14, at the task loop's head. -/
theorem prologue (hp : Placed code k) {m : MachineData} {data w0 : BitVec 64}
    (hst : StackOk m 24) (hdata : reg m .rdi = data) (he : WordAt m.dmem data 8 w0.toNat)
    (hnw : data.toNat + 8 ≤ 2 ^ 64) (hap : Apart (stackBelow m 24) 32 data 8)
    (hlt : (reg m .rsi).toNat < (reg m .rdx).toNat) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + b6Offset) ∧
      reg st.data .rbx = reg m .rdx ∧ reg st.data .r14 = w0 ∧ rspOf st.data = stackBelow m 24 ∧
      (∀ r ∈ [Reg64.rsi, .rbp, .r12, .r13], reg st.data r = reg m r) ∧
      SameOutside m.dmem st.data.dmem (InRange (stackBelow m 24) 24) ∧ Kept m.dmem st.data.dmem ∧
      Saves m st.data.dmem ∧ st.data.df = m.df)
      ⟨m, Host.addrOf (k + b0Offset)⟩ := by
  let env := frameEnv m m 24 [(data, 8)]
  have hwf : env.WF := Env.wf_of ⟨⟨hst.2.2, frame_noWrap hst⟩, ⟨he.1, hnw⟩, trivial⟩
    (List.pairwise_pair.mpr hap)
  have hm0 : Match env entryS m := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial trivial
    · exact ((frame_rsp (m := m) 24 0).trans (BitVec.add_zero _)).symm
    · show reg m .rdi = data + BitVec.ofInt 64 0
      rw [hdata]
      exact (BitVec.add_zero _).symm
  refine exec_at (at_code hp b0_in_code (by decide)) e0.run hwf
    (fun _ h ↦ by rw [e0_out.1] at h; cases h) rfl hm0 fun st1 hm1 hp1 ↦ ?_
  rw [e0_out.1] at hp1
  have hp1' := pc_cond_false hp1 (by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, BitVec.ult, Bool.not_eq_false']
    exact decide_eq_true hlt)
  rw [Nat.add_assoc, b0_next] at hp1'
  refine exec_at (at_code hp b1_in_code (by decide)) e1.run hwf
    (fun _ h ↦ by rw [e1_out.1] at h; cases h) hp1' hm1 fun st2 hm2 hp2 ↦ .done _ ⟨?_, ?_⟩
  · rw [e1_out.1] at hp2
    simp only [PcOk] at hp2
    exact hp2.trans (hp.label label_2_at)
  obtain ⟨-, hrbx, hr14, hrsp, hkeep, hmem⟩ := e1_out
  have hb0 : env.regions[0]? = some (stackBelow m 24, 32) := rfl
  have hsave : ∀ (j : Nat) (r : Reg64), j < 3 →
      (∀ i < 8, findWrite 0 (8 * j + i) e1.out.mem = some (.reg r, i)) →
      WordAt st2.data.dmem (stackBelow m 24 + BitVec.ofNat 64 (8 * j)) 8 (reg m r).toNat :=
    fun j r hj hw ↦ wordAt_of_bytesAt (hm2.bytesAt_write hb0 (by omega) hw)
  refine ⟨hm2.regs .rbx _ hrbx, ?_, ?_, ?_, ?_, hm2.kept hwf, ?_, hm2.df⟩
  · refine (hm2.regs .r14 _ hr14).trans ?_
    simp only [Sym.eval]
    rw [load_eq_wordOf]
    exact ofNat_wordOf (by
      rw [show env.base 1 + BitVec.ofNat 64 0 = data from BitVec.add_zero _]
      exact he)
  · show reg st2.data .rsp = _
    exact (hm2.regs .rsp _ hrsp).trans (BitVec.add_zero _)
  · intro r hr
    exact reg_of_keepsAll (fun r v h ↦ hm2.regs r v h) hkeep (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto)
  · intro q hq
    refine hm2.get?_mem0 hwf fun ⟨w, hw, b, sz, hbs, h1, h2⟩ ↦ hq ?_
    rw [hmem] at hw
    have hnw0 := frame_noWrap hst
    unfold NoWrap at hnw0
    simp only [pushes, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> cases hbs <;>
      · rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
        simp only at h1 h2
        omega
  · refine ⟨?_, ?_, ?_⟩
    · have := hsave 0 .rbx (by decide) (by rw [hmem]; decide)
      rwa [show 8 * 0 = 0 from rfl, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    · exact hsave 1 .r14 (by decide) (by rw [hmem]; decide)
    · exact hsave 2 .r15 (by decide) (by rw [hmem]; decide)

/-- **The epilogue**: from `L11`, RSP 24 below `m0`'s, the saved registers in their words and
`m0`'s return address at its RSP, `ret` to it, RBX, R14 and R15 back. -/
theorem epilogue (hp : Placed code k) {m0 : MachineData} (hst : StackOk m0 24) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b13Offset)) (hrsp : rspOf st.data = stackBelow m0 24)
    (hsv : Saves m0 st.data.dmem) (hmap : Mapped st.data.dmem (stackBelow m0 24) 32)
    (hret : ∀ j < 8, st.data.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) =
      m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
      st'.data.dmem = st.data.dmem ∧
      (∀ r ∈ [Reg64.rbx, .r14, .r15], reg st'.data r = reg m0 r) ∧
      (∀ r ∈ [Reg64.rbp, .r12, .r13], reg st'.data r = reg st.data r) ∧
      st'.data.df = st.data.df) st := by
  let env := frameEnv m0 st.data 24 []
  have hwf : env.WF := Env.wf_of ⟨⟨hmap, frame_noWrap hst⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match env exitS st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨by
      show rspOf st.data = stackBelow m0 24 + BitVec.ofInt 64 0
      rw [hrsp]
      exact (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
  refine exec_at (at_code hp b13_in_code (by decide)) x13.run hwf
    (fun _ h ↦ by rw [x13_out.1] at h; cases h) hpc hm fun st' hm' hp' ↦ .done _ ?_
  obtain ⟨hx, hrbx, hr14, hr15, hrsp', hkeep, hmem⟩ := x13_out
  rw [hx] at hp'
  have hload : ∀ (o : Nat) (r : Reg64),
      WordAt st.data.dmem (stackBelow m0 24 + BitVec.ofNat 64 o) 8 (reg m0 r).toNat →
        (Sym.load 0 o 8).eval env = reg m0 r := fun o r h ↦ by
    simp only [Sym.eval]
    rw [load_eq_wordOf]
    exact ofNat_wordOf h
  refine ⟨?_, ?_, hm'.dmem_eq hwf hmem, ?_, ?_, hm'.df⟩
  · simp only [PcOk, Sym.eval] at hp'
    rw [hp']
    exact load_ret hst hret
  · show reg st'.data .rsp = _
    exact (hm'.regs .rsp _ hrsp').trans (frame_rsp (m := st.data) 24 8)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · refine (hm'.regs _ _ hrbx).trans (hload 0 _ ?_)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hsv.1
    · exact (hm'.regs _ _ hr14).trans (hload 8 _ hsv.2.1)
    · exact (hm'.regs _ _ hr15).trans (hload 16 _ hsv.2.2)
  · intro r hr
    exact reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hkeep hr

end

end ProverAsm.Bus.X64.Products.FoldScalarTramp
