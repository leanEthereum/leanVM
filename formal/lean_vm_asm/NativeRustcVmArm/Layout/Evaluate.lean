module

public import NativeRustcVmArm.Code.Vm.EWMul.Names
public import NativeRustcVmArm.Code.Vm.Evaluate.Names
public import NativeRustcVmArm.Layout.Evaluate.Exec
public import NativeRustcVmArm.Layout.FormBufAddTerm.Lemmas
public import NativeRustcVm.Arrays.Folds

/-!
# `evaluate`

The prologue saves the registers in a 96-byte frame. At the outer head (`b3`), X25 is the term
index and X24/X20 hold the sum. The term's degree and coefficient initialize the inner loop
(`b7`): X28 is the remaining column count, X29 advances over the packed halfwords, and X0/X1
hold the partial product. Each call multiplies by a row entry or by zero past the row. At `b2`
the product is added to the sum; `b12` returns the sum and restores the frame.
-/

namespace NativeRustcVmArm.Layout.Evaluate

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.Evaluate
open NativeVm.Model NativeRustcVm.Layout
open NativeRustcVm.Transcript (off)
open NativeRustcVm (WordAt EWAt ewsOf addr_add_add addr_add_zero toNat_add_ofNat)
open NativeRustcVmArm.Arrays (Body calleeRegs inSlots keepsAll restores)

public section

/-! ## The model -/

/-- A term's product on a row: its coefficient times the row's entries at its columns. -/
abbrev gT (row : Array EW) (acc : EW) (c : Nat) : EW := acc * row.getD c 0

/-- The product after the first `j` columns. -/
def part (row : Array EW) (t : TermW) (j : Nat) : EW := (t.cols.toList.take j).foldl (gT row) t.coeff

/-- A term's product. -/
def prodT (row : Array EW) (t : TermW) : EW := t.cols.foldl (gT row) t.coeff

/-- The sum of the first `i` terms' products. -/
def sumAcc (f : FormW) (row : Array EW) (i : Nat) : EW :=
  ((f.toList.take i).map (prodT row)).foldl (· + ·) 0

theorem part_zero (row : Array EW) (t : TermW) : part row t 0 = t.coeff := by simp [part]

theorem part_succ (row : Array EW) (t : TermW) {j : Nat} (hj : j < t.cols.size) :
    part row t (j + 1) = part row t j * row.getD t.cols[j] 0 := by
  unfold part
  rw [List.take_succ_eq_append_getElem (by simpa using hj), List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, gT, Array.getElem_toList]

theorem part_size (row : Array EW) (t : TermW) : part row t t.cols.size = prodT row t := by
  unfold part prodT
  rw [← Array.foldl_toList, ← Array.length_toList, List.take_length]

theorem sumAcc_zero (f : FormW) (row : Array EW) : sumAcc f row 0 = 0 := by simp [sumAcc]

theorem sumAcc_succ (f : FormW) (row : Array EW) {i : Nat} (hi : i < f.size) :
    sumAcc f row (i + 1) = sumAcc f row i + prodT row f[i] := by
  unfold sumAcc
  rw [List.take_succ_eq_append_getElem (by simpa using hi), List.map_append, List.foldl_append]
  simp

theorem evaluate_eq (f : FormW) (row : Array EW) : f.evaluate row = sumAcc f row f.size := by
  unfold FormW.evaluate sumAcc
  show (f.map (prodT row)).foldl (· + ·) 0 = _
  rw [show f.size = f.toList.length from (Array.length_toList).symm, List.take_length,
    ← Array.foldl_toList, Array.toList_map]

theorem getD_of_lt {row : Array EW} {c : Nat} (h : c < row.size) : row.getD c 0 = row[c] := by
  simp [Array.getD, h]

theorem getD_of_ge {row : Array EW} {c : Nat} (h : ¬c < row.size) : row.getD c 0 = 0 := by
  simp [Array.getD, h]

/-! ## The state -/

/-- The terms. -/
abbrev tt (m0 : MachineData) : BitVec 64 := m0.regs.X0.toBitVec
/-- The row. -/
abbrev rw0 (m0 : MachineData) : Array EW := slice m0 m0.regs.X2 m0.regs.X3
/-- The stack. -/
abbrev SS : Nat := evaluateStack

private theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ 96 := by decide

theorem size_rw0 (m0 : MachineData) : (rw0 m0).size = m0.regs.X3.toNat := by simp [slice]

/-- The outer loop's registers after summing `i` terms. -/
structure Regs (f : FormW) (m0 : MachineData) (i : Nat) (st : MachineData) : Prop where
  body : Body m0 96 SS slots 0 0 st
  lt : i < f.size
  x19 : st.regs.X19 = m0.regs.X3
  x21 : st.regs.X21 = m0.regs.X2
  x22 : st.regs.X22.toBitVec = BitVec.ofNat 64 f.size
  x23 : st.regs.X23.toBitVec = tt m0
  x25 : st.regs.X25.toBitVec = BitVec.ofNat 64 i
  x26 : st.regs.X26 = 24
  x27 : st.regs.X27 = 2
  sum : (⟨st.regs.X24, st.regs.X20⟩ : EW) = sumAcc f (rw0 m0) i

/-- The `j`-column partial product in X0/X1, independent of the inner-loop cursor. -/
structure Mid (f : FormW) (m0 : MachineData) (i j : Nat) (st : MachineData) : Prop
    extends Regs f m0 i st where
  acc : (⟨st.regs.X0, st.regs.X1⟩ : EW) = part (rw0 m0) (f[i]'lt) j

/-- The address of the next packed column, immediately after the degree halfword. -/
abbrev colAddr (m0 : MachineData) (i j : Nat) : BitVec 64 :=
  tt m0 + BitVec.ofNat 64 (24 * i + (2 + 2 * j))

/-- The inner-loop head may read the next column; X28 counts down to zero. -/
structure Inner (f : FormW) (m0 : MachineData) (i j : Nat) (st : MachineData) : Prop
    extends Mid f m0 i j st where
  more : j < (f[i]'lt).cols.size
  left : st.regs.X28.toBitVec = BitVec.ofNat 64 ((f[i]'lt).cols.size - j)
  next : st.regs.X29.toBitVec = colAddr m0 i j

private theorem Regs.mono {f : FormW} {m0 st st' : MachineData} {i : Nat} (h : Regs f m0 i st)
    (hb : Body m0 96 SS slots 0 0 st')
    (he : ∀ r ∈ outer, st'.regs.getXReg r = st.regs.getXReg r) : Regs f m0 i st' := by
  refine ⟨hb, h.lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (he .X19 (by simp [outer])).trans h.x19
  · exact (he .X21 (by simp [outer])).trans h.x21
  · exact (congrArg UInt64.toBitVec (he .X22 (by simp [outer]))).trans h.x22
  · exact (congrArg UInt64.toBitVec (he .X23 (by simp [outer]))).trans h.x23
  · exact (congrArg UInt64.toBitVec (he .X25 (by simp [outer]))).trans h.x25
  · exact (he .X26 (by simp [outer])).trans h.x26
  · exact (he .X27 (by simp [outer])).trans h.x27
  · show (⟨st'.regs.getXReg .X24, st'.regs.getXReg .X20⟩ : EW) = _
    rw [he .X24 (by simp [outer]), he .X20 (by simp [outer])]
    exact h.sum

private theorem Mid.mono {f : FormW} {m0 st st' : MachineData} {i j : Nat} (h : Mid f m0 i j st)
    (hb : Body m0 96 SS slots 0 0 st')
    (he : ∀ r ∈ productRegs, st'.regs.getXReg r = st.regs.getXReg r) : Mid f m0 i j st' := by
  refine ⟨h.toRegs.mono hb (fun r hr ↦ he r (by simp [productRegs, hr])), ?_⟩
  show (⟨st'.regs.getXReg .X0, st'.regs.getXReg .X1⟩ : EW) = _
  rw [he .X0 (by simp [productRegs]), he .X1 (by simp [productRegs])]
  exact h.acc

private theorem Mid.call {f : FormW} {m0 st st' : MachineData} {i j : Nat} (h : Mid f m0 i j st)
    (hS : StackOk m0 SS) (hj : j < (f[i]'h.lt).cols.size)
    (he : (⟨st.regs.X2, st.regs.X3⟩ : EW) = (rw0 m0).getD ((f[i]'h.lt).cols[j]) 0)
    (hpost : EWMulPost st st') : Mid f m0 i (j + 1) st' := by
  have hb := h.body.call hS (by decide) slots_le hpost
  have hk : ∀ r ∈ outer, calleeSaved r = true := by decide
  refine ⟨h.toRegs.mono hb (fun r hr ↦ hpost.2.2.2.1 r (hk r hr)), ?_⟩
  rw [part_succ _ _ hj, ← h.acc, ← he, hpost.1, hpost.2.1]
  rfl

/-- `evaluate`'s postcondition, reached. -/
abbrev Post (f : FormW) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ EvaluatePost f m0 st.data

/-- The facts of the precondition the blocks use. -/
structure Facts (f : FormW) (m0 : MachineData) : Prop where
  stack : StackOk m0 SS
  size : m0.regs.X1.toNat = f.size
  terms : TermsAt m0.dmem (tt m0) f
  tr : Readable m0 (tt m0) (24 * f.size)
  toff : OffStack m0 (tt m0) (24 * f.size) SS
  row : SliceOk m0 m0.regs.X2 m0.regs.X3 SS

theorem Facts.of_pre {f : FormW} {m0 : MachineData} (h : EvaluatePre f m0) : Facts f m0 := by
  obtain ⟨hS, hsz, hT, hr, ho, hrow⟩ := h
  have e : termBytes * m0.regs.X1.toNat = 24 * f.size := by rw [hsz]; rfl
  rw [e] at hr ho
  exact ⟨hS, hsz, hT, hr, ho, hrow⟩

/-- Term `i`, read in a body. -/
theorem Facts.term {f : FormW} {m0 st : MachineData} (hF : Facts f m0)
    (hb : Body m0 96 SS slots 0 0 st) {i : Nat} (hi : i < f.size) :
    TermWAt st.dmem (tt m0 + BitVec.ofNat 64 (24 * i)) f[i] := by
  have hs : Same m0.dmem st.dmem (tt m0) (24 * f.size) :=
    Arrays.same_of_apart hb.same hF.stack hF.tr.2 hF.toff (Arrays.apart_zero _ _) Arrays.noWrap_zero
  exact Forms.TermWAt.of_same (hF.terms i hi)
    (hs.sub (o := 24 * i) (k := termBytes) (by unfold termBytes; omega))

/-- Term `i`'s bytes from `o`, a region of a body's state. -/
theorem Facts.sub {f : FormW} {m0 st : MachineData} (hF : Facts f m0)
    (hb : Body m0 96 SS slots 0 0 st) {i o n : Nat} (hi : i < f.size) (hon : o + n ≤ 24) :
    NativeRustcVm.Mapped st.dmem (tt m0 + BitVec.ofNat 64 (24 * i + o)) n ∧
      NativeRustcVm.NoWrap (tt m0 + BitVec.ofNat 64 (24 * i + o)) n :=
  ⟨fun j hj ↦ by rw [addr_add_add]; exact hb.kept _ (hF.tr.1 _ (by omega)),
    NativeRustcVm.NoWrap.sub (a := tt m0) (n := 24 * f.size) hF.tr.2 (by omega)⟩

theorem ofNat_beq {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ofNat 64 x == BitVec.ofNat 64 y) = decide (x = y) := by
  by_cases h : x = y
  · subst h; simp
  · simp only [h, decide_false, beq_eq_false_iff_ne]
    intro he
    have := congrArg BitVec.toNat he
    simp only [BitVec.toNat_ofNat] at this
    omega

theorem ofNat_ult {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ofNat 64 x).ult (BitVec.ofNat 64 y) = decide (x < y) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

theorem ptr_eval [Labels] (env : Env) (r : Nat) (o : Int) :
    (Sym.ptr r o).eval env = env.base r + BitVec.ofInt 64 o := by
  simp [Sym.eval]

theorem toBitVec_X3 (m0 : MachineData) : m0.regs.X3.toBitVec = BitVec.ofNat 64 m0.regs.X3.toNat := by
  simp

theorem ptr0 [Labels] (env : Env) (r : Nat) : (Sym.ptr r 0).eval env = env.base r := by
  simp [Sym.eval]

private theorem size_lt {f : FormW} {m0 : MachineData} (h : Facts f m0) : f.size < 2 ^ 64 :=
  h.size ▸ m0.regs.X1.toNat_lt
theorem shl4' (x : BitVec 64) (y : BitVec 64) (c : Nat) (hx : x.toNat = c) :
    y + x <<< 4 = y + BitVec.ofNat 64 (16 * c) + BitVec.ofInt 64 0 := by
  rw [Arrays.shl4, hx, Layout.ofInt_zero, BitVec.add_zero]

variable [Host] {k : Nat}

theorem pc_of {pc : Int64} {a b : Nat} (h : pc = Host.addrOf a) (e : a = b) : pc = Host.addrOf b :=
  e ▸ h

private theorem hb3 (hp : Placed code k) : b3a.IsInfixAt Host.prog (k + b3Offset) ∧
    b3b.IsInfixAt Host.prog (k + b3Offset + 2) := by
  have h := b3_in_code.trans hp.1 (by simp [b3])
  rw [← List.take_append_drop 2 b3] at h
  exact h.append

private theorem hb5 (hp : Placed code k) : b5a.IsInfixAt Host.prog (k + b5Offset) ∧
    b5b.IsInfixAt Host.prog (k + b5Offset + 2) := by
  have h := b5_in_code.trans hp.1 (by simp [b5])
  rw [← List.take_append_drop 2 b5] at h
  exact h.append

/-- At `.LEvaluate_2`: term `i`'s completed product in X0/X1. -/
abbrev AtSum (f : FormW) (m0 : MachineData) (i : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + b2Offset) ∧ ∃ h : i < f.size, Mid f m0 i (f[i]'h).cols.size st.data

private abbrev AtInner (f : FormW) (m0 : MachineData) (i j : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + b7Offset) ∧ Inner f m0 i j st.data

private abbrev Next (f : FormW) (m0 : MachineData) (i j : Nat) (st : MachineState) : Prop :=
  AtSum (k := k) f m0 i st ∨ AtInner (k := k) f m0 i j st

private theorem jump_sum (hp : Placed code k) {f : FormW} {m0 : MachineData} {i kb : Nat}
    {st : MachineState} {b : List Directive} {S' : SState} (hk : b.IsInfixAt Host.prog kb)
    (hx : exec b regsS = some (S', .jump label_2)) (hkeeps : keepsAll regsS S' keptRegs = true)
    (hkeep : keepR regsS S' productRegs = true) (hpc : st.pc = Host.addrOf kb)
    (hi : i < f.size) (h : Mid f m0 i (f[i]'hi).cols.size st.data) :
    Eventually (step1 Host.exe) (AtSum (k := k) f m0 i) st := by
  refine exec_at hk hx (Env.wf_nil _) hpc (match_nil _) fun st' hm' hpc' ↦ ?_
  have hb := h.body.of_block (match_nil _) hm' (Env.wf_nil _) rfl hkeeps
  have he := Arrays.regs_eq_of (match_nil _) hm' productRegs hkeep
  exact .done _ ⟨hpc'.trans (hp.label label_2_at), hi, h.mono hb he⟩

/-- The epilogue returns the sum in X24/X20 and restores the entire frame. -/
private theorem finish (hp : Placed code k) {f : FormW} {m0 : MachineData} (hF : Facts f m0)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b12Offset))
    (hb : Body m0 96 SS slots 0 0 st.data)
    (hsum : (⟨st.data.regs.X24, st.data.regs.X20⟩ : EW) = f.evaluate (rw0 m0)) :
    Eventually (step1 Host.exe) (Post f m0) st := by
  obtain ⟨hwf, hm⟩ := hb.exit_match hF.stack (by decide) (by decide)
  refine exec_at (infix_of b12_in_code (by simp [b12]) hp) run_b12 hwf hpc hm
    fun st' hm' hpc' ↦ .done _ ?_
  obtain ⟨hsaved, hx30, hdm⟩ := hb.saved hm' hwf
    (List.mem_map.mpr ⟨(8, .X30), by simp [slots], rfl⟩)
    (Arrays.after_eq run_b12 ▸ b12_restores).1 (Arrays.after_eq run_b12 ▸ b12_restores).2
  have h0 : st'.data.regs.X0 = st.data.regs.X24 := UInt64.toBitVec_inj.mp (hm'.regs .X0 _ rfl)
  have h1 : st'.data.regs.X1 = st.data.regs.X20 := UInt64.toBitVec_inj.mp (hm'.regs .X1 _ rfl)
  refine ⟨?_, ?_, ?_, hsaved⟩
  · simp only [PcOk] at hpc'
    rw [hpc']
    simp only [retOf, hx30]
  · show (⟨st'.data.regs.X0, st'.data.regs.X1⟩ : EW) = _
    rw [h0, h1]; exact hsum
  · intro q hq; rw [hdm]; exact hb.same q hq

/-- The outer loop adds the product, increments the term index, and tests for the end. -/
private theorem add_product (hp : Placed code k) {f : FormW} {m0 : MachineData}
    (hF : Facts f m0) {i : Nat} {st : MachineState} (hA : AtSum (k := k) f m0 i st) :
    Eventually (step1 Host.exe) (fun st' ↦ Post f m0 st' ∨
      (st'.pc = Host.addrOf (k + b3Offset) ∧ Regs f m0 (i + 1) st'.data)) st := by
  obtain ⟨hpc, hi, hM⟩ := hA
  refine exec_at (infix_of b2_in_code (by simp [b2]) hp) run_b2 (Env.wf_nil _) hpc (match_nil _)
    fun st' hm' hpc' ↦ ?_
  have hb := hM.body.of_block (match_nil _) hm' (Env.wf_nil _) rfl
    (Arrays.after_eq run_b2 ▸ b2_keeps)
  have hk := Arrays.regs_eq_of (match_nil _) hm' _ (Arrays.after_eq run_b2 ▸ b2_keep)
  have h20 := hm'.regs .X20 _ rfl
  have h24 := hm'.regs .X24 _ rfl
  have h25 := hm'.regs .X25 _ rfl
  sym_simp at h20 h24 h25
  have hsum : (⟨st'.data.regs.X24, st'.data.regs.X20⟩ : EW) = sumAcc f (rw0 m0) (i + 1) := by
    rw [sumAcc_succ _ _ hi, ← hM.sum, ← part_size, ← hM.acc]
    show (⟨st'.data.regs.getXReg .X24, st'.data.regs.getXReg .X20⟩ : EW) = _
    rw [UInt64.toBitVec_inj.mp (h24.trans (by rw [← UInt64.toBitVec_xor])),
      UInt64.toBitVec_inj.mp (h20.trans (by rw [← UInt64.toBitVec_xor]))]
    show (⟨_, _⟩ : EW) = ⟨st.data.regs.X24 ^^^ st.data.regs.X0, st.data.regs.X20 ^^^ st.data.regs.X1⟩
    rw [UInt64.xor_comm st.data.regs.X24, UInt64.xor_comm st.data.regs.X20]
    rfl
  have hx25 : (Env.ofMachine st.data []).regs .X25 + 1#64 = BitVec.ofNat 64 (i + 1) := by
    rw [show (Env.ofMachine st.data []).regs .X25 = _ from hM.x25, BitVec.ofNat_add]
  simp only [PcOk] at hpc'
  sym_simp at hpc'
  rw [hx25, show (Env.ofMachine st.data []).regs .X22 = _ from hM.x22,
    ofNat_beq (by have := size_lt hF; omega) (size_lt hF)] at hpc'
  obtain ⟨yes, no⟩ := Arrays.pc_cond hpc'
  by_cases hlast : i + 1 = f.size
  · refine Eventually.mono (finish hp hF ((yes (by simpa using hlast)).trans (hp.label label_8_at)) hb ?_)
      fun _ h ↦ Or.inl h
    rw [hsum, hlast, evaluate_eq]
  · exact .done _ (Or.inr ⟨pc_of (no (by simpa using hlast)) rfl, hb, by omega,
      (hk .X19 (by simp)).trans hM.x19, (hk .X21 (by simp)).trans hM.x21,
      (congrArg UInt64.toBitVec (hk .X22 (by simp))).trans hM.x22,
      (congrArg UInt64.toBitVec (hk .X23 (by simp))).trans hM.x23,
      h25.trans hx25, (hk .X26 (by simp)).trans hM.x26, (hk .X27 (by simp)).trans hM.x27, hsum⟩)

omit [Host] in
private theorem elem_eq {m0 : MachineData} {c : Nat} (h : c < m0.regs.X3.toNat) {x : EW}
    (hx : x = (ewsOf m0.dmem m0.regs.X2.toBitVec m0.regs.X3.toNat)[c]'(by simpa using h)) :
    x = (rw0 m0).getD c 0 := by
  rw [getD_of_lt (by rw [size_rw0]; exact h), hx]
  simp [slice]

/-- After either multiply call, decrement X28 and continue or finish the term. -/
private theorem after_mul (hp : Placed code k) {f : FormW} {m0 : MachineData} {i j : Nat}
    {st : MachineState} {kb : Nat} {b : List Directive} {S' : SState} {x : Exit}
    (hk : b.IsInfixAt Host.prog kb) (hx : exec b regsS = some (S', x))
    (hkeeps : keepsAll regsS S' keptRegs = true)
    (hkeep : keepR regsS S' (productRegs ++ [.X29]) = true)
    (hcount : S'.reg .X28 = some (.bin .sub .W64 (.reg .X28) (.lit 1)))
    (hpc : st.pc = Host.addrOf kb) (hM : Mid f m0 i (j + 1) st.data)
    (hj : j < (f[i]'hM.lt).cols.size) (hd : (f[i]'hM.lt).cols.size ≤ 2)
    (hleft : st.data.regs.X28.toBitVec = BitVec.ofNat 64 ((f[i]'hM.lt).cols.size - j))
    (hnext : st.data.regs.X29.toBitVec = colAddr m0 i (j + 1))
    (hbranch : ∀ st', PcOk (Env.ofMachine st.data []) x (Host.addrOf (kb + b.length)) st' →
      (st.data.regs.X28.toBitVec = 1#64 → st'.pc = Host.addrOf (k + b2Offset) ∨
        st'.pc = Host.addrOf (k + b10Offset)) ∧
      (st.data.regs.X28.toBitVec ≠ 1#64 → st'.pc = Host.addrOf (k + b7Offset))) :
    Eventually (step1 Host.exe) (Next (k := k) f m0 i (j + 1)) st := by
  refine exec_at hk hx (Env.wf_nil _) hpc (match_nil _) fun st' hm' hpc' ↦ ?_
  have hb := hM.body.of_block (match_nil _) hm' (Env.wf_nil _) rfl hkeeps
  have hr := Arrays.regs_eq_of (match_nil _) hm' _ hkeep
  have hM' := hM.mono hb fun r h ↦ hr r (List.mem_append_left _ h)
  obtain ⟨last, more⟩ := hbranch st' hpc'
  have heq : st.data.regs.X28.toBitVec = 1#64 ↔ j + 1 = (f[i]'hM.lt).cols.size := by
    rw [hleft]
    suffices ((BitVec.ofNat 64 ((f[i]'hM.lt).cols.size - j) == BitVec.ofNat 64 1) = true) ↔ _ by
      simpa only [beq_iff_eq] using this
    rw [ofNat_beq (by omega) (by decide), decide_eq_true_eq]
    omega
  by_cases hlast : j + 1 = (f[i]'hM.lt).cols.size
  · have hdone : Mid f m0 i (f[i]'hM.lt).cols.size st'.data := hlast ▸ hM'
    rcases last (heq.mpr hlast) with hpc2 | hpc10
    · exact .done _ (Or.inl ⟨hpc2, hM.lt, hdone⟩)
    · exact Eventually.mono (jump_sum hp (infix_of b10_in_code (by simp [b10]) hp) run_b10
        (Arrays.after_eq run_b10 ▸ b10_keeps) (Arrays.after_eq run_b10 ▸ b10_keep) hpc10 hM.lt hdone)
        fun _ h ↦ Or.inl h
  · have hp' := more (fun h ↦ hlast (heq.mp h))
    have hc := hm'.regs .X28 _ hcount
    sym_simp at hc
    have hc' : (st'.data.regs.getXReg .X28).toBitVec =
        BitVec.ofNat 64 ((f[i]'hM.lt).cols.size - (j + 1)) := by
      rw [hc, show (Env.ofMachine st.data []).regs .X28 = _ from hleft]
      have hlt : (f[i]'hM.lt).cols.size - j < 2 ^ 64 := by omega
      have hle : (1#64) ≤ BitVec.ofNat 64 ((f[i]'hM.lt).cols.size - j) := by
        rw [BitVec.le_def]
        change 1 ≤ (BitVec.ofNat 64 ((f[i]'hM.lt).cols.size - j)).toNat
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
        omega
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le hle]
      change (BitVec.ofNat 64 ((f[i]'hM.lt).cols.size - j)).toNat - 1 =
        (BitVec.ofNat 64 ((f[i]'hM.lt).cols.size - (j + 1))).toNat
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.sub_sub]
      rw [Nat.mod_eq_of_lt (by omega)]
    exact .done _ (Or.inr ⟨hp', hM', by omega, hc',
      (congrArg UInt64.toBitVec (hr .X29 (by simp))).trans hnext⟩)

/-- Load the column halfword and multiply by the selected row entry (or zero). -/
private theorem inner_step (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {f : FormW} {m0 : MachineData} (hF : Facts f m0) {i j : Nat} {st : MachineState}
    (hI : AtInner (k := k) f m0 i j st) :
    Eventually (step1 Host.exe) (Next (k := k) f m0 i (j + 1)) st := by
  obtain ⟨hpc, hI⟩ := hI
  have hi := hI.lt
  have hj := hI.more
  have hT := hF.term hI.body hi
  have hd := hT.degree_le
  obtain ⟨hmB, hnB⟩ := hF.sub hI.body hi (o := 2 + 2 * j) (n := 2) (by omega)
  let env := Env.ofMachine st.data [(colAddr m0 i j, 2)]
  have hwf : env.WF := Arrays.wf_one hmB hnB
  have hm : Match env colS st.data := match_ofMachine ⟨rfl, nofun, trivial⟩ rfl
    ⟨by show _ = (Sym.ptr 0 0).eval env; rw [ptr0]; exact hI.next, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of b7_in_code (by simp [b7]) hp) run_b7 hwf hpc hm fun st' hm' hpc' ↦ ?_
  have hb := hI.body.of_block hm hm' hwf rfl (Arrays.after_eq run_b7 ▸ b7_keeps)
  have hr := Arrays.regs_eq_of hm hm' _ (Arrays.after_eq run_b7 ▸ b7_keep)
  have hM := hI.toMid.mono hb fun r h ↦ hr r (List.mem_append_left _ h)
  have hleft := (congrArg UInt64.toBitVec (hr .X28 (by simp))).trans hI.left
  have hnext : (st'.data.regs.getXReg .X29).toBitVec = colAddr m0 i (j + 1) := by
    rw [hm'.regs .X29 _ rfl, ptr_eval]
    show (tt m0 + BitVec.ofNat 64 (24 * i + (2 + 2 * j))) + BitVec.ofNat 64 2 =
      tt m0 + BitVec.ofNat 64 (24 * i + (2 + 2 * (j + 1)))
    rw [addr_add_add, show 24 * i + (2 + 2 * j) + 2 = 24 * i + (2 + 2 * (j + 1)) by omega]
  let c := f[i].cols[j]
  have hc := hT.cols_lt j hj
  have hload : env.load 0 0 2 = BitVec.ofNat 64 c := by
    refine load_short hc ?_
    show BytesAt st.data.dmem (tt m0 + BitVec.ofNat 64 (24 * i + (2 + 2 * j)) + BitVec.ofNat 64 0) _
    rw [addr_add_zero, ← addr_add_add]
    exact hT.cols j hj
  have hx8 : (st'.data.regs.getXReg .X8).toBitVec = BitVec.ofNat 64 c :=
    (hm'.regs .X8 _ rfl).trans hload
  have h19 : env.regs .X19 = BitVec.ofNat 64 m0.regs.X3.toNat := by
    rw [Env.ofMachine_regs, show st.data.regs.getXReg .X19 = m0.regs.X3 from hI.x19, toBitVec_X3]
  simp only [PcOk] at hpc'
  sym_simp at hpc'
  rw [hload, h19, ofNat_ult m0.regs.X3.toNat_lt (by omega), ofNat_beq m0.regs.X3.toNat_lt (by omega)] at hpc'
  obtain ⟨yes, no⟩ := Arrays.pc_cond hpc'
  by_cases hin : c < m0.regs.X3.toNat
  · have hpc5 := (yes (by simp; omega)).trans (hp.label label_4_at)
    refine exec_at (hb5 hp).1 run_b5a (Env.wf_nil _) hpc5 (match_nil _) fun st1 hm1 hpc1 ↦ ?_
    have hb1 := hb.of_block (match_nil _) hm1 (Env.wf_nil _) rfl (Arrays.after_eq run_b5a ▸ b5a_keeps)
    have hr1 := Arrays.regs_eq_of (match_nil _) hm1 keepL (Arrays.after_eq run_b5a ▸ b5a_keep)
    have h8 := hm1.regs .X8 _ rfl
    sym_simp at h8
    have hreg : (st1.data.regs.getXReg .X8).toBitVec =
        m0.regs.X2.toBitVec + BitVec.ofNat 64 (16 * c) + BitVec.ofInt 64 0 := by
      rw [h8, Env.ofMachine_regs, Env.ofMachine_regs,
        show st'.data.regs.getXReg .X21 = m0.regs.X2 from hM.x21]
      exact shl4' _ _ _ (by rw [hx8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
    simp only [PcOk, show b5a.length = 2 from rfl] at hpc1
    refine Arrays.load_step (lo := .X2) (hi' := .X3) (hb5 hp).2 run_b5b rfl rfl
      (Arrays.after_eq run_b5b ▸ b5b_keeps) keepL (Arrays.after_eq run_b5b ▸ b5b_keep) hb1
      hF.stack hF.row.1 hF.row.2 (Arrays.apart_zero _ _) Arrays.noWrap_zero hin hpc1 hreg
      fun st2 _ hpc2 hb2 helem hr2 ↦ ?_
    have hr' : ∀ r ∈ keepL, st2.data.regs.getXReg r = st'.data.regs.getXReg r :=
      fun r h ↦ (hr2 r h).trans (hr1 r h)
    have hM2 := hM.mono hb2 fun r h ↦ hr' r (List.mem_append_left _ h)
    refine call_then hpc2 hmul (hb2.ewMulPre hF.stack (by decide) (by decide))
      fun st3 hpc3 hm3 ↦ ?_
    have hM3 := hM2.call hF.stack hj (elem_eq hin helem) hm3
    have h28 := (hm3.2.2.2.1 .X28 (by decide)).trans (hr' .X28 (by simp [keepL]))
    have h29 := (hm3.2.2.2.1 .X29 (by decide)).trans (hr' .X29 (by simp [keepL]))
    refine after_mul hp (infix_of b6_in_code (by simp [b6]) hp) run_b6
      (Arrays.after_eq run_b6 ▸ b6_keeps) (Arrays.after_eq run_b6 ▸ b6_keep) rfl
      (pc_of hpc3 rfl) hM3 hj hd
      ((congrArg UInt64.toBitVec h28).trans hleft) ((congrArg UInt64.toBitVec h29).trans hnext)
      fun st4 hpc4 ↦ ?_
    simp only [PcOk] at hpc4
    sym_simp at hpc4
    obtain ⟨done, more⟩ := Arrays.pc_cond hpc4
    exact ⟨fun h ↦ Or.inl ((done (beq_iff_eq.mpr h)).trans (hp.label label_2_at)),
      fun h ↦ pc_of (more (fun e ↦ h (beq_iff_eq.mp e))) rfl⟩
  · have hpc8 : st'.pc = Host.addrOf (k + b8Offset) := pc_of (no (by simp; omega)) rfl
    refine exec_at (infix_of b8_in_code (by simp [b8]) hp) run_b8 (Env.wf_nil _) hpc8
      (match_nil _) fun st1 hm1 hpc1 ↦ ?_
    have hb1 := hb.of_block (match_nil _) hm1 (Env.wf_nil _) rfl (Arrays.after_eq run_b8 ▸ b8_keeps)
    have hr1 := Arrays.regs_eq_of (match_nil _) hm1 keepL (Arrays.after_eq run_b8 ▸ b8_keep)
    have hM1 := hM.mono hb1 fun r h ↦ hr1 r (List.mem_append_left _ h)
    have e2 : st1.data.regs.X2 = 0 := UInt64.toBitVec_inj.mp ((hm1.regs .X2 _ rfl).trans rfl)
    have e3 : st1.data.regs.X3 = 0 := UInt64.toBitVec_inj.mp ((hm1.regs .X3 _ rfl).trans rfl)
    refine call_then hpc1 hmul (hb1.ewMulPre hF.stack (by decide) (by decide))
      fun st2 hpc2 hm2 ↦ ?_
    have hM2 := hM1.call hF.stack hj (by
      rw [getD_of_ge (by rw [size_rw0]; exact hin), e2, e3]; rfl) hm2
    have h28 := (hm2.2.2.2.1 .X28 (by decide)).trans (hr1 .X28 (by simp [keepL]))
    have h29 := (hm2.2.2.2.1 .X29 (by decide)).trans (hr1 .X29 (by simp [keepL]))
    refine after_mul hp (infix_of b9_in_code (by simp [b9]) hp) run_b9
      (Arrays.after_eq run_b9 ▸ b9_keeps) (Arrays.after_eq run_b9 ▸ b9_keep) rfl
      (pc_of hpc2 rfl) hM2 hj hd
      ((congrArg UInt64.toBitVec h28).trans hleft) ((congrArg UInt64.toBitVec h29).trans hnext)
      fun st3 hpc3 ↦ ?_
    simp only [PcOk] at hpc3
    sym_simp at hpc3
    obtain ⟨more, done⟩ := Arrays.pc_cond hpc3
    exact ⟨fun h ↦ Or.inr (pc_of (done (by
        simpa using (show (st2.data.regs.getXReg .X28).toBitVec = 1#64 from h))) rfl),
      fun h ↦ (more (by
        simpa using (show (st2.data.regs.getXReg .X28).toBitVec ≠ 1#64 from h))).trans (hp.label label_5_at)⟩

/-- The term head computes the term's address and loads its coefficient and degree. -/
private theorem head (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {f : FormW} {m0 : MachineData} (hF : Facts f m0) {i : Nat} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b3Offset)) (hR : Regs f m0 i st.data) :
    Eventually (step1 Host.exe) (AtSum (k := k) f m0 i) st := by
  refine exec_at (hb3 hp).1 run_b3a (Env.wf_nil _) hpc (match_nil _) fun st1 hm1 hpc1 ↦ ?_
  have hb1 := hR.body.of_block (match_nil _) hm1 (Env.wf_nil _) rfl (Arrays.after_eq run_b3a ▸ b3a_keeps)
  have hR1 := hR.mono hb1 (Arrays.regs_eq_of (match_nil _) hm1 outer (Arrays.after_eq run_b3a ▸ b3a_keep))
  have hi := hR.lt
  have ha := hm1.regs .X8 _ rfl
  sym_simp at ha
  have haddr : (st1.data.regs.getXReg .X8).toBitVec = tt m0 + BitVec.ofNat 64 (24 * i) := by
    rw [ha, show (Env.ofMachine st.data []).regs .X25 = _ from hR.x25,
      show (Env.ofMachine st.data []).regs .X26 = 24#64 from congrArg UInt64.toBitVec hR.x26,
      show (Env.ofMachine st.data []).regs .X23 = _ from hR.x23, BitVec.add_comm]
    rw [show (24#64) = BitVec.ofNat 64 24 from rfl, ← BitVec.ofNat_mul, Nat.mul_comm i 24]
  have hT := hF.term hb1 hi
  have hd := hT.degree_le
  obtain ⟨hmB, hnB⟩ := hF.sub hb1 hi (o := 0) (n := 24) (by omega)
  rw [Nat.add_zero] at hmB hnB
  let env := Env.ofMachine st1.data [(tt m0 + BitVec.ofNat 64 (24 * i), 24)]
  have hwf : env.WF := Arrays.wf_one hmB hnB
  have hm : Match env termS st1.data := match_ofMachine ⟨rfl, nofun, trivial⟩ rfl
    ⟨by show _ = (Sym.ptr 0 0).eval env; rw [ptr0]; exact haddr, trivial⟩ trivial trivial trivial
  simp only [PcOk, show b3a.length = 2 from rfl] at hpc1
  refine exec_at (hb3 hp).2 run_b3b hwf hpc1 hm fun st2 hm2 hpc2 ↦ ?_
  have hb2 := hb1.of_block hm hm2 hwf rfl (Arrays.after_eq run_b3b ▸ b3b_keeps)
  have hR2 := hR1.mono hb2 (Arrays.regs_eq_of hm hm2 outer (Arrays.after_eq run_b3b ▸ b3b_keep))
  have l0 : env.load 0 0 2 = BitVec.ofNat 64 f[i].cols.size := load_short (by omega)
    (by show BytesAt st1.data.dmem (_ + BitVec.ofNat 64 0) _; rw [addr_add_zero]; exact hT.degree)
  obtain ⟨hc0, hc1⟩ := NativeRustcVm.ewAt_iff.mp hT.coeff
  have l8 : env.load 0 8 8 = f[i].coeff.c0.toBitVec := load_word hc0
  have l16 : env.load 0 16 8 = f[i].coeff.c1.toBitVec := load_word (by
    simp only [off] at hc1; rw [addr_add_add _ 8 8] at hc1; exact hc1)
  have h28 : st2.data.regs.X28.toBitVec = BitVec.ofNat 64 f[i].cols.size :=
    (hm2.regs .X28 _ rfl).trans l0
  have hM : Mid f m0 i 0 st2.data := by
    refine ⟨hR2, ?_⟩
    rw [part_zero]
    show (⟨st2.data.regs.getXReg .X0, st2.data.regs.getXReg .X1⟩ : EW) = _
    rw [UInt64.toBitVec_inj.mp ((hm2.regs .X0 _ rfl).trans l8),
      UInt64.toBitVec_inj.mp ((hm2.regs .X1 _ rfl).trans l16)]
  have h29 := hm2.regs .X29 _ rfl
  sym_simp at h29
  rw [l0] at h29
  have hnext : (st2.data.regs.getXReg .X29).toBitVec = colAddr m0 i 0 := by
    have hp2 : env.base 0 + BitVec.ofInt 64 2 = colAddr m0 i 0 := addr_add_add _ _ _
    rw [h29, ← hp2]
    apply ite_eq_right
    rcases (show f[i].cols.size = 0 ∨ f[i].cols.size = 1 ∨ f[i].cols.size = 2 by omega) with hz | hz | hz <;>
      rw [hz] <;> decide
  simp only [PcOk] at hpc2
  sym_simp at hpc2
  rw [l0] at hpc2
  obtain ⟨yes, no⟩ := Arrays.pc_cond hpc2
  by_cases hz : f[i].cols.size = 0
  · have hpc4 := pc_of (no (by rw [hz]; decide)) rfl
    exact jump_sum hp (infix_of b4_in_code (by simp [b4]) hp) run_b4
      (Arrays.after_eq run_b4 ▸ b4_keeps) (Arrays.after_eq run_b4 ▸ b4_keep) hpc4 hi (hz.symm ▸ hM)
  · have hpc7 : st2.pc = Host.addrOf (k + b7Offset) := by
      refine (yes ?_).trans (hp.label label_5_at)
      rcases (show f[i].cols.size = 1 ∨ f[i].cols.size = 2 by omega) with h | h <;> rw [h] <;> decide
    refine Sym.loop (fun n st' ↦ ∃ j, f[i].cols.size - j = n ∧ AtInner (k := k) f m0 i j st')
      (fun n st' ⟨j, hn, hI⟩ ↦ ?_) (s := st2)
      ⟨0, Nat.sub_zero _, hpc7, hM, by omega, by simpa only [Nat.sub_zero] using h28, hnext⟩
    refine Eventually.mono (inner_step hp hmul hF hI) fun st' h ↦ ?_
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr ⟨f[i].cols.size - (j + 1), by have := h.2.more; omega, j + 1, rfl, h⟩

/-- `evaluate`'s function-machine contract. -/
theorem evaluate_spec (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost) {f : FormW} :
    Spec (Labels.label NativeRustcVmArm.Vm.Evaluate.entryLabel) (EvaluatePre f) (EvaluatePost f) := by
  intro m0 hpre
  have hF := Facts.of_pre hpre
  have hS := hF.stack
  obtain ⟨hwf, hm⟩ := Arrays.entry_match hS (F := 96) (by decide) (by decide)
  rw [show Labels.label NativeRustcVmArm.Vm.Evaluate.entryLabel = Host.addrOf (k + b0Offset) from
    hp.label (j := NativeRustcVmArm.Vm.Evaluate.entryOffset) NativeRustcVmArm.Vm.Evaluate.entry_at]
  refine exec_then (infix_of b0_in_code (by simp [b0]) hp) run_b0 hwf hm fun st0 hm0 hpc0 ↦ ?_
  simp only [PcOk] at hpc0
  sym_simp at hpc0
  have e1 : (Arrays.frameEnv m0 m0 96).regs .X1 = BitVec.ofNat 64 f.size := by
    apply BitVec.eq_of_toNat_eq
    show m0.regs.X1.toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (size_lt hF)]
    exact hF.size
  rw [e1, ofNat_beq (size_lt hF) (by decide)] at hpc0
  obtain ⟨yes, no⟩ := Arrays.pc_cond hpc0
  by_cases hz : f.size = 0
  · have hpc1 := (yes (by simpa using hz)).trans (hp.label label_7_at)
    refine exec_at (infix_of b11_in_code (by simp [b11]) hp) (Arrays.exec_after run_b0 run_b11) hwf
      hpc1 hm0 fun st1 hm1 hpc2 ↦ ?_
    obtain ⟨hw, hmem, hregs⟩ := Arrays.after_eq run_b11 ▸ b11_frame
    simp only [PcOk] at hpc2
    refine finish hp hF (pc_of hpc2 rfl) (Arrays.Body.of_entry hS (by decide) hm1 rfl hw hregs hmem) ?_
    rw [evaluate_eq, hz, sumAcc_zero]
    show (⟨st1.data.regs.getXReg .X24, st1.data.regs.getXReg .X20⟩ : EW) = ⟨0, 0⟩
    rw [UInt64.toBitVec_inj.mp ((hm1.regs .X24 _ rfl).trans rfl),
      UInt64.toBitVec_inj.mp ((hm1.regs .X20 _ rfl).trans rfl)]
    rfl
  · have hpc1 := pc_of (no (by simpa using hz)) rfl
    refine exec_at (infix_of b1_in_code (by simp [b1]) hp) (Arrays.exec_after run_b0 run_b1) hwf
      hpc1 hm0 fun st1 hm1 hpc2 ↦ ?_
    obtain ⟨hw, hmem, hregs⟩ := Arrays.after_eq run_b1 ▸ b1_frame
    simp only [PcOk] at hpc2
    have hR : Regs f m0 0 st1.data := by
      refine ⟨Arrays.Body.of_entry hS (by decide) hm1 rfl hw hregs hmem, by omega,
        UInt64.toBitVec_inj.mp (hm1.regs .X19 _ rfl), UInt64.toBitVec_inj.mp (hm1.regs .X21 _ rfl),
        (hm1.regs .X22 _ rfl).trans e1, hm1.regs .X23 _ rfl, hm1.regs .X25 _ rfl,
        UInt64.toBitVec_inj.mp (hm1.regs .X26 _ rfl), UInt64.toBitVec_inj.mp (hm1.regs .X27 _ rfl), ?_⟩
      rw [sumAcc_zero]
      show (⟨st1.data.regs.getXReg .X24, st1.data.regs.getXReg .X20⟩ : EW) = ⟨0, 0⟩
      rw [UInt64.toBitVec_inj.mp ((hm1.regs .X24 _ rfl).trans rfl),
        UInt64.toBitVec_inj.mp ((hm1.regs .X20 _ rfl).trans rfl)]
      rfl
    refine Sym.loop (fun n st ↦ st.pc = Host.addrOf (k + b3Offset) ∧ ∃ i, f.size - i = n ∧
      Regs f m0 i st.data) (fun n st ⟨hpc, i, hn, hR⟩ ↦ ?_)
      ⟨hpc2.trans (hp.label label_3_at), 0, Nat.sub_zero _, hR⟩
    refine Eventually.bind (head hp hmul hF hpc hR) fun st' hA ↦ ?_
    refine Eventually.mono (add_product hp hF hA) fun st'' h ↦ ?_
    rcases h with h | ⟨hpc', hR'⟩
    · exact Or.inl h
    · exact Or.inr ⟨f.size - (i + 1), by have := hR.lt; omega, hpc', i + 1, rfl, hR'⟩

end

end NativeRustcVmArm.Layout.Evaluate
