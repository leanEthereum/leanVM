module

public import NativeRustcVmX64.Layout.Evaluate.Exec
public import NativeRustcVmX64.Layout.Forms.Lemmas
public import NativeRustcVm.Arrays.ReadLemmas
public import Bridge.NativeRustcVmX64.Code.Vm.EWMul.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Evaluate.Names

/-!
# `evaluate` on x86-64

At `.L3` the first `i` terms have been summed in RSI, RDX, RCX. Block `b4` saves
this sum and copies the next packed term's coefficient to the product slot.
The inner loop at `.L4` walks that term's packed columns. It stages the product and
the selected row entry (zero out of bounds) for the `EW::mul` call. Block `b3` adds
the completed product to the sum. The epilogue writes the sum to the result pointer.
-/

namespace NativeRustcVmX64.Layout.Evaluate

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.Evaluate NativeVm.Model
open NativeRustcVm.Layout NativeRustcVmX64.Layout.Forms
open NativeRustcVmX64.Field (frameEnv frame_wf match_frame midS)
open NativeRustcVmX64.Arrays (Body after after_eq exec_after freeRegs keepsAll keepsRegs restores
  pc_cond stackOk_mono regs_eq_of)
open NativeRustcVmX64.Transcript (infix_of)
open NativeRustcVm.Transcript (off off_off)
open NativeRustcVm (WordAt EWAt ewsOf ewOf)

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

theorem getD_of_ge {row : Array EW} {c : Nat} (h : ¬c < row.size) : row.getD c 0 = 0 := by
  simp [Array.getD, h]

abbrev sumRegs (st : MachineData) : EW := ewArg (reg st .rsi) (reg st .rdx) (reg st .rcx)

private theorem load_short {env : Env} {r o n : Nat} (hn : n < 2 ^ 16)
    (h : BytesAt env.mem0 (env.base r + BitVec.ofNat 64 o) (NativeRustcVm.shortBytes n)) :
    env.load r o 2 = BitVec.ofNat 64 n := by
  have hbytes : NativeRustcVm.shortBytes n =
      (List.range 2).map (fun i ↦ byteOf (BitVec.ofNat 64 n) (0 + i)) := by
    change (LeanVM.Protocol.KeccakHash.wordBytes (UInt64.ofBitVec (BitVec.ofNat 64 n))).take 2 = _
    rw [Hasher.wordBytes_ofBitVec, ← List.map_take, List.take_range]
    rfl
  rw [Env.load_of_bytesAt (by rw [hbytes]; simp) h, hbytes, ofBytes_byteOf]
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  change BitVec.ofInt 64 (Int.ofNat ((BitVec.ofNat 64 n).toNat % 2 ^ 16)) = BitVec.ofNat 64 n
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.mod_eq_of_lt hn]
  rfl

private theorem zext16_nat (n : Nat) (hn : n < 2 ^ 16) :
    UnOp.apply (.zext .W16) .W32 (BitVec.ofNat 64 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp [UnOp.apply, ext, low, Width.bits]
  omega

private theorem packed_row_offset (n : Nat) :
    (BitVec.ofNat 64 n + BitVec.ofNat 64 n * 2#64) * 8#64 = BitVec.ofNat 64 (24 * n) := by
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul]
  congr 1
  omega

private theorem low8_merge (x y : BitVec 64) :
    low .W8 (BinOp.apply .merge .W8 x y) = low .W8 y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BinOp.apply]
  simp [BitVec.replaceLow, low, Width.bits] at hi ⊢
  rw [BitVec.getLsbD_append]
  simp [hi]

/-- `b3` jumps if the degree is invalid or zero. For `TermWAt`, only zero can take it. -/
private theorem deg_cond (d : Nat) (hd : d ≤ 2) (x y : BitVec 64) :
    (!CmpOp.apply .eq .W8 (BinOp.apply .or .W8
      (BinOp.apply .merge .W8 x
        (if CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (BitVec.ofNat 64 d) 32767#64) 0#64
          then 1#64 else 0#64))
      (BinOp.apply .merge .W8 y
        (if !CmpOp.apply .ult .W64 (BitVec.ofNat 64 d) 3#64 then 1#64 else 0#64))) 0#64) =
      decide (d = 0) := by
  simp only [CmpOp.apply.eq_1, BinOp.apply.eq_4, low8_merge]
  interval_cases d <;> native_decide

/-- Unsigned `ja`: neither the carry flag nor the zero flag is set. -/
private theorem above (x y : BitVec 64) :
    (!CmpOp.apply .ult .W64 x y && !CmpOp.apply .eq .W64 x y) = decide (y.toNat < x.toNat) := by
  simp only [CmpOp.apply, low_W64, BitVec.ult_eq_decide]
  by_cases he : x.toNat = y.toNat
  · simp [BitVec.eq_of_toNat_eq he]
  · have hne : x ≠ y := fun e ↦ he (congrArg BitVec.toNat e)
    have hb : (x == y) = false := by simpa using hne
    rw [hb]
    by_cases hlt : x.toNat < y.toNat
    · simp [hlt, show ¬ y.toNat < x.toNat by omega]
    · simp [hlt, show y.toNat < x.toNat by omega]

/-- `b3`'s columns' address for a degree `d ≤ 2`. -/
theorem deg_lt3 (d : Nat) (hd : d ≤ 2) :
    CmpOp.apply .ult .W64 (BitVec.ofNat 64 d) (BitVec.ofNat 64 3) = true := by
  interval_cases d <;> native_decide

/-- `test x, x` for `je`: `x = 0`. -/
theorem test_self (x : BitVec 64) :
    CmpOp.apply .eq .W64 (BinOp.apply .and .W64 x x) (BitVec.ofNat 64 0) = decide (x.toNat = 0) := by
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
  by_cases h : x.toNat = 0
  · have : x = 0#64 := BitVec.eq_of_toNat_eq h
    simp [this]
  · have : x ≠ BitVec.ofNat 64 0 := fun e ↦ h (by rw [e]; rfl)
    simp [this, h]

theorem beq_ofNat {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ofNat 64 x == BitVec.ofNat 64 y) = decide (x = y) :=
  NativeRustcX64.Sym.ofNat_beq hx hy

/-! ## The state -/

/-- The terms. -/
abbrev tt (m0 : MachineData) : BitVec 64 := reg m0 .rsi
/-- The row. -/
abbrev row (m0 : MachineData) : Array EW := slice m0 (reg m0 .rcx) (reg m0 .r8)
/-- The stack. -/
abbrev SS : Nat := evaluateStack
/-- The frame's base. -/
abbrev fb (m0 : MachineData) : BitVec 64 := stackBelow m0 192

theorem size_row (m0 : MachineData) : (row m0).size = (reg m0 .r8).toNat := by simp [slice]

/-- The frame's bytes `lo ≤ j < hi` the same. -/
def FSame (m0 st st' : MachineData) (lo hi : Nat) : Prop :=
  ∀ j, lo ≤ j → j < hi →
    st'.dmem.get? (fb m0 + BitVec.ofNat 64 j) = st.dmem.get? (fb m0 + BitVec.ofNat 64 j)

theorem FSame.trans {m0 a b c : MachineData} {lo hi : Nat} (h : FSame m0 a b lo hi)
    (h' : FSame m0 b c lo hi) : FSame m0 a c lo hi :=
  fun j h1 h2 ↦ (h' j h1 h2).trans (h j h1 h2)

theorem FSame.mono {m0 a b : MachineData} {lo hi lo' hi' : Nat} (h : FSame m0 a b lo hi)
    (h1 : lo ≤ lo') (h2 : hi' ≤ hi) : FSame m0 a b lo' hi' :=
  fun j h3 h4 ↦ h j (by omega) (by omega)

theorem FSame.of_eq {m0 a b : MachineData} {lo hi : Nat} (h : b.dmem = a.dmem) :
    FSame m0 a b lo hi := fun _ _ _ ↦ by rw [h]

theorem FSame.word {m0 a b : MachineData} {lo hi o : Nat} {w : UInt64} (h : FSame m0 a b lo hi)
    (h1 : lo ≤ o) (h2 : o + 8 ≤ hi) (hw : WordAt a.dmem (fb m0 + BitVec.ofNat 64 o) w) :
    WordAt b.dmem (fb m0 + BitVec.ofNat 64 o) w :=
  Arrays.wordAt_congr hw fun j hj ↦ by
    rw [NativeRustcVm.addr_add_add]; exact h _ (by omega) (by omega)

/-- **Frame bytes a block's writes miss**. -/
theorem fsame_of_writes [Labels] {m0 st st' : MachineData} {rs : List (BitVec 64 × Nat)}
    {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    (hwf : (Env.ofMachine st ((fb m0, 192 + 8) :: rs) vars ret).WF)
    (hm : Match (Env.ofMachine st ((fb m0, 192 + 8) :: rs) vars ret) S st') {lo hi : Nat}
    (hhi : hi ≤ 200) (hw : ∀ w ∈ S.mem, w.r = 0 ∧ (w.off + w.n ≤ lo ∨ hi ≤ w.off)) :
    FSame m0 st st' lo hi := by
  intro j hlo hj
  refine hm.get?_mem0 hwf fun ⟨w, hw', b, sz, hb, h1, h2⟩ ↦ ?_
  obtain ⟨hr, hd⟩ := hw w hw'
  rw [hr] at hb
  simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq,
    Prod.mk.injEq] at hb
  obtain ⟨hb1, -⟩ := hb
  subst hb1
  have hnw := hwf.noWrap 0 (fb m0) (192 + 8) rfl
  rw [NativeRustcVm.toNat_add_ofNat (by omega)] at h1 h2
  omega

abbrev FAt (m0 st : MachineData) (o : Nat) (x : EW) : Prop :=
  EWAt st.dmem (fb m0 + BitVec.ofNat 64 o) x

theorem FSame.ew {m0 a b : MachineData} {lo hi o : Nat} {x : EW} (h : FSame m0 a b lo hi)
    (h1 : lo ≤ o) (h2 : o + 24 ≤ hi) (hx : FAt m0 a o x) : FAt m0 b o x :=
  NativeRustcVm.Layout.EWAt.of_same (n := 24) hx (fun j hj ↦ by
    rw [NativeRustcVm.addr_add_add]; exact h _ (by omega) (by omega)) le_rfl

/-- Every loop state keeps the arguments at frame offsets 64, 72, and 80,
the term index in R13, the row pointer and length in R15 and R14, and a pointer
to the multiplication's row input in R12. -/
structure Core (f : FormW) (m0 : MachineData) (i : Nat) (st : MachineData) : Prop where
  body : Body m0 192 SS slots 0 0 st
  lt : i < f.size
  out : WordAt st.dmem (fb m0 + 64#64) (UInt64.ofBitVec (reg m0 .rdi))
  t : WordAt st.dmem (fb m0 + 72#64) (UInt64.ofBitVec (tt m0))
  n : WordAt st.dmem (fb m0 + 80#64) (UInt64.ofBitVec (reg m0 .rdx))
  r12 : reg st .r12 = fb m0 + 40#64
  r13 : reg st .r13 = BitVec.ofNat 64 i
  r14 : reg st .r14 = reg m0 .r8
  r15 : reg st .r15 = reg m0 .rcx

theorem Core.mono {f : FormW} {m0 st st' : MachineData} {i : Nat} (h : Core f m0 i st)
    (hb : Body m0 192 SS slots 0 0 st') (hf : FSame m0 st st' 64 88)
    (he : ∀ r ∈ keepCore, reg st' r = reg st r) : Core f m0 i st' :=
  ⟨hb, h.lt, hf.word (by native_decide) (by native_decide) h.out, hf.word (by native_decide) (by native_decide) h.t,
    hf.word (by native_decide) (by native_decide) h.n, (he .r12 (by simp [keepCore])).trans h.r12,
    (he .r13 (by simp [keepCore])).trans h.r13, (he .r14 (by simp [keepCore])).trans h.r14,
    (he .r15 (by simp [keepCore])).trans h.r15⟩

/-- At `.L3`, the sum of the first `i` terms is in the three sum registers. -/
structure Outer (f : FormW) (m0 : MachineData) (i : Nat) (st : MachineData) : Prop
    extends Core f m0 i st where
  sum : sumRegs st = sumAcc f (row m0) i

/-- At `.L8`, the accumulator and the completed term product are in the frame. -/
structure AtEnd (f : FormW) (m0 : MachineData) (i : Nat) (st : MachineData) : Prop
    extends Core f m0 i st where
  stored : FAt m0 st 88 (sumAcc f (row m0) i)
  acc : FAt m0 st 16 (prodT (row m0) (f[i]'lt))

/-- At `.L4`, RBX points at column `j`, RBP counts the remaining columns, and the
product slot holds the coefficient multiplied by the first `j` row entries. -/
structure Inner (f : FormW) (m0 : MachineData) (i j : Nat) (st : MachineData) : Prop
    extends Core f m0 i st where
  stored : FAt m0 st 88 (sumAcc f (row m0) i)
  rbx : reg st .rbx = off (tt m0) (termBytes * i + (2 + 2 * j))
  rbp : reg st .rbp = BitVec.ofNat 64 ((f[i]'lt).cols.size - j)
  jlt : j < (f[i]'lt).cols.size
  acc : FAt m0 st 16 (part (row m0) (f[i]'lt) j)

/-- After staging the row entry, the product's copy is the input to `EW::mul`;
the stage does not need the old contents of the destination slot. -/
structure MulReady (f : FormW) (m0 : MachineData) (i j : Nat) (st : MachineData) : Prop
    extends Core f m0 i st where
  stored : FAt m0 st 88 (sumAcc f (row m0) i)
  rbx : reg st .rbx = off (tt m0) (termBytes * i + (2 + 2 * j))
  rbp : reg st .rbp = BitVec.ofNat 64 ((f[i]'lt).cols.size - j)
  jlt : j < (f[i]'lt).cols.size
  product : FAt m0 st 112 (part (row m0) (f[i]'lt) j)
  entry : FAt m0 st 40 ((row m0).getD ((f[i]'lt).cols[j]'jlt) 0)

/-- The facts of the precondition the blocks use. -/
structure Facts (f : FormW) (m0 : MachineData) : Prop where
  stack : StackOk m0 SS
  size : (reg m0 .rdx).toNat = f.size
  terms : TermsAt m0.dmem (tt m0) f
  tr : Readable m0 (tt m0) (termBytes * f.size)
  toff : OffStack m0 (tt m0) (termBytes * f.size) SS
  row : SliceOk m0 (reg m0 .rcx) (reg m0 .r8) SS
  out : EWArgOk m0 (reg m0 .rdi) SS

theorem Facts.of_pre {f : FormW} {m0 : MachineData} (h : EvaluatePre f m0) : Facts f m0 := by
  obtain ⟨hS, hsz, hT, hr, ho, hrow, hout⟩ := h
  rw [hsz] at hr ho
  exact ⟨hS, hsz, hT, hr, ho, hrow, hout⟩

/-- Term `i`, read in a body. -/
theorem Facts.term {f : FormW} {m0 st : MachineData} (hF : Facts f m0)
    (hb : Body m0 192 SS slots 0 0 st) {i : Nat} (hi : i < f.size) :
    TermWAt st.dmem (off (tt m0) (termBytes * i)) f[i] := by
  have hs : Same m0.dmem st.dmem (tt m0) (termBytes * f.size) :=
    Arrays.same_of_apart hb.same hF.stack hF.tr.2 hF.toff (Arrays.apart_zero _ _)
      Arrays.noWrap_zero
  exact TermWAt.of_same (hF.terms i hi) (hs.sub (o := termBytes * i) (k := termBytes)
    (by simp only [termBytes]; omega))

/-- Term `i`'s bytes from `o`, mapped in a body's state and not wrapping. -/
theorem Facts.sub {f : FormW} {m0 st : MachineData} (hF : Facts f m0)
    (hb : Body m0 192 SS slots 0 0 st) {i o n : Nat} (hi : i < f.size) (hon : o + n ≤ termBytes) :
    NativeRustcVm.Mapped st.dmem (off (tt m0) (termBytes * i + o)) n ∧
      NativeRustcVm.NoWrap (off (tt m0) (termBytes * i + o)) n := by
  simp only [termBytes] at hon ⊢
  have hm : NativeRustcVm.Mapped m0.dmem (tt m0) (32 * f.size) := hF.tr.1
  exact ⟨fun j hj ↦ by rw [NativeRustcVm.addr_add_add]; exact hb.kept _ (hm _ (by omega)),
    NativeRustcVm.NoWrap.sub (a := tt m0) (n := 32 * f.size) hF.tr.2 (by omega)⟩

/-- Term `i`'s bytes from `o` are apart from the frame. -/
theorem Facts.apart {f : FormW} {m0 : MachineData} (hF : Facts f m0) {i o n : Nat}
    (hi : i < f.size) (hon : o + n ≤ termBytes) (hn : 0 < n) :
    NativeRustcVm.Apart (fb m0) (192 + 8) (off (tt m0) (termBytes * i + o)) n := by
  have ha : NativeRustcVm.Apart (tt m0) (termBytes * f.size) (stackBelow m0 192) (192 + 8) :=
    Transcript.apart_frame hF.toff hF.stack.1 (show 192 ≤ SS by native_decide)
  have hnw : (tt m0).toNat + termBytes * f.size ≤ 2 ^ 64 := hF.tr.2
  simp only [termBytes] at hon ha hnw ⊢
  unfold NativeRustcVm.Apart at ha ⊢
  rw [show fb m0 = stackBelow m0 192 from rfl, off, NativeRustcVm.toNat_add_ofNat (by omega)]
  omega

theorem deg_le {f : FormW} {m0 st : MachineData} (hF : Facts f m0)
    (hb : Body m0 192 SS slots 0 0 st) {i : Nat} (hi : i < f.size) : f[i].cols.size ≤ 2 :=
  (hF.term hb hi).degree_le

variable [Host] {k : Nat}

theorem lbl_entry (hp : Placed code k) : Labels.label NativeRustcVmX64.Vm.Evaluate.entryLabel = Host.addrOf (k + NativeRustcVmX64.Vm.Evaluate.b0Offset) :=
  hp.label NativeRustcVmX64.Vm.Evaluate.entry_at
theorem lbl_1 (hp : Placed code k) : Labels.label NativeRustcVmX64.Vm.Evaluate.label_1 = Host.addrOf (k + NativeRustcVmX64.Vm.Evaluate.b11Offset) :=
  hp.label NativeRustcVmX64.Vm.Evaluate.label_1_at
theorem lbl_3 (hp : Placed code k) : Labels.label NativeRustcVmX64.Vm.Evaluate.label_3 = Host.addrOf (k + NativeRustcVmX64.Vm.Evaluate.b4Offset) :=
  hp.label NativeRustcVmX64.Vm.Evaluate.label_3_at
theorem lbl_4 (hp : Placed code k) : Labels.label NativeRustcVmX64.Vm.Evaluate.label_4 = Host.addrOf (k + NativeRustcVmX64.Vm.Evaluate.b9Offset) :=
  hp.label NativeRustcVmX64.Vm.Evaluate.label_4_at
theorem lbl_6 (hp : Placed code k) : Labels.label NativeRustcVmX64.Vm.Evaluate.label_6 = Host.addrOf (k + NativeRustcVmX64.Vm.Evaluate.b6Offset) :=
  hp.label NativeRustcVmX64.Vm.Evaluate.label_6_at
theorem lbl_7 (hp : Placed code k) : Labels.label NativeRustcVmX64.Vm.Evaluate.label_7 = Host.addrOf (k + NativeRustcVmX64.Vm.Evaluate.b7Offset) :=
  hp.label NativeRustcVmX64.Vm.Evaluate.label_7_at
theorem lbl_8 (hp : Placed code k) : Labels.label NativeRustcVmX64.Vm.Evaluate.label_8 = Host.addrOf (k + NativeRustcVmX64.Vm.Evaluate.b3Offset) :=
  hp.label NativeRustcVmX64.Vm.Evaluate.label_8_at
theorem lbl_9 (hp : Placed code k) : Labels.label NativeRustcVmX64.Vm.Evaluate.label_9 = Host.addrOf (k + NativeRustcVmX64.Vm.Evaluate.b12Offset) :=
  hp.label NativeRustcVmX64.Vm.Evaluate.label_9_at

/-- `evaluate`'s postcondition, reached. -/
abbrev Post (f : FormW) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ EvaluatePost f m0 st.data

/-- The epilogue stores the cubic result before restoring the caller's frame. -/
theorem finish (hp : Placed code k) {f : FormW} {m0 : MachineData} (hF : Facts f m0)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.Evaluate.b12Offset))
    (hb : Body m0 192 SS slots 0 0 st.data)
    (hout : WordAt st.data.dmem (fb m0 + 64#64) (UInt64.ofBitVec (reg m0 .rdi)))
    (hsum : sumRegs st.data = f.evaluate (row m0)) :
    Eventually (step1 Host.exe) (Post f m0) st := by
  have hS := hF.stack
  have h192 : 192 ≤ SS := by native_decide
  let o := reg m0 .rdi
  let env := Env.ofMachine st.data [(fb m0, 200), (o, 24)]
  have hwf : env.WF := Arrays.wf_two (stackOk_mono hS h192) hb.kept ⟨
    (fun j hj ↦ hb.kept _ (hF.out.1 j hj)), hF.out.2.1⟩
    (Arrays.offStack_apart_frame hS h192 hF.out.2.2)
  have hload : env.load 0 64 8 = o := Arrays.load_word hout
  have hm : Match env outS st.data := match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hb.rsp, trivial⟩
    trivial trivial ⟨by
      change env.load 0 64 8 = env.base 1 + BitVec.ofInt 64 0
      rw [Transcript.ofInt_zero64, BitVec.add_zero]
      exact hload, trivial⟩
  refine exec_at (infix_of ((Transcript.infix_take b12 5).trans b12_in_code (by simp [b12])) (by simp [b12]) hp)
    run_b12a hwf nofun (by simpa using hpc) hm fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hkeep, hw, h0, h1, h2⟩ := after_eq run_b12a ▸ b12a_facts
  have hb' : Body m0 192 SS slots o 24 st.data :=
    ⟨hb.rsp, hb.frame, hb.regs, fun p h ↦ hb.same p (fun h' ↦
      h'.elim (Arrays.not_inRange_zero _) (fun h'' ↦ h (.inr h''))), hb.kept⟩
  have hb1 := body_of_store (r := 1) hb' hwf hm hm1 hkeep (by native_decide) rfl hw (fun _ h ↦ h)
    (fun p hp ↦ (slots_ok p hp).2)
  have hval : EWAt st1.data.dmem o (f.evaluate (row m0)) := by
    rw [← hsum]
    have hv := Arrays.ewAt_of_writes hm1 (r := 1) (o := 0) (b := o) (sz := 24) rfl (by native_decide) h0 h1 h2
    change EWAt st1.data.dmem (o + 0#64) (sumRegs st.data) at hv
    rwa [BitVec.add_zero] at hv
  have hwf1 := hb1.wf (vars := fun _ ↦ 0) (ret := 0) hS h192
  have hpc1' : st1.pc = Host.addrOf (k + (b12Offset + 5)) := by
    simpa only [PcOk, Nat.add_zero, Nat.add_assoc, show (b12.take 5).length = 5 from rfl] using hpc1
  refine exec_at (infix_of ((Transcript.infix_drop b12 5).trans b12_in_code (by simp [b12])) (by simp [b12]) hp)
    run_b12b hwf1 nofun hpc1' hb1.mid_match fun st2 hm2 hpc2 ↦ .done _ ?_
  obtain ⟨hres, hmem⟩ := after_eq run_b12b ▸ b12b_facts
  obtain ⟨hpc', hrsp, hdm, hsaved⟩ := hb1.done hS h192 hm2 hpc2 hres hmem
    (Arrays.ret_not_in hS hF.out.2.1 hF.out.2.2)
  exact ⟨hpc', hrsp, hdm ▸ hval, fun p hp' ↦ by rw [hdm]; exact hb1.same p hp', hsaved⟩

/-- Run the multiplication, then advance RBX and the remaining-column counter. -/
theorem mul_step (hp : Placed code k) (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {f : FormW} {m0 : MachineData} (hF : Facts f m0) {i j : Nat} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b7Offset)) (hI : MulReady f m0 i j st.data) :
    Eventually (step1 Host.exe) (fun s ↦ (s.pc = Host.addrOf (k + b3Offset) ∧ AtEnd f m0 i s.data) ∨
      (s.pc = Host.addrOf (k + b9Offset) ∧ Inner f m0 i (j + 1) s.data)) st := by
  have hS := hF.stack
  have h192 : 192 ≤ SS := by native_decide
  have hb := hI.body
  let ret7 := (Host.addrOf (k + b7Offset + b7.length)).toBitVec
  have hwf := hb.wf (vars := fun _ ↦ 0) (ret := ret7) hS h192
  refine exec_at (infix_of b7_in_code (by simp [b7]) hp) run_b7 hwf (fun _ _ ↦ rfl) hpc
    hb.mid_match fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hk, hkr, hsp, hw, hdi, hsi, hdx⟩ := after_eq run_b7 ▸ b7_call
  have hd : reg st1.data .rdi = fb m0 + 16#64 := hm1.regs .rdi _ hdi
  have hs : reg st1.data .rsi = fb m0 + 112#64 := hm1.regs .rsi _ hsi
  have hx : reg st1.data .rdx = fb m0 + 40#64 := (hm1.regs .rdx _ hdx).trans hI.r12
  have hf1 : FSame m0 st.data st1.data 8 200 :=
    fsame_of_writes hwf hm1 le_rfl fun w hw' ↦ ⟨(hw w hw').1, Or.inl (hw w hw').2⟩
  have hsz : 192 + ewMulStack ≤ SS := by native_decide
  have hlocal : ∀ p, InRange (reg st1.data .rdi) 24 p → InRange (fb m0) 40 p := by
    intro p h
    rw [hd] at h
    exact NativeRustcVm.InRange.of_sub (o := 16) h (by
      have hN := Transcript.frame_noWrap hS h192
      change (fb m0).toNat + 200 ≤ 2 ^ 64 at hN
      change (fb m0).toNat + 40 ≤ 2 ^ 64
      omega) (by native_decide)
  refine Arrays.Body.callEW hmul hb hS hsz (by native_decide) (L := 40) (by native_decide)
    (fun p hp ↦ ⟨by have := (slots_ok p hp).1; omega, (slots_ok p hp).2⟩) hwf hb.mid_match hm1
    hpc1 hk hsp (fun w h ↦ ⟨(hw w h).1, (hw w h).2.trans (by native_decide)⟩) ?_
    (fun p h ↦ .inl (hlocal p h)) (fun p _ ↦ Arrays.not_inRange_zero _) fun st2 hpc2 hb2 hprod hsv hch ↦ ?_
  · intro hR hk1 hstack
    rw [EWMulPre, hd, hs, hx]
    exact ⟨hstack,
      Arrays.ewArgOk_local hS hsz (by native_decide) (by native_decide) hR hk1,
      Arrays.ewArgOk_local hS hsz (by native_decide) (by native_decide) hR hk1,
      Arrays.ewArgOk_local hS hsz (by native_decide) (by native_decide) hR hk1⟩
  have hR : rspOf st1.data = fb m0 := by
    change st1.data.regs.get64 .rsp = _
    rw [hm1.regs .rsp _ hsp]; simp [Sym.eval]
  have hf2 : FSame m0 st.data st2.data 64 112 := hf1.mono (by native_decide) (by native_decide) |>.trans (by
    intro o hlo hhi
    have hN := Transcript.frame_noWrap hS h192
    have ho : (fb m0).toNat + o < 2 ^ 64 := by
      change (fb m0).toNat + 200 ≤ 2 ^ 64 at hN; omega
    apply hch
    rintro (h | h)
    · exact Arrays.not_inRange_above (by omega) ho (hlocal _ h)
    · unfold stackBelow at h
      rw [hR] at h
      have hlow : ewMulStack ≤ (fb m0).toNat := by
        change ewMulStack ≤ (stackBelow m0 192).toNat
        rw [stackBelow_toNat (stackOk_mono hS h192).1]; have := hS.1; omega
      exact Arrays.not_inRange_below hlow ho h)
  have e1 := regs_eq_of hb.mid_match hm1 hkr
  have e2 : ∀ r ∈ keepInner, reg st2.data r = reg st.data r := by
    intro r hr
    have hc : calleeSaved r = true := by
      simp only [keepInner, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    exact (hsv.1 r hc).trans (e1 r hr)
  rw [hd, hs, hx, NativeRustcVm.ewOf_of_ewAt (hf1.ew (o := 112) (by native_decide) (by native_decide) hI.product),
    NativeRustcVm.ewOf_of_ewAt (hf1.ew (o := 40) (by native_decide) (by native_decide) hI.entry)] at hprod
  have hP : FAt m0 st2.data 16 (part (row m0) (f[i]'hI.lt) (j + 1)) := by
    rw [part_succ _ _ hI.jlt]
    exact hprod
  refine exec_at (infix_of b8_in_code (by simp [b8]) hp) run_b8 (Env.wf_nil _) nofun
    (hpc2.trans (congrArg Host.addrOf (by rw [Nat.add_assoc, b7_next]))) (match_nil _)
    fun st3 hm3 hpc3 ↦ ?_
  obtain ⟨hk8, hkr8, hrbx8, hrbp8⟩ := after_eq run_b8 ▸ b8_facts
  have hb3 := hb2.of_block (match_nil _) hm3 (Env.wf_nil _) rfl hk8
  have hd3 := hm3.dmem_eq (Env.wf_nil _) (mem_of_keepsAll hk8)
  have e3 := regs_eq_of (match_nil _) hm3 hkr8
  have hf3 := hf2.trans (FSame.of_eq hd3)
  have hcore := hI.toCore.mono hb3 (hf3.mono le_rfl (by native_decide)) fun r hr ↦
    (e3 r hr).trans (e2 r (by simp only [keepCore, keepInner, List.mem_cons] at hr ⊢; tauto))
  have hst3 := hf3.ew (o := 88) (by native_decide) (by native_decide) hI.stored
  have hacc : FAt m0 st3.data 16 (part (row m0) (f[i]'hI.lt) (j + 1)) := by
    change EWAt st3.data.dmem _ _
    rw [hd3]; exact hP
  have hdeg := deg_le hF hb hI.lt
  have hj := hI.jlt
  have hcnt : BitVec.ofNat 64 ((f[i]'hI.lt).cols.size - j) - 1#64 =
      BitVec.ofNat 64 ((f[i]'hI.lt).cols.size - (j + 1)) := by
    conv_lhs => rw [show (f[i]'hI.lt).cols.size - j = ((f[i]'hI.lt).cols.size - (j + 1)) + 1 by omega]
    rw [BitVec.ofNat_add]
    bv_omega
  have hrbp : reg st3.data .rbp = BitVec.ofNat 64 ((f[i]'hI.lt).cols.size - (j + 1)) := by
    rw [show reg st3.data .rbp = _ from hm3.regs .rbp _ hrbp8]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
    rw [show st2.data.regs.get64 .rbp = reg st.data .rbp from e2 .rbp (by simp [keepInner]), hI.rbp, hcnt]
  simp only [PcOk] at hpc3
  obtain ⟨hy, hn⟩ := pc_cond hpc3
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs] at hy hn
  rw [show st2.data.regs.get64 .rbp = reg st.data .rbp from e2 .rbp (by simp [keepInner]),
    hI.rbp, hcnt, beq_ofNat (by omega) (by native_decide)] at hy hn
  by_cases hlast : (f[i]'hI.lt).cols.size = j + 1
  · refine .done _ (.inl ⟨(hy (by simp [hlast])).trans (lbl_8 hp), hcore, hst3, ?_⟩)
    rw [← part_size, hlast]
    exact hacc
  · have hnot : (f[i]'hI.lt).cols.size - (j + 1) ≠ 0 := by omega
    refine .done _ (.inr ⟨(hn (by simp [hnot])).trans (congrArg Host.addrOf (by rw [Nat.add_assoc, b8_next])),
      hcore, hst3, ?_, hrbp, by omega, hacc⟩)
    rw [show reg st3.data .rbx = _ from hm3.regs .rbx _ hrbx8]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
    rw [show st2.data.regs.get64 .rbx = reg st.data .rbx from e2 .rbx (by simp [keepInner]), hI.rbx,
      BitVec.add_comm 2#64, off, NativeRustcVm.addr_add_add]
    congr 2

/-- Read the packed column, stage the row entry (or zero), and multiply it into the product. -/
theorem inner_step (hp : Placed code k) (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {f : FormW} {m0 : MachineData} (hF : Facts f m0) {i j : Nat} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b9Offset)) (hI : Inner f m0 i j st.data) :
    Eventually (step1 Host.exe) (fun s ↦ (s.pc = Host.addrOf (k + b3Offset) ∧ AtEnd f m0 i s.data) ∨
      (s.pc = Host.addrOf (k + b9Offset) ∧ Inner f m0 i (j + 1) s.data)) st := by
  have hS := hF.stack
  have h192 : 192 ≤ SS := by native_decide
  have hb := hI.body
  have hi := hI.lt
  have hdeg := deg_le hF hb hi
  have hj := hI.jlt
  have ht := hF.term hb hi
  set c := (f[i]'hi).cols[j]'hj with hcdef
  have hclt : c < 2 ^ 16 := ht.cols_lt j hj
  let p := off (tt m0) (termBytes * i + (2 + 2 * j))
  let env := Env.ofMachine st.data [(fb m0, 200), (p, 2)]
  have hfit : 2 + 2 * j + 2 ≤ termBytes := by unfold termBytes; omega
  have hwf : env.WF := Arrays.wf_two (stackOk_mono hS h192) hb.kept
    (hF.sub hb hi hfit) (hF.apart hi hfit (by native_decide))
  have hm : Match env colS st.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hb.rsp, Transcript.known_ptr rfl hI.rbx, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of b9_in_code (by simp [b9]) hp) run_b9 hwf nofun hpc hm fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hk, hkr, hw, hcopy, hrax⟩ := after_eq run_b9 ▸ b9_facts
  have hb1 := hb.of_frame hS h192 hwf hm hm1 hk (fun w hw' ↦ ⟨(hw w hw').1, (hw w hw').2.2⟩)
    (by native_decide) slots_ok
  have hf1 : FSame m0 st.data st1.data 64 112 :=
    fsame_of_writes hwf hm1 (by native_decide) fun w hw' ↦ ⟨(hw w hw').1, .inr (hw w hw').2.1⟩
  have e1 := regs_eq_of hm hm1 hkr
  have hcore := hI.toCore.mono hb1 (hf1.mono le_rfl (by native_decide)) fun r hr ↦
    e1 r (by simp only [keepCore, keepInner, List.mem_cons] at hr ⊢; tauto)
  have hsum := hf1.ew (o := 88) (by native_decide) (by native_decide) hI.stored
  have hP : FAt m0 st1.data 112 (part (row m0) (f[i]'hi) j) := by
    have h := Arrays.ewAt_of_writes hm1 (r := 0) (o := 112) (b := fb m0) (sz := 200) rfl (by native_decide)
      (hcopy 0 (by native_decide)) (hcopy 8 (by native_decide)) (hcopy 16 (by native_decide))
    rw [Arrays.eval_load, Arrays.eval_load, Arrays.eval_load, ← Arrays.ewOf_loads] at h
    exact (NativeRustcVm.ewOf_of_ewAt hI.acc) ▸ h
  have hcol : env.load 1 0 2 = BitVec.ofNat 64 c := by
    refine load_short hclt ?_
    rw [show env.base 1 = p from rfl, Arrays.add_ofNat_zero, show p = off (tt m0) (termBytes * i + (2 + 2 * j)) from rfl]
    have h := ht.cols j hj
    rwa [off_off] at h
  have hrax1 : reg st1.data .rax = BitVec.ofNat 64 c := by
    rw [show reg st1.data .rax = _ from hm1.regs .rax _ hrax]
    simp only [Sym.eval, hcol, zext16_nat c hclt]
  simp only [PcOk] at hpc1
  obtain ⟨hy, hn⟩ := pc_cond hpc1
  simp only [SBool.eval, Sym.eval, hcol, zext16_nat c hclt, above] at hy hn
  rw [show env.regs .r14 = reg st.data .r14 from rfl, hI.r14, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show c < 2 ^ 64 by omega)] at hy hn
  have toMul : ∀ {s : MachineState}, s.pc = Host.addrOf (k + b7Offset) →
      Body m0 192 SS slots 0 0 s.data →
      (∀ r ∈ keepInner, reg s.data r = reg st1.data r) →
      FSame m0 st1.data s.data 64 136 → FAt m0 s.data 40 ((row m0).getD c 0) →
      Eventually (step1 Host.exe) (fun s ↦ (s.pc = Host.addrOf (k + b3Offset) ∧ AtEnd f m0 i s.data) ∨
        (s.pc = Host.addrOf (k + b9Offset) ∧ Inner f m0 i (j + 1) s.data)) s := by
    intro s hpc' hB he hF' hentry
    exact mul_step hp hmul hF hpc'
      ⟨hcore.mono hB (hF'.mono le_rfl (by native_decide)) (fun r hr ↦ he r (by
        simp only [keepCore, keepInner, List.mem_cons] at hr ⊢; tauto)),
      hF'.ew (o := 88) (by native_decide) (by native_decide) hsum,
      (he .rbx (by simp [keepInner])).trans ((e1 .rbx (by simp [keepInner])).trans hI.rbx),
      (he .rbp (by simp [keepInner])).trans ((e1 .rbp (by simp [keepInner])).trans hI.rbp),
      hj, hF'.ew (o := 112) (by native_decide) (by native_decide) hP, hentry⟩
  by_cases hin : c < (reg m0 .r8).toNat
  · have hpc2 := (hy (by simpa using hin)).trans (lbl_6 hp)
    obtain ⟨⟨hrm, hrn⟩, hro⟩ := hF.row
    let a := reg m0 .rcx + BitVec.ofNat 64 (24 * c)
    let env2 := Env.ofMachine st1.data [(fb m0, 200), (a, 24)]
    have hrd := Arrays.elem_mapped ⟨hrm, hrn⟩ hb1.kept hin
    have hwf2 : env2.WF := Arrays.wf_two (stackOk_mono hS h192) hb1.kept hrd
      (Arrays.offStack_apart_frame hS h192 (Arrays.elem_offStack ⟨hrm, hrn⟩ hro hin))
    have halias : elemAddr.eval env2 = env2.base 1 + BitVec.ofInt 64 0 := by
      simp only [elemAddr, Sym.eval, BinOp.apply, low_W64, ext_W64, Transcript.ofInt_zero64, BitVec.add_zero]
      rw [show env2.regs .r15 = reg st1.data .r15 from rfl, hcore.r15,
        show env2.regs .rax = reg st1.data .rax from rfl, hrax1, packed_row_offset]
      rfl
    have hm2 : Match env2 elemS st1.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hb1.rsp, trivial⟩ trivial trivial ⟨halias, trivial⟩
    refine exec_at (infix_of b6_in_code (by simp [b6]) hp) run_b6 hwf2 nofun hpc2 hm2 fun st2 hm3 hpc3 ↦ ?_
    obtain ⟨hk6, hkr6, hw6, hcp⟩ := after_eq run_b6 ▸ b6_facts
    have hb2 := hb1.of_frame hS h192 hwf2 hm2 hm3 hk6
      (fun w wh ↦ ⟨(hw6 w wh).1, (hw6 w wh).2.2.trans (by native_decide)⟩) (by native_decide) slots_ok
    have hf2 : FSame m0 st1.data st2.data 64 136 := fsame_of_writes hwf2 hm3 (by native_decide)
      fun w wh ↦ ⟨(hw6 w wh).1, .inl (hw6 w wh).2.2⟩
    have hew : ewOf st1.data.dmem a = (row m0).getD c 0 := by
      rw [Arrays.elem_of_apart hb1.same hS hrn hro (Arrays.apart_zero _ _) Arrays.noWrap_zero hin]
      simp [row, slice, Array.getD, hin]
    simp only [PcOk] at hpc3
    refine toMul (hpc3.trans (congrArg Host.addrOf (by rw [Nat.add_assoc, b6_next]))) hb2
      (regs_eq_of hm2 hm3 hkr6) hf2 ?_
    have h := Arrays.ewAt_of_writes hm3 (r := 0) (o := 40) (b := fb m0) (sz := 200) rfl (by native_decide)
      (u := .load 1 0 8) (v := .load 1 8 8) (w := .load 1 16 8)
      (hcp 0 (by native_decide)) (hcp 8 (by native_decide)) (hcp 16 (by native_decide))
    rw [Arrays.eval_load, Arrays.eval_load, Arrays.eval_load, ← Arrays.ewOf_loads] at h
    change EWAt st2.data.dmem (fb m0 + 40#64) (ewOf st1.data.dmem (a + 0#64)) at h
    rwa [BitVec.add_zero, hew] at h
  · have hpc2 := (hn (by simpa using hin)).trans (congrArg Host.addrOf (by rw [Nat.add_assoc, b9_next]))
    have hwf2 := hb1.wf (vars := fun _ ↦ 0) (ret := 0) hS h192
    refine exec_at (infix_of b10_in_code (by simp [b10]) hp) run_b10 hwf2 nofun hpc2 hb1.mid_match fun st2 hm3 hpc3 ↦ ?_
    obtain ⟨hk10, hkr10, hw10, hcp⟩ := after_eq run_b10 ▸ b10_facts
    have hb2 := hb1.of_frame hS h192 hwf2 hb1.mid_match hm3 hk10
      (fun w wh ↦ ⟨(hw10 w wh).1, (hw10 w wh).2.2.trans (by native_decide)⟩) (by native_decide) slots_ok
    have hf2 : FSame m0 st1.data st2.data 64 136 := fsame_of_writes hwf2 hm3 (by native_decide)
      fun w wh ↦ ⟨(hw10 w wh).1, .inl (hw10 w wh).2.2⟩
    simp only [PcOk] at hpc3
    refine toMul (hpc3.trans (lbl_7 hp)) hb2 (regs_eq_of hb1.mid_match hm3 hkr10) hf2 ?_
    rw [getD_of_ge (by rwa [size_row])]
    exact Arrays.ewAt_of_writes hm3 (r := 0) (o := 40) (b := fb m0) (sz := 200) rfl (by native_decide)
      (u := .lit 0) (v := .lit 0) (w := .lit 0)
      (hcp 0 (by native_decide)) (hcp 8 (by native_decide)) (hcp 16 (by native_decide))

/-- Save the sum, read term `i`, and start the inner loop only for a nonzero degree. -/
theorem outer_step (hp : Placed code k) {f : FormW} {m0 : MachineData} (hF : Facts f m0) {i : Nat}
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b4Offset)) (hO : Outer f m0 i st.data) :
    Eventually (step1 Host.exe) (fun s ↦ (s.pc = Host.addrOf (k + b3Offset) ∧ AtEnd f m0 i s.data) ∨
      (s.pc = Host.addrOf (k + b9Offset) ∧ Inner f m0 i 0 s.data)) st := by
  have hS := hF.stack
  have h192 : 192 ≤ SS := by native_decide
  have hb := hO.body
  have hi := hO.lt
  have ht := hF.term hb hi
  have hdeg := ht.degree_le
  have hsub := hF.sub hb hi (o := 0) (n := termBytes) (by simp)
  let env := Env.ofMachine st.data [(fb m0, 200), (off (tt m0) (termBytes * i + 0), termBytes)]
  have hwf : env.WF := Arrays.wf_two (stackOk_mono hS h192) hb.kept hsub
    (hF.apart hi (by simp) (by native_decide))
  have h72 : env.load 0 72 8 = tt m0 := Arrays.load_word hO.t
  have halias : termAddr.eval env = env.base 1 + BitVec.ofInt 64 0 := by
    rw [show env.base 1 = off (tt m0) (termBytes * i + 0) from rfl, Transcript.ofInt_zero64, BitVec.add_zero]
    simp only [termAddr, Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [h72, show env.regs .r13 = reg st.data .r13 from rfl, hO.r13]
    rw [show shiftCount .W64 (BitVec.ofNat 64 5) = 5 from rfl, BitVec.shiftLeft_eq_mul_twoPow,
      show BitVec.twoPow 64 5 = BitVec.ofNat 64 32 from rfl, ← BitVec.ofNat_mul]
    rw [off, Nat.add_zero, Nat.mul_comm i 32]
    rfl
  have hm : Match env termS st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hb.rsp, trivial⟩ trivial trivial ⟨halias, trivial⟩
  refine exec_at (infix_of b4_in_code (by simp [b4]) hp) run_b4 hwf nofun hpc hm fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hk, hkr, hw, hw', hv0, hv1, hv2, hcop, hrbp, hrbx⟩ := after_eq run_b4 ▸ b4_facts
  have hb1 := hb.of_frame hS h192 hwf hm hm1 hk hw (by native_decide) slots_ok
  have hf1 : FSame m0 st.data st1.data 64 88 := fsame_of_writes hwf hm1 (by native_decide) hw'
  have hcore := hO.toCore.mono hb1 hf1 (regs_eq_of hm hm1 hkr)
  have hstored : FAt m0 st1.data 88 (sumAcc f (row m0) i) := by
    rw [← hO.sum]
    exact Arrays.ewAt_of_writes hm1 (r := 0) (o := 88) (b := fb m0) (sz := 200) rfl (by native_decide)
      (u := .reg .rsi) (v := .reg .rdx) (w := .reg .rcx) hv0 hv1 hv2
  have hcoef : FAt m0 st1.data 16 (f[i]'hi).coeff := by
    have h := Arrays.ewAt_of_writes hm1 (r := 0) (o := 16) (b := fb m0) (sz := 200) rfl (by native_decide)
      (hcop 0 (by native_decide)) (hcop 8 (by native_decide)) (hcop 16 (by native_decide))
    rw [Arrays.eval_load, Arrays.eval_load, Arrays.eval_load, ← Arrays.ewOf_loads] at h
    exact (NativeRustcVm.ewOf_of_ewAt ht.coeff) ▸ h
  have hdeg16 : (f[i]'hi).cols.size < 2 ^ 16 := by omega
  have hd : env.load 1 0 2 = BitVec.ofNat 64 (f[i]'hi).cols.size := by
    refine load_short hdeg16 ?_
    rw [show env.base 1 = off (tt m0) (termBytes * i + 0) from rfl, Arrays.add_ofNat_zero, Nat.add_zero]
    exact ht.degree
  simp only [PcOk] at hpc1
  obtain ⟨hy, hn⟩ := pc_cond hpc1
  simp only [SBool.eval, Sym.eval, hd, zext16_nat _ hdeg16] at hy hn
  have hcond := congrArg (fun x : Bool ↦ !x) (deg_cond _ hdeg (env.load 1 16 8) (env.regs .rcx))
  simp only [Bool.not_not] at hcond
  rw [hcond] at hy hn
  by_cases h0 : (f[i]'hi).cols.size = 0
  · have hpc2 := hn (by simp [h0])
    have hwf1 := hb1.wf (vars := fun _ ↦ 0) (ret := 0) hS h192
    refine exec_at (infix_of b5_in_code (by simp [b5]) hp) run_b5 hwf1 nofun
      (hpc2.trans (congrArg Host.addrOf (by rw [Nat.add_assoc, b4_next]))) hb1.mid_match
      fun st2 hm2 hpc3 ↦ ?_
    obtain ⟨hk5, hkr5⟩ := after_eq run_b5 ▸ b5_facts
    have hb2 := hb1.of_block hb1.mid_match hm2 hwf1 rfl hk5
    have hm0 : st2.data.dmem = st1.data.dmem := hm2.dmem_eq hwf1 (mem_of_keepsAll hk5)
    have e2 := regs_eq_of hb1.mid_match hm2 hkr5
    simp only [PcOk] at hpc3
    refine .done _ (.inl ⟨hpc3.trans (lbl_8 hp), hcore.mono hb2 (FSame.of_eq hm0) e2,
      (FSame.of_eq hm0).ew (o := 88) (lo := 88) (hi := 112) le_rfl le_rfl hstored, ?_⟩)
    rw [← part_size, h0, part_zero]
    exact (FSame.of_eq hm0).ew (o := 16) (lo := 16) (hi := 40) le_rfl le_rfl hcoef
  · refine .done _ (.inr ⟨(hy (by simp [h0])).trans (lbl_4 hp), hcore, hstored, ?_, ?_, by omega, ?_⟩)
    · rw [show reg st1.data .rbx = _ from hm1.regs .rbx _ hrbx]
      simp only [rbxS, badDegree, degreeS, Sym.eval, SBool.eval, hd, zext16_nat _ hdeg16,
        deg_lt3 _ hdeg, Bool.not_true, Bool.false_eq_true, ite_false, BinOp.apply, low_W64, ext_W64]
      change termAddr.eval env + 2#64 = _
      rw [halias, show env.base 1 = off (tt m0) (termBytes * i + 0) from rfl, Transcript.ofInt_zero64,
        BitVec.add_zero, Nat.add_zero]
      exact NativeRustcVm.addr_add_add (tt m0) (termBytes * i) 2
    · have h := hm1.regs .rbp _ hrbp
      simpa only [degreeS, Sym.eval, hd, zext16_nat _ hdeg16, Nat.sub_zero] using h
    · rwa [part_zero]

/-- Add the completed term to the sum and either continue or write the result. -/
theorem end_step (hp : Placed code k) {f : FormW} {m0 : MachineData} (hF : Facts f m0) {i : Nat}
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b3Offset)) (hA : AtEnd f m0 i st.data) :
    Eventually (step1 Host.exe) (fun s ↦ Post f m0 s ∨
      (s.pc = Host.addrOf (k + b4Offset) ∧ Outer f m0 (i + 1) s.data)) st := by
  have hS := hF.stack
  have h192 : 192 ≤ SS := by native_decide
  have hb := hA.body
  have hi := hA.lt
  have hwf := hb.wf (vars := fun _ ↦ 0) (ret := 0) hS h192
  refine exec_at (infix_of b3_in_code (by simp [b3]) hp) run_b3 hwf nofun hpc hb.mid_match fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hk, hkr, hsi, hdx, hcx, hr13⟩ := after_eq run_b3 ▸ b3_facts
  have hb1 := hb.of_block hb.mid_match hm1 hwf rfl hk
  have hd1 := hm1.dmem_eq hwf (mem_of_keepsAll hk)
  have e1 := regs_eq_of hb.mid_match hm1 hkr
  have hsize := hF.size
  have hsz64 : f.size < 2 ^ 64 := by rw [← hsize]; exact BitVec.isLt _
  have hsum : sumRegs st1.data = sumAcc f (row m0) (i + 1) := by
    unfold sumRegs
    rw [show reg st1.data .rsi = _ from hm1.regs .rsi _ hsi,
      show reg st1.data .rdx = _ from hm1.regs .rdx _ hdx, show reg st1.data .rcx = _ from hm1.regs .rcx _ hcx]
    simp only [Sym.eval, Arrays.xor_eval, Arrays.ewArg_xor]
    rw [← Arrays.ewOf_loads, ← Arrays.ewOf_loads]
    exact congrArg₂ (· + ·) (NativeRustcVm.ewOf_of_ewAt hA.stored) (NativeRustcVm.ewOf_of_ewAt hA.acc) |>.trans
      (sumAcc_succ _ _ hi).symm
  have hr13' : reg st1.data .r13 = BitVec.ofNat 64 (i + 1) := by
    rw [show reg st1.data .r13 = _ from hm1.regs .r13 _ hr13]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
    rw [show st.data.regs.get64 .r13 = reg st.data .r13 from rfl, hA.r13, BitVec.ofNat_add]
  simp only [PcOk] at hpc1
  obtain ⟨hy, hn⟩ := pc_cond hpc1
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs] at hy hn
  rw [Arrays.load_word hA.n, show st.data.regs.get64 .r13 = reg st.data .r13 from rfl, hA.r13,
    ← BitVec.ofNat_add, show (UInt64.ofBitVec (reg m0 .rdx)).toBitVec = BitVec.ofNat 64 f.size by
      rw [← hsize]; simp, beq_ofNat (by omega) hsz64] at hy hn
  by_cases hlast : i + 1 = f.size
  · refine Eventually.mono (finish hp hF ((hy (by simpa using hlast)).trans (lbl_9 hp)) hb1 (hd1 ▸ hA.out) ?_)
      fun _ h ↦ .inl h
    rw [hsum, hlast, evaluate_eq]
  · exact .done _ (.inr ⟨(hn (by simpa using hlast)).trans
      (congrArg Host.addrOf (by rw [Nat.add_assoc, b3_next])),
      ⟨⟨hb1, by omega, hd1 ▸ hA.out, hd1 ▸ hA.t, hd1 ▸ hA.n, (e1 .r12 (by simp)).trans hA.r12,
        hr13', (e1 .r14 (by simp)).trans hA.r14, (e1 .r15 (by simp)).trans hA.r15⟩, hsum⟩⟩)

/-- **`evaluate` meets its contract.** -/
theorem evaluate_spec (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost) (f : FormW) :
    Spec (Labels.label NativeRustcVmX64.Vm.Evaluate.entryLabel) (EvaluatePre f) (EvaluatePost f) := by
  intro m0 hpre
  have hF := Facts.of_pre hpre
  have hS := hF.stack
  have h192 : 192 ≤ SS := by native_decide
  rw [lbl_entry hp]
  have hwf := frame_wf (m0 := m0) (m := m0) (vars := fun _ ↦ 0) (ret := 0) (stackOk_mono hS h192)
    fun _ h ↦ h
  have hm : Match (frameEnv m0 m0 192) entryS m0 := match_frame
  refine exec_then (infix_of b0_in_code (by simp [b0]) hp) run_b0 hwf nofun hm
    fun st1 hm1 hpc1 ↦ ?_
  simp only [PcOk, NativeRustcVmX64.Vm.Evaluate.b0_length] at hpc1
  obtain ⟨hy, hn⟩ := pc_cond hpc1
  have hsize : (reg m0 .rdx).toNat = f.size := hF.size
  have entry : ∀ {S' : SState} {st : MachineState}, EntryOk S' →
      Match (frameEnv m0 m0 192) S' st.data →
      Body m0 192 SS slots 0 0 st.data ∧
        WordAt st.data.dmem (fb m0 + 64#64) (UInt64.ofBitVec (reg m0 .rdi)) ∧
        WordAt st.data.dmem (fb m0 + 72#64) (UInt64.ofBitVec (tt m0)) ∧
        WordAt st.data.dmem (fb m0 + 80#64) (UInt64.ofBitVec (reg m0 .rdx)) ∧
        sumRegs st.data = 0 := by
    intro S' st hE hm2
    obtain ⟨hw, hregs, hmem, hsp, hout, ht, hn, hsi, hdx, hcx⟩ := hE
    have w0 := Arrays.wordAt_of_write hm2 (r := 0) (o := 64) (b := fb m0) (sz := 200)
      (v := .reg .rdi) rfl (by native_decide) hout
    have w1 := Arrays.wordAt_of_write hm2 (r := 0) (o := 72) (b := fb m0) (sz := 200)
      (v := .reg .rsi) rfl (by native_decide) ht
    have w2 := Arrays.wordAt_of_write hm2 (r := 0) (o := 80) (b := fb m0) (sz := 200)
      (v := .reg .rdx) rfl (by native_decide) hn
    refine ⟨Body.of_entry hS h192 hm2 hsp hw hregs hmem, w0, w1, w2, ?_⟩
    unfold sumRegs
    rw [show reg st.data .rsi = _ from hm2.regs .rsi _ hsi, show reg st.data .rdx = _ from hm2.regs .rdx _ hdx,
      show reg st.data .rcx = _ from hm2.regs .rcx _ hcx]
    rfl
  by_cases hz : f.size = 0
  · -- no terms
    have hpc2 := (hy (by
      simp only [SBool.eval, Sym.eval, Env.ofMachine_regs]
      rw [test_self]
      simpa [hsize] using hz)).trans (lbl_1 hp)
    refine exec_at (infix_of b11_in_code (by simp [b11]) hp) (exec_after run_b0 run_b11) hwf nofun
      hpc2 hm1 fun st2 hm2 hpc3 ↦ ?_
    obtain ⟨hb2, ho2, -, -, h0⟩ := entry (after_eq run_b11 ▸ b11_entry) hm2
    simp only [PcOk] at hpc3
    refine finish hp hF (hpc3.trans (congrArg Host.addrOf (by rw [Nat.add_assoc, b11_next]))) hb2 ho2 ?_
    rw [h0, evaluate_eq, hz, sumAcc_zero]
  · -- the loop
    have hpc2 := hn (by
      simp only [SBool.eval, Sym.eval, Env.ofMachine_regs]
      rw [test_self]
      simpa [hsize] using hz)
    refine exec_at (infix_of b1_in_code (by simp [b1]) hp) (exec_after run_b0 run_b1) hwf nofun
      hpc2 hm1 fun st2 hm2 hpc3 ↦ ?_
    obtain ⟨hE, h13, h14, h15, h12⟩ := after_eq run_b1 ▸ b1_entry
    obtain ⟨hb2, ho2, ht2, hn2, h0⟩ := entry hE hm2
    simp only [PcOk] at hpc3
    have hO : Outer f m0 0 st2.data :=
      ⟨⟨hb2, Nat.pos_of_ne_zero hz, ho2, ht2, hn2, hm2.regs .r12 _ h12, hm2.regs .r13 _ h13,
        hm2.regs .r14 _ h14, hm2.regs .r15 _ h15⟩, by rw [h0, sumAcc_zero]⟩
    refine Sym.loop (fun n s ↦ s.pc = Host.addrOf (k + NativeRustcVmX64.Vm.Evaluate.b4Offset) ∧ ∃ i, f.size - i = n ∧
      Outer f m0 i s.data) (fun n s ⟨hpc, i, hni, hOi⟩ ↦ ?_) ⟨hpc3.trans (lbl_3 hp), 0, rfl, hO⟩
    have hlt := hOi.lt
    refine Eventually.bind (outer_step hp hF hpc hOi) fun s1 h1 ↦ ?_
    have toEnd : ∀ {s2 : MachineState}, s2.pc = Host.addrOf (k + NativeRustcVmX64.Vm.Evaluate.b3Offset) → AtEnd f m0 i s2.data →
        Eventually (step1 Host.exe) (fun s' ↦ Post f m0 s' ∨ ∃ n' < n,
          s'.pc = Host.addrOf (k + NativeRustcVmX64.Vm.Evaluate.b4Offset) ∧ ∃ i, f.size - i = n' ∧ Outer f m0 i s'.data) s2 :=
      fun h2 hA ↦ Eventually.mono (end_step hp hF h2 hA) fun s' h ↦ h.elim Or.inl
        fun ⟨hp', hO'⟩ ↦ Or.inr ⟨f.size - (i + 1), by omega, hp', i + 1, rfl, hO'⟩
    rcases h1 with ⟨h2, hA⟩ | ⟨h2, hI⟩
    · exact toEnd h2 hA
    · refine Eventually.bind (p := fun s ↦ s.pc = Host.addrOf (k + NativeRustcVmX64.Vm.Evaluate.b3Offset) ∧ AtEnd f m0 i s.data)
        (Sym.loop (fun n' s ↦ s.pc = Host.addrOf (k + NativeRustcVmX64.Vm.Evaluate.b9Offset) ∧ ∃ j, (f[i]'hlt).cols.size - j = n' ∧
          Inner f m0 i j s.data) (fun n' s ⟨hpc', j, hnj, hIj⟩ ↦ ?_) ⟨h2, 0, rfl, hI⟩)
        fun s3 ⟨h3, hA⟩ ↦ toEnd h3 hA
      refine Eventually.mono (inner_step hp hmul hF hpc' hIj) fun s' h ↦ ?_
      rcases h with h | ⟨h4, hI'⟩
      · exact Or.inl h
      · exact Or.inr ⟨(f[i]'hlt).cols.size - (j + 1), by have := hI'.jlt; omega, h4, j + 1, rfl,
          hI'⟩

end

end NativeRustcVmX64.Layout.Evaluate
