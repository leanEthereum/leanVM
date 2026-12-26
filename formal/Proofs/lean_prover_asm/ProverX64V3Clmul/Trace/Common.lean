module

public import ProverAsm.Runtime.TraceAppendSite
public import ProverX64V3Clmul.Pool.Basic
public import Elf.X64.Sym.Walk
public import ProverX64V3Clmul.Runtime.Common
public import ProverAsm.Runtime.FirstDispatch
public import ProverX64V3Clmul.Calib.Run
public import ProverAsm.Runtime.Hole

/-!
# What the `Rows::append` trampolines' proofs share (x86-64)

The three trampolines (`Drow`'s, which `Xrow` and `Jrow` share, `Srow`'s and `Krow`'s) have one
shape: for each task `t` of the claim, the task's head reads its entry and its source chunk, then
the row loop copies source row `j` to the table's row `pos t + j`, its `bytecode_read` advanced by
the part's offset at its pc.

- `doneTo s t j d`: memory after the claim's tasks `[s, t)` and task `t`'s first `j` rows, from
  `d`; `doneTo s stop 0` is the claim's effect (`doneTo_eff`), `doneTo_succ` adds a row,
  `doneTo_next` closes a task. It changes only rows (`doneTo_out`) and keeps memory mapped
  (`doneTo_kept`).
- `MemAt m0 S X d`: `d` is `X` outside the claim's scratch stack, the loops' memory invariant. From
  it and the job's invariant, the bytes the trampoline reads are the claim's entry memory's
  (`reads_eq`), the environment holds (`envAt_of_memAt`) and the rows are mapped (`rows_mapped`).
- `claim_loop`: the task and row loops from the blocks' contracts (head, row, next).
- `rowOk`: a check, on the writes a row step leaves, that each byte of the row is the source's or
  the sum's; `row_bytes` reads the row back, `memAt_row` adds it to the invariant.
- `drainRt_of_sameOutside`: a claim that writes only the job's bytes and its stack keeps the
  runtime's state.
-/

namespace ProverX64V3Clmul.Trace

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

@[expose] public section

/-- Row `e` of the table, below `pos n`. -/
abbrev rowW (k : RowKind) (L : AppendLayout) (e : Nat) : DataMem → DataMem :=
  taskAt (rowWrite k L.chunkPtr L.bytes) (L.pos L.n) e

/-- Task `t`, below `n`. -/
abbrev taskW (k : RowKind) (L : AppendLayout) (t : Nat) : DataMem → DataMem :=
  taskAt (appendTask k L.chunkPtr L.bytes L.pos L.len L.n) L.n t

/-- Memory after a claim from task `s`: the tasks `s` to `t`, then task `t`'s first `j` rows. -/
def doneTo (k : RowKind) (L : AppendLayout) (s t j : Nat) (d : DataMem) : DataMem :=
  (List.range' (L.pos t) j).foldl (fun d e ↦ rowW k L e d)
    ((List.range' s (t - s)).foldl (fun d t ↦ taskW k L t d) d)

/-- `d` is `X` outside the `S` bytes below `m0`'s RSP. -/
def MemAt (m0 : MachineData) (S : Nat) (X d : DataMem) : Prop :=
  ∀ p, ¬ scratch m0 S p → d.get? p = X.get? p

/-- The byte `p` is in no row of `[pos 0, pos n)`. -/
def OffRows (k : RowKind) (L : AppendLayout) (p : BitVec 64) : Prop :=
  ∀ i, L.pos 0 ≤ i → i < L.pos L.n → ¬ rowReg k L.chunkPtr i p

/-- The `u32` sum of the source's `bytecode_read` (region 0) and the offset (region 2). -/
def sumS (k : RowKind) : Sym := .bin .add .W32 (.load 0 k.brOff 4) (.load 2 0 4)

/-- Byte `b` of a row as the writes `ws` in region 4 leave it: in the `bytecode_read` field the
sum's (`sumS`, either order), elsewhere a load of the source row (region 0) at the same offset. -/
def byteOk (k : RowKind) (ws : List Write) (b : Nat) : Bool :=
  match findWrite 4 b ws with
  | some (v, t) =>
    if k.brOff ≤ b ∧ b < k.brOff + 4 then
      (v == sumS k || v == .bin .add .W32 (.load 2 0 4) (.load 0 k.brOff 4)) && t == b - k.brOff
    else
      match v with
      | .load 0 o n => o + t == b && decide (t < n) && decide (n ≤ 8)
      | _ => false
  | none => false

/-- Every byte of the row is `byteOk`. -/
def rowOk (k : RowKind) (ws : List Write) : Bool := (List.range k.size).all (byteOk k ws)

/-- A row step's regions, row `pos t + j` of task `t`, `pc` its source row's pc: 0 the source row,
1 the chunk addresses' `Vec`'s buffer and length, 2 the offset at `pc`, 3 the row's chunk's
address, 4 the row. -/
def rowRegs (k : RowKind) (L : AppendLayout) (t j pc : Nat) : List (BitVec 64 × Nat) :=
  [(L.srcRow k t j, k.size), (L.dv + 8#64, 16), (L.offs t + BitVec.ofNat 64 (4 * pc), 4),
    (L.dp + BitVec.ofNat 64 (8 * ((L.pos t + j) / 16384)), 8),
    (rowAddr k L.chunkPtr (L.pos t + j), k.size)]

/-- A row step's environment: `rowRegs`, the first four read-only, then the regions `extra`. -/
def rowEnv (k : RowKind) (L : AppendLayout) (m : MachineData) (t j pc : Nat)
    (extra : List (BitVec 64 × Nat)) : Env :=
  { Env.ofMachine m (rowRegs k L t j pc ++ extra) with roRegions := [0, 1, 2, 3] }

end

public section

variable {k : RowKind} {L : AppendLayout}

/-! ## The claim's memory -/

theorem doneTo_eff (s stop w : Nat) (d : DataMem) :
    doneTo k L s stop 0 d = appendEff k L.chunkPtr L.bytes L.pos L.len L.n ⟨s, stop, w⟩ d := rfl

theorem doneTo_succ {s t j : Nat} (h : L.pos t + j < L.pos L.n) (d : DataMem) :
    doneTo k L s t (j + 1) d = rowWrite k L.chunkPtr L.bytes (L.pos t + j) (doneTo k L s t j d) := by
  simp only [doneTo, List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil,
    Nat.one_mul]
  simp only [rowW, taskAt, h, ↓reduceIte]

theorem doneTo_next {s t : Nat} (hs : s ≤ t) (ht : t < L.n) (d : DataMem) :
    doneTo k L s t (L.len t) d = doneTo k L s (t + 1) 0 d := by
  have e : t + 1 - s = (t - s) + 1 := by omega
  simp only [doneTo, e, List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil,
    List.range'_zero, Nat.one_mul, show s + (t - s) = t by omega]
  simp only [taskW, taskAt, ht, ↓reduceIte, appendTask, rangeTask, Nat.add_sub_cancel_left]

theorem get?_rowW_out {e : Nat} {p : BitVec 64} (h : ¬ rowReg k L.chunkPtr e p) (d : DataMem) :
    (rowW k L e d).get? p = d.get? p := by
  unfold rowW taskAt
  split
  · rw [get?_rowWrite, ite_eq_right h]
  · rfl

theorem foldl_rowW_out {p : BitVec 64} (hp : OffRows k L p) :
    ∀ (l : List Nat), (∀ e ∈ l, L.pos 0 ≤ e) → ∀ d,
      (l.foldl (fun d e ↦ rowW k L e d) d).get? p = d.get? p
  | [], _, _ => rfl
  | e :: l, hl, d => by
    rw [List.foldl_cons, foldl_rowW_out hp l (fun x hx ↦ hl x (List.mem_cons_of_mem _ hx))]
    unfold rowW taskAt
    split
    · rw [get?_rowWrite, ite_eq_right (hp e (hl e List.mem_cons_self) ‹_›)]
    · rfl

theorem get?_taskW_out (hc : Consecutive L.pos L.len) {p : BitVec 64} (hp : OffRows k L p) (t : Nat)
    (d : DataMem) : (taskW k L t d).get? p = d.get? p := by
  unfold taskW taskAt
  split
  · exact foldl_rowW_out hp _ (fun e he ↦ by
      have := (List.mem_range'_1.mp he).1
      exact Nat.le_trans (hc.pos_zero_le t) this) d
  · rfl

/-- **The claim writes only rows.** -/
theorem doneTo_out (hc : Consecutive L.pos L.len) {p : BitVec 64} (hp : OffRows k L p)
    (s t j : Nat) (d : DataMem) : (doneTo k L s t j d).get? p = d.get? p := by
  unfold doneTo
  rw [foldl_rowW_out hp _ (fun e he ↦ Nat.le_trans (hc.pos_zero_le t)
    (List.mem_range'_1.mp he).1)]
  generalize List.range' s (t - s) = l
  induction l generalizing d with
  | nil => rfl
  | cons t l ih => rw [List.foldl_cons, ih, get?_taskW_out hc hp]

/-- **A claim's rows leave the hole alone** (`ClaimPost`'s `HoleKept`): memory changes only in the
rows and the scratch stack, both mapped (`AppendInv`'s `mapped`, `StackOk`). -/
theorem holeKept_of_rows (hc : Consecutive L.pos L.len) {m m' : MachineData} (hinv : AppendInv k L m.dmem)
    {S : Nat} (hst : StackOk m S) {s t : Nat}
    (hso : SameOutside (doneTo k L s t 0 m.dmem) m'.dmem (scratch m S)) : HoleKept m m' := fun p _ hn ↦ by
  by_cases hs : scratch m S p
  · have h := hst.isSome_of_scratch le_rfl hs
    rw [Option.isNone_iff_eq_none.mp hn] at h
    cases h
  rw [hso p hs]
  by_cases hr : ∃ i, L.pos 0 ≤ i ∧ i < L.pos L.n ∧ rowReg k L.chunkPtr i p
  · obtain ⟨i, h0, hi, hrr⟩ := hr
    have h := (hinv.mapped i h0 hi).isSome_of_inRange hrr
    rw [Option.isNone_iff_eq_none.mp hn] at h
    cases h
  · rw [doneTo_out hc (fun i h0 hi hrr ↦ hr ⟨i, h0, hi, hrr⟩)]
    exact hn

theorem kept_rowWrite (e : Nat) (d : DataMem) : Kept d (rowWrite k L.chunkPtr L.bytes e d) :=
  fun p hp ↦ by
    rw [get?_rowWrite]
    split
    · rfl
    · exact hp

theorem foldl_kept {α : Type} (f : α → DataMem → DataMem) (hf : ∀ a d, Kept d (f a d)) :
    ∀ (l : List α) (d : DataMem), Kept d (l.foldl (fun d a ↦ f a d) d)
  | [], _ => fun _ h ↦ h
  | a :: l, d => fun p h ↦ foldl_kept f hf l (f a d) p (hf a d p h)

theorem kept_rowW (e : Nat) (d : DataMem) : Kept d (rowW k L e d) := by
  unfold rowW taskAt
  split
  · exact kept_rowWrite e d
  · exact fun _ h ↦ h

theorem kept_taskW (t : Nat) (d : DataMem) : Kept d (taskW k L t d) := by
  unfold taskW taskAt
  split
  · exact foldl_kept (fun e d ↦ rowW k L e d) kept_rowW _ d
  · exact fun _ h ↦ h

/-- **The claim keeps memory mapped.** -/
theorem doneTo_kept (s t j : Nat) (d : DataMem) : Kept d (doneTo k L s t j d) := fun p h ↦
  foldl_kept (fun e d ↦ rowW k L e d) kept_rowW _ _ p
    (foldl_kept (fun t d ↦ taskW k L t d) kept_taskW _ d p h)

/-! ## The memory a block reads -/

theorem scratchRet_of_scratch {m : MachineData} {S : Nat} {p : BitVec 64} (h : scratch m S p) :
    scratchRet m S p := by
  unfold scratch scratchRet InRange at *
  omega

theorem rowReg_add {e b : Nat} (hb : b < k.size) :
    rowReg k L.chunkPtr e (rowAddr k L.chunkPtr e + BitVec.ofNat 64 b) := by
  simp only [rowReg, InRange]
  rw [toNat_add_ofNat_sub _ (by have := k.size_le; omega)]
  exact hb

/-- **What the trampoline reads is as at the claim's entry**, where memory is the claim's so far
outside the scratch stack. -/
theorem reads_eq (hc : Consecutive L.pos L.len) {d0 : DataMem} (hinv : AppendInv k L d0)
    {m0 : MachineData} {S : Nat} (hJ : ∀ p, scratchRet m0 S p → ¬ L.J k p) {s t j : Nat}
    {d : DataMem} (hm : MemAt m0 S (doneTo k L s t j d0) d) :
    ∀ p, L.Reads k p → d.get? p = d0.get? p := fun p hp ↦ by
  rw [hm p fun h ↦ hJ p (scratchRet_of_scratch h) (.inl hp)]
  exact doneTo_out hc (hinv.apart p hp) s t j d0

theorem envAt_of_memAt (hc : Consecutive L.pos L.len) {d0 : DataMem} (hinv : AppendInv k L d0)
    {m0 : MachineData} {S : Nat} (hJ : ∀ p, scratchRet m0 S p → ¬ L.J k p) {s t j : Nat}
    {d : DataMem} (hm : MemAt m0 S (doneTo k L s t j d0) d) : AppendEnvAt k L d :=
  hinv.env.of_agree hinv.srcFit hinv.offsFit (reads_eq hc hinv hJ hm)

/-- **The rows are mapped** in the claim's memory. -/
theorem rows_mapped {d0 : DataMem} (hinv : AppendInv k L d0) {m0 : MachineData} {S : Nat}
    (hJ : ∀ p, scratchRet m0 S p → ¬ L.J k p) {s t j : Nat} {d : DataMem}
    (hm : MemAt m0 S (doneTo k L s t j d0) d) {i : Nat} (h0 : L.pos 0 ≤ i) (hi : i < L.pos L.n) :
    Mapped d (rowAddr k L.chunkPtr i) k.size := fun b hb ↦ by
  rw [hm _ fun h ↦ hJ _ (scratchRet_of_scratch h) (.inr ⟨i, h0, hi, rowReg_add hb⟩)]
  exact doneTo_kept s t j d0 _ (hinv.mapped i h0 hi b hb)

/-- The source chunks are mapped in the claim's memory. -/
theorem src_mapped (hc : Consecutive L.pos L.len) {d0 : DataMem} (hinv : AppendInv k L d0)
    {m0 : MachineData} {S : Nat} (hJ : ∀ p, scratchRet m0 S p → ¬ L.J k p) {s t' j : Nat}
    {d : DataMem} (hm : MemAt m0 S (doneTo k L s t' j d0) d) {t : Nat} (ht : t < L.n) :
    Mapped d (L.src t) (k.size * L.len t) := fun b hb ↦ by
  rw [reads_eq hc hinv hJ hm _ (.inr ⟨t, ht, .inl (by
    simp only [InRange]
    rw [toNat_add_ofNat_sub _ (by have := hinv.srcFit t ht; omega)]
    exact hb)⟩)]
  exact hinv.srcMapped t ht b hb

/-! ## The loops -/

/-- **The claim's loops**: from task `t`'s head, the tasks to `stop`, from the contracts of the
head (to the row loop, or to the loop's end for an empty task), of a row step and of the loop's
end (the next task's head, or `Done` past the last). -/
theorem claim_loop [Host] {Outer : Nat → MachineState → Prop}
    {Inner : Nat → Nat → MachineState → Prop} {Next : Nat → MachineState → Prop}
    {Done : MachineState → Prop} {len : Nat → Nat} {s stop : Nat}
    (head : ∀ t, s ≤ t → t < stop → ∀ st, Outer t st → Eventually (step1 Host.exe)
      (fun st' ↦ if len t = 0 then Next t st' else Inner t 0 st') st)
    (row : ∀ t j, s ≤ t → t < stop → j < len t → ∀ st, Inner t j st → Eventually (step1 Host.exe)
      (fun st' ↦ if j + 1 = len t then Next t st' else Inner t (j + 1) st') st)
    (next : ∀ t, s ≤ t → t < stop → ∀ st, Next t st → Eventually (step1 Host.exe)
      (fun st' ↦ if t + 1 = stop then Done st' else Outer (t + 1) st') st) :
    ∀ t, s ≤ t → t < stop → ∀ st, Outer t st → Eventually (step1 Host.exe) Done st := by
  have rows : ∀ t, s ≤ t → t < stop → ∀ r j, j + r = len t → 0 < r → ∀ st, Inner t j st →
      Eventually (step1 Host.exe) (Next t) st := by
    intro t hs ht r
    induction r with
    | zero => intro _ _ h; omega
    | succ r ih =>
      intro j hj _ st h
      refine Eventually.bind (row t j hs ht (by omega) st h) fun st' h' ↦ ?_
      by_cases e : j + 1 = len t
      · rw [ite_eq_left e] at h'
        exact .done _ h'
      · rw [ite_eq_right e] at h'
        exact ih (j + 1) (by omega) (by omega) st' h'
  have task : ∀ t, s ≤ t → t < stop → ∀ st, Outer t st → Eventually (step1 Host.exe) (Next t) st :=
    fun t hs ht st h ↦ Eventually.bind (head t hs ht st h) fun st' h' ↦ by
      by_cases e : len t = 0
      · rw [ite_eq_left e] at h'
        exact .done _ h'
      · rw [ite_eq_right e] at h'
        exact rows t hs ht (len t) 0 (by omega) (by omega) st' h'
  intro t hs ht
  induction h : stop - t generalizing t with
  | zero => omega
  | succ r ih =>
    intro st hst
    refine Eventually.bind (task t hs ht st hst) fun st1 h1 ↦
      Eventually.bind (next t hs ht st1 h1) fun st2 h2 ↦ ?_
    by_cases e : t + 1 = stop
    · rw [ite_eq_left e] at h2
      exact .done _ h2
    · rw [ite_eq_right e] at h2
      exact ih (t + 1) (by omega) (by omega) (by omega) st2 h2

/-! ## A row's bytes -/

/-- An environment's load of `n` bytes is the runtime's little-endian `wordOf` of them. -/
theorem load_eq_wordOf' [Kraken.Labels] (env : Env) (r off n : Nat) :
    env.load r off n =
      BitVec.ofNat 64 (wordOf env.mem0 (env.base r + BitVec.ofNat 64 off) n) := by
  have ha : ∀ i, env.base r + BitVec.ofNat 64 (off + i) =
      env.base r + BitVec.ofNat 64 off + BitVec.ofNat 64 i := fun i ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [Env.load, ofBytes_natCast, ProverX64V3Clmul.Pool.natOfBytes_map_range,
    BitVec.ofInt_natCast, wordOf]
  simp only [ha]

theorem wordOf_lt' (d : DataMem) (a : BitVec 64) (n : Nat) : wordOf d a n < 256 ^ n := by
  have h := natOfBytes_lt ((List.range n).map fun i ↦ (d.get? (a + BitVec.ofNat 64 i)).getD 0)
  rw [ProverX64V3Clmul.Pool.natOfBytes_map_range, List.length_map, List.length_range,
    Nat.pow_mul] at h
  exact h

/-- The `u32` sum's bytes. -/
theorem byteOf_add32 (a b i : Nat) :
    byteOf (BinOp.apply .add .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) i =
      u32Byte ((a + b) % 2 ^ 32) i := by
  have h : (BinOp.apply .add .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)).toNat =
      (a + b) % 2 ^ 32 := by
    simp only [BinOp.apply, ext, low, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat,
      Width.bits]
    omega
  rw [byteOf, h, u32Byte, Nat.pow_mul]

/-- **A row's bytes after its writes**: with region 4 the row and region 0 its source, writes
that pass `rowOk` leave in the row the source's bytes and, in `bytecode_read`, the `u32` sum of
the source's and region 2's. -/
theorem row_bytes [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    (hok : rowOk k S.mem = true) {row : BitVec 64} (h4 : env.regions[4]? = some (row, k.size))
    {bytes : Nat → UInt8}
    (hsrc : ∀ b < k.size, ¬ (k.brOff ≤ b ∧ b < k.brOff + 4) →
      bytes b = (env.mem0.get? (env.base 0 + BitVec.ofNat 64 b)).getD 0)
    (hsum : ∀ i < 4, bytes (k.brOff + i) = u32Byte ((wordOf env.mem0
      (env.base 0 + BitVec.ofNat 64 k.brOff) 4 + wordOf env.mem0 (env.base 2 + BitVec.ofNat 64 0) 4)
        % 2 ^ 32) i) :
    ∀ b < k.size, m.dmem.get? (row + BitVec.ofNat 64 b) = some (bytes b) := by
  intro b hb
  have hok' : byteOk k S.mem b = true :=
    List.all_eq_true.mp hok b (List.mem_range.mpr hb)
  rw [hm.mem 4 row k.size h4 b hb, memByte]
  unfold byteOk at hok'
  split at hok'
  · rename_i v t hf
    rw [hf, Option.some.injEq]
    split at hok'
    · rename_i hbr
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok'
      obtain ⟨hv, rfl⟩ := hok'
      rw [show b = k.brOff + (b - k.brOff) by omega, hsum _ (by omega),
        show k.brOff + (b - k.brOff) - k.brOff = b - k.brOff by omega]
      rcases hv with rfl | rfl
      · simp only [sumS, Sym.eval, load_eq_wordOf']
        exact byteOf_add32 _ _ _
      · simp only [Sym.eval, load_eq_wordOf']
        rw [byteOf_add32, Nat.add_comm]
    · rename_i hbr
      split at hok'
      · rename_i o n
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok'
        obtain ⟨⟨ho, ht⟩, hn⟩ := hok'
        rw [Sym.eval, byteOf_load ht hn, ho, hsrc b hb hbr]
      · cases hok'
  · cases hok'

/-- **A row added to the claim's memory**: where the row holds its bytes and the rest of memory
outside the scratch stack is as before, the invariant gains the row. -/
theorem memAt_row {m0 : MachineData} {S : Nat} {X d d' : DataMem} {e : Nat}
    (hm : MemAt m0 S X d)
    (hrow : ∀ b < k.size, d'.get? (rowAddr k L.chunkPtr e + BitVec.ofNat 64 b) = some (L.bytes e b))
    (hout : ∀ p, ¬ rowReg k L.chunkPtr e p → ¬ scratch m0 S p → d'.get? p = d.get? p) :
    MemAt m0 S (rowWrite k L.chunkPtr L.bytes e X) d' := fun p hp ↦ by
  rw [get?_rowWrite]
  split
  · rename_i hr
    have e1 : rowAddr k L.chunkPtr e + BitVec.ofNat 64 (p - rowAddr k L.chunkPtr e).toNat = p := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    have := hrow _ hr
    rwa [e1] at this
  · rename_i hr
    rw [hout p hr hp, hm p hp]

/-! ## Blocks' environments -/

theorem mapped_sub' {d : DataMem} {p : BitVec 64} {N a n : Nat} (h : Mapped d p N)
    (hn : a + n ≤ N) : Mapped d (p + BitVec.ofNat 64 a) n := fun i hi ↦ by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h (a + i) (by omega)

theorem mapped_append {d : DataMem} {a : BitVec 64} {n n' : Nat} (h : Mapped d a n)
    (h' : Mapped d (a + BitVec.ofNat 64 n) n') : Mapped d a (n + n') := fun i hi ↦ by
  rcases Nat.lt_or_ge i n with hi' | hi'
  · exact h i hi'
  · have := h' (i - n) (by omega)
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show n + (i - n) = i by omega] at this

theorem mapped16 {d : DataMem} {a : BitVec 64} (h0 : Mapped d a 8) (h1 : Mapped d (a + 8#64) 8) :
    Mapped d a 16 :=
  mapped_append (n' := 8) h0 h1

theorem mapped32 {d : DataMem} {a : BitVec 64} (h0 : Mapped d a 8) (h1 : Mapped d (a + 8#64) 8)
    (h2 : Mapped d (a + 16#64) 8) (h3 : Mapped d (a + 24#64) 8) : Mapped d a 32 :=
  mapped_append (n' := 16) (mapped16 h0 h1)
    (mapped16 h2 (by rw [BitVec.add_assoc]; exact h3))

/-- Two runs of bytes that do not wrap and share no byte are apart. -/
theorem apart_of_not_inRange {a b : BitVec 64} {n n' : Nat} (hn : 0 < n) (hn' : 0 < n')
    (h : ∀ i < n', ¬ InRange a n (b + BitVec.ofNat 64 i)) : Apart a n b n' := by
  unfold Apart
  have := a.isLt
  have := b.isLt
  refine Classical.byContradiction fun hc ↦ ?_
  let i := if a.toNat ≤ b.toNat then 0 else a.toNat - b.toNat
  have hi : i < n' := by simp only [i]; split <;> omega
  refine h i hi ?_
  simp only [InRange]
  rw [BitVec.toNat_sub, toNat_add_ofNat _ _ (by simp only [i]; split <;> omega)]
  simp only [i]
  split <;> omega

/-- A load of `n` bytes is the word there. -/
theorem eval_load [Kraken.Labels] {env : Env} {r off n v : Nat}
    (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 off) n v) :
    env.load r off n = BitVec.ofNat 64 v := by
  rw [load_eq_wordOf', h.2]

/-- A word that a write leaves, little-endian. -/
theorem wordAt_of_bytesAt {d : DataMem} {a x : BitVec 64}
    (h : BytesAt d a ((List.range 8).map (Sym.byteOf x))) : WordAt d a 8 x.toNat := by
  refine wordAt_of_digits x.isLt fun i hi ↦ ?_
  have := h i (by simp; exact hi)
  rw [this, List.getElem_map, List.getElem_range, Sym.byteOf, Nat.pow_mul]

theorem ofNat_toNat' (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- A row's index in its chunk, as the trampolines compute it: the low 32 bits masked. -/
theorem and32_eval {e : Nat} (he : e < 2 ^ 64) :
    BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 e)) (BitVec.ofNat 64 16383) =
      BitVec.ofNat 64 (e % 16384) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, UnOp.apply, ext, low, BitVec.toNat_setWidth, BitVec.toNat_and,
    BitVec.toNat_ofNat, Width.bits]
  rw [Nat.mod_eq_of_lt he, show 16383 % 2 ^ 64 % 2 ^ 32 = 2 ^ 14 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

/-! ### The executor's operations on literal values -/

theorem add_apply (a b : BitVec 64) : BinOp.apply .add .W64 a b = a + b := by
  simp only [BinOp.apply, low_W64, ext_W64]

theorem add_ofNat_apply (a b : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a + b) := by
  rw [add_apply, BitVec.ofNat_add]

theorem mul_apply (a b : Nat) :
    BinOp.apply .mul .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a * b) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, ← Nat.mul_mod]

theorem shl_apply (a c : Nat) (hc : c < 64) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 c) = BitVec.ofNat 64 (2 ^ c * a) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 c) = c by
    simp only [shiftCount, shiftMask, low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_mul_mod, Nat.mul_comm]

theorem shr_apply {a : Nat} (ha : a < 2 ^ 64) (c : Nat) (hc : c < 64) :
    BinOp.apply .shr .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 c) = BitVec.ofNat 64 (a / 2 ^ c) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 c) = c by
    simp only [shiftCount, shiftMask, low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega]
  apply BitVec.eq_of_toNat_eq
  show (BitVec.ofNat 64 a >>> c).toNat = (BitVec.ofNat 64 (a / 2 ^ c)).toNat
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)]

theorem shl32_4_apply {a : Nat} (ha : a < 2 ^ 28) :
    BinOp.apply .shl .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * a) := by
  have hs : shiftCount .W32 (BitVec.ofNat 64 4) = 4 := rfl
  simp only [BinOp.apply, hs]
  apply BitVec.eq_of_toNat_eq
  simp only [ext, low, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Width.bits]
  omega

theorem ult_apply {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .ult .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Width.bits]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  omega

theorem eq_apply {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a = b) := by
  simp only [CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    exact this
  · intro h
    rw [h]

/-- `eq` of two nonzero values up to `2 ^ 64`: an end pointer may be `2 ^ 64`. -/
theorem eq_apply_le {a b : Nat} (ha0 : 0 < a) (hb0 : 0 < b) (ha : a ≤ 2 ^ 64) (hb : b ≤ 2 ^ 64) :
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a = b) := by
  simp only [CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at this
    omega
  · intro h
    rw [h]

theorem add_ofInt_zero (x : BitVec 64) : x + BitVec.ofInt 64 0 = x := by
  rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]

theorem add_ofInt_neg8 (x : BitVec 64) : x + 8#64 + BitVec.ofInt 64 (-8) = x := by
  rw [BitVec.add_assoc, show 8#64 + BitVec.ofInt 64 (-8) = 0#64 by decide, BitVec.add_zero]

theorem add_ofNat_zero (x : BitVec 64) : x + BitVec.ofNat 64 0 = x := BitVec.add_zero x

theorem lt_of_wordAt {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) : v < 2 ^ 64 := by
  rw [← h.2]
  exact wordOf_lt' d a 8

/-! ### The frame -/

theorem stackOk_le {m : MachineData} {S F : Nat} (hs : StackOk m S) (hle : F ≤ S) : StackOk m F := by
  obtain ⟨h1, h2, h3⟩ := hs
  refine ⟨by omega, h2, fun i hi ↦ ?_⟩
  have := h3 (S - F + i) (by omega)
  rwa [show rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - F + i) =
    rspOf m - BitVec.ofNat 64 F + BitVec.ofNat 64 i by bv_omega] at this

/-- The frame's `F` bytes are in the scratch stack. -/
theorem scratch_of_frame {m : MachineData} {S F : Nat} (hs : StackOk m S) (hle : F ≤ S)
    {q : BitVec 64} (h : InRange (stackBelow m F) F q) : scratch m S q := by
  have h1 := hs.1
  have := (rspOf m).isLt
  unfold scratch stackBelow InRange at *
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at h ⊢
  omega

/-- The frame's `F` bytes and the return address are in the scratch stack and the return
address. -/
theorem scratchRet_of_frame {m : MachineData} {S F : Nat} (hs : StackOk m S) (hle : F ≤ S)
    {q : BitVec 64} (h : InRange (stackBelow m F) (F + 8) q) : scratchRet m S q := by
  have h1 := hs.1
  have := (rspOf m).isLt
  unfold scratchRet stackBelow InRange at *
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at h ⊢
  omega

/-- The return address: in the scratch stack's `S + 8` bytes, past its `S`. -/
theorem ret_scratchRet {m : MachineData} {S : Nat} (hs : StackOk m S) {j : Nat} (hj : j < 8) :
    scratchRet m S (rspOf m + BitVec.ofNat 64 j) ∧ ¬ scratch m S (rspOf m + BitVec.ofNat 64 j) := by
  have h1 := hs.1
  have h2 := hs.2.1
  have e : (rspOf m + BitVec.ofNat 64 j - (rspOf m - BitVec.ofNat 64 S)).toNat = S + j := by
    rw [show rspOf m + BitVec.ofNat 64 j - (rspOf m - BitVec.ofNat 64 S) =
      BitVec.ofNat 64 (S + j) by bv_omega]
    simp only [BitVec.toNat_ofNat]
    omega
  unfold scratchRet scratch InRange
  rw [e]
  omega

/-- A byte of the frame's `F` bytes is apart from every row, its stack apart from the job's
bytes. -/
theorem offRows_of_scratch {k : RowKind} {L : AppendLayout} {m : MachineData} {S : Nat}
    (hJ : ∀ p, scratchRet m S p → ¬ L.J k p) {q : BitVec 64} (h : scratch m S q) :
    OffRows k L q := fun i h0 hi hr ↦ hJ q (scratchRet_of_scratch h) (.inr ⟨i, h0, hi, hr⟩)

/-- The writes of a block's state are in the regions `rs`, within them. -/
@[expose] def writesIn (rs : List Nat) (S : SState) : Bool :=
  S.mem.all fun w ↦ rs.contains w.r &&
    match S.regions[w.r]? with
    | some n => decide (w.off + w.n ≤ n)
    | none => false

/-- **What a block writes**: a byte that a write covers is in one of the regions the writes go
to. -/
theorem written_in [Kraken.Labels] {env : Env} {S : SState} {m : MachineData}
    (hm : Match env S m) {rs : List Nat} (hw : writesIn rs S = true) {p : BitVec 64}
    (h : Written env S p) : ∃ r ∈ rs, ∃ b sz, env.regions[r]? = some (b, sz) ∧ InRange b sz p := by
  obtain ⟨w, hwm, b, sz, hb, h1, h2⟩ := h
  have hw' := List.all_eq_true.mp hw w hwm
  simp only [Bool.and_eq_true, List.contains_iff_mem] at hw'
  obtain ⟨hr, hn⟩ := hw'
  split at hn
  · rename_i n hs
    obtain ⟨b', hb'⟩ := hm.regions w.r n hs
    rw [hb] at hb'
    cases hb'
    simp only [decide_eq_true_eq] at hn
    refine ⟨w.r, hr, b, sz, hb, ?_⟩
    simp only [InRange]
    rw [BitVec.toNat_sub]
    omega
  · cases hn

/-! ## A row step -/

theorem _root_.ProverAsm.Runtime.RowKind.size_pos (k : RowKind) : 0 < k.size := by cases k <;> decide

theorem apart_symm {a b : BitVec 64} {n n' : Nat} (h : Apart a n b n') : Apart b n' a n := by
  unfold Apart at *
  omega

/-- **What a row step reads is what the trampoline reads**: its first four regions. -/
theorem rowRegs_reads {d0 : DataMem} (hinv : AppendInv k L d0) {t j pc : Nat} (ht : t < L.n)
    (hj : j < L.len t) (hlt : pc < L.m t) (hcf : (L.pos t + j) / 16384 < L.chunks) :
    ∀ y ∈ (rowRegs k L t j pc).take 4, ∀ i < y.2, L.Reads k (y.1 + BitVec.ofNat 64 i) := by
  intro y hy i hi
  simp only [rowRegs, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil,
    or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl
  · exact AppendLayout.reads_src ht hj hi (hinv.srcFit t ht)
  · rcases Nat.lt_or_ge i 8 with h8 | h8
    · exact AppendLayout.reads_word (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) h8
    · rw [show L.dv + 8#64 + BitVec.ofNat 64 i = L.dv + 16#64 + BitVec.ofNat 64 (i - 8) by
        rw [BitVec.add_assoc, BitVec.add_assoc]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega]
      exact AppendLayout.reads_word (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (by omega)
  · exact AppendLayout.reads_offs ht hlt hi (hinv.offsFit t ht)
  · exact AppendLayout.reads_word
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, hcf, rfl⟩)))))))) hi

/-- **A row step's regions are the job's bytes.** -/
theorem rowRegs_J {d0 : DataMem} (hinv : AppendInv k L d0) {t j pc : Nat} (ht : t < L.n)
    (hj : j < L.len t) (hlt : pc < L.m t) (he0 : L.pos 0 ≤ L.pos t + j)
    (he : L.pos t + j < L.pos L.n) (hcf : (L.pos t + j) / 16384 < L.chunks) :
    ∀ y ∈ rowRegs k L t j pc, ∀ i < y.2, L.J k (y.1 + BitVec.ofNat 64 i) := by
  intro y hy i hi
  have h4 : y ∈ (rowRegs k L t j pc).take 4 ∨ y = (rowAddr k L.chunkPtr (L.pos t + j), k.size) := by
    simp only [rowRegs, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil,
      or_false] at hy ⊢
    rcases hy with h | h | h | h | h <;> simp [h]
  rcases h4 with h4 | rfl
  · exact .inl (rowRegs_reads hinv ht hj hlt hcf y h4 i hi)
  · exact .inr ⟨_, he0, he, rowReg_add hi⟩

/-- A row step's regions are not empty. -/
theorem rowRegs_pos {t j pc : Nat} : ∀ y ∈ rowRegs k L t j pc, 0 < y.2 := by
  intro y hy
  simp only [rowRegs, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl
  · exact k.size_pos
  · exact Nat.succ_pos _
  · exact Nat.succ_pos _
  · exact Nat.succ_pos _
  · exact k.size_pos

/-- **The row is apart from what its step reads.** -/
theorem row_aparts {d0 : DataMem} (hinv : AppendInv k L d0) {t j pc : Nat} (ht : t < L.n)
    (hj : j < L.len t) (hlt : pc < L.m t) (he0 : L.pos 0 ≤ L.pos t + j)
    (he : L.pos t + j < L.pos L.n) (hcf : (L.pos t + j) / 16384 < L.chunks) :
    ∀ y ∈ (rowRegs k L t j pc).take 4,
      Apart (rowAddr k L.chunkPtr (L.pos t + j)) k.size y.1 y.2 := fun y hy ↦
  apart_of_not_inRange k.size_pos (rowRegs_pos y (List.mem_of_mem_take hy)) fun i hi hin ↦
    hinv.apart _ (rowRegs_reads hinv ht hj hlt hcf y hy i hi) _ he0 he hin

/-- The spill slot's address, 56 below an entry RSP that is `8` modulo `16`, is 16-aligned. -/
theorem slot_aligned {m : MachineData} (h56 : 56 ≤ (rspOf m).toNat)
    (ha : (rspOf m).toNat % 16 = 8) :
    (BinOp.apply .and .W64 (stackBelow m 56) (BitVec.ofNat 64 15)).toNat = 0 := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [ProverX64V3Clmul.Calib.stackBelow_toNat h56, show 15 % 2 ^ 64 = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- **A row step's regions are mapped and do not wrap**, in the loop's memory. -/
theorem rowRegs_ok (hc : Consecutive L.pos L.len) {d0 : DataMem} (hinv : AppendInv k L d0)
    {m0 : MachineData} {S : Nat} (hJ : ∀ p, scratchRet m0 S p → ¬ L.J k p) {s t j : Nat}
    {d : DataMem} (hm : MemAt m0 S (doneTo k L s t j d0) d) (ht : t < L.n) (hj : j < L.len t)
    {pc off : Nat} (hoffw : WordAt d (L.offs t + BitVec.ofNat 64 (4 * pc)) 4 off)
    (hlt : pc < L.m t) (he0 : L.pos 0 ≤ L.pos t + j) (he : L.pos t + j < L.pos L.n)
    (hcf : (L.pos t + j) / 16384 < L.chunks) :
    ∀ y ∈ rowRegs k L t j pc, Mapped d y.1 y.2 ∧ NoWrap y.1 y.2 := by
  have hd := envAt_of_memAt hc hinv hJ hm
  have hf := hinv.fits
  have hsj : k.size * j + k.size ≤ k.size * L.len t := by
    have := Nat.mul_le_mul_left k.size (show j + 1 ≤ L.len t by omega)
    rwa [Nat.mul_succ] at this
  have hsrc := hf.src t ht
  have hk := k.size_pos
  unfold NoWrap at hsrc
  have hoffNW := hf.offs t ht
  unfold NoWrap at hoffNW
  intro y hy
  simp only [rowRegs, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl
  · refine ⟨mapped_sub' (src_mapped hc hinv hJ hm ht) hsj, ?_⟩
    unfold NoWrap AppendLayout.srcRow
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  · exact ⟨mapped16 hd.dstBuf.1 (by rw [BitVec.add_assoc]; exact hd.dstLen.1), hf.dv⟩
  · refine ⟨hoffw.1, ?_⟩
    unfold NoWrap
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  · exact ⟨(hd.chunk _ hcf).1, hf.dp _ hcf⟩
  · exact ⟨rows_mapped hinv hJ hm he0 he, hf.rows _ he0 he⟩

/-- **A row step's environment is well formed**: its regions mapped and not wrapping, the row
apart from the four it reads, and an extra region (the stack's spill slot) apart from them all. -/
theorem rowEnv_wf {m : MachineData} {t j pc : Nat}
    (hok : ∀ y ∈ rowRegs k L t j pc, Mapped m.dmem y.1 y.2 ∧ NoWrap y.1 y.2)
    (hap : ∀ y ∈ (rowRegs k L t j pc).take 4,
      Apart (rowAddr k L.chunkPtr (L.pos t + j)) k.size y.1 y.2)
    {extra : List (BitVec 64 × Nat)}
    (hx : extra = [] ∨ ∃ x, extra = [x] ∧ Mapped m.dmem x.1 x.2 ∧ NoWrap x.1 x.2 ∧
      ∀ y ∈ rowRegs k L t j pc, Apart x.1 x.2 y.1 y.2) :
    (rowEnv k L m t j pc extra).WFRo := by
  have hall : ∀ y ∈ rowRegs k L t j pc ++ extra, Mapped m.dmem y.1 y.2 ∧ NoWrap y.1 y.2 := by
    intro y hy
    rcases List.mem_append.mp hy with h | h
    · exact hok y h
    · rcases hx with rfl | ⟨x, rfl, hxm, hxn, -⟩
      · cases h
      · rw [List.mem_singleton] at h
        subst h
        exact ⟨hxm, hxn⟩
  have hlen : (rowRegs k L t j pc).length = 5 := rfl
  refine ⟨fun r b n h ↦ (hall _ (List.mem_of_getElem? h)).2,
    fun r b n h ↦ (hall _ (List.mem_of_getElem? h)).1, ?_⟩
  intro r r' b b' n n' hr hne h1 h2
  change (rowRegs k L t j pc ++ extra)[r]? = some (b, n) at h1
  change (rowRegs k L t j pc ++ extra)[r']? = some (b', n') at h2
  change r ∉ [0, 1, 2, 3] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  -- A region before the extra one is in `rowRegs`, one of the first four read.
  have hin : ∀ {i : Nat} {y : BitVec 64 × Nat}, i < 5 → (rowRegs k L t j pc ++ extra)[i]? = some y →
      y ∈ rowRegs k L t j pc ∧ (i < 4 → y ∈ (rowRegs k L t j pc).take 4) := fun hi h ↦ by
    rw [List.getElem?_append_left (by rw [hlen]; exact hi)] at h
    refine ⟨List.mem_of_getElem? h, fun h4 ↦ ?_⟩
    rw [← List.getElem?_take_of_lt h4] at h
    exact List.mem_of_getElem? h
  have hext : ∀ {i : Nat} {y : BitVec 64 × Nat}, 5 ≤ i → (rowRegs k L t j pc ++ extra)[i]? = some y →
      i = 5 ∧ ∃ x, extra = [x] ∧ y = x := by
    intro i y hi h
    rw [List.getElem?_append_right (by rw [hlen]; exact hi), hlen] at h
    rcases hx with rfl | ⟨x, rfl, -⟩
    · simp at h
    · have : i - 5 = 0 := by
        have := (List.getElem?_eq_some_iff.mp h).1
        simp only [List.length_singleton] at this
        omega
      rw [this] at h
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      exact ⟨by omega, x, rfl, h.symm⟩
  by_cases h5 : r < 5
  · have hr4 : r = 4 := by omega
    subst hr4
    have hrow : (b, n) = (rowAddr k L.chunkPtr (L.pos t + j), k.size) := by
      rw [List.getElem?_append_left (by rw [hlen]; decide)] at h1
      exact (Option.some.inj h1).symm
    simp only [Prod.mk.injEq] at hrow
    obtain ⟨rfl, rfl⟩ := hrow
    by_cases h5' : r' < 5
    · exact hap _ ((hin h5' h2).2 (by omega))
    · obtain ⟨-, x, rfl, rfl⟩ := hext (by omega) h2
      rcases hx with h | ⟨x', hx', -, -, hxa⟩
      · cases h
      · simp only [List.cons.injEq, and_true] at hx'
        subst hx'
        exact apart_symm (hxa (rowAddr k L.chunkPtr (L.pos t + j), k.size) (by simp [rowRegs]))
  · obtain ⟨rfl, x, rfl, rfl⟩ := hext (by omega) h1
    rcases hx with h | ⟨x', hx', -, -, hxa⟩
    · cases h
    · simp only [List.cons.injEq, and_true] at hx'
      subst hx'
      by_cases h5' : r' < 5
      · exact hxa _ (hin h5' h2).1
      · exact absurd (hext (by omega) h2).1 hne.symm

/-- **A row step's writes**: where its environment's memory is the loop's, the writes pass `rowOk`
in the row and go elsewhere only into regions in the scratch stack, the loop's memory gains the
row. -/
theorem row_post [Kraken.Labels] {m0 : MachineData} {S s t j pc : Nat} {m m' : MachineData}
    {extra : List (BitVec 64 × Nat)} {S' : SState}
    (hm' : Match (rowEnv k L m t j pc extra) S' m') (hwf : (rowEnv k L m t j pc extra).WFRo)
    (he : L.pos t + j < L.pos L.n) (hm : MemAt m0 S (doneTo k L s t j m0.dmem) m.dmem)
    (hok : rowOk k S'.mem = true) {rs : List Nat} (hwi : writesIn rs S' = true)
    (hrs : ∀ r ∈ rs, r ≠ 4 → ∀ b sz, (rowRegs k L t j pc ++ extra)[r]? = some (b, sz) →
      ∀ q, InRange b sz q → scratch m0 S q)
    {br off : Nat} (hbrw : WordAt m.dmem (L.srcRow k t j + BitVec.ofNat 64 k.brOff) 4 br)
    (hoffw : WordAt m.dmem (L.offs t + BitVec.ofNat 64 (4 * pc)) 4 off)
    (hbytes : ∀ b < k.size, L.bytes (L.pos t + j) b =
      if k.brOff ≤ b ∧ b < k.brOff + 4 then u32Byte ((br + off) % 2 ^ 32) (b - k.brOff)
      else (m.dmem.get? (L.srcRow k t j + BitVec.ofNat 64 b)).getD 0) :
    MemAt m0 S (doneTo k L s t (j + 1) m0.dmem) m'.dmem := by
  have hw2 : wordOf (rowEnv k L m t j pc extra).mem0
      ((rowEnv k L m t j pc extra).base 2 + BitVec.ofNat 64 0) 4 = off := by
    rw [add_ofNat_zero]; exact hoffw.2
  have hrow := row_bytes (k := k) hm' hok (row := rowAddr k L.chunkPtr (L.pos t + j)) rfl
    (bytes := L.bytes (L.pos t + j)) (fun b hb hn ↦ by rw [hbytes b hb, ite_eq_right hn]; rfl)
    (fun i hi ↦ by
      rw [hbytes _ (by have := k.brOff_add; omega),
        ite_eq_left ⟨Nat.le_add_right _ _, by omega⟩, Nat.add_sub_cancel_left]
      exact congrArg (u32Byte · i) (by rw [← hbrw.2, ← hw2]; rfl))
  rw [doneTo_succ he]
  refine memAt_row hm hrow fun q hq hs ↦ hm'.get?_mem0_ro hwf fun hw ↦ ?_
  obtain ⟨r, hr, b, sz, hb, hin⟩ := written_in hm' hwi hw
  by_cases h4 : r = 4
  · subst h4
    change (rowRegs k L t j pc ++ extra)[4]? = some (b, sz) at hb
    rw [List.getElem?_append_left (by rw [show (rowRegs k L t j pc).length = 5 from rfl]; decide)]
      at hb
    simp only [rowRegs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact hq hin
  · exact hs (hrs r hr h4 b sz hb q hin)

/-- **What a row step loads** from the chunk addresses. -/
theorem rowEnv_loads [Kraken.Labels] {m : MachineData} (hd : AppendEnvAt k L m.dmem) {t j pc : Nat}
    {extra : List (BitVec 64 × Nat)} (hcf : (L.pos t + j) / 16384 < L.chunks) :
    (rowEnv k L m t j pc extra).load 1 0 8 = L.dp ∧
      (rowEnv k L m t j pc extra).load 1 8 8 = BitVec.ofNat 64 L.chunks ∧
      (rowEnv k L m t j pc extra).load 3 0 8 = L.chunkPtr ((L.pos t + j) / 16384) := by
  refine ⟨?_, eval_load (by
    show WordAt m.dmem (L.dv + 8#64 + 8#64) 8 _
    rw [BitVec.add_assoc]; exact hd.dstLen), ?_⟩
  · rw [eval_load (v := L.dp.toNat) (by
      show WordAt m.dmem (L.dv + 8#64 + BitVec.ofNat 64 0) 8 _
      rw [add_ofNat_zero]; exact hd.dstBuf), ofNat_toNat']
  · rw [eval_load (v := (L.chunkPtr _).toNat) (by
      show WordAt m.dmem (L.dp + BitVec.ofNat 64 (8 * ((L.pos t + j) / 16384)) +
        BitVec.ofNat 64 0) 8 _
      rw [add_ofNat_zero]; exact hd.chunk _ hcf), ofNat_toNat']

/-- A byte that no region a block writes holds keeps its value. -/
theorem get?_of_unwritten [Kraken.Labels] {env : Env} {S' : SState} {m' : MachineData}
    (hm' : Match env S' m') (hwf : env.WFRo) {rs : List Nat} (hwi : writesIn rs S' = true)
    {q : BitVec 64} (hq : ∀ r ∈ rs, ∀ b sz, env.regions[r]? = some (b, sz) → ¬ InRange b sz q) :
    m'.dmem.get? q = env.mem0.get? q :=
  hm'.get?_mem0_ro hwf fun hw ↦ by
    obtain ⟨r, hr, b, sz, hb, hin⟩ := written_in hm' hwi hw
    exact hq r hr b sz hb hin

/-! ## The runtime's state -/

/-- **A claim that writes only the job's bytes `J` and its stack keeps the runtime's state**, the
job's bytes and its stack off it: `RtStep` to the same state and lines. -/
theorem rtStep_of_sameOutside [Kraken.Labels] {rt : Runtime} {σ : RtState} {T : Nat}
    {tbs : Nat → BitVec 64} {off : Nat} {lines : Nat → BitVec 64 × Nat} {J : BitVec 64 → Prop}
    {m m' : MachineData} {S : Nat} (hrt : RtAt rt σ m.dmem)
    (htls : TlsScratch σ T tbs off lines m.dmem)
    (hoff : ∀ p, J p ∨ scratchRet m S p → OffRt σ T tbs off lines p) (hsv : Saved m m')
    (hW : SameOutside m.dmem m'.dmem (fun p ↦ J p ∨ scratchRet m S p)) :
    RtStep rt T tbs off σ lines σ lines m m' := by
  have hin1 : ∀ x : BitVec 64, InRange x 1 x := fun x ↦ by simp [InRange]
  refine ⟨⟨rt.inv_frame σ _ _ hrt.1 fun p hp ↦ hW p fun h ↦ (hoff p h).1 hp,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hrt.2.1 hsv.2,
    ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hrt.2.2 hW
      fun l hl i hi h ↦ (hoff _ h).2.1 l hl i hi (hin1 _)⟩,
    fun i hi ↦ ⟨ScratchAt.of_sameOutside (htls i hi).1 hsv.2 hW fun j hj _ h ↦ (hoff _ h).2.2 i hi
      (Or.inl (by
        rw [InRange, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
        simp only [scratchCellBytes] at hj ⊢
        omega)), (htls i hi).2.1, (htls i hi).2.2.1, (htls i hi).2.2.2.1, (htls i hi).2.2.2.2.1,
      fun p hp ↦ ((htls i hi).2.2.2.2.2.1 p hp).imp_left (hsv.2 p), (htls i hi).2.2.2.2.2.2⟩,
    fun i hi _ hp ↦ Or.inr (Or.inr ⟨i, hi, hp⟩), fun b hb _ ↦ hb, fun p hp ↦ Or.inl hp,
    fun _ hb hn ↦ absurd hb hn, rfl, rfl⟩

end

end ProverX64V3Clmul.Trace
