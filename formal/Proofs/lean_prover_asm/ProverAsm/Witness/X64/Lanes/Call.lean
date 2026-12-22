module

public import ProverAsm.Witness.X64.Lanes.Transpose
public import ProverAsm.Witness.X64.Lanes.Commit
public import ProverAsm.Witness.X64.Lanes.LoopWalks
public import Elf.X64.Got
import Mathlib.Tactic.Ring

/-!
# The `lanes` closure's call: its arguments, its frame and what it may change

A call of `run`'s `lanes` closure (`LanesPre`), its arguments and its entry state bundled (`Call`):

- `Call.F`: the frame, RSP after the prologue's pushes, `andq $-32` and `subq $1248`: 32-aligned,
  `1304` or `1320` bytes below the entry's RSP (`Call.Ok.F_facts`);
- `Call.Ok`: `LanesPre`'s facts by name (`Call.ok_of_pre`);
- `Call.Changes`: what the closure may change, the destination runs and the scratch stack; the
  state, the column's and the block index's words, the constants, `memcpy`'s GOT slot and the
  return address are not among them (`Call.Ok.notChanges_*`);
- `Call.RunOk d l w`: the destination run of lane `l` and word `w` in `d` holds the transpose of
  the state's rows, as `LanesPost` says; runs are apart (`Call.Ok.runs_apart`).
-/

namespace ProverAsm.Witness.X64.Lanes

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness (wordOf_eq_ofBytes)

@[expose] public section

/-- **A call of the closure**: the entry state, `memcpy`'s scratch budget `S'` and the arguments. -/
structure Call where
  m0 : MachineData
  S' : Nat
  cp : BitVec 64
  gp : BitVec 64
  col : BitVec 64
  st : BitVec 64
  n : Nat
  g : Nat
  mm : Nat

namespace Call

variable (c : Call)

/-- The closure's scratch stack. -/
def S : Nat := c.S' + 1328

/-- RSP at the entry. -/
def rsp0 : BitVec 64 := rspOf c.m0

/-- **The frame**: RSP after the pushes, `andq $-32` and `subq $1248`. -/
def F : BitVec 64 := ((c.rsp0 - 48#64) &&& BitVec.ofNat 64 M32) - 1248#64

/-- The column's slot of lane `l`. -/
def s (l : Nat) : Nat := 25 * c.mm + l

/-- The column's size in bytes. -/
def colSize : Nat := 8 * (25 * (c.mm + 1) * c.n)

/-- The destination run of lane `l` and word `w`. -/
def D (l w : Nat) : BitVec 64 := lanesDst c.col c.n c.g c.mm l w 0

section
variable [Kraken.Labels]

/-- What the closure may change: the destination runs and the scratch stack. -/
def Changes (p : BitVec 64) : Prop := LanesDsts c.col c.n c.g c.mm p ∨ scratch c.m0 c.S p

/-- **A run written**: the run of lane `l` and word `w` in `d` holds the transpose of the rows, bit
`b` of word `z` bit `z` of the state's word `8·(64·l + b) + w` at the entry. -/
def RunOk (d : DataMem) (l w : Nat) : Prop :=
  ∀ z < 64, ∃ v : BitVec 64, WordAt d (lanesDst c.col c.n c.g c.mm l w z) 8 v.toNat ∧
    ∀ b < 64, v.getLsbD b = (BitVec.ofNat 64
      (wordOf c.m0.dmem (c.st + BitVec.ofNat 64 (8 * (8 * (64 * l + b) + w))) 8)).getLsbD z

/-- **`LanesPre`'s facts**, by name. -/
structure Ok : Prop where
  rdi : c.m0.regs.get64 .rdi = c.cp
  rsi : c.m0.regs.get64 .rsi = c.gp
  rdx : (c.m0.regs.get64 .rdx).toNat = c.mm
  rcx : c.m0.regs.get64 .rcx = c.st
  cpW : WordAt c.m0.dmem c.cp 8 c.col.toNat
  cpN : WordAt c.m0.dmem (c.cp + 8#64) 8 c.n
  gpG : WordAt c.m0.dmem c.gp 8 c.g
  cpNW : NoWrap c.cp 16
  gpNW : NoWrap c.gp 8
  stM : Mapped c.m0.dmem c.st 102400
  stNW : NoWrap c.st 102400
  colM : Mapped c.m0.dmem c.col c.colSize
  colNW : NoWrap c.col c.colSize
  gn : 512 * (c.g + 1) ≤ c.n
  got : GotAt c.m0 c.S [(c.st, 102400), (c.cp, 16), (c.gp, 8), (c.col, c.colSize)] ["memcpy"]
  tables : TablesIn c.m0.dmem lanesTables
  dsts : ∀ p, LanesDsts c.col c.n c.g c.mm p → ¬ InRange c.st 102400 p ∧ ¬ InRange c.cp 16 p ∧
    ¬ InRange c.gp 8 p ∧ ¬ InTables lanesTables p ∧ ¬ scratchRet c.m0 c.S p
  stack : ∀ p, scratchRet c.m0 c.S p → ¬ InRange c.st 102400 p ∧ ¬ InRange c.cp 16 p ∧
    ¬ InRange c.gp 8 p ∧ ¬ InTables lanesTables p
  stackOk : StackOk c.m0 c.S
  align : c.rsp0.toNat % 16 = 8
  df : c.m0.df = false

end

end Call

end

public section

namespace Call

variable {c : Call}

theorem ok_of_pre [Kraken.Labels] (h : LanesPre c.S c.cp c.gp c.col c.st c.n c.g c.mm c.m0) : c.Ok := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21⟩

/-- `andq $-32` rounds down to a multiple of `32`. -/
theorem and_m32_64 (x : BitVec 64) : (x &&& BitVec.ofNat 64 M32).toNat = x.toNat / 32 * 32 := by
  have hc0 : ∀ i : Fin 64, (BitVec.ofNat 64 M32).getLsbD i = decide (5 ≤ i.val) := by decide
  have h : x &&& BitVec.ofNat 64 M32 = (x >>> 5) <<< 5 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hc0 ⟨i, hi⟩]
    by_cases h5 : i < 5
    · simp [h5, show ¬ 5 ≤ i by omega]
    · simp [h5, hi, show 5 ≤ i by omega, show 5 + (i - 5) = i by omega]
  rw [h, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have := x.isLt
  rw [Nat.mod_eq_of_lt (by omega)]

/-- **A word of mapped memory**, as the frame's `word` reads it. -/
theorem word_eq {d : DataMem} {a : BitVec 64} (h : Mapped d a 8) :
    word d a = BitVec.ofNat 64 (wordOf d a 8) := by
  have hget : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) =
      some ((d.get? (a + BitVec.ofNat 64 i)).getD 0) := fun i hi ↦ by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (h i hi)
    rw [hy]
    rfl
  unfold word
  rw [loadInt_of_get? d a 8 _ hget, Option.getD_some, ofBytes_natCast, BitVec.ofInt_natCast,
    wordOf_eq_ofBytes]

/-- A word of memory holding `v`, as the frame's `word` reads it. -/
theorem word_of_wordAt {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) :
    word d a = BitVec.ofNat 64 v := by
  rw [word_eq h.1, h.2]

/-- Two nonempty ranges that do not wrap and share no address are apart. -/
theorem apart_of_pointwise {a b : BitVec 64} {n n' : Nat} (ha : NoWrap a n) (hb : NoWrap b n')
    (hn : 0 < n) (hn' : 0 < n') (h : ∀ p, InRange a n p → ¬ InRange b n' p) : Apart a n b n' := by
  unfold NoWrap at ha hb
  unfold Apart
  apply Classical.byContradiction
  intro hc
  rcases Nat.lt_or_ge a.toNat b.toNat with hab | hab
  · apply h b
    · rw [inRange_iff ha]; omega
    · rw [inRange_iff hb]; omega
  · apply h a
    · rw [inRange_iff ha]; omega
    · rw [inRange_iff hb]; omega

namespace Ok

variable [Kraken.Labels] (h : c.Ok)
include h

theorem rsp0_ge : c.S ≤ c.rsp0.toNat := h.stackOk.1

theorem rsp0_top : c.rsp0.toNat + 8 ≤ 2 ^ 64 := h.stackOk.2.1

/-- **The frame**: 32-aligned, `1304` or `1320` bytes below the entry's RSP. -/
theorem F_facts : c.F.toNat % 32 = 0 ∧ c.F.toNat + 1304 ≤ c.rsp0.toNat ∧
    c.rsp0.toNat ≤ c.F.toNat + 1320 := by
  have h1 := h.rsp0_ge
  have h2 := h.align
  have hS : c.S = c.S' + 1328 := rfl
  have e48 : (c.rsp0 - 48#64).toNat = c.rsp0.toNat - 48 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; have := c.rsp0.isLt; omega
  have eA := and_m32_64 (c.rsp0 - 48#64)
  rw [e48] at eA
  have eF : c.F.toNat = (c.rsp0.toNat - 48) / 32 * 32 - 1248 := by
    show (((c.rsp0 - 48#64) &&& BitVec.ofNat 64 M32) - 1248#64).toNat = _
    rw [BitVec.toNat_sub, eA]
    simp only [BitVec.toNat_ofNat]
    omega
  omega

theorem F_ge : c.S' + 8 ≤ c.F.toNat := by
  have := h.F_facts; have := h.rsp0_ge; simp only [S] at *; omega

/-- The stack below the entry's RSP. -/
theorem toNat_stack : (rspOf c.m0 - BitVec.ofNat 64 c.S).toNat = c.rsp0.toNat - c.S := by
  show (c.rsp0 - BitVec.ofNat 64 c.S).toNat = _
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := h.rsp0_ge; have := c.rsp0.isLt; have : c.S < 2 ^ 64 := by omega
  omega

/-- An address of the stack below the entry's RSP is scratch. -/
theorem scratch_of {p : BitVec 64} (h1 : c.rsp0.toNat - c.S ≤ p.toNat) (h2 : p.toNat < c.rsp0.toNat) :
    scratch c.m0 c.S p := by
  show InRange (rspOf c.m0 - BitVec.ofNat 64 c.S) c.S p
  have := h.rsp0_ge; have := h.rsp0_top
  rw [inRange_iff (by rw [h.toNat_stack]; omega), h.toNat_stack]
  omega

/-- An address of the stack below the entry's RSP, or of the return address, is the call's own. -/
theorem scratchRet_of {p : BitVec 64} (h1 : c.rsp0.toNat - c.S ≤ p.toNat)
    (h2 : p.toNat < c.rsp0.toNat + 8) : scratchRet c.m0 c.S p := by
  show InRange (rspOf c.m0 - BitVec.ofNat 64 c.S) (c.S + 8) p
  have := h.rsp0_ge; have := h.rsp0_top
  rw [inRange_iff (by rw [h.toNat_stack]; omega), h.toNat_stack]
  omega

/-- **A range of the stack is apart from a constant.** -/
theorem apart_table {a : BitVec 64} {n : Nat} (h1 : c.rsp0.toNat - c.S ≤ a.toNat)
    (h2 : a.toNat + n ≤ c.rsp0.toNat + 8) (hn : 0 < n) {t : Table} (ht : t ∈ lanesTables) :
    Apart a n (tableAddr t) t.2.1.length := by
  have hnw := (h.tables t ht).2.1
  have hlen : 0 < t.2.1.length := by
    simp only [lanesTables, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> simp [qwordBytes]
  have := h.rsp0_top
  refine apart_of_pointwise (by unfold NoWrap; omega) hnw hn hlen fun p hp hq ↦ ?_
  rw [inRange_iff (by omega)] at hp
  exact (h.stack p (h.scratchRet_of (by omega) (by omega))).2.2.2 ⟨t, ht, hq⟩

/-- An address of the stack below the entry's RSP may change. -/
theorem changes_of {p : BitVec 64} (h1 : c.rsp0.toNat - c.S ≤ p.toNat) (h2 : p.toNat < c.rsp0.toNat) :
    c.Changes p :=
  .inr (h.scratch_of h1 h2)

/-- The stack and the return address are mapped. -/
theorem mapped_stack {a : BitVec 64} {k : Nat} (h1 : c.rsp0.toNat - c.S ≤ a.toNat)
    (h2 : a.toNat + k ≤ c.rsp0.toNat + 8) : Mapped c.m0.dmem a k := fun i hi ↦ by
  have := h.rsp0_ge; have := h.rsp0_top
  have e : a + BitVec.ofNat 64 i = (rspOf c.m0 - BitVec.ofNat 64 c.S) +
      BitVec.ofNat 64 (a.toNat - (c.rsp0.toNat - c.S) + i) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_add, h.toNat_stack,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [e]
  exact h.stackOk.2.2 _ (by omega)

omit [Kraken.Labels] h in
theorem scratchRet_of_scratch {p : BitVec 64} (hp : scratch c.m0 c.S p) : scratchRet c.m0 c.S p := by
  unfold scratch at hp
  unfold scratchRet InRange
  unfold InRange at hp
  omega

omit [Kraken.Labels] h in
/-- **What the closure does not change**: a range none of whose addresses is a destination run or
scratch. -/
theorem notChanges {a : BitVec 64} {n : Nat}
    (hd : ∀ p, LanesDsts c.col c.n c.g c.mm p → ¬ InRange a n p)
    (hs : ∀ p, scratchRet c.m0 c.S p → ¬ InRange a n p) :
    ∀ p, InRange a n p → ¬ c.Changes p := by
  rintro p hp (hc | hc)
  · exact hd p hc hp
  · exact hs p (scratchRet_of_scratch hc) hp

theorem notChanges_st : ∀ p, InRange c.st 102400 p → ¬ c.Changes p :=
  notChanges (fun p hp ↦ (h.dsts p hp).1) (fun p hp ↦ (h.stack p hp).1)

theorem notChanges_cp : ∀ p, InRange c.cp 16 p → ¬ c.Changes p :=
  notChanges (fun p hp ↦ (h.dsts p hp).2.1) (fun p hp ↦ (h.stack p hp).2.1)

theorem notChanges_gp : ∀ p, InRange c.gp 8 p → ¬ c.Changes p :=
  notChanges (fun p hp ↦ (h.dsts p hp).2.2.1) (fun p hp ↦ (h.stack p hp).2.2.1)

theorem notChanges_tables : ∀ p, InTables lanesTables p → ¬ c.Changes p := by
  rintro p hp (hc | hc)
  · exact (h.dsts p hc).2.2.2.1 hp
  · exact (h.stack p (scratchRet_of_scratch hc)).2.2.2 hp

/-- The return address is neither scratch nor a destination. -/
theorem notChanges_ret : ∀ p, InRange c.rsp0 8 p → ¬ c.Changes p := by
  have := h.rsp0_ge; have := h.rsp0_top
  have hr : ∀ p, InRange c.rsp0 8 p → scratchRet c.m0 c.S p := fun p hp ↦ by
    rw [inRange_iff (by omega)] at hp
    show InRange (rspOf c.m0 - BitVec.ofNat 64 c.S) (c.S + 8) p
    rw [inRange_iff (by rw [h.toNat_stack]; omega), h.toNat_stack]
    omega
  rintro p hp (hc | hc)
  · exact (h.dsts p hc).2.2.2.2 (hr p hp)
  · unfold scratch InRange at hc
    rw [inRange_iff (by omega)] at hp
    rw [BitVec.toNat_sub, h.toNat_stack] at hc
    have := p.isLt
    omega

omit [Kraken.Labels] h in
/-- Memory that agrees with the entry's outside `Changes` agrees on a range that is not. -/
theorem keep {d : DataMem} (hs : SameOutside c.m0.dmem d c.Changes) {a : BitVec 64} {n : Nat}
    (hnw : NoWrap a n) (hn : ∀ p, InRange a n p → ¬ c.Changes p) :
    ∀ i < n, d.get? (a + BitVec.ofNat 64 i) = c.m0.dmem.get? (a + BitVec.ofNat 64 i) := by
  intro i hi
  refine hs _ (hn _ ?_)
  unfold NoWrap at hnw
  rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]
  omega

omit [Kraken.Labels] h in
/-- A word that does not change. -/
theorem keepWord {d : DataMem} (hs : SameOutside c.m0.dmem d c.Changes) {a : BitVec 64} {v : Nat}
    (hw : WordAt c.m0.dmem a 8 v) (hnw : NoWrap a 8) (hn : ∀ p, InRange a 8 p → ¬ c.Changes p) :
    WordAt d a 8 v :=
  hw.of_agree (keep hs hnw hn)

/-- **A destination word**: lane `l`, word `w`, word `z` of the run. -/
theorem toNat_dst {l w z : Nat} (hl : l < 25) (hw : w < 8) (hz : z < 64) :
    (lanesDst c.col c.n c.g c.mm l w z).toNat = c.col.toNat + 8 * ((25 * c.mm + l) * c.n + 512 * c.g + 64 * w + z) ∧
      8 * ((25 * c.mm + l) * c.n + 512 * c.g + 64 * w + z) + 8 ≤ c.colSize := by
  have hgn := h.gn
  have hnw := h.colNW
  unfold NoWrap colSize at hnw
  have hb : (25 * c.mm + l) * c.n + c.n ≤ 25 * (c.mm + 1) * c.n := by
    have : (25 * c.mm + l) * c.n + c.n = (25 * c.mm + l + 1) * c.n := by ring
    rw [this]
    exact Nat.mul_le_mul_right _ (by omega)
  have hle : 8 * ((25 * c.mm + l) * c.n + 512 * c.g + 64 * w + z) + 8 ≤ c.colSize := by
    unfold colSize; omega
  refine ⟨?_, hle⟩
  unfold lanesDst
  unfold colSize at hle
  rw [toNat_add_ofNat _ _ (by omega)]

/-- **The runs are apart**: two runs of distinct lanes or words share no byte. -/
theorem runs_apart {l w l' w' : Nat} (hl : l < 25) (hw : w < 8) (hl' : l' < 25) (hw' : w' < 8)
    (hne : (l, w) ≠ (l', w')) : Apart (c.D l w) 512 (c.D l' w') 512 := by
  have hgn := h.gn
  obtain ⟨e1, -⟩ := h.toNat_dst hl hw (show 0 < 64 by decide)
  obtain ⟨e2, -⟩ := h.toNat_dst hl' hw' (show 0 < 64 by decide)
  unfold D Apart
  rw [e1, e2]
  have key : ∀ a b : Nat, a < b → (25 * c.mm + a) * c.n + c.n ≤ (25 * c.mm + b) * c.n := by
    intro a b hab
    have : (25 * c.mm + b) * c.n = (25 * c.mm + a) * c.n + (b - a) * c.n := by
      rw [← Nat.add_mul]; congr 1; omega
    rw [this]
    have : c.n ≤ (b - a) * c.n := Nat.le_mul_of_pos_left _ (by omega)
    omega
  rcases Nat.lt_trichotomy l l' with hll | rfl | hll
  · have := key l l' hll; omega
  · have : w ≠ w' := fun h' ↦ hne (by rw [h'])
    omega
  · have := key l' l hll; omega

/-- A destination run is within the column. -/
theorem dst_in_col {p : BitVec 64} (hp : LanesDsts c.col c.n c.g c.mm p) : InRange c.col c.colSize p := by
  obtain ⟨l, hl, w, hw, hin⟩ := hp
  obtain ⟨e, hle⟩ := h.toNat_dst hl hw (show 63 < 64 by decide)
  obtain ⟨e0, -⟩ := h.toNat_dst hl hw (show 0 < 64 by decide)
  have hnw := h.colNW
  unfold NoWrap at hnw
  rw [inRange_iff (by rw [e0]; omega), e0] at hin
  rw [inRange_iff hnw]
  omega

/-- `memcpy`'s GOT slot does not change. -/
theorem notChanges_got : ∀ p, InRange (gotAddr "memcpy") 8 p → ¬ c.Changes p := by
  obtain ⟨-, hgnw, hgst, hgar⟩ := h.got.1 "memcpy" (List.mem_singleton_self _)
  have hgc := hgar (c.col, c.colSize) (by simp)
  have hcnw := h.colNW
  have := h.rsp0_ge; have := h.rsp0_top
  unfold NoWrap at hgnw hcnw
  unfold Apart at hgst hgc
  simp only at hgc
  rw [h.toNat_stack] at hgst
  rintro p hp (hc | hc)
  · have := h.dst_in_col hc
    rw [inRange_iff hcnw] at this
    rw [inRange_iff hgnw] at hp
    omega
  · unfold scratch at hc
    rw [inRange_iff (by rw [h.toNat_stack]; omega), h.toNat_stack] at hc
    rw [inRange_iff hgnw] at hp
    omega

end Ok

end Call

end

@[expose] public section

namespace Call

variable (c : Call)

section
variable [Kraken.Labels]

/-- **What holds at both loop heads**: RSP the frame, RBP the pushed RBP's address, the pushed
registers, YMM9 the `j = 8` mask, the frame's words that stay (`25·mm` at `32`, the arguments at
`48`, `56`, `64`), memory the entry's outside `Changes` and still mapped, the direction flag clear. -/
structure Base (d : MachineData) : Prop where
  rsp : rspOf d = c.F
  rbp : d.regs.get64 .rbp = c.rsp0 - 8#64
  pRbx : WordAt d.dmem (c.rsp0 - 48#64) 8 (c.m0.regs.get64 .rbx).toNat
  pR12 : WordAt d.dmem (c.rsp0 - 40#64) 8 (c.m0.regs.get64 .r12).toNat
  pR13 : WordAt d.dmem (c.rsp0 - 32#64) 8 (c.m0.regs.get64 .r13).toNat
  pR14 : WordAt d.dmem (c.rsp0 - 24#64) 8 (c.m0.regs.get64 .r14).toNat
  pR15 : WordAt d.dmem (c.rsp0 - 16#64) 8 (c.m0.regs.get64 .r15).toNat
  pRbp : WordAt d.dmem (c.rsp0 - 8#64) 8 (c.m0.regs.get64 .rbp).toNat
  ymm9 : ∀ j, 64 * j < 512 → lane64 (d.zmms.get512 .mm9) j =
    if j < 4 then BitVec.ofNat 64 mask8 else 0
  f32 : WordAt d.dmem (c.F + 32#64) 8 (BitVec.ofNat 64 (25 * c.mm)).toNat
  f48 : WordAt d.dmem (c.F + 48#64) 8 c.cp.toNat
  f56 : WordAt d.dmem (c.F + 56#64) 8 c.gp.toNat
  f64 : WordAt d.dmem (c.F + 64#64) 8 c.st.toNat
  same : SameOutside c.m0.dmem d.dmem c.Changes
  kept : Kept c.m0.dmem d.dmem
  df : d.df = false

/-- The frame's words `8` and `16` in lane `l`: `∓8·s l`. -/
structure LaneWords (l : Nat) (d : MachineData) : Prop where
  f8 : WordAt d.dmem (c.F + 8#64) 8 (-BitVec.ofNat 64 (8 * c.s l)).toNat
  f16 : WordAt d.dmem (c.F + 16#64) 8 (BitVec.ofNat 64 (8 * c.s l)).toNat

/-- **At the lane loop's head** (`laneAt`) for lane `l`: the runs of the lanes before written. -/
structure LaneInv (l : Nat) (d : MachineData) : Prop where
  base : c.Base d
  words : c.LaneWords l d
  hl : l < 25
  rax : d.regs.get64 .rax = BitVec.ofNat 64 l
  runs : ∀ l' < l, ∀ w' < 8, c.RunOk d.dmem l' w'

/-- **At the word loop's head** (`gatherAt`) for lane `l` and word `w`: the runs before written. -/
structure WordInv (l w : Nat) (d : MachineData) : Prop where
  base : c.Base d
  words : c.LaneWords l d
  hl : l < 25
  hw : w < 8
  rax : d.regs.get64 .rax = BitVec.ofNat 64 w
  r14 : d.regs.get64 .r14 = BitVec.ofNat 64 (4096 * l)
  r13 : d.regs.get64 .r13 = c.F + 96#64 - (BitVec.ofNat 64 w <<< 9)
  f24 : WordAt d.dmem (c.F + 24#64) 8 (63#64 + (BitVec.ofNat 64 w <<< 9)).toNat
  f40 : WordAt d.dmem (c.F + 40#64) 8 (BitVec.ofNat 64 (l + 1)).toNat
  f72 : WordAt d.dmem (c.F + 72#64) 8 (BitVec.ofNat 64 (c.s l)).toNat
  runs : ∀ l' < 25, ∀ w' < 8, (l' < l ∨ (l' = l ∧ w' < w)) → c.RunOk d.dmem l' w'

end

end Call

end

public section

namespace Call

variable {c : Call}

theorem RunOk.of_agree [Kraken.Labels] {d d' : DataMem} {l w : Nat} (hr : c.RunOk d l w)
    (he : ∀ z < 64, ∀ i < 8, d'.get? (lanesDst c.col c.n c.g c.mm l w z + BitVec.ofNat 64 i) =
      d.get? (lanesDst c.col c.n c.g c.mm l w z + BitVec.ofNat 64 i)) : c.RunOk d' l w := by
  intro z hz
  obtain ⟨v, hv, hb⟩ := hr z hz
  exact ⟨v, hv.of_agree (he z hz), hb⟩

/-- **A word stays** under writes that avoid it. -/
theorem wordAt_keep {d d' : DataMem} {W : BitVec 64 → Prop} (hs : SameOutside d d' W) {a : BitVec 64}
    {v : Nat} (hnw : a.toNat + 8 ≤ 2 ^ 64) (hW : ∀ p, W p → p.toNat < a.toNat ∨ a.toNat + 8 ≤ p.toNat)
    (hw : WordAt d a 8 v) : WordAt d' a 8 v :=
  hw.of_agree fun i hi ↦ hs _ fun hp ↦ by
    have hp' := hW _ hp
    rw [toNat_add_ofNat _ _ (by omega)] at hp'
    omega

namespace Ok

variable [Kraken.Labels] (h : c.Ok)
include h

/-- A destination is apart from the stack and the return address. -/
theorem dst_not_stack {p : BitVec 64} (hp : LanesDsts c.col c.n c.g c.mm p) :
    p.toNat < c.rsp0.toNat - c.S ∨ c.rsp0.toNat + 8 ≤ p.toNat := by
  by_contra hc
  exact (h.dsts p hp).2.2.2.2 (h.scratchRet_of (by omega) (by omega))

/-- A word of a destination run. -/
theorem dst_word {l w z i : Nat} (hl : l < 25) (hw : w < 8) (hz : z < 64) (hi : i < 8) :
    LanesDsts c.col c.n c.g c.mm (lanesDst c.col c.n c.g c.mm l w z + BitVec.ofNat 64 i) := by
  obtain ⟨e, hle⟩ := h.toNat_dst hl hw hz
  obtain ⟨e0, -⟩ := h.toNat_dst hl hw (show 0 < 64 by decide)
  obtain ⟨-, h63⟩ := h.toNat_dst hl hw (show 63 < 64 by decide)
  have hnw := h.colNW
  unfold NoWrap Call.colSize at hnw
  unfold Call.colSize at hle h63
  refine ⟨l, hl, w, hw, ?_⟩
  rw [inRange_iff (by rw [e0]; omega), e0, toNat_add_ofNat _ _ (by rw [e]; omega), e]
  omega

/-- **Runs stay** when memory changes only on the stack. -/
theorem runs_of_stack {d d' : DataMem} {W : BitVec 64 → Prop} (hs : SameOutside d d' W)
    (hW : ∀ p, W p → c.rsp0.toNat - c.S ≤ p.toNat ∧ p.toNat < c.rsp0.toNat + 8) {l w : Nat}
    (hl : l < 25) (hw : w < 8) (hr : c.RunOk d l w) : c.RunOk d' l w :=
  hr.of_agree fun z hz i hi ↦ hs _ fun hp ↦ by
    have := hW _ hp
    have := h.dst_not_stack (h.dst_word hl hw hz hi)
    omega

theorem toNat_F_add {o : Nat} (ho : o ≤ 1248) : (c.F + BitVec.ofNat 64 o).toNat = c.F.toNat + o := by
  have := h.F_facts; have := h.rsp0_top
  rw [toNat_add_ofNat _ _ (by omega)]

theorem toNat_rsp0_sub {o : Nat} (ho : o ≤ 48) : (c.rsp0 - BitVec.ofNat 64 o).toNat = c.rsp0.toNat - o := by
  have := h.rsp0_ge; have : c.S = c.S' + 1328 := rfl
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := c.rsp0.isLt; omega

/-- **A frame word stays** under writes that avoid it. -/
theorem frame_keep {d d' : DataMem} {W : BitVec 64 → Prop} (hs : SameOutside d d' W) {o v : Nat}
    (ho : o + 8 ≤ 1248) (hW : ∀ p, W p → p.toNat < c.F.toNat + o ∨ c.F.toNat + o + 8 ≤ p.toNat)
    (hw : WordAt d (c.F + BitVec.ofNat 64 o) 8 v) : WordAt d' (c.F + BitVec.ofNat 64 o) 8 v :=
  hw.of_agree fun i hi ↦ hs _ fun hp ↦ by
    have hp' := hW _ hp
    have := h.F_facts; have := h.rsp0_top
    rw [toNat_add_ofNat _ _ (by rw [h.toNat_F_add (by omega)]; omega), h.toNat_F_add (by omega)] at hp'
    omega

/-- **`Base` stays** under writes that avoid its words, from a state with its registers. -/
theorem base_of_same {d d' : MachineData} (hb : c.Base d) {W : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ p, W p → c.Changes p ∧ (p.toNat < c.F.toNat + 32 ∨ c.F.toNat + 40 ≤ p.toNat) ∧
      (p.toNat < c.F.toNat + 48 ∨ c.F.toNat + 72 ≤ p.toNat) ∧
      (p.toNat < c.rsp0.toNat - 48 ∨ c.rsp0.toNat ≤ p.toNat))
    (hk : Kept d.dmem d'.dmem) (hrsp : rspOf d' = c.F) (hrbp : d'.regs.get64 .rbp = c.rsp0 - 8#64)
    (hy : ∀ j, 64 * j < 512 → lane64 (d'.zmms.get512 .mm9) j =
      if j < 4 then BitVec.ofNat 64 mask8 else 0) (hdf : d'.df = false) : c.Base d' := by
  have hF := h.F_facts
  have hS := h.rsp0_ge
  have hSdef : c.S = c.S' + 1328 := rfl
  have hfa : ∀ o i, o ≤ 1240 → i < 8 → (c.F + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat =
      c.F.toNat + o + i := fun o i ho hi ↦ by
    rw [toNat_add_ofNat _ _ (by rw [h.toNat_F_add (by omega)]; omega), h.toNat_F_add (by omega)]
  have hpa : ∀ o i, 8 ≤ o → o ≤ 48 → i < 8 → (c.rsp0 - BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat =
      c.rsp0.toNat - o + i := fun o i h1 h2 hi ↦ by
    rw [toNat_add_ofNat _ _ (by rw [h.toNat_rsp0_sub h2]; have := h.rsp0_top; omega),
      h.toNat_rsp0_sub h2]
  have keepW : ∀ {a : BitVec 64} {v : Nat}, (∀ i < 8, ¬ W (a + BitVec.ofNat 64 i)) →
      WordAt d.dmem a 8 v → WordAt d'.dmem a 8 v := fun hn hw ↦
    hw.of_agree fun i hi ↦ hs _ (hn i hi)
  have hfr : ∀ o, (32 ≤ o ∧ o + 8 ≤ 40) ∨ (48 ≤ o ∧ o + 8 ≤ 72) →
      ∀ i < 8, ¬ W (c.F + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun o ho i hi hp ↦ by
    have := hW _ hp
    rw [hfa o i (by omega) hi] at this
    omega
  have hpu : ∀ o, 8 ≤ o → o ≤ 48 → ∀ i < 8, ¬ W (c.rsp0 - BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun o h1 h2 i hi hp ↦ by
      have := hW _ hp
      rw [hpa o i h1 h2 hi] at this
      omega
  exact ⟨hrsp, hrbp, keepW (hpu 48 (by decide) (by decide)) hb.pRbx,
    keepW (hpu 40 (by decide) (by decide)) hb.pR12, keepW (hpu 32 (by decide) (by decide)) hb.pR13,
    keepW (hpu 24 (by decide) (by decide)) hb.pR14, keepW (hpu 16 (by decide) (by decide)) hb.pR15,
    keepW (hpu 8 (by decide) (by decide)) hb.pRbp, hy, keepW (hfr 32 (by decide)) hb.f32,
    keepW (hfr 48 (by decide)) hb.f48, keepW (hfr 56 (by decide)) hb.f56,
    keepW (hfr 64 (by decide)) hb.f64,
    (hb.same.trans hs).mono fun p hp ↦ hp.elim id fun hw ↦ (hW p hw).1,
    fun p hp ↦ hk p (hb.kept p hp), hdf⟩

end Ok

end Call

end

end ProverAsm.Witness.X64.Lanes
