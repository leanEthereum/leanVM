module

public import Kraken.X64.OmniSemantics
public import Kraken.X64.Parser
public import StackOffsetsX64.Body
public import StackOffsetsX64.DivSteps
import all Kraken.Mem
import StackOffsetsX64.TextLookup

/-!
# The linked sort entry, from `driftsort_main` through the divide of `drift::sort`

The `stack_offsets` body calls `core::slice::sort::stable::driftsort_main` at `0x4006e0` from its row at
`0x4002cd` (`StackOffsetsX64.Body.bodyCallTargets`), with RDI the index buffer, RSI the length `n` and RDX the
address of the comparison closure on the body's stack. This file lays out the start of that call as Kraken
directive rows `(pc, Sized Directive)`, with each row's linked address and size:

| Rows | Range | Instructions | Function |
| --- | --- | --- | --- |
| `driftsortMainCode` | `[0x4006e0, 0x400744)` | 26, through the call at `0x40073f` | `driftsort_main` |
| `driftSortCode` | `[0x4007d0, 0x400805)` | 15, through `div %rsi` at `0x400802` | `core::slice::sort::stable::drift::sort` |

The last row of `driftSortCode` is `StackOffsetsX64.DivSteps.divqRsi`. The `jae` at `0x400725`, the branch to the
heap scratch, names its target `0x400753` by the label `so_400753`, which `sortEntryLabels` binds;
`sortEntryBranchTargets` resolves it. The call carries a numeric displacement, and `sortEntryCallTargets` computes
its target `pc + size + displacement`: `0x40073f` calls `0x4007d0`, the first row of `driftSortCode`.

`sortEntryText` is an executable at `0x4006e0` that holds both row lists, with the 140 bytes between them as two
zero data rows around the label `so_400753`. The linked image holds the rest of `driftsort_main` and padding
there, which these rows do not model; Kraken steps a data row to `.unimplemented`. `SortEntryAt e` requires each
row's directive alone at its address and the label binding, and `sortEntryTextAt` proves it for `sortEntryText`.

## The runs

The three theorems hold for any executable with `SortEntryAt`. Each takes the length `n` in RSI and a stack
premise `StackPresent`: every byte of the span below the entry RSP, down to the run's lowest store, is present in
memory. The span is contiguous, so it also covers the bytes that the run skips. Kraken checks no write permission
and no stack alignment, so the stack premise only makes the stores land, and the theorems assume no alignment.

- `driftsortMainEntersDriftSort`: from `0x4006e0`, with `n ≤ 512` and the 4144 bytes below RSP present, the run
  reaches `drift::sort` at `0x4007d0` in `driftSortEntryState`, for each value of the status flags. Its prefix
  computes `max(min(n, 1_000_000), n - ⌊n/2⌋)`, which is `n`, and the `jae` branches to the heap scratch when that
  value is at least 513, so these lengths take the 512-element stack scratch. The run pushes R15, R14, R12 and RBX,
  writes zero to the probe slot at entry RSP - 4128, pushes RAX, and calls with RDI unchanged, RSI `n`, RDX entry
  RSP - 4128 (the stack scratch), RCX 512, R8 1 if `n < 65` and 0 otherwise, R9 the entry RDX, and the return
  address `0x400744` at entry RSP - 4144 (`driftsortMainWrites`).
- `driftSortRunsDivide`: from `0x4007d0`, with `n ≥ 1` and the 792 bytes below RSP present, the run reaches
  `0x400805`, after the divide, in `driftSortAfterDivide`, for each value of the status flags: RAX `2^62 / n` and
  RDX `2^62 % n` (`StackOffsetsX64.DivSteps.sortDivqPow62`), RSP lowered by 808, R9 the entry RCX and R11 the entry
  RDX. It pushes RBP, R15, R14, R13, R12 and RBX, and stores R9, R8D and RDI at RSP + `0x10`, `0x4c` and `0x20`
  after the frame is reserved (`driftSortWrites`).
- `sortEntryRunsDivide` composes both: from `0x4006e0`, with `1 ≤ n ≤ 512` and the 4936 bytes below RSP present,
  the run reaches `0x400805` in `sortEntryAfterDivide`.

The fixture's lengths for which the body calls `driftsort_main`, 21 to 96, lie in this range. By the body's rows
(`Body.bodyCode`), the lengths 0 and 1 skip sorting: the `je` at `0x400136` takes 0 past the allocation, and 1 falls
through the `jne` at `0x400215`. When `__rust_alloc` returns a block, every longer length reaches the dispatch at
`0x4002a6`, the multiples of 8 by the `je` at `0x4001e0` and the others by that `jne`. There the `jae` at `0x4002aa`,
which compares the length with 21, sends the lengths 2 to 20 to `insertion_sort_shift_left` and the longer ones to
`driftsort_main`; the stub admits lengths up to 96.

No Lean theorem derives these rows from file bytes: the encoding replay (`replay/replay-sort-entry.sh`, which runs
`cli/SortEntryEncodingReplay.lean`) checks that GNU as assembles them to the linked prefixes, whose digests
`replay/check-image.py` checks in both linked images. These rows do not cover the rest of `driftsort_main`, with
its heap branch, or `drift::sort` after the divide.
-/

@[expose] public section

namespace StackOffsetsX64.SortEntry

open StackOffsetsX64.DivSteps (divqRsi)

/-- The 26 rows of the linked prefix of `driftsort_main`, from `0x4006e0` through the call at `0x40073f`: each
row's address and its sized directive. The call's displacement `0x8c` reaches `0x4007d0` from `0x400744`. -/
def driftsortMainCode : List (Int64 × Kraken.Sized Directive) :=
  [ (0x4006e0, ⟨⸨dir| push %r15⸩, 2⟩)
  , (0x4006e2, ⟨⸨dir| push %r14⸩, 2⟩)
  , (0x4006e4, ⟨⸨dir| push %r12⸩, 2⟩)
  , (0x4006e6, ⟨⸨dir| push %rbx⸩, 1⟩)
  , (0x4006e7, ⟨⸨dir| sub $0x1000,%rsp⸩, 7⟩)
  , (0x4006ee, ⟨⸨dir| movq $0x0,(%rsp)⸩, 8⟩)
  , (0x4006f6, ⟨⸨dir| push %rax⸩, 1⟩)
  , (0x4006f7, ⟨⸨dir| mov %rdx,%rbx⸩, 3⟩)
  , (0x4006fa, ⟨⸨dir| mov %rsi,%rax⸩, 3⟩)
  , (0x4006fd, ⟨⸨dir| shr $1,%rax⸩, 3⟩)
  , (0x400700, ⟨⸨dir| mov %rsi,%rcx⸩, 3⟩)
  , (0x400703, ⟨⸨dir| sub %rax,%rcx⸩, 3⟩)
  , (0x400706, ⟨⸨dir| cmp $0xf4240,%rsi⸩, 7⟩)
  , (0x40070d, ⟨⸨dir| mov $0xf4240,%r14d⸩, 6⟩)
  , (0x400713, ⟨⸨dir| cmovb %rsi,%r14⸩, 4⟩)
  , (0x400717, ⟨⸨dir| cmp %rcx,%r14⸩, 3⟩)
  , (0x40071a, ⟨⸨dir| cmovbe %rcx,%r14⸩, 4⟩)
  , (0x40071e, ⟨⸨dir| cmp $0x201,%r14⸩, 7⟩)
  , (0x400725, ⟨⸨dir| jae so_400753⸩, 2⟩)
  , (0x400727, ⟨⸨dir| xor %r8d,%r8d⸩, 3⟩)
  , (0x40072a, ⟨⸨dir| cmp $0x41,%rsi⸩, 4⟩)
  , (0x40072e, ⟨⸨dir| setb %r8b⸩, 4⟩)
  , (0x400732, ⟨⸨dir| lea 0x8(%rsp),%rdx⸩, 5⟩)
  , (0x400737, ⟨⸨dir| mov $0x200,%ecx⸩, 5⟩)
  , (0x40073c, ⟨⸨dir| mov %rbx,%r9⸩, 3⟩)
  , (0x40073f, ⟨.instr (.regular .W64 .W64 (.call (.rel (.int64 0x8c)))), 5⟩) ]

/-- The 15 rows of the linked prefix of `drift::sort`, from `0x4007d0` through `div %rsi` at `0x400802`. -/
def driftSortCode : List (Int64 × Kraken.Sized Directive) :=
  [ (0x4007d0, ⟨⸨dir| push %rbp⸩, 1⟩)
  , (0x4007d1, ⟨⸨dir| push %r15⸩, 2⟩)
  , (0x4007d3, ⟨⸨dir| push %r14⸩, 2⟩)
  , (0x4007d5, ⟨⸨dir| push %r13⸩, 2⟩)
  , (0x4007d7, ⟨⸨dir| push %r12⸩, 2⟩)
  , (0x4007d9, ⟨⸨dir| push %rbx⸩, 1⟩)
  , (0x4007da, ⟨⸨dir| sub $0x2f8,%rsp⸩, 7⟩)
  , (0x4007e1, ⟨⸨dir| mov %r9,0x10(%rsp)⸩, 5⟩)
  , (0x4007e6, ⟨⸨dir| mov %r8d,0x4c(%rsp)⸩, 5⟩)
  , (0x4007eb, ⟨⸨dir| mov %rcx,%r9⸩, 3⟩)
  , (0x4007ee, ⟨⸨dir| mov %rdx,%r11⸩, 3⟩)
  , (0x4007f1, ⟨⸨dir| mov %rdi,0x20(%rsp)⸩, 5⟩)
  , (0x4007f6, ⟨⸨dir| movabs $0x4000000000000000,%rax⸩, 10⟩)
  , (0x400800, ⟨⸨dir| xor %edx,%edx⸩, 2⟩)
  , (0x400802, divqRsi) ]

/-- The rows of both prefixes. -/
def sortEntryCode : List (Int64 × Kraken.Sized Directive) := driftsortMainCode ++ driftSortCode

/-- The target of the `jae` at `0x400725`, bound to a label named after its address. -/
def sortEntryLabels : List (Label × Int64) := [("so_400753", 0x400753)]

/-- A data row of `size` zero bytes. -/
def zeroData (size : Nat) : Kraken.Sized Directive := ⟨.byteArray ⟨Array.replicate size 0⟩, size⟩

/-- Both prefixes as an executable at `0x4006e0`: the rows of `driftsortMainCode`, 15 zero bytes, the label
`so_400753`, 125 zero bytes and the rows of `driftSortCode`. -/
def sortEntryText : Executable :=
  ⟨0x4006e0, driftsortMainCode.map (·.2) ++ [zeroData 15, ⟨.label "so_400753", 0⟩, zeroData 125] ++
    driftSortCode.map (·.2)⟩

/-- Both prefixes placed in `e`: at each row's address, `e` holds that row's directive alone, and `e` resolves
the label of `sortEntryLabels` to its address. -/
structure SortEntryAt (e : Executable) : Prop where
  directiveAt : ∀ pc instr, (pc, instr) ∈ sortEntryCode → e.directivesAtAddress pc = [instr]
  labelAt : ∀ name addr, (name, addr) ∈ sortEntryLabels → e.labels.label? name = some addr

private theorem textRows :
    sortEntryCode.all (fun (pc, instr) =>
      decide (TextLookup.keysAt sortEntryText pc = TextLookup.keys [instr])) = true := by
  decide +kernel

private theorem textLabels :
    sortEntryLabels.all (fun (name, addr) =>
      decide (TextLookup.labelAt sortEntryText name = some addr)) = true := by
  decide +kernel

/-- `sortEntryText` satisfies `SortEntryAt`. -/
theorem sortEntryTextAt : SortEntryAt sortEntryText where
  directiveAt _ _ row :=
    TextLookup.directivesAtAddress_of_keys (of_decide_eq_true (List.all_eq_true.mp textRows _ row))
  labelAt _ _ label :=
    TextLookup.label?_of_labelAt (of_decide_eq_true (List.all_eq_true.mp textLabels _ label))

/-- The call row of the prefixes and its target: `driftsort_main` calls `drift::sort` at `0x4007d0`. -/
theorem sortEntryCallTargets : sortEntryCode.filterMap Body.callTarget? = [(0x40073f, 0x4007d0)] := by
  decide +kernel

/-- The jump row of the prefixes and the address its label resolves to through `sortEntryLabels`. -/
theorem sortEntryBranchTargets :
    sortEntryCode.filterMap (fun row => (Body.branchLabel? row).bind fun (pc, name) =>
      (sortEntryLabels.lookup name).map (pc, ·)) = [(0x400725, 0x400753)] := by
  decide +kernel

private theorem rowStep {e : Executable} (placed : SortEntryAt e) {pc : Int64}
    {instr : Kraken.Sized Directive} (row : (pc, instr) ∈ sortEntryCode) (s : MachineData)
    (post : MachineState → Prop) :
    step1 e ⟨s, pc⟩ post ↔
      (@Directives.interp e.labels [instr] s pc (fun pc s => .done ⟨s, pc⟩)).All post := by
  unfold step1
  simp only [Executable.step, placed.directiveAt pc instr row]

private theorem stepThen {e : Executable} {post : MachineState → Prop} {s : MachineState}
    (step : step1 e s (Eventually (step1 e) post)) : Eventually (step1 e) post s :=
  .step s _ step (fun _ next => next)

/-- Every byte of the `size` bytes below `top`, from `top - size` to `top - 1`, is present in `m`. The theorems take
for `size` the span down to the run's lowest store. -/
def StackPresent (m : DataMem) (top : BitVec 64) (size : Nat) : Prop :=
  ∀ k, 1 ≤ k → k ≤ size → (m.get? (top - BitVec.ofNat 64 k)).isSome

private theorem mapMSome (l : List (Option UInt8)) (h : ∀ x ∈ l, x.isSome) : ∃ bs, l.mapM id = some bs := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h x List.mem_cons_self)
    obtain ⟨bs, hbs⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    exact ⟨b :: bs, by simp [List.mapM_cons, hb, hbs]⟩

private theorem loadPresent (m : DataMem) (top : BitVec 64) (size : Nat) (stack : StackPresent m top size)
    (addr : BitVec 64) (k bytes : Nat) (at_ : addr = top - BitVec.ofNat 64 k) (fits : bytes ≤ k)
    (inside : k ≤ size) : ∃ v, m.loadInt addr bytes = some v := by
  obtain ⟨bs, hbs⟩ := mapMSome ((List.range bytes).map fun i => m.get? (addr + BitVec.ofNat 64 i)) (by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have hi := List.mem_range.mp hi
    have := stack (k - i) (by omega) (by omega)
    rw [at_]
    have eq : top - BitVec.ofNat 64 k + BitVec.ofNat 64 i = top - BitVec.ofNat 64 (k - i) := by
      bv_omega
    rw [eq]; exact this)
  exact ⟨Int.ofBytes bs, by simp only [Mem.loadInt, Mem.loadBytes, hbs, Option.map_some]⟩

private theorem storeBelow (s : MachineData) (top : BitVec 64) (size : Nat)
    (stack : StackPresent s.dmem top size) (addr : BitVec 64) (k : Nat) (at_ : addr = top - BitVec.ofNat 64 k)
    {w : Width} (fits : w.bytes ≤ k) (inside : k ≤ size) (v : w.type) (ret : MachineData → Effects)
    (post : MachineState → Prop) :
    (s.store addr v ret).All post ↔ (ret { s with dmem := s.dmem.storeInt addr w.bytes v.toInt }).All post := by
  obtain ⟨old, hold⟩ := loadPresent s.dmem top size stack addr k w.bytes at_ fits inside
  unfold MachineData.store
  rw [Kraken.Effects.All_require_write_access]
  simp only [hold]

private theorem stackStore {m : DataMem} {top : BitVec 64} {size : Nat} (stack : StackPresent m top size)
    (a : BitVec 64) (n : Nat) (v : Int) : StackPresent (m.storeInt a n v) top size := by
  intro k low high
  have := stack k low high
  simp only [Mem.storeInt, Mem.storeBytes, Std.ExtHashMap.get?_eq_getElem?] at this ⊢
  change (m ∪ _)[_]?.isSome = true
  rw [Std.ExtHashMap.getElem?_union]
  simp [this]

private theorem getLow64 (regs : Reg64s) (r : Reg64) : regs.get (.low r .W64) = regs.get64 r := by
  simp [Reg64s.get, Reg.base, Reg.offset, BitVec.take, BitVec.drop, Width.bits]

private theorem getLow32 (regs : Reg64s) (r : Reg64) :
    regs.get (.low r .W32) = (regs.get64 r).setWidth 32 := by
  simp [Reg64s.get, Reg.base, Reg.offset, BitVec.take, BitVec.drop, Width.bits, BitVec.setWidth_eq_extractLsb']

private theorem setLow64 (regs : Reg64s) (r : Reg64) (v : BitVec 64) :
    regs.set (.low r .W64) v = regs.set64 r v := rfl

private theorem setLow32 (regs : Reg64s) (r : Reg64) (v : BitVec 32) :
    regs.set (.low r .W32) v = regs.set64 r (v.setWidth 64) := rfl

private theorem setLow8 (regs : Reg64s) (r : Reg64) (v : BitVec 8) :
    regs.set (.low r .W8) v = regs.set64 r ((regs.get64 r).replaceLow v) := rfl

private theorem borrow (a b : BitVec 64) :
    ((a - b).unsigned != a.unsigned - b.unsigned) = decide (a.toNat < b.toNat) := by
  simp only [BitVec.unsigned, BitVec.toNat_sub]
  by_cases h : a.toNat < b.toNat
  · have := b.isLt
    simp only [h, decide_true, bne_iff_ne, ne_eq]
    omega
  · have := a.isLt
    simp only [h, decide_false, bne_eq_false_iff_eq]
    omega

private theorem cmovbeKeeps (x : BitVec 64) :
    (if (decide (x.toNat < (x - x.ushiftRight 1).toNat) || x - (x - x.ushiftRight 1) == BitVec.zero 64) = true
      then x - x.ushiftRight 1 else x) = x := by
  have half : (x.ushiftRight 1).toNat = x.toNat / 2 := by
    simp [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  split
  · rename_i h
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, BitVec.zero_eq] at h
    rcases h with h | h
    · bv_omega
    · generalize x.ushiftRight 1 = y at h ⊢
      bv_omega
  · rfl

private theorem forgetStatus {e : Executable} {post : MachineState → Prop} {regs : Reg64s} {zmms : RegZmms}
    {status : StatusFlags} {df : Bool} {dmem : DataMem} {pc : Int64}
    (next : ∀ status : StatusFlags, Eventually (step1 e) post ⟨⟨regs, zmms, status, df, dmem⟩, pc⟩) :
    Eventually (step1 e) post ⟨⟨regs, zmms, status, df, dmem⟩, pc⟩ :=
  next status

/-- Steps the row at index `i` of `sortEntryCode` and unfolds Kraken's semantics of its directive. -/
local macro "sort_step" placed:ident i:num : tactic => `(tactic| (
  refine stepThen ((rowStep $placed (List.mem_of_getElem? (i := $i) rfl) _ _).mpr ?_)
  simp only [Directives.interp, Directive.interp, Instr.interp, Operation.interp, Operand.interp,
    RegOrMem.interp, MachineData.set, MachineData.setReg, Kraken.Effects.All, getLow64, getLow32, setLow64,
    setLow32, Reg64s.get64, Reg64s.set64, Width.bytesv, Width.bytes, Width.bits, UInt64.toBitVec_ofBitVec,
    ConstExpr.interp!, Int64.toBitVec_ofNat, BitVec.truncate_eq_setWidth, BitVec.setWidth_eq, BitVec.sub_sub,
    BitVec.reduceAdd, AddrExpr.interp, BitVec.toAddressSize, AddressSize.address_size, BitVec.signed, Int.add_zero,
    BitVec.zeroExtend_eq_setWidth, BitVec.ofInt_add, BitVec.ofInt_toInt, Int64.toInt_ofNat, BitVec.ofInt_ofNat,
    Int64.size, Int.reduceBmod, Int.cast_ofNat_Int, Int.reduceNatCast, BitVec.take, BitVec.extractLsb'_eq_self,
    BitVec.add_zero, ShiftCountExpr.interpMasked, ShiftCountExpr.interp, BitVec.reduceExtractLsb',
    BitVec.reduceToNat, Nat.reduceAnd, Nat.reduceBEq, Nat.reduceLT, ↓reduceIte, Bool.false_eq_true, Nat.reduceSub,
    beq_self_eq_true, CondCode.interp, StatusFlags.from_result, borrow, setLow8, BitVec.xor_self,
    RelRegOrMem.interp]))

/-- Reduces a store `k` bytes below `top`, inside the stack that `stack` makes present, to `Mem.storeInt`. -/
local macro "sort_store" stack:ident top:term:max size:num k:num : tactic => `(tactic| (
  rw [storeBelow _ $top $size ?stack _ $k ?addr (by decide) (by decide)]
  case stack => repeat (first | exact $stack | apply stackStore)
  case addr =>
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits] <;> omega
  simp only [Kraken.Effects.All]))

private theorem reachedAs {e : Executable} {post : MachineState → Prop} {t u : MachineState} (eq : t = u)
    (next : Eventually (step1 e) post u) : Eventually (step1 e) post t :=
  eq ▸ next

/-- The memory of `s` after the stores of `driftsort_main`'s prefix, below the entry RSP `r`: R15, R14, R12 and RBX
at `r - 8` to `r - 32`, zero at the probe slot `r - 4128`, RAX at `r - 4136` and the return address `0x400744` at
`r - 4144`, eight bytes each. -/
def driftsortMainWrites (s : MachineData) : DataMem :=
  let r := s.regs.rsp.toBitVec
  ((((((s.dmem.storeInt (r - 8) 8 s.regs.r15.toBitVec.toInt).storeInt (r - 16) 8 s.regs.r14.toBitVec.toInt).storeInt
    (r - 24) 8 s.regs.r12.toBitVec.toInt).storeInt (r - 32) 8 s.regs.rbx.toBitVec.toInt).storeInt
    (r - 4128) 8 0).storeInt (r - 4136) 8 s.regs.rax.toBitVec.toInt).storeInt (r - 4144) 8 0x400744

/-- The entry state of `drift::sort` after the prefix of `driftsort_main` from `s`, with status flags `status`:
RAX `n >>> 1`, RBX and R9 the entry RDX, RCX 512, RDX entry RSP - 4128, RSP entry RSP - 4144, R8 1 if `n < 65`
and 0 otherwise, R14 `n`, where `n` is RSI, and memory `driftsortMainWrites s`. -/
def driftSortEntryState (s : MachineData) (status : StatusFlags) : MachineData :=
  { s with
    regs := { s.regs with
      rax := s.regs.rsi >>> 1
      rbx := s.regs.rdx
      rcx := 0x200
      rdx := s.regs.rsp - 4128
      rsp := s.regs.rsp - 4144
      r8 := if s.regs.rsi < 0x41 then 1 else 0
      r9 := s.regs.rdx
      r14 := s.regs.rsi }
    status
    dmem := driftsortMainWrites s }

/-- The prefix of `driftsort_main` as a run. For an executable with `SortEntryAt`, when RSI is at most 512 and the
4144 bytes below RSP are present: if `post` eventually holds from `driftSortEntryState s status` at `0x4007d0` for
each `status`, it eventually holds from `0x4006e0`. -/
theorem driftsortMainEntersDriftSort {e : Executable} (placed : SortEntryAt e) (s : MachineData)
    (bound : s.regs.rsi.toNat ≤ 512) (stack : StackPresent s.dmem s.regs.rsp.toBitVec 4144)
    (post : MachineState → Prop)
    (continueFrom : ∀ status, Eventually (step1 e) post ⟨driftSortEntryState s status, 0x4007d0⟩) :
    Eventually (step1 e) post ⟨s, 0x4006e0⟩ := by
  sort_step placed 0
  sort_store stack s.regs.rsp.toBitVec 4144 8
  sort_step placed 1
  sort_store stack s.regs.rsp.toBitVec 4144 16
  sort_step placed 2
  sort_store stack s.regs.rsp.toBitVec 4144 24
  sort_step placed 3
  sort_store stack s.regs.rsp.toBitVec 4144 32
  sort_step placed 4
  refine forgetStatus fun _ => ?_
  sort_step placed 5
  sort_store stack s.regs.rsp.toBitVec 4144 4128
  sort_step placed 6
  sort_store stack s.regs.rsp.toBitVec 4144 4136
  sort_step placed 7
  sort_step placed 8
  sort_step placed 9
  intro _
  refine forgetStatus fun _ => ?_
  sort_step placed 10
  sort_step placed 11
  refine forgetStatus fun _ => ?_
  sort_step placed 12
  sort_step placed 13
  sort_step placed 14
  have belowMillion : s.regs.rsi.toBitVec.toNat < 1000000 := by simp only [UInt64.toNat_toBitVec]; omega
  simp only [belowMillion, decide_true, ↓reduceIte]
  refine forgetStatus fun _ => ?_
  sort_step placed 15
  sort_step placed 16
  rw [cmovbeKeeps]
  refine forgetStatus fun _ => ?_
  sort_step placed 17
  sort_step placed 18
  have below513 : s.regs.rsi.toBitVec.toNat < 513 := by simp only [UInt64.toNat_toBitVec]; omega
  simp only [below513, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
  refine forgetStatus fun _ => ?_
  sort_step placed 19
  intro _
  refine forgetStatus fun _ => ?_
  sort_step placed 20
  sort_step placed 21
  refine forgetStatus fun status => ?_
  sort_step placed 22
  sort_step placed 23
  sort_step placed 24
  sort_step placed 25
  sort_store stack s.regs.rsp.toBitVec 4144 4144
  refine reachedAs ?_ (continueFrom status)
  congr 1
  congr 1
  congr 1
  · apply UInt64.toBitVec_inj.mp
    change s.regs.rsp.toBitVec - 4136#64 + 8#64 = s.regs.rsp.toBitVec - 4128#64
    bv_omega
  · have below : decide (s.regs.rsi.toBitVec.toNat < 65) = decide (s.regs.rsi < 65) := by
      simp [UInt64.lt_iff_toNat_lt]
    by_cases h : s.regs.rsi < 65 <;> simp only [below, h, decide_true, decide_false, ↓reduceIte] <;> rfl

/-- The memory of `s` after the stores of `drift::sort`'s prefix, below the entry RSP `q`: RBP, R15, R14, R13, R12
and RBX at `q - 8` to `q - 48`, then, in the frame from `q - 808`, R9 at `q - 792`, the low 32 bits of R8 at
`q - 732` (four bytes) and RDI at `q - 776`. -/
def driftSortWrites (s : MachineData) : DataMem :=
  let q := s.regs.rsp.toBitVec
  ((((((((s.dmem.storeInt (q - 8) 8 s.regs.rbp.toBitVec.toInt).storeInt (q - 16) 8 s.regs.r15.toBitVec.toInt).storeInt
    (q - 24) 8 s.regs.r14.toBitVec.toInt).storeInt (q - 32) 8 s.regs.r13.toBitVec.toInt).storeInt
    (q - 40) 8 s.regs.r12.toBitVec.toInt).storeInt (q - 48) 8 s.regs.rbx.toBitVec.toInt).storeInt
    (q - 792) 8 s.regs.r9.toBitVec.toInt).storeInt (q - 732) 4 (s.regs.r8.toBitVec.setWidth 32).toInt).storeInt
    (q - 776) 8 s.regs.rdi.toBitVec.toInt

/-- The state at `0x400805` after the prefix of `drift::sort` from `s`, with status flags `status`: RAX `2^62 / n`,
RDX `2^62 % n`, RSP entry RSP - 808, R9 the entry RCX, R11 the entry RDX, where `n` is RSI, and memory
`driftSortWrites s`. -/
def driftSortAfterDivide (s : MachineData) (status : StatusFlags) : MachineData :=
  { s with
    regs := { s.regs with
      rax := .ofNat (2 ^ 62 / s.regs.rsi.toNat)
      rdx := .ofNat (2 ^ 62 % s.regs.rsi.toNat)
      rsp := s.regs.rsp - 808
      r9 := s.regs.rcx
      r11 := s.regs.rdx }
    status
    dmem := driftSortWrites s }

/-- The prefix of `drift::sort` through its divide as a run. For an executable with `SortEntryAt`, when RSI is
positive and the 792 bytes below RSP, the span down to the lowest store at RSP - 792, are present: if `post`
eventually holds from `driftSortAfterDivide s status` at `0x400805` for each `status`, it eventually holds from
`0x4007d0`. -/
theorem driftSortRunsDivide {e : Executable} (placed : SortEntryAt e) (s : MachineData)
    (positive : 0 < s.regs.rsi.toNat) (stack : StackPresent s.dmem s.regs.rsp.toBitVec 792)
    (post : MachineState → Prop)
    (continueFrom : ∀ status, Eventually (step1 e) post ⟨driftSortAfterDivide s status, 0x400805⟩) :
    Eventually (step1 e) post ⟨s, 0x4007d0⟩ := by
  sort_step placed 26
  sort_store stack s.regs.rsp.toBitVec 792 8
  sort_step placed 27
  sort_store stack s.regs.rsp.toBitVec 792 16
  sort_step placed 28
  sort_store stack s.regs.rsp.toBitVec 792 24
  sort_step placed 29
  sort_store stack s.regs.rsp.toBitVec 792 32
  sort_step placed 30
  sort_store stack s.regs.rsp.toBitVec 792 40
  sort_step placed 31
  sort_store stack s.regs.rsp.toBitVec 792 48
  sort_step placed 32
  refine forgetStatus fun _ => ?_
  sort_step placed 33
  sort_store stack s.regs.rsp.toBitVec 792 792
  sort_step placed 34
  sort_store stack s.regs.rsp.toBitVec 792 732
  sort_step placed 35
  sort_step placed 36
  sort_step placed 37
  sort_store stack s.regs.rsp.toBitVec 792 776
  sort_step placed 38
  sort_step placed 39
  intro _
  have divAt : e.directivesAtAddress 0x400802 = [divqRsi] :=
    placed.directiveAt _ _ (List.mem_of_getElem? (i := 40) rfl)
  refine stepThen
    ((DivSteps.sortDivqPow62 [] divAt _ ?low ?high s.regs.rsi.toNat ?divisor ?positive _).mpr fun status => ?_)
  case low => rfl
  case high => rfl
  case divisor => rfl
  case positive => exact positive
  refine reachedAs ?_ (continueFrom status)
  have slot (k : Nat) (low : k ≤ 808) :
      s.regs.rsp.toBitVec - 808#64 + BitVec.ofNat 64 k = s.regs.rsp.toBitVec - BitVec.ofNat 64 (808 - k) := by
    bv_omega
  rw [slot 16 (by decide), slot 76 (by decide), slot 32 (by decide)]
  rfl

private theorem stackBelow {m : DataMem} {top : BitVec 64} {size : Nat} (stack : StackPresent m top size)
    (depth inner : Nat) (fits : depth + inner ≤ size) :
    StackPresent m (top - BitVec.ofNat 64 depth) inner := by
  intro k low high
  have eq : top - BitVec.ofNat 64 depth - BitVec.ofNat 64 k = top - BitVec.ofNat 64 (depth + k) := by
    bv_omega
  rw [eq]
  exact stack (depth + k) (by omega) (by omega)

/-- The state at `0x400805` after both prefixes from `s`, with status flags `status`: `driftSortAfterDivide` from
`driftSortEntryState`. RSI keeps the length `n`, RAX is `2^62 / n`, RDX `2^62 % n`, RCX and R9 are 512, R11 entry
RSP - 4128, RSP entry RSP - 4952, and memory holds the stores of both prefixes. -/
def sortEntryAfterDivide (s : MachineData) (status : StatusFlags) : MachineData :=
  driftSortAfterDivide (driftSortEntryState s s.status) status

/-- The sort entry from `driftsort_main` through the divide of `drift::sort` as a run. For an executable with
`SortEntryAt`, when RSI is from 1 to 512 and the 4936 bytes below RSP, the span down to the lowest store, are
present: if `post` eventually holds from `sortEntryAfterDivide s status` at `0x400805` for each `status`, it
eventually holds from `0x4006e0`. -/
theorem sortEntryRunsDivide {e : Executable} (placed : SortEntryAt e) (s : MachineData)
    (positive : 0 < s.regs.rsi.toNat) (bound : s.regs.rsi.toNat ≤ 512)
    (stack : StackPresent s.dmem s.regs.rsp.toBitVec 4936) (post : MachineState → Prop)
    (continueFrom : ∀ status, Eventually (step1 e) post ⟨sortEntryAfterDivide s status, 0x400805⟩) :
    Eventually (step1 e) post ⟨s, 0x4006e0⟩ := by
  have mainStack : StackPresent s.dmem s.regs.rsp.toBitVec 4144 := by
    simpa using stackBelow stack 0 4144 (by decide)
  refine driftsortMainEntersDriftSort placed s bound mainStack post fun entryStatus => ?_
  refine driftSortRunsDivide placed (driftSortEntryState s entryStatus) positive ?_ post
    fun status => continueFrom status
  have shifted := stackBelow stack 4144 792 (by decide)
  simp only [driftSortEntryState, driftsortMainWrites, UInt64.toBitVec_sub]
  repeat apply stackStore
  exact shifted

end StackOffsetsX64.SortEntry
