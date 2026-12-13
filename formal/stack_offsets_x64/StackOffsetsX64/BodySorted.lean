module

public import StackOffsetsX64.BodyCalls
public import StackOffsetsX64.SortContracts
import StackOffsetsX64.MachineSteps

/-!
# The run of `stack_offsets` for 2 to 96 entries, under the sort contracts

For an input of `n` exponents, `2 ≤ n ≤ 96`, the body of `stack_offsets` allocates `order` (`8 n` bytes), fills it
with the indices `0` to `n - 1`, sorts it by calling `insertion_sort_shift_left` (`n ≤ 20`) or `driftsort_main`
(`n ≥ 21`), allocates `offsets` (`8 n` zero bytes), writes each block's offset in the sorted order while it sums the
total, and returns the vector with the log size of the total. Here the two sort functions are not run: their
contracts, `SortContracts.InsertionSortContract` and `SortContracts.DriftsortMainContract`, are premises, and the
theorems hold for an executable whose code at `0x401fc0` and `0x4006e0` meets them.

* `stackOffsetsOutcomeUnderSortContracts`: from `0x400120` under `SortedEntry`, with `FixtureAt e` and the two
  contracts on `step1 e`, every run either returns to `0x400449` in `SortedReturned`, when the cursor rounded up to 8
  leaves `16 n` bytes below `0x78000000`, or reaches the first `ud2` at `0x400580`, when either allocator returns
  null (`BodyCalls.bodyAllocNullReachesUd2`, `BodyCalls.bodyZeroedNullReachesUd2`).
* `stackOffsetsReturnsUnderSortContracts`: the run returns in `SortedReturned` when both blocks fit.
* `sortedPremisesSatisfiable`: for each `n` from 2 to 96, one state with `fixtureText` meets `SortedEntry` with room
  for both blocks.

`SortedReturned` states the result against `stackOffsets`, a pure Lean specification of `stack_offsets`: the blocks
`2 ^ sizes[i]` laid end to end, largest first and ties by index, their offsets, and `log2Ceil` of the total. Its
definition, with `bitLength` and `log2Ceil`, is the text of `LeanVM.Protocol.Verifier.stackOffsets`
(`formal/Statement/Verifier/Layout.lean`) and of `bitLength` and `log2Ceil` (`formal/Statement/Keccak.lean`), in this
project's namespace: the project requires Kraken alone, not `Statement`. The run computes the sorted order as
`List.mergeSort` with `WordArrays.keyLe`, which is the order of `stackOffsets` (`order_eq`), the offsets by the loop at
`0x400230`, which `place` steps, and the log size from the `bsr` at `0x400269` of the total less one, with the total
at least 2.

The run's parts, each a lemma: the prologue to the call of `__rust_alloc`; `BodyCalls.bodyAllocCallReturns`; the
fill of `order` (an unrolled loop of eight stores for `n ≥ 8`, `unrolledFill`, and a loop of one store,
`remainderFill`) and the stores of the sort closure's captures; the call of the sort and its contract
(`sortCallReturns`); `BodyCalls.bodyZeroedCallReturns`; the loop that writes the offsets (`offsetsLoop`); and the log
size, the result's stores and the epilogue (`totalReachesReturn`). Memory is tracked through `WordArrays.WordsAt`,
`WordArrays.Unchanged` and `WordArrays.KeepsPresent`, not through towers of stores.

The premises of `SortedEntry` are explicit and local to the fixture's entry, as `Singleton.SingletonEntry`'s are,
with the input of `n` words below the GOT slot of `memcpy`, each below 64, their blocks' total below `2 ^ 64`, the
stack present down to the bottom of the sort's window, the `2 n` arena qwords present, `memcpy`'s entry in its GOT
slot for `n ≥ 21`, and DF clear, which the sort contracts take. They do not follow from the loader or from `_start`
in any theorem. Not stated here: what the sort functions do, which their contracts assume; what holds at each step
before the run's end; and who owns the blocks, which needs the runtime's invariant that no live object lies at or
above the cursor.
-/

@[expose] public section

namespace StackOffsetsX64.BodySorted

open Allocator MachineSteps BodyCalls WordArrays SortContracts
open PanicPaths (PanicAt callPush framePush)
open TextLookup (Executes)

/-! ## The specification -/

/-- The number of bits of `n`, zero for zero. -/
def bitLength (n : Nat) : Nat := if n = 0 then 0 else Nat.log2 n + 1

/-- `log2_ceil`: the bit length of `value - 1`, the least `h` with `value ≤ 2 ^ h`, and zero for zero. -/
def log2Ceil (value : Nat) : Nat := bitLength (value - 1)

/-- `stack_offsets`: blocks of `2 ^ size` laid end to end, largest first, ties by index; their offsets, and the
log size of the total. -/
def stackOffsets (sizes : List Nat) : List Nat × Nat :=
  let size := fun i ↦ sizes.getD i 0
  let order := (List.range sizes.length).mergeSort fun i j ↦
    decide (size j < size i) || (decide (size i = size j) && decide (i ≤ j))
  let placed := order.foldl (fun (acc : List Nat × Nat) i ↦
    (acc.1.set i acc.2, acc.2 + 2 ^ size i)) (List.replicate sizes.length 0, 0)
  (placed.1, log2Ceil placed.2)

/-- The stack window of the sort call for `n` entries: `insertion_sort_shift_left`'s up to 20 entries, and
`driftsort_main`'s from 21. -/
def sortStackBytes (n : Nat) : Nat := if n ≤ 20 then insertionSortStackBytes else driftsortMainStackBytes n

/-- One step of the loop that places the blocks: the block `i` at the running total, which grows by its size. -/
private def place (sizes : List Nat) (acc : List Nat × Nat) (i : Nat) : List Nat × Nat :=
  (acc.1.set i acc.2, acc.2 + 2 ^ sizes.getD i 0)

/-- The order of `stackOffsets` is `keyLe`'s. -/
private theorem order_eq (sizes : List Nat) :
    (fun i j ↦ decide (sizes.getD j 0 < sizes.getD i 0) ||
      (decide (sizes.getD i 0 = sizes.getD j 0) && decide (i ≤ j))) = keyLe sizes := by
  funext i j
  simp only [keyLe, keyLt]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
    decide_eq_false_iff_not, Bool.and_eq_false_iff]
  omega

/-- The order in which `stack_offsets` places the blocks: the indices sorted by the key. -/
private def blockOrder (sizes : List Nat) : List Nat := (List.range sizes.length).mergeSort (keyLe sizes)

/-- The offsets and the total after the loop that places the blocks. -/
private def placed (sizes : List Nat) : List Nat × Nat :=
  (blockOrder sizes).foldl (place sizes) (List.replicate sizes.length 0, 0)

/-- `stackOffsets` as the loop that places the blocks in the key order. -/
private theorem stackOffsets_eq (sizes : List Nat) :
    stackOffsets sizes = ((placed sizes).1, log2Ceil (placed sizes).2) := by
  simp only [stackOffsets, order_eq]
  rfl

/-- The running total of the loop is its start plus the sizes of the blocks it placed. -/
private theorem place_total (sizes : List Nat) : ∀ (l : List Nat) (acc : List Nat × Nat),
    (l.foldl (place sizes) acc).2 = acc.2 + (l.map fun i => 2 ^ sizes.getD i 0).sum
  | [], acc => by simp
  | i :: l, acc => by
    rw [List.foldl_cons, place_total sizes l, List.map_cons, List.sum_cons]
    simp only [place]
    omega

/-- The loop keeps the length of the offsets. -/
private theorem place_length (sizes : List Nat) : ∀ (l : List Nat) (acc : List Nat × Nat),
    (l.foldl (place sizes) acc).1.length = acc.1.length
  | [], _ => rfl
  | i :: l, acc => by rw [List.foldl_cons, place_length sizes l]; simp [place]

/-- The sizes of the blocks in any order of the indices sum to the sizes' total. -/
private theorem order_total (sizes : List Nat) {order : List Nat} (perm : order.Perm (List.range sizes.length)) :
    (order.map fun i => 2 ^ sizes.getD i 0).sum = (sizes.map (2 ^ ·)).sum := by
  rw [(perm.map _).sum_nat]
  congr 1
  refine List.ext_getElem (by simp) fun i h _ => ?_
  have hi : i < sizes.length := by simpa using h
  simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    Option.getD_some]

/-! ## Memory -/

/-- A load of `len` bytes at `a` returns a value when the `n` bytes from `base` are present and contain the `len`
bytes from `a`. -/
private theorem presentWithin {m : DataMem} {base a : BitVec 64} {n len : Nat} (present : (m.loadInt base n).isSome)
    (inside : base.toNat ≤ a.toNat ∧ a.toNat + len ≤ base.toNat + n) : (m.loadInt a len).isSome := by
  refine loadInt_isSome.mpr fun i hi => ?_
  have byte := loadInt_isSome.mp present (a.toNat - base.toNat + i) (by omega)
  have eq : base + BitVec.ofNat 64 (a.toNat - base.toNat + i) = a + BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    have := a.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rwa [eq] at byte

/-- A store keeps a load that returns a value returning one. -/
private theorem storeKeepsLoadSome {m : DataMem} {a : BitVec 64} {n : Nat} (present : (m.loadInt a n).isSome)
    (b : BitVec 64) (k : Nat) (v : Int) : ((m.storeInt b k v).loadInt a n).isSome :=
  loadInt_isSome.mpr fun i hi => storeKeepsPresent (loadInt_isSome.mp present i hi) b k v

/-! ## Steps of the body's rows -/

/-- A run from a state holds for its flags when it holds for every value of the flags. -/
private theorem forgetStatus {e : Executable} {post : MachineState → Prop} {regs : Reg64s} {zmms : RegZmms}
    {status : StatusFlags} {df : Bool} {dmem : DataMem} {pc : Int64}
    (next : ∀ status : StatusFlags, Eventually (step1 e) post ⟨⟨regs, zmms, status, df, dmem⟩, pc⟩) :
    Eventually (step1 e) post ⟨⟨regs, zmms, status, df, dmem⟩, pc⟩ :=
  next status

/-- Steps the body's row at index `i` and unfolds Kraken's semantics of its directive, folding the constants. -/
local macro "row_step" placed:ident i:num : tactic => `(tactic| (
  refine stepThen ((TextLookup.RowsAt.executes $placed (i := $i) rfl _ _).mpr ?_)
  simp only [Directives.interp, Directive.interp, Instr.interp, Operation.interp, Operand.interp,
    RegOrMem.interp, RelRegOrMem.interp, MachineData.set, MachineData.setReg, MachineData.load, MachineData.store,
    Kraken.Effects.All, Kraken.Effects.All_require_read_access, Kraken.Effects.All_require_write_access,
    get_low64, get_low32, set_low64, set_low32, Reg64s.get64, Reg64s.set64, Width.bytesv, Width.bytes, Width.bits,
    UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofNat, UInt64.toBitVec_ofNat', ConstExpr.interp!,
    Int64.toBitVec_ofNat, BitVec.truncate_eq_setWidth, BitVec.setWidth_eq, BitVec.sub_sub, BitVec.reduceAdd,
    BitVec.reduceSetWidth, BitVec.reduceAnd, BitVec.reduceToInt, BitVec.reduceOfInt, BitVec.reduceXOr,
    BitVec.reduceHShiftLeft, Int.reduceMul, AddrExpr.interp, BitVec.toAddressSize, AddressSize.address_size,
    BitVec.signed, Int.add_zero, BitVec.zeroExtend_eq_setWidth, BitVec.ofInt_add, BitVec.ofInt_toInt,
    Int64.toInt_ofNat, BitVec.ofInt_ofNat, Int64.size, Int.reduceBmod, Int.cast_ofNat_Int, Int.reduceNatCast,
    BitVec.take, BitVec.extractLsb'_eq_self, BitVec.add_zero, BitVec.reduceExtractLsb', BitVec.reduceToNat,
    Nat.reduceAnd, Nat.reduceBEq, Nat.reduceLT, ↓reduceIte, Bool.false_eq_true, Nat.reduceSub, beq_self_eq_true,
    StatusFlags.from_result, BitVec.xor_self, BitVec.zero_eq, Bool.not_true, Bool.not_false, Bool.true_eq_false,
    CondCode.interp, Bool.cond_false, Bool.cond_true]))

/-- `row_step`, then the subtractions of constants. -/
local macro "body_step" placed:ident i:num : tactic => `(tactic| (
  row_step $placed $i
  try simp only [BitVec.reduceSub, BitVec.zero_eq, beq_self_eq_true, Bool.not_true, Bool.not_false,
    Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte]))

/-- Discharges the absent case of a store or load whose eight bytes lie in the `n` bytes that `present` makes
present, through the stores since. `presentWithin` comes first: at a fixed address it is decided at once, while
`exact` against a window of another length unfolds both loads before it fails. -/
local macro "mem_present" present:term : tactic => `(tactic| (
  split
  rotate_left
  · rename_i none
    refine absurd none (Option.isSome_iff_ne_none.mp ?_)
    repeat apply storeKeepsLoadSome
    first | exact presentWithin $present (by decide) | exact $present
  simp only [Kraken.Effects.All]))


/-- Resolves a load whose eight bytes the rewrite `known` gives, through the stores since at addresses apart from
them. -/
local macro "mem_load" known:term : tactic => `(tactic| (
  split
  rotate_left
  · rename_i none
    repeat rw [storeKeepsLoad _ _ _ _ (by decide)] at none
    rw [$known:term] at none
    cases none
  rename_i v loaded
  repeat rw [storeKeepsLoad _ _ _ _ (by decide)] at loaded
  rw [$known:term] at loaded
  cases loaded
  simp only [Kraken.Effects.All]))

/-- Rewrites the eight-byte loads of stores apart from the load at hand away. -/
local macro "keep_loads" : tactic => `(tactic|
  repeat rw [storeKeepsLoad _ _ _ _
    (by first | decide | (simp only [BitVec.toNat_ofNat, UInt64.toNat_toBitVec] at *; omega))])

/-! ## The prologue, to the call of `__rust_alloc` -/

/-- Memory after the prologue's pushes of R15, R14, R13, R12 and RBX below the entry RSP `0x10010ff8`. -/
private def prologueWrites (s : MachineData) : DataMem :=
  ((((s.dmem.storeInt 0x10010ff0#64 8 s.regs.r15.toBitVec.toInt).storeInt 0x10010fe8#64 8
    s.regs.r14.toBitVec.toInt).storeInt 0x10010fe0#64 8 s.regs.r13.toBitVec.toInt).storeInt 0x10010fd8#64 8
    s.regs.r12.toBitVec.toInt).storeInt 0x10010fd0#64 8 s.regs.rbx.toBitVec.toInt

/-- The state at the call of `__rust_alloc` at `0x40014b` for `n` entries: the five registers pushed, 32 bytes
reserved, the length in RBX, the result pointer in R14, the input pointer in R15, the size `8 n` in R12 and RDI and
the alignment 8 in RSI. -/
private def prologueState (s : MachineData) (n : Nat) (status : StatusFlags) : MachineData :=
  { s with
    regs := { s.regs with
      rsp := 0x10010fb0
      rbx := .ofNat n
      r12 := .ofNat (8 * n)
      r14 := s.regs.rdi
      r15 := s.regs.rsi
      rsi := 8
      rdi := .ofNat (8 * n) }
    status
    dmem := prologueWrites s }

/-- The prologue of the body for `n` entries, `1 ≤ n ≤ 96`, from `0x400120` to the call of `__rust_alloc` at
`0x40014b`. -/
private theorem prologueReachesAllocCall {e : Executable} (body : Body.BodyAt e) (s : MachineData) (n : Nat)
    (rsp : s.regs.rsp = 0x10010ff8) (length : s.regs.rdx = .ofNat n) (range : 1 ≤ n ∧ n ≤ 96)
    (stack : (s.dmem.loadInt 0x10010f98#64 96).isSome) (post : MachineState → Prop)
    (next : ∀ status, Eventually (step1 e) post ⟨prologueState s n status, 0x40014b⟩) :
    Eventually (step1 e) post ⟨s, 0x400120⟩ := by
  obtain ⟨⟨rax, rbx, rcx, rdx, rsi, rdi, rsp', rbp, r8, r9, r10, r11, r12, r13, r14, r15⟩, zmms, status, df,
    dmem⟩ := s
  simp only at rsp length stack
  subst rsp length
  body_step body 0
  mem_present stack
  body_step body 1
  mem_present stack
  body_step body 2
  mem_present stack
  body_step body 3
  mem_present stack
  body_step body 4
  mem_present stack
  body_step body 5
  refine forgetStatus fun _ => ?_
  body_step body 6
  body_step body 7
  refine stepThen (testSelf64Step (body.executes (i := 8) rfl) _ _ fun status zf => ?_)
  refine stepThen (jccStep (body.executes (i := 9) rfl) (body.labelAt "so_40016e" 0x40016e (by decide)) _ _ ?_)
  have notTaken : status.zf = false := Bool.eq_false_iff.mpr fun taken => by
    have zero := zf.mp taken
    simp only [Reg64s.get64, UInt64.toBitVec_ofNat'] at zero
    have := congrArg BitVec.toNat zero
    have zeroNat : BitVec.toNat (0 : BitVec 64) = 0 := rfl
    simp only [BitVec.toNat_ofNat, zeroNat] at this
    omega
  simp only [CondCode.interp, notTaken, Bool.cond_false, Int64.reduceOfNat, Int64.reduceAdd]
  body_step body 10
  body_step body 11
  body_step body 12
  body_step body 13
  have size : 0#64 + BitVec.ofInt 64 ((BitVec.ofNat 64 n).toInt * 8) = BitVec.ofNat 64 (8 * n) := by
    rw [toIntSmall _ (by simp only [BitVec.toNat_ofNat]; omega)]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
    omega
  rw [size]
  exact next status

/-! ## From the total to the return -/

/-- Memory after the body writes the result for `n` entries through RDI `0x405008`: the capacity `n`, the data
pointer `q`, the length `n` and the log size `log`. -/
private def resultWrites (m : DataMem) (q n : Nat) (log : UInt64) : DataMem :=
  (((m.storeInt 0x405008#64 8 (BitVec.ofNat 64 n).toInt).storeInt 0x405010#64 8 (BitVec.ofNat 64 q).toInt).storeInt
    0x405018#64 8 (BitVec.ofNat 64 n).toInt).storeInt 0x405020#64 8 log.toBitVec.toInt

/-- The log size that the rows `xor $-64,%rcx` and `add $0x41,%rcx` compute from the result `c` of the `bsr`. -/
private def logSize (c : UInt64) : UInt64 := .ofBitVec (65 + (c.toBitVec ^^^ (-64 : Int64).toBitVec))

/-- The state at the return address `0x400449` after the body's epilogue from `x` at `0x40026d`: the log size in
RCX, RBX and R12 to R15 popped from the values `vbx` to `v15` that the stack holds, RSP `0x10011000` and the result
written. -/
private def returnState (x : MachineData) (q n : Nat) (vbx v12 v13 v14 v15 : Int) (status : StatusFlags) :
    MachineData :=
  { x with
    regs := { x.regs with
      rcx := logSize x.regs.rcx
      rbx := .ofBitVec (.ofInt 64 vbx)
      r12 := .ofBitVec (.ofInt 64 v12)
      r13 := .ofBitVec (.ofInt 64 v13)
      r14 := .ofBitVec (.ofInt 64 v14)
      r15 := .ofBitVec (.ofInt 64 v15)
      rsp := 0x10011000 }
    status
    dmem := resultWrites x.dmem q n (logSize x.regs.rcx) }

/-- From `0x40026d`, after the `bsr`, the body computes the log size, writes the result through RDI `0x405008`,
restores RBX and R12 to R15 from the stack and returns to `0x400449`. -/
private theorem logReachesReturn {e : Executable} (body : Body.BodyAt e) (x : MachineData) (q n : Nat)
    (vbx v12 v13 v14 v15 : Int)
    (rax : x.regs.rax = .ofNat q) (rbx : x.regs.rbx = .ofNat n) (r14 : x.regs.r14 = 0x405008)
    (rsp : x.regs.rsp = 0x10010fb0) (result : (x.dmem.loadInt 0x405008#64 32).isSome)
    (savedRbx : x.dmem.loadInt 0x10010fd0#64 8 = some vbx) (savedR12 : x.dmem.loadInt 0x10010fd8#64 8 = some v12)
    (savedR13 : x.dmem.loadInt 0x10010fe0#64 8 = some v13) (savedR14 : x.dmem.loadInt 0x10010fe8#64 8 = some v14)
    (savedR15 : x.dmem.loadInt 0x10010ff0#64 8 = some v15)
    (returnSlot : x.dmem.loadInt 0x10010ff8#64 8 = some 0x400449)
    (post : MachineState → Prop)
    (next : ∀ status, post ⟨returnState x q n vbx v12 v13 v14 v15 status, 0x400449⟩) :
    Eventually (step1 e) post ⟨x, 0x40026d⟩ := by
  obtain ⟨⟨rax', rbx', rcx, rdx, rsi, rdi, rsp', rbp, r8, r9, r10, r11, r12, r13, r14', r15⟩, zmms, status, df,
    dmem⟩ :=
    x
  simp only at rax rbx r14 rsp result savedRbx savedR12 savedR13 savedR14 savedR15 returnSlot
  subst rax rbx r14 rsp
  body_step body 83
  intro _
  body_step body 84
  body_step body 85
  mem_present result
  body_step body 86
  mem_present result
  body_step body 87
  mem_present result
  body_step body 88
  mem_present result
  body_step body 89
  body_step body 90
  mem_load savedRbx
  body_step body 91
  mem_load savedR12
  body_step body 92
  mem_load savedR13
  body_step body 93
  mem_load savedR14
  body_step body 94
  mem_load savedR15
  body_step body 95
  mem_load returnSlot
  exact .done _ (next _)

/-- The log size from the `bsr` of `63 - c` for `c` below 64. -/
private theorem logSizeOfIndex : ∀ c : Fin 64,
    logSize (.ofBitVec (63#64 - BitVec.ofNat 64 c.val)) = .ofNat (64 - c.val) := by
  decide +kernel

/-- The log size from the `bsr` of a nonzero `x` is the bit length of `x`. -/
private theorem logSizeOfBsr (x : BitVec 64) (nonzero : x ≠ 0) :
    logSize (.ofBitVec (63#64 - x.clz)) = .ofNat (Nat.log2 x.toNat + 1) := by
  have upper := BitVec.toNat_lt_two_pow_sub_clz (x := x)
  have lower := BitVec.two_pow_sub_clz_le_toNat_of_ne_zero (by decide) nonzero
  have bound : x.clz.toNat < 64 := by
    have := BitVec.clz_le (x := x)
    rw [BitVec.le_def] at this
    have le : x.clz.toNat ≤ 64 := by simpa using this
    refine Nat.lt_of_le_of_ne le fun full => nonzero ?_
    rw [full] at upper
    exact BitVec.eq_of_toNat_eq (by simp at upper ⊢; omega)
  have log : Nat.log2 x.toNat = 63 - x.clz.toNat := by
    rw [Nat.log2_eq_iff (by intro zero; exact nonzero (BitVec.eq_of_toNat_eq (by simpa using zero)))]
    exact ⟨by simpa [show 64 - 1 - x.clz.toNat = 63 - x.clz.toNat by omega] using lower,
      by rwa [show 63 - x.clz.toNat + 1 = 64 - x.clz.toNat by omega]⟩
  have index := logSizeOfIndex ⟨x.clz.toNat, bound⟩
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at index
  rw [index, log, show 63 - x.clz.toNat + 1 = 64 - x.clz.toNat by omega]

/-- The log size of the total `t` is `log2Ceil t`, for `t ≥ 2`. -/
private theorem logSizeTotal {t : Nat} (two : 2 ≤ t) (small : t < 2 ^ 64) :
    logSize (.ofBitVec (63#64 - (BitVec.ofNat 64 (t - 1)).clz)) = .ofNat (log2Ceil t) := by
  rw [logSizeOfBsr _ (fun zero => by
    have := congrArg BitVec.toNat zero
    simp only [BitVec.toNat_ofNat] at this
    have : BitVec.toNat (0 : BitVec 64) = 0 := rfl
    omega)]
  simp only [log2Ceil, bitLength, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show t - 1 < 2 ^ 64 by omega),
    show t - 1 ≠ 0 by omega, ↓reduceIte]

/-- From `0x40025c`, with the total `t` from 2 to below `2 ^ 64` in RDX, the body computes `t - 1`, its `bsr` and
the log size `log2Ceil t`, writes the result through RDI `0x405008`, restores RBX and R12 to R15 from the stack and
returns to `0x400449`. -/
private theorem totalReachesReturn {e : Executable} (body : Body.BodyAt e) (x : MachineData) (q n t : Nat)
    (vbx v12 v13 v14 v15 : Int)
    (rax : x.regs.rax = .ofNat q) (rbx : x.regs.rbx = .ofNat n) (r14 : x.regs.r14 = 0x405008)
    (rsp : x.regs.rsp = 0x10010fb0) (rdx : x.regs.rdx = .ofNat t) (two : 2 ≤ t) (small : t < 2 ^ 64)
    (result : (x.dmem.loadInt 0x405008#64 32).isSome)
    (savedRbx : x.dmem.loadInt 0x10010fd0#64 8 = some vbx) (savedR12 : x.dmem.loadInt 0x10010fd8#64 8 = some v12)
    (savedR13 : x.dmem.loadInt 0x10010fe0#64 8 = some v13) (savedR14 : x.dmem.loadInt 0x10010fe8#64 8 = some v14)
    (savedR15 : x.dmem.loadInt 0x10010ff0#64 8 = some v15)
    (returnSlot : x.dmem.loadInt 0x10010ff8#64 8 = some 0x400449)
    (post : MachineState → Prop)
    (next : ∀ (rcx : UInt64) (status : StatusFlags), rcx = .ofNat (log2Ceil t) →
      post ⟨{ x with
        regs := { x.regs with
          rcx
          rdx := .ofNat (t - 1)
          rbx := .ofBitVec (.ofInt 64 vbx)
          r12 := .ofBitVec (.ofInt 64 v12)
          r13 := .ofBitVec (.ofInt 64 v13)
          r14 := .ofBitVec (.ofInt 64 v14)
          r15 := .ofBitVec (.ofInt 64 v15)
          rsp := 0x10011000 }
        status
        dmem := resultWrites x.dmem q n rcx }, 0x400449⟩) :
    Eventually (step1 e) post ⟨x, 0x40025c⟩ := by
  refine stepThen (cmp64RIStep (body.executes (i := 79) rfl) _ _ fun status cf _ => ?_)
  have noBorrow : status.cf = false := by
    rw [Bool.eq_false_iff]
    intro borrow
    have := cf.mp borrow
    simp only [Reg64s.get64, rdx, UInt64.toBitVec_ofNat', BitVec.toNat_ofNat, Width.bits] at this
    have one : (Int64.toBitVec 1).toNat = 1 := rfl
    omega
  obtain ⟨⟨rax', rbx', rcx, rdx', rsi, rdi, rsp', rbp, r8, r9, r10, r11, r12, r13, r14', r15⟩, zmms, status', df,
    dmem⟩ := x
  simp only at rax rbx r14 rsp rdx result savedRbx savedR12 savedR13 savedR14 savedR15 returnSlot
  subst rax rbx r14 rsp rdx
  row_step body 80
  have decremented : (-1 : Int64).toBitVec + BitVec.ofNat 64 t + BitVec.ofNat 64 status.cf.toNat =
      BitVec.ofNat 64 (t - 1) := by
    apply BitVec.eq_of_toNat_eq
    have one : (-1 : Int64).toBitVec = 18446744073709551615#64 := rfl
    simp only [one, noBorrow, BitVec.toNat_add, BitVec.toNat_ofNat, Bool.toNat_false]
    omega
  simp only [decremented]
  body_step body 81
  have nonzero : (UInt64.ofBitVec (BitVec.ofNat 64 (t - 1)) : UInt64) ≠ 0 := by
    intro zero
    have := congrArg UInt64.toNat zero
    simp only [UInt64.toNat_ofBitVec, BitVec.toNat_ofNat] at this
    have : UInt64.toNat 0 = 0 := rfl
    omega
  refine stepThen ((Body.bodyBsrNonzero body _ nonzero _).mpr fun status => ?_)
  refine logReachesReturn body _ q n vbx v12 v13 v14 v15 rfl rfl rfl rfl result savedRbx savedR12 savedR13 savedR14
    savedR15 returnSlot _ fun status => ?_
  exact next _ status (logSizeTotal two small)

/-! ## Steps of the loops' instruction forms -/

/-- Unfolds one instruction's interpretation down to its effects, with its address. -/
local macro "interpret" : tactic => `(tactic| simp only [Directives.interp, Directive.interp, Instr.interp,
  Operation.interp, Operand.interp, RegOrMem.interp, RelRegOrMem.interp, AddrExpr.interp, ConstExpr.interp!,
  MachineData.load, MachineData.store, MachineData.set, MachineData.setReg, get_low64, get_low32,
  set_low64, set_low32, Kraken.Effects.All, Kraken.Effects.All_require_read_access,
  Kraken.Effects.All_require_write_access, Width.bits, Width.bytes, BitVec.toAddressSize, BitVec.signed,
  BitVec.take, AddressSize.address_size, BitVec.extractLsb'_eq_self, BitVec.zeroExtend_eq_setWidth,
  BitVec.setWidth_eq])

/-- The address `b + scale i + k` that Kraken computes from signed values is the unsigned sum modulo `2 ^ 64`. -/
private theorem scaledAddress (b i : BitVec 64) (scale k : Nat) (disp : Int64) (small : disp.toInt = k) :
    BitVec.ofInt 64 (b.toInt + i.toInt * (scale : Int) + disp.toInt) =
      BitVec.ofNat 64 (b.toNat + scale * i.toNat + k) := by
  rw [small, BitVec.ofInt_add, BitVec.ofInt_add, BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt,
    BitVec.ofInt_natCast, BitVec.ofInt_natCast, BitVec.ofNat_add, BitVec.ofNat_add, BitVec.ofNat_mul,
    BitVec.ofNat_toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.setWidth_eq, BitVec.mul_comm]

variable {e : Executable} {pc : Int64} {n : Nat}

/-- The step of a 64-bit store `mov %r,disp(%b,%i,8)` to the address `a` that it computes, when the eight bytes at
`a` are present. -/
private theorem storeScaledStep {r b i : Reg64} {disp : Int64} {a : BitVec 64} {old : Int}
    (h : Executes e pc ⟨.instr (.regular .W64 .W64
      (.mov (.mem ⟨some (.reg b), some ⟨i, .W64⟩, .int64 disp⟩) (.regOrMem (.reg (.low r .W64))))), n⟩)
    (s : MachineData)
    (address : BitVec.ofInt 64 ((s.regs.get64 b).toInt + (s.regs.get64 i).toInt * ((8 : Nat) : Int) + disp.toInt) = a)
    (slot : s.dmem.loadInt a 8 = some old) (P : MachineState → Prop)
    (post : P ⟨{ s with dmem := s.dmem.storeInt a 8 (s.regs.get64 r).toInt }, pc + .ofNat n⟩) :
    step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret; simp only [address, slot]; exact post

/-- The step of a 64-bit store `mov %r,disp(%b)` to the address `a` that it computes, when the eight bytes at `a` are
present. -/
private theorem storeDispStep {r b : Reg64} {disp : Int64} {a : BitVec 64} {old : Int}
    (h : Executes e pc ⟨.instr (.regular .W64 .W64
      (.mov (.mem ⟨some (.reg b), none, .int64 disp⟩) (.regOrMem (.reg (.low r .W64))))), n⟩)
    (s : MachineData) (address : BitVec.ofInt 64 ((s.regs.get64 b).toInt + 0 + disp.toInt) = a)
    (slot : s.dmem.loadInt a 8 = some old) (P : MachineState → Prop)
    (post : P ⟨{ s with dmem := s.dmem.storeInt a 8 (s.regs.get64 r).toInt }, pc + .ofNat n⟩) :
    step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret; simp only [address, slot]; exact post

/-- The step of `and %r,%d` on 64-bit registers, the flags any value. -/
private theorem and64RRStep {d r : Reg64}
    (h : Executes e pc
      ⟨.instr (.regular .W64 .W64 (.and (.reg (.low d .W64)) (.regOrMem (.reg (.low r .W64))))), n⟩)
    (s : MachineData) (P : MachineState → Prop)
    (post : ∀ status : StatusFlags,
      P ⟨{ s with regs := s.regs.set64 d (s.regs.get64 d &&& s.regs.get64 r), status }, pc + .ofNat n⟩) :
    step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret; intro af; exact post _

/-- The step of a relative `jmp` to the label `name`, bound to `target`. -/
private theorem jmpLabelStep {name : Label} {target : Int64}
    (h : Executes e pc ⟨.instr (.regular .W64 .W64
      (.jmp (.rel (.sub (.label name) .after_current_instruction)))), n⟩)
    (label : e.labels.label? name = some target) (s : MachineData) (P : MachineState → Prop)
    (post : P ⟨s, target⟩) :
    step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret
  simp only [@Kraken.Labels.label!_of_label? e.labels _ _ label, Int64.add_sub_cancel_left,
    Int64.ofBitVec_toBitVec]
  exact post

/-- The step of a 64-bit load `mov disp(%b,%i,1),%d` from the address `a` that it computes, when the eight bytes at
`a` hold `v`. -/
private theorem loadIndexStep {d b i : Reg64} {disp : Int64} {a : BitVec 64} {v : Int}
    (h : Executes e pc ⟨.instr (.regular .W64 .W64
      (.mov (.reg (.low d .W64)) (.regOrMem (.mem ⟨some (.reg b), some ⟨i, .W8⟩, .int64 disp⟩)))), n⟩)
    (s : MachineData)
    (address : BitVec.ofInt 64 ((s.regs.get64 b).toInt + (s.regs.get64 i).toInt * ((1 : Nat) : Int) + disp.toInt) = a)
    (slot : s.dmem.loadInt a 8 = some v) (P : MachineState → Prop)
    (post : P ⟨{ s with regs := s.regs.set64 d (BitVec.ofInt 64 v) }, pc + .ofNat n⟩) : step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret; simp only [address, slot]; exact post

/-- The step of `movzbl disp(%b,%i,8),%d`: the byte at the address `a` that it computes, zero-extended, when it
holds `v`. -/
private theorem loadByteScaledStep {d b i : Reg64} {disp : Int64} {a : BitVec 64} {v : Int}
    (h : Executes e pc ⟨.instr (.regular .W64 .W32
      (.movzx (.reg (.low d .W32)) (.mem (w := .W8) ⟨some (.reg b), some ⟨i, .W64⟩, .int64 disp⟩))), n⟩)
    (s : MachineData)
    (address : BitVec.ofInt 64 ((s.regs.get64 b).toInt + (s.regs.get64 i).toInt * ((8 : Nat) : Int) + disp.toInt) = a)
    (slot : s.dmem.loadInt a 1 = some v) (P : MachineState → Prop)
    (post : P ⟨{ s with regs := s.regs.set64 d (((BitVec.ofInt 8 v).setWidth 32).setWidth 64) }, pc + .ofNat n⟩) :
    step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret; simp only [address, slot]; exact post

/-- The step of `lea disp(%b),%d`: `b` plus the displacement. -/
private theorem leaDispStep {d b : Reg64} {disp : Int64}
    (h : Executes e pc ⟨.instr (.regular .W64 .W64 (.lea (.low d .W64) ⟨some (.reg b), none, .int64 disp⟩)), n⟩)
    (s : MachineData) (P : MachineState → Prop)
    (post : P ⟨{ s with regs := s.regs.set64 d (s.regs.get64 b + disp.toBitVec) }, pc + .ofNat n⟩) :
    step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret
  have sum : BitVec.ofInt 64 ((s.regs.get64 b).toInt + 0 + disp.toInt) = s.regs.get64 b + disp.toBitVec := by
    rw [Int.add_zero, BitVec.ofInt_add, BitVec.ofInt_toInt, Int64.toInt, BitVec.ofInt_toInt]
  rw [sum]; exact post

/-- The step of `inc %d` on a 64-bit register, the flags any value. -/
private theorem incStep {d : Reg64}
    (h : Executes e pc ⟨.instr (.regular .W64 .W64 (.inc (.reg (.low d .W64)))), n⟩)
    (s : MachineData) (P : MachineState → Prop)
    (post : ∀ status : StatusFlags, P ⟨{ s with regs := s.regs.set64 d (s.regs.get64 d + 1), status },
      pc + .ofNat n⟩) :
    step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret; exact post _

/-- The step of `dec %d` on a 64-bit register: the zero flag set exactly when the result is zero. -/
private theorem decStep {d : Reg64}
    (h : Executes e pc ⟨.instr (.regular .W64 .W64 (.dec (.reg (.low d .W64)))), n⟩)
    (s : MachineData) (P : MachineState → Prop)
    (post : ∀ status : StatusFlags, (status.zf = true ↔ s.regs.get64 d - 1 = 0) →
      P ⟨{ s with regs := s.regs.set64 d (s.regs.get64 d - 1), status }, pc + .ofNat n⟩) :
    step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret
  exact post _ (by simp only [StatusFlags.from_result, beq_iff_eq, BitVec.zero_eq]; rfl)

/-! ## The fill of `order` -/

/-- `m` holds the indices `0` to `c - 1` in the `c` words from `P`, keeps the bytes present in `u`'s memory, and is
`u`'s memory outside those words. -/
private def Filled (u : MachineData) (P c : Nat) (m : DataMem) : Prop :=
  WordsAt m P (List.range c) ∧ KeepsPresent u.dmem m ∧ Unchanged u.dmem m fun a => P ≤ a ∧ a < P + 8 * c

/-- The fill starts with nothing filled. -/
private theorem filledZero (u : MachineData) (P : Nat) : Filled u P 0 u.dmem :=
  ⟨wordsAt_nil _ _, KeepsPresent.refl _, Unchanged.refl _ _⟩

/-- The store of the index `c` at the word `c` extends the fill. -/
private theorem Filled.store {u : MachineData} {P c : Nat} {m : DataMem} (filled : Filled u P c m)
    (fits : P + 8 * (c + 1) ≤ 2 ^ 64) (x : BitVec 64) (value : x.toNat = c) :
    Filled u P (c + 1) (m.storeInt (BitVec.ofNat 64 (P + 8 * c)) 8 x.toInt) := by
  obtain ⟨words, keeps, frame⟩ := filled
  refine ⟨?_, keeps.trans (keepsPresent_storeInt _ _ _ _), (frame.trans (unchanged_storeInt _ _ _ ?_)).mono ?_⟩
  · have := words.storeAppend (by simpa using fits) x
    rwa [List.length_range, value, ← List.range_succ] at this
  · simp only [BitVec.toNat_ofNat]; omega
  · intro a written
    simp only [BitVec.toNat_ofNat] at written
    omega

/-- The slot of the word `c` of a fill whose words are present in `u`. -/
private theorem Filled.slot {u : MachineData} {P c : Nat} {m : DataMem} (filled : Filled u P c m)
    (present : (u.dmem.loadInt (BitVec.ofNat 64 (P + 8 * c)) 8).isSome) :
    ∃ old, m.loadInt (BitVec.ofNat 64 (P + 8 * c)) 8 = some old :=
  Option.isSome_iff_exists.mp (filled.2.1.loadInt_isSome present)

/-- The address of the word `c + j` of an array at `P` that the body computes from R13 and RCX. -/
private theorem wordAddress (b i : UInt64) (P c j : Nat) (disp : Int64) (base : b.toNat = P) (index : i.toNat = c)
    (offset : disp.toInt = (8 * j : Nat)) :
    BitVec.ofInt 64 (b.toBitVec.toInt + i.toBitVec.toInt * ((8 : Nat) : Int) + disp.toInt) =
      BitVec.ofNat 64 (P + 8 * (c + j)) := by
  rw [scaledAddress _ _ 8 (8 * j) disp offset]
  congr 1
  simp only [UInt64.toNat_toBitVec, base, index]
  omega

/-- The state of the fill loops: the registers of `u` with RAX, RCX, RDX and RSI as given and R13 the block `P`, the
flags `status` and the memory `dmem`. -/
private def fillState (u : MachineData) (P : Nat) (rax rcx rdx rsi : UInt64) (status : StatusFlags)
    (dmem : DataMem) : MachineData :=
  { u with regs := { u.regs with rax, rcx, rdx, rsi, r13 := .ofNat P }, status, dmem }

/-- A run from a state that agrees with `u` outside RAX, RCX, RDX, RSI, R13, the flags and memory, with R13 the
block `P`, is a run from its `fillState`. -/
private theorem asFill {e : Executable} {post : MachineState → Prop} {u s : MachineData} {P : Nat} {pc : Int64}
    (same : s.regs = { u.regs with
      rax := s.regs.rax, rcx := s.regs.rcx, rdx := s.regs.rdx, rsi := s.regs.rsi, r13 := .ofNat P })
    (zmms : s.zmms = u.zmms) (df : s.df = u.df)
    (run : Eventually (step1 e) post
      ⟨fillState u P s.regs.rax s.regs.rcx s.regs.rdx s.regs.rsi s.status s.dmem, pc⟩) :
    Eventually (step1 e) post ⟨s, pc⟩ := by
  obtain ⟨regs, zmms', status, df', dmem⟩ := s
  simp only at same zmms df run
  subst zmms df
  rw [same] at run ⊢
  exact run

/-- The loop at `0x4001f0` that fills the last `r` words: from the word `c`, with RAX `r` and RCX `c`, it stores
each index at its word and reaches `0x4001fd` with all `c + r` words filled. -/
private theorem remainderFill {e : Executable} (body : Body.BodyAt e) (u : MachineData) (P n : Nat)
    (fits : P + 8 * n < 2 ^ 64) (block : ∀ j < n, (u.dmem.loadInt (BitVec.ofNat 64 (P + 8 * j)) 8).isSome)
    (rdx : UInt64) (post : MachineState → Prop)
    (next : ∀ (rax rcx rsi : UInt64) (status : StatusFlags) (dmem : DataMem), Filled u P n dmem →
      Eventually (step1 e) post ⟨fillState u P rax rcx rdx rsi status dmem, 0x4001fd⟩) :
    ∀ (r c : Nat) (rax rcx rsi : UInt64) (status : StatusFlags) (dmem : DataMem), c + r = n → 0 < r →
      rax.toNat = r → rcx.toNat = c → Filled u P c dmem →
      Eventually (step1 e) post ⟨fillState u P rax rcx rdx rsi status dmem, 0x4001f0⟩ := by
  intro r
  induction r with
  | zero => intro _ _ _ _ _ _ _ _ positive; omega
  | succ r ih =>
    intro c rax rcx rsi status dmem total _ raxValue rcxValue filled
    obtain ⟨old, slot⟩ := filled.slot (block c (by omega))
    refine stepThen (storeScaledStep (body.executes (i := 52) rfl) _
      (wordAddress _ _ P c 0 _ (by simp [fillState]; omega) (by simpa [fillState, Reg64s.get64])
        rfl) slot _ ?_)
    refine stepThen (incStep (body.executes (i := 53) rfl) _ _ fun status => ?_)
    refine stepThen (decStep (body.executes (i := 54) rfl) _ _ fun status zf => ?_)
    refine stepThen (jccStep (body.executes (i := 55) rfl) (body.labelAt "so_4001f0" 0x4001f0 (by decide)) _ _ ?_)
    have filled' := filled.store (c := c) (by omega) rcx.toBitVec rcxValue
    have one : BitVec.toNat (1 : BitVec 64) = 1 := rfl
    have raxNext : (UInt64.ofBitVec (rax.toBitVec - 1)).toNat = r := by
      simp only [UInt64.toNat_ofBitVec, BitVec.toNat_sub, UInt64.toNat_toBitVec, raxValue, one]
      omega
    have rcxNext : (UInt64.ofBitVec (rcx.toBitVec + 1)).toNat = c + 1 := by
      simp only [UInt64.toNat_ofBitVec, BitVec.toNat_add, UInt64.toNat_toBitVec, rcxValue, one]
      omega
    by_cases last : r = 0
    · have taken : status.zf = true := zf.mpr (by
        apply BitVec.eq_of_toNat_eq
        simp [Reg64s.get64, Reg64s.set64, fillState]
        omega)
      simp only [CondCode.interp, taken, Bool.not_true, Bool.cond_false, Int64.reduceOfNat, Int64.reduceAdd]
      have size : n = c + 1 := by omega
      subst size
      exact next _ _ _ _ _ filled'
    · have notTaken : status.zf = false := Bool.eq_false_iff.mpr fun taken => by
        have := congrArg BitVec.toNat (zf.mp taken)
        simp [Reg64s.get64, Reg64s.set64, fillState] at this
        omega
      simp only [CondCode.interp, notTaken, Bool.not_false, Bool.cond_true]
      exact ih (c + 1) _ _ _ _ _ (by omega) (by omega) raxNext rcxNext filled'

/-- A pair of rows of the unrolled fill, `lea j(%rcx),%rsi` and `mov %rsi,8j(%r13,%rcx,8)`, with RCX `c`, stores the
index `c + j` at its word. -/
private theorem fillPair {e : Executable} (u : MachineData) (P n : Nat) (fits : P + 8 * n < 2 ^ 64)
    (block : ∀ j < n, (u.dmem.loadInt (BitVec.ofNat 64 (P + 8 * j)) 8).isSome)
    {pcLea pcStore pcNext disp scaled : Int64} (j : Nat)
    (lea : Executes e pcLea ⟨.instr (.regular .W64 .W64
      (.lea (.low .rsi .W64) ⟨some (.reg .rcx), none, .int64 disp⟩)), 4⟩)
    (store : Executes e pcStore ⟨.instr (.regular .W64 .W64
      (.mov (.mem ⟨some (.reg .r13), some ⟨.rcx, .W64⟩, .int64 scaled⟩)
        (.regOrMem (.reg (.low .rsi .W64))))), 5⟩)
    (afterLea : pcLea + .ofNat 4 = pcStore) (afterStore : pcStore + .ofNat 5 = pcNext)
    (dispValue : disp.toBitVec.toNat = j) (scaledValue : scaled.toInt = (8 * j : Nat))
    (rax rcx rdx rsi : UInt64) (status : StatusFlags) (dmem : DataMem) (c m : Nat) (rcxValue : rcx.toNat = c)
    (index : m = c + j) (inside : m < n) (filled : Filled u P m dmem) (post : MachineState → Prop)
    (next : ∀ (rsi : UInt64) (dmem : DataMem), Filled u P (m + 1) dmem →
      Eventually (step1 e) post ⟨fillState u P rax rcx rdx rsi status dmem, pcNext⟩) :
    Eventually (step1 e) post ⟨fillState u P rax rcx rdx rsi status dmem, pcLea⟩ := by
  subst index
  obtain ⟨old, slot⟩ := filled.slot (block (c + j) inside)
  refine stepThen (leaDispStep lea _ _ ?_)
  rw [afterLea]
  have value : (rcx.toBitVec + disp.toBitVec).toNat = c + j := by
    simp only [BitVec.toNat_add, UInt64.toNat_toBitVec, rcxValue, dispValue]
    omega
  refine stepThen (storeScaledStep store _ (wordAddress _ _ P c j _ (by simp [fillState, Reg64s.set64]; omega)
    (by simpa [fillState, Reg64s.set64, Reg64s.get64]) scaledValue) (by simpa [fillState, Reg64s.set64] using slot)
    _ ?_)
  rw [afterStore]
  exact next _ _ (filled.store (by omega) _ value)

/-- One iteration of the unrolled loop at `0x400190`, from RCX `c`, stores the indices `c` to `c + 7` at their words,
adds 8 to RCX and compares it with RDX. -/
private theorem unrolledFill {e : Executable} (body : Body.BodyAt e) (u : MachineData) (P n : Nat)
    (fits : P + 8 * n < 2 ^ 64) (block : ∀ j < n, (u.dmem.loadInt (BitVec.ofNat 64 (P + 8 * j)) 8).isSome)
    (D : Nat) (below : D ≤ n) (rax rdx : UInt64) (rdxValue : rdx.toNat = D) (post : MachineState → Prop)
    (next : ∀ (rcx rsi : UInt64) (status : StatusFlags) (dmem : DataMem), rcx.toNat = D → Filled u P D dmem →
      Eventually (step1 e) post ⟨fillState u P rax rcx rdx rsi status dmem, 0x4001dd⟩) :
    ∀ (r c : Nat) (rcx rsi : UInt64) (status : StatusFlags) (dmem : DataMem), c + 8 * r = D → 0 < r →
      rcx.toNat = c → Filled u P c dmem →
      Eventually (step1 e) post ⟨fillState u P rax rcx rdx rsi status dmem, 0x400190⟩ := by
  intro r
  induction r with
  | zero => intro _ _ _ _ _ _ _ positive; omega
  | succ r ih =>
    intro c rcx rsi status dmem total _ rcxValue filled
    obtain ⟨old, slot⟩ := filled.slot (block c (by omega))
    refine stepThen (storeScaledStep (body.executes (i := 31) rfl) _
      (wordAddress _ _ P c 0 _ (by simp [fillState]; omega) (by simpa [fillState, Reg64s.get64]) rfl) slot _ ?_)
    have filled1 := filled.store (c := c) (by omega) rcx.toBitVec rcxValue
    refine fillPair (pcNext := 0x40019e) u P n fits block 1 (body.executes (i := 32) rfl)
      (body.executes (i := 33) rfl) (by decide) (by decide) rfl rfl _ _ _ _ _ _ c (c + 1) rcxValue rfl
      (by omega) filled1 _ fun rsi dmem filled => ?_
    refine fillPair (pcNext := 0x4001a7) u P n fits block 2 (body.executes (i := 34) rfl)
      (body.executes (i := 35) rfl) (by decide) (by decide) rfl rfl _ _ _ _ _ _ c _ rcxValue
      (by omega) (by omega) filled _ fun rsi dmem filled => ?_
    refine fillPair (pcNext := 0x4001b0) u P n fits block 3 (body.executes (i := 36) rfl)
      (body.executes (i := 37) rfl) (by decide) (by decide) rfl rfl _ _ _ _ _ _ c _ rcxValue
      (by omega) (by omega) filled _ fun rsi dmem filled => ?_
    refine fillPair (pcNext := 0x4001b9) u P n fits block 4 (body.executes (i := 38) rfl)
      (body.executes (i := 39) rfl) (by decide) (by decide) rfl rfl _ _ _ _ _ _ c _ rcxValue
      (by omega) (by omega) filled _ fun rsi dmem filled => ?_
    refine fillPair (pcNext := 0x4001c2) u P n fits block 5 (body.executes (i := 40) rfl)
      (body.executes (i := 41) rfl) (by decide) (by decide) rfl rfl _ _ _ _ _ _ c _ rcxValue
      (by omega) (by omega) filled _ fun rsi dmem filled => ?_
    refine fillPair (pcNext := 0x4001cb) u P n fits block 6 (body.executes (i := 42) rfl)
      (body.executes (i := 43) rfl) (by decide) (by decide) rfl rfl _ _ _ _ _ _ c _ rcxValue
      (by omega) (by omega) filled _ fun rsi dmem filled => ?_
    refine fillPair (pcNext := 0x4001d4) u P n fits block 7 (body.executes (i := 44) rfl)
      (body.executes (i := 45) rfl) (by decide) (by decide) rfl rfl _ _ _ _ _ _ c _ rcxValue
      (by omega) (by omega) filled _ fun rsi dmem filled => ?_
    refine stepThen (addImm64Step (body.executes (i := 46) rfl) _ _ fun status => ?_)
    refine stepThen (cmp64RRStep (body.executes (i := 47) rfl) _ _ fun status _ zf => ?_)
    refine stepThen (jccStep (body.executes (i := 48) rfl) (body.labelAt "so_400190" 0x400190 (by decide)) _ _ ?_)
    have rcxNext : (UInt64.ofBitVec ((8 : Int64).toBitVec + rcx.toBitVec)).toNat = c + 8 := by
      have eight : (8 : Int64).toBitVec.toNat = 8 := rfl
      simp only [UInt64.toNat_ofBitVec, BitVec.toNat_add, UInt64.toNat_toBitVec, rcxValue, eight]
      omega
    have filled8 : Filled u P (c + 8) dmem := by simpa only [show c + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = c + 8 by omega]
      using filled
    by_cases last : r = 0
    · have taken : status.zf = true := zf.mpr (by
        apply BitVec.eq_of_toNat_eq
        have := rcxNext
        simp only [UInt64.toNat_ofBitVec] at this
        simp [Reg64s.get64, Reg64s.set64, fillState, rdxValue]
        omega)
      simp only [CondCode.interp, taken, Bool.not_true, Bool.cond_false, Int64.reduceOfNat, Int64.reduceAdd]
      have size : c + 8 = D := by omega
      rw [size] at rcxNext filled8
      exact next _ _ _ _ rcxNext filled8
    · have notTaken : status.zf = false := Bool.eq_false_iff.mpr fun taken => by
        have := congrArg BitVec.toNat (zf.mp taken)
        have value := rcxNext
        simp only [UInt64.toNat_ofBitVec] at value
        simp [Reg64s.get64, Reg64s.set64, fillState, rdxValue] at this
        omega
      simp only [CondCode.interp, notTaken, Bool.not_false, Bool.cond_true]
      exact ih (c + 8) _ _ _ _ (by omega) (by omega) rcxNext filled8

/-- Memory after the stores of the sort closure's captures for RSP `0x10010fb0`: the input pointer at `0x10010fb8`,
the length at `0x10010fc0` and the address `rax` of that pair at `0x10010fc8`. -/
private def closureWrites (m : DataMem) (input length rax : UInt64) : DataMem :=
  ((m.storeInt 0x10010fb8#64 8 input.toBitVec.toInt).storeInt 0x10010fc0#64 8 length.toBitVec.toInt).storeInt
    0x10010fc8#64 8 rax.toBitVec.toInt

/-- The four rows that store the sort closure's captures, `mov %r15,0x8(%rsp)`, `mov %rbx,0x10(%rsp)`,
`lea 0x8(%rsp),%rax` and `mov %rax,0x18(%rsp)`, at either of their two places in the body. -/
private theorem closureStores {e : Executable} {pc0 pc1 pc2 pc3 pcEnd : Int64}
    (row0 : Executes e pc0 ⟨⸨dir| mov %r15,0x8(%rsp)⸩, 5⟩)
    (row1 : Executes e pc1 ⟨⸨dir| mov %rbx,0x10(%rsp)⸩, 5⟩)
    (row2 : Executes e pc2 ⟨⸨dir| lea 0x8(%rsp),%rax⸩, 5⟩)
    (row3 : Executes e pc3 ⟨⸨dir| mov %rax,0x18(%rsp)⸩, 5⟩)
    (pcs : pc0 + .ofNat 5 = pc1 ∧ pc1 + .ofNat 5 = pc2 ∧ pc2 + .ofNat 5 = pc3 ∧ pc3 + .ofNat 5 = pcEnd)
    (x : MachineData) (rsp : x.regs.rsp = 0x10010fb0) (slots : (x.dmem.loadInt 0x10010fb8#64 24).isSome)
    (post : MachineState → Prop)
    (next : ∀ rax : UInt64, rax.toBitVec = 0x10010fb8#64 →
      Eventually (step1 e) post ⟨{ x with
        regs := { x.regs with rax }
        dmem := closureWrites x.dmem x.regs.r15 x.regs.rbx rax }, pcEnd⟩) :
    Eventually (step1 e) post ⟨x, pc0⟩ := by
  obtain ⟨pc01, pc12, pc23, pc3End⟩ := pcs
  have slot : ∀ {m : DataMem} (a : BitVec 64), (m.loadInt 0x10010fb8#64 24).isSome →
      0x10010fb8 ≤ a.toNat ∧ a.toNat + 8 ≤ 0x10010fd0 → ∃ old, m.loadInt a 8 = some old :=
    fun a present inside => Option.isSome_iff_exists.mp (presentWithin present inside)
  obtain ⟨_, slot0⟩ := slot 0x10010fb8#64 slots (by decide)
  refine stepThen (storeDispStep row0 _ (by simp only [Reg64s.get64, rsp]; decide) slot0 _ ?_)
  rw [pc01]
  obtain ⟨_, slot1⟩ := slot 0x10010fc0#64 (storeKeepsLoadSome slots _ _ _) (by decide)
  refine stepThen (storeDispStep row1 _ (by simp only [Reg64s.get64, rsp]; decide) slot1 _ ?_)
  rw [pc12]
  refine stepThen (leaDispStep row2 _ _ ?_)
  rw [pc23]
  obtain ⟨_, slot3⟩ := slot 0x10010fc8#64 (storeKeepsLoadSome (storeKeepsLoadSome slots _ _ _) _ _ _) (by decide)
  refine stepThen (storeDispStep row3 _ (by simp only [Reg64s.get64, Reg64s.set64, rsp]; decide) slot3 _ ?_)
  rw [pc3End]
  exact next _ (by simp only [Reg64s.get64, rsp]; decide)

/-- From `0x4001fd`, after the fill loops, the body stores the closure's captures and, for a length other than 1,
branches to `0x4002a6`. -/
private theorem fillTail {e : Executable} (body : Body.BodyAt e) (u : MachineData) (P n : Nat)
    (rbx : u.regs.rbx = .ofNat n) (rsp : u.regs.rsp = 0x10010fb0) (range : 2 ≤ n ∧ n ≤ 96)
    (closure : (u.dmem.loadInt 0x10010fb8#64 24).isSome) (post : MachineState → Prop)
    (next : ∀ (rax rcx rdx rsi : UInt64) (status : StatusFlags) (dmem : DataMem), Filled u P n dmem →
      rax.toBitVec = 0x10010fb8#64 →
      Eventually (step1 e) post ⟨fillState u P rax rcx rdx rsi status (closureWrites dmem u.regs.r15 u.regs.rbx rax),
        0x4002a6⟩)
    (rax rcx rdx rsi : UInt64) (status : StatusFlags) (dmem : DataMem) (filled : Filled u P n dmem) :
    Eventually (step1 e) post ⟨fillState u P rax rcx rdx rsi status dmem, 0x4001fd⟩ := by
  refine closureStores (body.executes (i := 56) rfl) (body.executes (i := 57) rfl) (body.executes (i := 58) rfl)
    (body.executes (i := 59) rfl) (pcEnd := 0x400211) (by decide) (fillState u P rax rcx rdx rsi status dmem) rsp
    (filled.2.1.loadInt_isSome closure) _
    fun rax' raxValue => ?_
  refine stepThen (cmp64RIStep (body.executes (i := 60) rfl) _ _ fun status _ zf => ?_)
  refine stepThen (jccStep (body.executes (i := 61) rfl) (body.labelAt "so_4002a6" 0x4002a6 (by decide)) _ _ ?_)
  have notOne : status.zf = false := Bool.eq_false_iff.mpr fun taken => by
    have := congrArg BitVec.toNat (zf.mp taken)
    simp [Reg64s.get64, fillState, rbx] at this
    omega
  simp only [CondCode.interp, notOne, Bool.not_false, Bool.cond_true]
  exact next rax' rcx rdx rsi status dmem filled raxValue

/-- From the return of `__rust_alloc` at `0x400150` with the block `P` of `n` qwords, `2 ≤ n ≤ 96`, the body fills
`order` with the indices `0` to `n - 1`, stores the closure's captures and reaches `0x4002a6`, where it chooses the
sort. -/
private theorem allocReturnFills {e : Executable} (body : Body.BodyAt e) (u : MachineData) (P n : Nat)
    (rax : u.regs.rax = .ofNat P) (rbx : u.regs.rbx = .ofNat n) (rsp : u.regs.rsp = 0x10010fb0)
    (range : 2 ≤ n ∧ n ≤ 96) (low : 0x20000000 ≤ P) (high : P + 8 * n ≤ 0x78000000)
    (block : ∀ j < n, (u.dmem.loadInt (BitVec.ofNat 64 (P + 8 * j)) 8).isSome)
    (closure : (u.dmem.loadInt 0x10010fb8#64 24).isSome) (post : MachineState → Prop)
    (next : ∀ (rax rcx rdx rsi : UInt64) (status : StatusFlags) (dmem : DataMem), Filled u P n dmem →
      rax.toBitVec = 0x10010fb8#64 →
      Eventually (step1 e) post ⟨fillState u P rax rcx rdx rsi status (closureWrites dmem u.regs.r15 u.regs.rbx rax),
        0x4002a6⟩) :
    Eventually (step1 e) post ⟨u, 0x400150⟩ := by
  have fits : P + 8 * n < 2 ^ 64 := by omega
  have tail := fillTail body u P n rbx rsp range closure post next
  refine stepThen (testSelf64Step (body.executes (i := 15) rfl) _ _ fun status zf => ?_)
  refine stepThen (jccStep (body.executes (i := 16) rfl) (body.labelAt "so_4002df" 0x4002df (by decide)) _ _ ?_)
  have notNull : status.zf = false := Bool.eq_false_iff.mpr fun taken => by
    have := congrArg BitVec.toNat (zf.mp taken)
    simp [Reg64s.get64, rax] at this
    omega
  simp only [CondCode.interp, notNull, Bool.cond_false, Int64.reduceOfNat, Int64.reduceAdd]
  refine stepThen (movRR64Step (body.executes (i := 17) rfl) _ _ ?_)
  refine stepThen (movRR32Step (body.executes (i := 18) rfl) _ _ ?_)
  refine stepThen (andImm32Step (body.executes (i := 19) rfl) _ _ fun status => ?_)
  refine stepThen (cmp64RIStep (body.executes (i := 20) rfl) _ _ fun status cf _ => ?_)
  refine stepThen (jccStep (body.executes (i := 21) rfl) (body.labelAt "so_40017a" 0x40017a (by decide)) _ _ ?_)
  simp only [Reg64s.get64, Reg64s.set64, rax] at cf ⊢
  rw [rbx] at cf
  have remainder : ∀ n < 97, (UInt64.ofBitVec (((((UInt64.ofNat n).toBitVec.setWidth 32).setWidth 64).setWidth 32 &&&
      (7 : Int64).toBitVec.truncate 32).setWidth 64)).toNat = n % 8 := by decide +kernel
  have unrolled : ∀ n < 97,
      (UInt64.ofBitVec (1152921504606846968#64 &&& (UInt64.ofNat n).toBitVec)).toNat = 8 * (n / 8) := by
    decide +kernel
  have eight : (Int64.toBitVec 8).toNat = 8 := rfl
  simp only [UInt64.toBitVec_ofNat', BitVec.toNat_ofNat, eight, Width.bits, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]
    at cf
  have raxRemainder := remainder n (by omega)
  have rdxUnrolled := unrolled n (by omega)
  rw [← rbx] at raxRemainder rdxUnrolled
  by_cases small : n < 8
  · have short : status.cf = true := cf.mpr small
    simp only [CondCode.interp, short, Bool.not_true, Bool.cond_false, Int64.reduceOfNat, Int64.reduceAdd]
    refine stepThen (xorSelf32Step (body.executes (i := 22) rfl) _ _ fun status => ?_)
    refine stepThen (jmpLabelStep (body.executes (i := 23) rfl) (body.labelAt "so_4001f0" 0x4001f0 (by decide)) _ _ ?_)
    refine asFill (u := u) (P := P) rfl rfl rfl ?_
    rw [Nat.mod_eq_of_lt small] at raxRemainder
    exact remainderFill body u P n fits block _ post (fun rax rcx rsi status dmem filled =>
      tail rax rcx u.regs.rdx rsi status dmem filled) n 0 _ _ _ _ _ (by omega) (by omega) raxRemainder rfl
      (filledZero u P)
  · have long : status.cf = false := Bool.eq_false_iff.mpr fun short => small (cf.mp short)
    simp only [CondCode.interp, long, Bool.not_false, Bool.cond_true]
    refine stepThen (movImm64Step (body.executes (i := 27) rfl) _ _ ?_)
    refine stepThen (and64RRStep (body.executes (i := 28) rfl) _ _ fun status => ?_)
    refine stepThen (xorSelf32Step (body.executes (i := 29) rfl) _ _ fun status => ?_)
    refine stepThen (nopStep (body.executes (i := 30) rfl) _ _ ?_)
    simp only [Int64.reduceOfNat, Int64.reduceAdd]
    refine asFill (u := u) (P := P) rfl rfl rfl ?_
    refine unrolledFill body u P n fits block (8 * (n / 8)) (by omega) _ _ rdxUnrolled post
      (fun rcx rsi status dmem rcxValue filled => ?_) (n / 8) 0 _ _ _ _ (by omega) (by omega) rfl (filledZero u P)
    refine stepThen (testSelf64Step (body.executes (i := 49) rfl) _ _ fun status zf => ?_)
    refine stepThen (jccStep (body.executes (i := 50) rfl) (body.labelAt "so_400292" 0x400292 (by decide)) _ _ ?_)
    by_cases whole : n % 8 = 0
    · have taken : status.zf = true := zf.mpr (BitVec.eq_of_toNat_eq (raxRemainder.trans whole))
      simp only [CondCode.interp, taken, Bool.cond_true]
      have size : 8 * (n / 8) = n := by omega
      rw [size] at filled
      exact closureStores (body.executes (i := 96) rfl) (body.executes (i := 97) rfl) (body.executes (i := 98) rfl)
        (body.executes (i := 99) rfl) (pcEnd := 0x4002a6) (by decide) _ (by exact rsp)
        (by exact filled.2.1.loadInt_isSome closure) _ fun rax raxValue => next rax _ _ _ _ dmem filled raxValue
    · have notTaken : status.zf = false := Bool.eq_false_iff.mpr fun taken =>
        whole ((raxRemainder.symm.trans (congrArg BitVec.toNat (zf.mp taken))).trans rfl)
      simp only [CondCode.interp, notTaken, Bool.cond_false, Int64.reduceOfNat, Int64.reduceAdd]
      refine stepThen (nopStep (body.executes (i := 51) rfl) _ _ ?_)
      simp only [Int64.reduceOfNat, Int64.reduceAdd]
      exact remainderFill body u P n fits block _ post (fun rax rcx rsi status dmem filled =>
        tail rax rcx _ rsi status dmem filled) (n % 8) (8 * (n / 8)) _ _ _ _ _ (by omega) (by omega)
        raxRemainder rcxValue filled

/-! ## The sort -/

/-- The state `x` at `0x40021b` after the sort from the state `w` at `0x4002a6` for the sizes `sizes`, with `order`
at `P`: the callee-saved registers, RSP and DF as in `w`, `order` sorted by the key, every byte present in `w`
present, and every byte outside `order` and the stack below RSP to the sort's window unchanged. -/
private def SortedBack (w : MachineData) (P : Nat) (sizes : List Nat) (x : MachineData) : Prop :=
  x.regs.rbx = w.regs.rbx ∧ x.regs.rbp = w.regs.rbp ∧ x.regs.r12 = w.regs.r12 ∧ x.regs.r13 = w.regs.r13 ∧
    x.regs.r14 = w.regs.r14 ∧ x.regs.r15 = w.regs.r15 ∧ x.regs.rsp = w.regs.rsp ∧ x.df = w.df ∧
    WordsAt x.dmem P (blockOrder sizes) ∧ KeepsPresent w.dmem x.dmem ∧
    Unchanged w.dmem x.dmem fun a => P ≤ a ∧ a < P + 8 * sizes.length ∨
      0x10010fa8 - sortStackBytes sizes.length ≤ a ∧ a < 0x10010fb0

/-- A sort function's return, in `SortReturned` from its entry `c`, gives `SortedBack` from the body's state `w`,
when the call changed only scratch registers and RSP and stored the return address at `0x10010fa8`. -/
private theorem sortedBack {w c : MachineData} {t : MachineState} {P : Nat} {sizes : List Nat} {ret : Int64}
    {B : Nat} (stackBytes : B = sortStackBytes sizes.length) (bound : B ≤ 0x10010fa8)
    (rbx : c.regs.rbx = w.regs.rbx) (rbp : c.regs.rbp = w.regs.rbp) (r12 : c.regs.r12 = w.regs.r12)
    (r13 : c.regs.r13 = w.regs.r13) (r14 : c.regs.r14 = w.regs.r14) (r15 : c.regs.r15 = w.regs.r15)
    (rsp : w.regs.rsp = 0x10010fb0) (rspCall : c.regs.rsp = w.regs.rsp - 8) (df : c.df = w.df)
    (rdi : c.regs.rdi.toNat = P) (memory : c.dmem = w.dmem.storeInt 0x10010fa8#64 8 ret.toBitVec.toInt)
    (returned : SortReturned c sizes (List.range sizes.length) ret B t) : SortedBack w P sizes t.data := by
  obtain ⟨-, rspT, rbxT, rbpT, r12T, r13T, r14T, r15T, dfT, words, keeps, frame⟩ := returned
  have calleeRsp : c.regs.rsp.toNat = 0x10010fa8 := by rw [rspCall, rsp]; rfl
  refine ⟨rbxT.trans rbx, rbpT.trans rbp, r12T.trans r12, r13T.trans r13, r14T.trans r14, r15T.trans r15,
    by rw [rspT, rspCall, UInt64.sub_add_cancel], dfT.trans df, by rwa [rdi] at words, ?_, ?_⟩
  · exact (memory ▸ keepsPresent_storeInt _ _ _ _).trans keeps
  · rw [memory] at frame
    refine ((unchanged_storeInt w.dmem 0x10010fa8#64 _ (by decide)).trans frame).mono fun a written => ?_
    simp only [List.length_range, rdi, calleeRsp, BitVec.toNat_ofNat] at written
    omega

/-- From `0x4002a6`, with `order` at `P` holding `0` to `n - 1`, the sizes at R15 and the closure's captures stored,
the body calls `insertion_sort_shift_left` for `n ≤ 20` or `driftsort_main` for `n ≥ 21`; under their contracts,
the run returns and jumps to `0x40021b` in `SortedBack`. -/
private theorem sortCallReturns {e : Executable} (body : Body.BodyAt e)
    (insertion : InsertionSortContract (step1 e)) (driftsort : DriftsortMainContract (step1 e))
    (w : MachineData) (P : Nat) (sizes : List Nat)
    (rbx : w.regs.rbx = .ofNat sizes.length) (r13 : w.regs.r13 = .ofNat P) (rsp : w.regs.rsp = 0x10010fb0)
    (range : 2 ≤ sizes.length ∧ sizes.length ≤ 96) (direction : w.df = false)
    (low : 0x20000000 ≤ P) (high : P + 8 * sizes.length ≤ 0x78000000)
    (order : WordsAt w.dmem P (List.range sizes.length)) (input : WordsAt w.dmem w.regs.r15.toNat sizes)
    (inputBelow : w.regs.r15.toNat + 8 * sizes.length ≤ memcpySlot)
    (captured : w.dmem.loadInt 0x10010fb8#64 8 = some (w.regs.r15.toNat : Int))
    (capturedLength : w.dmem.loadInt 0x10010fc0#64 8 = some (sizes.length : Int))
    (closure : w.dmem.loadInt 0x10010fc8#64 8 = some 0x10010fb8)
    (memcpyGot : 21 ≤ sizes.length → w.dmem.loadInt (BitVec.ofNat 64 memcpySlot) 8 = some (memcpyEntry : Int))
    (stack : (w.dmem.loadInt (BitVec.ofNat 64 (0x10010fa8 - sortStackBytes sizes.length))
      (sortStackBytes sizes.length + 8)).isSome)
    (post : MachineState → Prop)
    (next : ∀ x, SortedBack w P sizes x → Eventually (step1 e) post ⟨x, 0x40021b⟩) :
    Eventually (step1 e) post ⟨w, 0x4002a6⟩ := by
  have bytes : sortStackBytes sizes.length ≤ 7648 := by
    unfold sortStackBytes insertionSortStackBytes driftsortMainStackBytes; split <;> (try split) <;> omega
  have bytesLow : 24 ≤ sortStackBytes sizes.length := by
    unfold sortStackBytes insertionSortStackBytes driftsortMainStackBytes; split <;> (try split) <;> omega
  have slotPresent : ∀ {m : DataMem}, KeepsPresent w.dmem m → ∃ old, m.loadInt 0x10010fa8#64 8 = some old :=
    fun keeps => Option.isSome_iff_exists.mp (keeps.loadInt_isSome (presentWithin stack (by
      simp only [BitVec.toNat_ofNat]; omega)))
  have storeApart : ∀ {p : Nat} {xs : List Nat}, WordsAt w.dmem p xs → p + 8 * xs.length ≤ 2 ^ 64 →
      (p + 8 * xs.length ≤ 0x10010fa8 ∨ 0x10010fb0 ≤ p) → ∀ v : Int,
      WordsAt (w.dmem.storeInt 0x10010fa8#64 8 v) p xs := fun words fits apart v =>
    words.storeApart _ _ fits (by simp only [BitVec.toNat_ofNat]; omega) (by decide)
  have loadApart : ∀ {a : BitVec 64} {r : Option Int}, w.dmem.loadInt a 8 = r →
      (a.toNat + 8 ≤ 0x10010fa8 ∨ 0x10010fb0 ≤ a.toNat ∧ a.toNat + 8 ≤ 2 ^ 64) → ∀ v : Int,
      (w.dmem.storeInt 0x10010fa8#64 8 v).loadInt a 8 = r := fun known apart v => by
    rw [storeKeepsLoad _ _ _ _ (by simp only [BitVec.toNat_ofNat]; omega), known]
  have inputFits : w.regs.r15.toNat + 8 * sizes.length ≤ 2 ^ 64 := by unfold memcpySlot at inputBelow; omega
  refine stepThen (cmp64RIStep (body.executes (i := 100) rfl) _ _ fun status cf _ => ?_)
  refine stepThen (jccStep (body.executes (i := 101) rfl) (body.labelAt "so_4002c2" 0x4002c2 (by decide)) _ _ ?_)
  have twentyOne : (Int64.toBitVec 21).toNat = 21 := rfl
  simp only [Reg64s.get64, rbx, UInt64.toBitVec_ofNat', BitVec.toNat_ofNat, twentyOne, Width.bits,
    Nat.mod_eq_of_lt (show sizes.length < 2 ^ 64 by omega)] at cf
  by_cases short : sizes.length < 21
  · have notTaken : status.cf = true := cf.mpr short
    simp only [CondCode.interp, notTaken, Bool.not_true, Bool.cond_false, Int64.reduceOfNat, Int64.reduceAdd]
    refine stepThen (movRR64Step (body.executes (i := 102) rfl) _ _ ?_)
    refine stepThen (movRR64Step (body.executes (i := 103) rfl) _ _ ?_)
    refine stepThen (movRR64Step (body.executes (i := 104) rfl) _ _ ?_)
    refine stepThen (movRR64Step (body.executes (i := 105) rfl) _ _ ?_)
    obtain ⟨_, slot⟩ := slotPresent (KeepsPresent.refl _)
    refine stepThen (callRelStep (body.executes (i := 106) rfl) _ (by simpa [Reg64s.set64, rsp] using slot) _ ?_)
    simp only [Int64.reduceOfNat, Int64.reduceAdd]
    have slotAddress : (0x10010fb0 : UInt64).toBitVec - 8 = 0x10010fa8#64 := by decide
    have pNat : (UInt64.ofNat P).toNat = P := by simp only [UInt64.toNat_ofNat']; omega
    have nNat : (UInt64.ofNat sizes.length).toNat = sizes.length := by simp only [UInt64.toNat_ofNat']; omega
    have stackBytes : sortStackBytes sizes.length = insertionSortStackBytes := by
      simp only [sortStackBytes, show sizes.length ≤ 20 by omega, ↓reduceIte]
    have calleeRsp : ((0x10010fb0 : UInt64) - 8).toNat = 0x10010fa8 := by decide
    have calleeSlot : ((0x10010fb0 : UInt64) - 8).toBitVec = 0x10010fa8#64 := by decide
    refine eventually_trans _ _ _ _ (insertion _ sizes (List.range sizes.length) 0x4002bd
      { order := ?order, length := ?length, indices := ?indices, sizesWords := ?sizesWords, direction := ?direction,
        returnSlot := ?returnSlot, window := ?window, stackFits := ?stackFits, orderFits := ?orderFits,
        sizesFits := ?sizesFits, orderApartSizes := ?orderApartSizes, orderApartStack := ?orderApartStack,
        sizesApartStack := ?sizesApartStack, sizesLength := ?sizesLength, lengthRange := ?lengthRange })
      fun t returned => ?_
    all_goals try simp only [Reg64s.set64, Reg64s.get64, rsp, r13, rbx, slotAddress, pNat, nNat, calleeRsp,
      calleeSlot, UInt64.toNat_ofBitVec, UInt64.toNat_toBitVec, List.length_range, insertionSortStackBytes, Apart]
    case order =>
      exact storeApart order (by simp only [List.length_range]; omega) (by simp only [List.length_range]; omega) _
    case indices => exact ⟨List.nodup_range, fun x mem => List.mem_range.mp mem⟩
    case sizesWords => exact storeApart input inputFits (by unfold memcpySlot at inputBelow; omega) _
    case direction => exact direction
    case returnSlot => exact loadStoreWord _ _ _
    case window =>
      exact ⟨by decide, storeKeepsLoadSome (presentWithin stack (by
        simp only [BitVec.toNat_ofNat, stackBytes, insertionSortStackBytes]; omega)) _ _ _⟩
    case lengthRange => omega
    all_goals try (unfold memcpySlot at inputBelow; omega)
    have back := sortedBack (w := w) (P := P) (returned := returned) stackBytes.symm (by decide) (by rfl) (by rfl)
      (by rfl) (by rfl) (by rfl) (by rfl) rsp (by rfl) (by rfl)
      (by simp only [Reg64s.set64, Reg64s.get64, r13, pNat])
      (by simp only [Reg64s.set64, Reg64s.get64, rsp, slotAddress])
    obtain ⟨t, pc⟩ := t
    obtain rfl : pc = 0x4002bd := returned.1
    exact stepThen (jmpLabelStep (body.executes (i := 107) rfl) (body.labelAt "so_40021b" 0x40021b (by decide)) _ _
      (next t back))
  · have taken : status.cf = false := Bool.eq_false_iff.mpr fun lt => short (cf.mp lt)
    simp only [CondCode.interp, taken, Bool.not_false, Bool.cond_true]
    refine stepThen (leaDispStep (body.executes (i := 108) rfl) _ _ ?_)
    refine stepThen (movRR64Step (body.executes (i := 109) rfl) _ _ ?_)
    refine stepThen (movRR64Step (body.executes (i := 110) rfl) _ _ ?_)
    obtain ⟨_, slot⟩ := slotPresent (KeepsPresent.refl _)
    refine stepThen (callRelStep (body.executes (i := 111) rfl) _ (by simpa [Reg64s.set64, rsp] using slot) _ ?_)
    simp only [Int64.reduceOfNat, Int64.reduceAdd]
    have slotAddress : (0x10010fb0 : UInt64).toBitVec - 8 = 0x10010fa8#64 := by decide
    have pNat : (UInt64.ofNat P).toNat = P := by simp only [UInt64.toNat_ofNat']; omega
    have nNat : (UInt64.ofNat sizes.length).toNat = sizes.length := by simp only [UInt64.toNat_ofNat']; omega
    have stackBytes : sortStackBytes sizes.length = driftsortMainStackBytes sizes.length := by
      simp only [sortStackBytes, show ¬sizes.length ≤ 20 by omega, ↓reduceIte]
    have calleeRsp : ((0x10010fb0 : UInt64) - 8).toNat = 0x10010fa8 := by decide
    have calleeSlot : ((0x10010fb0 : UInt64) - 8).toBitVec = 0x10010fa8#64 := by decide
    have closureSlot : (0x10010fb0 : UInt64).toBitVec + (0x18 : Int64).toBitVec = 0x10010fc8#64 := by decide
    rw [stackBytes] at bytes bytesLow stack
    refine eventually_trans _ _ _ _ (driftsort _ 0x10010fb8 w.regs.r15.toNat sizes (List.range sizes.length) 0x4002d2
      { order := ?driftOrder, length := ?driftLength, indices := ?driftIndices, sizesWords := ?driftSizesWords,
        direction := ?driftDirection, returnSlot := ?driftReturnSlot, window := ?driftWindow,
        stackFits := ?driftStackFits, orderFits := ?driftOrderFits, sizesFits := ?driftSizesFits,
        orderApartSizes := ?driftOrderApartSizes, orderApartStack := ?driftOrderApartStack,
        sizesApartStack := ?driftSizesApartStack, closure := ?driftClosure, capturedPointer := ?driftCapturedPointer,
        capturedLength := ?driftCapturedLength, closureApart := ?driftClosureApart, memcpyGot := ?driftMemcpyGot,
        memcpyGotApart := ?driftMemcpyGotApart, lengthRange := ?driftLengthRange })
      fun t returned => ?_
    all_goals try simp only [Reg64s.set64, Reg64s.get64, rsp, r13, rbx, slotAddress, pNat, nNat, calleeRsp,
      calleeSlot, closureSlot, UInt64.toNat_ofBitVec, BitVec.toNat_ofNat, List.length_range, Apart]
    case driftOrder =>
      exact storeApart order (by simp only [List.length_range]; omega) (by simp only [List.length_range]; omega) _
    case driftIndices => exact ⟨List.nodup_range, fun x mem => List.mem_range.mp mem⟩
    case driftSizesWords => exact storeApart input inputFits (by unfold memcpySlot at inputBelow; omega) _
    case driftDirection => exact direction
    case driftReturnSlot => exact loadStoreWord _ _ _
    case driftWindow =>
      exact ⟨by omega, storeKeepsLoadSome (presentWithin stack (by simp only [BitVec.toNat_ofNat]; omega)) _ _ _⟩
    case driftClosure => exact loadApart closure (by decide) _
    case driftCapturedPointer => exact loadApart captured (by decide) _
    case driftCapturedLength => exact loadApart capturedLength (by decide) _
    case driftMemcpyGot => exact loadApart (memcpyGot (by omega)) (by decide) _
    case driftLengthRange => omega
    all_goals try simp only [memcpySlot] at inputBelow ⊢
    all_goals try omega
    have back := sortedBack (w := w) (P := P) (returned := returned) (by rw [List.length_range]; exact stackBytes.symm)
      (by simp only [List.length_range]; omega) (by rfl) (by rfl)
      (by rfl) (by rfl) (by rfl) (by rfl) rsp (by rfl) (by rfl)
      (by simp only [Reg64s.set64, Reg64s.get64, r13, pNat])
      (by simp only [Reg64s.set64, Reg64s.get64, rsp, slotAddress])
    obtain ⟨t, pc⟩ := t
    obtain rfl : pc = 0x4002d2 := returned.1
    exact stepThen (jmpLabelStep (body.executes (i := 112) rfl) (body.labelAt "so_40021b" 0x40021b (by decide)) _ _
      (next t back))

/-! ## The offsets -/

/-- The offsets and the total after the first `k` blocks of the key order are placed. -/
private def placedPrefix (sizes : List Nat) (k : Nat) : List Nat × Nat :=
  ((blockOrder sizes).take k).foldl (place sizes) (List.replicate sizes.length 0, 0)

/-- The key order is a permutation of the indices. -/
private theorem blockOrder_perm (sizes : List Nat) : (blockOrder sizes).Perm (List.range sizes.length) :=
  List.mergeSort_perm _ _

/-- The key order has an entry per index. -/
private theorem blockOrder_length (sizes : List Nat) : (blockOrder sizes).length = sizes.length := by
  simp [blockOrder]

/-- Each entry of the key order is an index of `sizes`. -/
private theorem blockOrder_lt {sizes : List Nat} {k : Nat} (hk : k < (blockOrder sizes).length) :
    (blockOrder sizes)[k] < sizes.length :=
  List.mem_range.mp ((blockOrder_perm sizes).mem_iff.mp (List.getElem_mem hk))

/-- Placing one more block. -/
private theorem placedPrefix_succ (sizes : List Nat) {k : Nat} (hk : k < (blockOrder sizes).length) :
    placedPrefix sizes (k + 1) = place sizes (placedPrefix sizes k) (blockOrder sizes)[k] := by
  simp only [placedPrefix, List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.foldl_append,
    List.foldl_cons, List.foldl_nil]

/-- All the blocks placed. -/
private theorem placedPrefix_all (sizes : List Nat) : placedPrefix sizes sizes.length = placed sizes := by
  simp only [placedPrefix, placed, List.take_of_length_le (Nat.le_of_eq (blockOrder_length sizes))]

/-- The offsets keep their length. -/
private theorem placedPrefix_length (sizes : List Nat) (k : Nat) : (placedPrefix sizes k).1.length = sizes.length := by
  simp [placedPrefix, place_length]

/-- The running total after `k + 1` blocks is at most the total of all the blocks. -/
private theorem placedPrefix_le (sizes : List Nat) (k : Nat) :
    (placedPrefix sizes k).2 ≤ (sizes.map (2 ^ ·)).sum := by
  have whole := List.take_append_drop k (blockOrder sizes)
  have sum := congrArg (fun l : List Nat => (l.map fun i => 2 ^ sizes.getD i 0).sum) whole
  simp only [List.map_append, List.sum_append] at sum
  rw [placedPrefix, place_total, ← order_total sizes (blockOrder_perm sizes)]
  simp only [Nat.zero_add]
  omega

/-- The step of `shl %cl,%r8` at `0x400249` for a count below 64 in RCX: R8 shifted left by RCX, the flags any
value; Kraken leaves the flags unchanged for a zero count. -/
private theorem shlStep {e : Executable} (body : Body.BodyAt e) (s : MachineData) (count : s.regs.rcx.toNat < 64)
    (post : MachineState → Prop)
    (next : ∀ status : StatusFlags, post ⟨{ s with
      regs := { s.regs with r8 := UInt64.ofBitVec (s.regs.r8.toBitVec <<< s.regs.rcx.toNat) }, status }, 0x40024c⟩) :
    step1 e ⟨s, 0x400249⟩ post := by
  have low : (s.regs.rcx.toBitVec.take 8).toNat &&& 63 = s.regs.rcx.toNat := by
    simp only [BitVec.take, BitVec.extractLsb'_toNat, Nat.shiftRight_zero, UInt64.toNat_toBitVec]
    rw [Nat.and_two_pow_sub_one_eq_mod _ 6]
    omega
  refine (TextLookup.RowsAt.executes body (i := 73) rfl _ _).mpr ?_
  simp only [Directives.interp, Directive.interp, Instr.interp, Operation.interp, RegOrMem.interp, MachineData.set,
    MachineData.setReg, Kraken.Effects.All, get_low64, set_low64, Reg64s.get64, Reg64s.set64, Width.bits,
    ShiftCountExpr.interpMasked, ShiftCountExpr.interp, low, Int64.reduceOfNat, Int64.reduceAdd]
  by_cases zero : s.regs.rcx.toNat = 0
  · simp only [zero, beq_self_eq_true, ↓reduceIte, Kraken.Effects.All]
    have reached := next s.status
    rwa [zero, BitVec.shiftLeft_zero] at reached
  · simp only [show (s.regs.rcx.toNat == 0) = false from by simpa using zero, Bool.false_eq_true, ↓reduceIte,
      count, Kraken.Effects.All]
    intro af
    split
    · exact next _
    · intro of
      exact next _

/-- The state of the offsets loop: the registers of `y` with RCX, RDX, RSI, RDI and R8 as given, the flags `status`
and the memory `dmem`. -/
private def loopState (y : MachineData) (rcx rdx rsi rdi r8 : UInt64) (status : StatusFlags) (dmem : DataMem) :
    MachineData :=
  { y with regs := { y.regs with rcx, rdx, rsi, rdi, r8 }, status, dmem }

/-- A run from a state that agrees with `y` outside RCX, RDX, RSI, RDI, R8, the flags and memory is a run from its
`loopState`. -/
private theorem asLoop {e : Executable} {post : MachineState → Prop} {y s : MachineData} {pc : Int64}
    (same : s.regs = { y.regs with
      rcx := s.regs.rcx, rdx := s.regs.rdx, rsi := s.regs.rsi, rdi := s.regs.rdi, r8 := s.regs.r8 })
    (zmms : s.zmms = y.zmms) (df : s.df = y.df)
    (run : Eventually (step1 e) post
      ⟨loopState y s.regs.rcx s.regs.rdx s.regs.rsi s.regs.rdi s.regs.r8 s.status s.dmem, pc⟩) :
    Eventually (step1 e) post ⟨s, pc⟩ := by
  obtain ⟨regs, zmms', status, df', dmem⟩ := s
  simp only at same zmms df run
  subst zmms df
  rw [same] at run ⊢
  exact run

/-- The loop at `0x400230` that writes the offsets: from the block `k` of the key order, with RSI `8 k`, RDX the
running total and the offsets of the first `k` blocks at `q`, it places the remaining blocks and reaches
`0x40025c` with RDX the total and the offsets of `stackOffsets` at `q`. -/
private theorem offsetsLoop {e : Executable} (body : Body.BodyAt e) (y : MachineData) (P q : Nat)
    (sizes : List Nat) (rax : y.regs.rax = .ofNat q) (rbx : y.regs.rbx = .ofNat sizes.length)
    (r12 : y.regs.r12 = .ofNat (8 * sizes.length)) (r13 : y.regs.r13 = .ofNat P)
    (range : 1 ≤ sizes.length ∧ sizes.length ≤ 96) (offsetsFit : q + 8 * sizes.length < 2 ^ 64)
    (orderFits : P + 8 * sizes.length < 2 ^ 64) (inputFits : y.regs.r15.toNat + 8 * sizes.length < 2 ^ 64)
    (order : WordsAt y.dmem P (blockOrder sizes)) (input : WordsAt y.dmem y.regs.r15.toNat sizes)
    (orderApart : P + 8 * sizes.length ≤ q ∨ q + 8 * sizes.length ≤ P)
    (inputApart : y.regs.r15.toNat + 8 * sizes.length ≤ q ∨ q + 8 * sizes.length ≤ y.regs.r15.toNat)
    (exponents : ∀ k ∈ sizes, k < 64) (total : (sizes.map (2 ^ ·)).sum < 2 ^ 64) (post : MachineState → Prop)
    (next : ∀ (rcx rdx rsi rdi r8 : UInt64) (status : StatusFlags) (dmem : DataMem), rdx.toNat = (placed sizes).2 →
      WordsAt dmem q (placed sizes).1 → KeepsPresent y.dmem dmem →
      Unchanged y.dmem dmem (fun a => q ≤ a ∧ a < q + 8 * sizes.length) →
      Eventually (step1 e) post ⟨loopState y rcx rdx rsi rdi r8 status dmem, 0x40025c⟩) :
    ∀ (r k : Nat) (rcx rdx rsi rdi r8 : UInt64) (status : StatusFlags) (dmem : DataMem), k + r = sizes.length →
      0 < r → rsi.toNat = 8 * k → rdx.toNat = (placedPrefix sizes k).2 →
      WordsAt dmem q (placedPrefix sizes k).1 →
      KeepsPresent y.dmem dmem → Unchanged y.dmem dmem (fun a => q ≤ a ∧ a < q + 8 * sizes.length) →
      Eventually (step1 e) post ⟨loopState y rcx rdx rsi rdi r8 status dmem, 0x400230⟩ := by
  intro r
  induction r with
  | zero => intro _ _ _ _ _ _ _ _ _ _ positive; omega
  | succ r ih =>
    intro k rcx rdx rsi rdi r8 status dmem count _ rsiValue rdxValue offsets keeps frame
    have hk : k < (blockOrder sizes).length := by rw [blockOrder_length]; omega
    have orderNow := order.unchanged (by rw [blockOrder_length]; omega) frame fun x low high => by
      rw [blockOrder_length] at high; omega
    have inputNow := input.unchanged (by omega) frame fun x low high => by omega
    have index := blockOrder_lt hk
    refine stepThen (loadIndexStep (body.executes (i := 68) rfl) _ (scaledAddress _ _ 1 0 _ rfl) (by
      have := orderNow k hk
      simp only [loopState, Reg64s.get64, r13, UInt64.toNat_toBitVec, UInt64.toNat_ofNat', rsiValue]
      rwa [Nat.mod_eq_of_lt (by omega), show P + 1 * (8 * k) + 0 = P + 8 * k by omega]) _ ?_)
    -- The block `i` placed in this iteration, and its size.
    generalize iDef : (blockOrder sizes)[k] = i at index
    have iWord : (BitVec.ofInt 64 ((i : Nat) : Int)).toNat = i := by
      rw [BitVec.toNat_ofInt]; omega
    have sizeBound : sizes.getD i 0 < 64 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem index, Option.getD_some]
      exact exponents _ (List.getElem_mem index)
    have sizeWord : sizes.getD i 0 = sizes[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem index, Option.getD_some]
    refine stepThen (cmp64RRStep (body.executes (i := 69) rfl) _ _ fun status cf _ => ?_)
    refine stepThen (jccStep (body.executes (i := 70) rfl) (body.labelAt "so_4002d7" 0x4002d7 (by decide)) _ _ ?_)
    have inBounds : status.cf = true := cf.mpr (by
      simp only [loopState, Reg64s.get64, Reg64s.set64, rbx, UInt64.toBitVec_ofBitVec, iWord,
        UInt64.toBitVec_ofNat', BitVec.toNat_ofNat, Width.bits]
      omega)
    simp only [CondCode.interp, inBounds, Bool.not_true, Bool.cond_false, Int64.reduceOfNat, Int64.reduceAdd]
    refine stepThen (loadByteScaledStep (body.executes (i := 71) rfl) _ (scaledAddress _ _ 8 0 _ rfl)
      (by
        have := loadWordLowByte (inputNow i index)
        simp only [loopState, Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec, iWord,
          UInt64.toNat_toBitVec, Nat.add_zero]
        exact this) _ ?_)
    refine stepThen (movImm32Step (body.executes (i := 72) rfl) _ _ ?_)
    refine asLoop (by rfl) (by rfl) (by rfl) ?_
    dsimp only [loopState, Reg64s.set64, Reg64s.get64]
    simp only [Int64.reduceOfNat, Int64.reduceAdd]
    have rcxSize : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofInt 8 ((sizes[i] : Nat) % 256 : Int)))).toNat =
        sizes[i] := by
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
      rw [← sizeWord]
      omega
    refine stepThen (shlStep body _ (by change BitVec.toNat _ < 64; rw [rcxSize, ← sizeWord]; exact sizeBound) _
      fun status => ?_)
    have slotOffset := offsets i (by rw [placedPrefix_length]; exact index)
    have qNat : y.regs.rax.toNat = q := by rw [rax, UInt64.toNat_ofNat']; omega
    refine stepThen (storeScaledStep (body.executes (i := 74) rfl) _ (a := BitVec.ofNat 64 (q + 8 * i)) (by
      rw [scaledAddress _ _ 8 0 _ rfl]
      simp only [Reg64s.get64, UInt64.toNat_toBitVec, qNat, iWord, Nat.add_zero]) slotOffset _ ?_)
    refine stepThen (add64RRStep (body.executes (i := 75) rfl) _ _ fun status => ?_)
    refine stepThen (addImm64Step (body.executes (i := 76) rfl) _ _ fun status => ?_)
    refine stepThen (cmp64RRStep (body.executes (i := 77) rfl) _ _ fun status _ zf => ?_)
    refine stepThen (jccStep (body.executes (i := 78) rfl) (body.labelAt "so_400230" 0x400230 (by decide)) _ _ ?_)
    dsimp only [Reg64s.set64, Reg64s.get64] at zf
    have one : BitVec.setWidth 64 (BitVec.truncate 32 (Int64.toBitVec 1)) = 1#64 := by decide
    have eight : (Int64.toBitVec 8).toNat = 8 := rfl
    have shifted : (1#64 <<< sizes[i]).toNat = 2 ^ sizes[i] := by
      have := Nat.pow_lt_pow_right (by decide : 1 < 2) (show sizes[i] < 64 by rw [← sizeWord]; exact sizeBound)
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      omega
    have nextTotal := placedPrefix_le sizes (k + 1)
    rw [placedPrefix_succ sizes hk, iDef] at nextTotal
    simp only [place, sizeWord] at nextTotal
    have rdxNext : (UInt64.ofBitVec ((BitVec.setWidth 64 (BitVec.truncate 32 (Int64.toBitVec 1)) <<<
        (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofInt 8 ((sizes[i] : Nat) % 256 : Int)))).toNat) +
        rdx.toBitVec)).toNat = (placedPrefix sizes (k + 1)).2 := by
      rw [placedPrefix_succ sizes hk, iDef, rcxSize, one]
      simp only [place, UInt64.toNat_ofBitVec, BitVec.toNat_add, shifted, UInt64.toNat_toBitVec, rdxValue,
        sizeWord]
      omega
    have rsiNext : (UInt64.ofBitVec ((8 : Int64).toBitVec + rsi.toBitVec)).toNat = 8 * (k + 1) := by
      simp only [UInt64.toNat_ofBitVec, BitVec.toNat_add, eight, UInt64.toNat_toBitVec, rsiValue]
      omega
    have offsetsNext : WordsAt (dmem.storeInt (BitVec.ofNat 64 (q + 8 * i)) 8 rdx.toBitVec.toInt) q
        (placedPrefix sizes (k + 1)).1 := by
      rw [placedPrefix_succ sizes hk, iDef]
      have := offsets.storeSet (by rw [placedPrefix_length]; exact index) (by rw [placedPrefix_length]; omega)
        rdx.toBitVec
      simpa only [place, UInt64.toNat_toBitVec, rdxValue] using this
    have keepsNext := keeps.trans (keepsPresent_storeInt dmem (BitVec.ofNat 64 (q + 8 * i)) 8 rdx.toBitVec.toInt)
    have frameNext : Unchanged y.dmem (dmem.storeInt (BitVec.ofNat 64 (q + 8 * i)) 8 rdx.toBitVec.toInt)
        (fun a => q ≤ a ∧ a < q + 8 * sizes.length) :=
      (frame.trans (unchanged_storeInt _ _ _ (by simp only [BitVec.toNat_ofNat]; omega))).mono fun a written => by
        simp only [BitVec.toNat_ofNat] at written
        omega
    refine asLoop (by rfl) (by rfl) (by rfl) ?_
    dsimp only [Reg64s.set64, Reg64s.get64]
    have r12Value : y.regs.r12.toBitVec.toNat = 8 * sizes.length := by
      rw [r12, UInt64.toBitVec_ofNat', BitVec.toNat_ofNat]; omega
    by_cases last : r = 0
    · have taken : status.zf = true := zf.mpr (BitVec.eq_of_toNat_eq (by
        rw [r12Value]
        have := rsiNext
        simp only [UInt64.toNat_ofBitVec] at this
        rw [this]
        omega))
      simp only [CondCode.interp, taken, Bool.not_true, Bool.cond_false, Int64.reduceOfNat, Int64.reduceAdd]
      have size : k + 1 = sizes.length := by omega
      rw [size, placedPrefix_all] at rdxNext offsetsNext
      exact next _ _ _ _ _ _ _ rdxNext offsetsNext keepsNext frameNext
    · have notTaken : status.zf = false := Bool.eq_false_iff.mpr fun taken => by
        have := congrArg BitVec.toNat (zf.mp taken)
        have value := rsiNext
        simp only [UInt64.toNat_ofBitVec] at value
        rw [r12Value, value] at this
        omega
      simp only [CondCode.interp, notTaken, Bool.not_false, Bool.cond_true]
      exact ih (k + 1) _ _ _ _ _ _ _ (by omega) (by omega) rsiNext rdxNext offsetsNext keepsNext frameNext

/-- From the return of `__rust_alloc_zeroed` at `0x400223` with the zeroed block `q` of `n` qwords, the body clears
RDX and RSI and runs the loop that writes the offsets, reaching `0x40025c` with RDX the total and the offsets of
`stackOffsets` at `q`. -/
private theorem zeroedReturnWritesOffsets {e : Executable} (body : Body.BodyAt e) (y : MachineData) (P q : Nat)
    (sizes : List Nat) (rax : y.regs.rax = .ofNat q) (rbx : y.regs.rbx = .ofNat sizes.length)
    (r12 : y.regs.r12 = .ofNat (8 * sizes.length)) (r13 : y.regs.r13 = .ofNat P)
    (range : 1 ≤ sizes.length ∧ sizes.length ≤ 96) (low : 0x20000000 ≤ q)
    (offsetsFit : q + 8 * sizes.length < 2 ^ 64)
    (orderFits : P + 8 * sizes.length < 2 ^ 64) (inputFits : y.regs.r15.toNat + 8 * sizes.length < 2 ^ 64)
    (order : WordsAt y.dmem P (blockOrder sizes)) (input : WordsAt y.dmem y.regs.r15.toNat sizes)
    (zero : WordsAt y.dmem q (List.replicate sizes.length 0))
    (orderApart : P + 8 * sizes.length ≤ q ∨ q + 8 * sizes.length ≤ P)
    (inputApart : y.regs.r15.toNat + 8 * sizes.length ≤ q ∨ q + 8 * sizes.length ≤ y.regs.r15.toNat)
    (exponents : ∀ k ∈ sizes, k < 64) (total : (sizes.map (2 ^ ·)).sum < 2 ^ 64) (post : MachineState → Prop)
    (next : ∀ (rcx rdx rsi rdi r8 : UInt64) (status : StatusFlags) (dmem : DataMem), rdx.toNat = (placed sizes).2 →
      WordsAt dmem q (placed sizes).1 → KeepsPresent y.dmem dmem →
      Unchanged y.dmem dmem (fun a => q ≤ a ∧ a < q + 8 * sizes.length) →
      Eventually (step1 e) post ⟨loopState y rcx rdx rsi rdi r8 status dmem, 0x40025c⟩) :
    Eventually (step1 e) post ⟨y, 0x400223⟩ := by
  refine stepThen (testSelf64Step (body.executes (i := 64) rfl) _ _ fun status zf => ?_)
  refine stepThen (jccStep (body.executes (i := 65) rfl) (body.labelAt "so_4002df" 0x4002df (by decide)) _ _ ?_)
  have notNull : status.zf = false := Bool.eq_false_iff.mpr fun taken => by
    have := congrArg BitVec.toNat (zf.mp taken)
    simp [Reg64s.get64, rax] at this
    omega
  simp only [CondCode.interp, notNull, Bool.cond_false, Int64.reduceOfNat, Int64.reduceAdd]
  refine stepThen (xorSelf32Step (body.executes (i := 66) rfl) _ _ fun status => ?_)
  refine stepThen (xorSelf32Step (body.executes (i := 67) rfl) _ _ fun status => ?_)
  refine asLoop (by rfl) (by rfl) (by rfl) ?_
  dsimp only [Reg64s.set64, Reg64s.get64]
  simp only [Int64.reduceOfNat, Int64.reduceAdd]
  have start : placedPrefix sizes 0 = (List.replicate sizes.length 0, 0) := rfl
  exact offsetsLoop body y P q sizes rax rbx r12 r13 range offsetsFit orderFits inputFits order input orderApart
    inputApart exponents total post next sizes.length 0 _ _ _ _ _ _ _ (by omega) (by omega) rfl (by rw [start]; rfl)
    (by rw [start]; exact zero) (KeepsPresent.refl _) (Unchanged.refl _ _)

/-! ## The run from the entry -/

/-- The premises on the state `s` at the entry of `stack_offsets` for the input `sizes` of 2 to 96 entries, at the
fixture's addresses (`Admission.stockFixtureEntryAbi`), with the cursor `cursor` in `NEXT`. -/
structure SortedEntry (s : MachineData) (cursor : Nat) (sizes : List Nat) : Prop where
  /-- RSP is the fixture's entry RSP, which fixes the addresses of the frame and keeps it apart from `NEXT`, the
  result buffer, the input and the arena. -/
  stackPointer : s.regs.rsp = 0x10010ff8
  /-- The eight bytes at RSP hold the return address `0x400449`, which the `ret` at `0x400291` reads. -/
  returnSlot : s.dmem.loadInt 0x10010ff8#64 8 = some 0x400449
  /-- The stack below RSP is present, down to the bottom of the sort's window: the frame, the calls' return slots,
  a panic path's stores and the sort's stack window `sortStackBytes`, which the run writes. -/
  stack : (s.dmem.loadInt (BitVec.ofNat 64 (0x10010fa8 - sortStackBytes sizes.length))
    (sortStackBytes sizes.length + 80)).isSome
  /-- RDI is the result buffer `0x405008`, the fixture's, apart from `NEXT`, the stack and the arena. -/
  resultPointer : s.regs.rdi = 0x405008
  /-- The 32 bytes of the result buffer are present, so that the body's four stores there write. -/
  result : (s.dmem.loadInt 0x405008#64 32).isSome
  /-- RDX is the number of entries. -/
  length : s.regs.rdx.toNat = sizes.length
  /-- The input has 2 to 96 entries: two or more take the sort, and the stub admits at most 96. -/
  lengthRange : 2 ≤ sizes.length ∧ sizes.length ≤ 96
  /-- The input words at RSI hold the sizes, which the body and the sort read. -/
  input : WordsAt s.dmem s.regs.rsi.toNat sizes
  /-- The input ends at or below the GOT slot of `memcpy`, as the fixture's case inputs do, so that it lies apart
  from the GOT slots, `NEXT`, the stack and the arena, which the run writes or reads. -/
  inputBelow : s.regs.rsi.toNat + 8 * sizes.length ≤ memcpySlot
  /-- Each size is below 64, so that `shl %cl,%r8` shifts by the size itself and `movzbl` reads it whole; the Rust
  shift masks larger sizes. -/
  exponents : ∀ k ∈ sizes, k < 64
  /-- The total of the blocks is below `2 ^ 64`: the Rust sum is not checked in a release build, and a larger total
  wraps, so that the offsets and the log size differ from `stackOffsets`. -/
  total : (sizes.map (2 ^ ·)).sum < 2 ^ 64
  /-- The eight bytes of `NEXT` hold the cursor, which `__rust_alloc` reads. -/
  nextSlot : s.dmem.loadInt 0x405000#64 8 = some (cursor : Int)
  /-- The cursor lies in the arena, from `HEAP_START` to `HEAP_END`, as the allocator call theorems require; the
  lower bound keeps the blocks apart from `NEXT`, the result buffer, the input and the stack. -/
  arena : 0x20000000 ≤ cursor ∧ cursor ≤ 0x78000000
  /-- Each of the `2 n` qwords from the cursor rounded up to 8 that ends at or below `0x78000000` is present, so
  that the stores into `order` and `memset`'s into `offsets` write. -/
  arenaPresent : ∀ j < 2 * sizes.length, alignUp8 cursor + 8 * (j + 1) ≤ 0x78000000 →
    (s.dmem.loadInt (BitVec.ofNat 64 (alignUp8 cursor + 8 * j)) 8).isSome
  /-- The GOT slot at `0x404d10` holds `memset`'s address, which the tail jump of `__rust_alloc_zeroed` reads. -/
  memsetGot : s.dmem.loadInt 0x404d10#64 8 = some ((0x400640 : Int64).toBitVec.toNat : Int)
  /-- For 21 entries or more, the GOT slot of `memcpy` holds its entry, a premise of `DriftsortMainContract`. -/
  memcpyGot : 21 ≤ sizes.length → s.dmem.loadInt (BitVec.ofNat 64 memcpySlot) 8 = some (memcpyEntry : Int)
  /-- DF is clear, as the System V ABI requires at a call; the sort contracts take it. -/
  direction : s.df = false

/-- `stack_offsets` has returned to `0x400449` from `s` for the input `sizes`, with the cursor `cursor` in `NEXT` at
the entry. Let `p` be the cursor rounded up to 8, where `order` lies, `n` the number of entries and `p + 8 n` the
block of the result vector. RSP is eight bytes up; RBX, RBP, R12 to R15 and DF hold their entry values. The result
buffer at `0x405008` holds the capacity `n`, the data pointer `p + 8 n`, the length `n` and the log size of
`stackOffsets sizes`, and the block holds its offsets. `p` is aligned and at or above the entry cursor, the two
blocks end at the new `NEXT`, `p + 16 n`, at most `0x78000000`, and every byte outside the stack from the bottom of
the sort's window to the entry RSP, `NEXT` with the result buffer `[0x405000, 0x405028)` and the two blocks
`[p, p + 16 n)` is unchanged. -/
def SortedReturned (s : MachineData) (cursor : Nat) (sizes : List Nat) (t : MachineState) : Prop :=
  t.pc = 0x400449 ∧ t.data.regs.rsp = 0x10011000 ∧
    t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧ t.data.regs.r12 = s.regs.r12 ∧
    t.data.regs.r13 = s.regs.r13 ∧ t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15 ∧
    t.data.df = s.df ∧
    t.data.dmem.loadInt 0x405008#64 8 = some (sizes.length : Int) ∧
    t.data.dmem.loadInt 0x405010#64 8 = some ((alignUp8 cursor + 8 * sizes.length : Nat) : Int) ∧
    t.data.dmem.loadInt 0x405018#64 8 = some (sizes.length : Int) ∧
    t.data.dmem.loadInt 0x405020#64 8 = some ((stackOffsets sizes).2 : Int) ∧
    WordsAt t.data.dmem (alignUp8 cursor + 8 * sizes.length) (stackOffsets sizes).1 ∧
    alignUp8 cursor % 8 = 0 ∧ cursor ≤ alignUp8 cursor ∧ alignUp8 cursor + 16 * sizes.length ≤ 0x78000000 ∧
    t.data.dmem.loadInt 0x405000#64 8 = some ((alignUp8 cursor + 16 * sizes.length : Nat) : Int) ∧
    Unchanged s.dmem t.data.dmem fun a =>
      0x10010fa8 - sortStackBytes sizes.length ≤ a ∧ a < 0x10010ff8 ∨ 0x405000 ≤ a ∧ a < 0x405028 ∨
        alignUp8 cursor ≤ a ∧ a < alignUp8 cursor + 16 * sizes.length

/-- The prologue's pushes write only the five saved registers. -/
private theorem unchanged_prologueWrites (s : MachineData) :
    Unchanged s.dmem (prologueWrites s) fun a => 0x10010fd0 ≤ a ∧ a < 0x10010ff8 := by
  unfold prologueWrites
  refine ((((unchanged_storeInt _ _ _ (by decide)).trans (unchanged_storeInt _ _ _ (by decide))).trans
    (unchanged_storeInt _ _ _ (by decide))).trans (unchanged_storeInt _ _ _ (by decide))).trans
    (unchanged_storeInt _ _ _ (by decide)) |>.mono fun a written => ?_
  simp only [BitVec.toNat_ofNat] at written
  omega

/-- The prologue's pushes keep every present byte present. -/
private theorem keepsPresent_prologueWrites (s : MachineData) : KeepsPresent s.dmem (prologueWrites s) :=
  ((((keepsPresent_storeInt _ _ _ _).trans (keepsPresent_storeInt _ _ _ _)).trans (keepsPresent_storeInt _ _ _ _)).trans
    (keepsPresent_storeInt _ _ _ _)).trans (keepsPresent_storeInt _ _ _ _)

/-- The stores of the closure's captures write only `[0x10010fb8, 0x10010fd0)`. -/
private theorem unchanged_closureWrites (m : DataMem) (input length rax : UInt64) :
    Unchanged m (closureWrites m input length rax) fun a => 0x10010fb8 ≤ a ∧ a < 0x10010fd0 := by
  unfold closureWrites
  refine (((unchanged_storeInt _ _ _ (by decide)).trans (unchanged_storeInt _ _ _ (by decide))).trans
    (unchanged_storeInt _ _ _ (by decide))) |>.mono fun a written => ?_
  simp only [BitVec.toNat_ofNat] at written
  omega

/-- The stores of the closure's captures keep every present byte present. -/
private theorem keepsPresent_closureWrites (m : DataMem) (input length rax : UInt64) :
    KeepsPresent m (closureWrites m input length rax) :=
  ((keepsPresent_storeInt _ _ _ _).trans (keepsPresent_storeInt _ _ _ _)).trans (keepsPresent_storeInt _ _ _ _)

/-- The result's stores write only the result buffer `[0x405008, 0x405028)`. -/
private theorem unchanged_resultWrites (m : DataMem) (q n : Nat) (log : UInt64) :
    Unchanged m (resultWrites m q n log) fun a => 0x405008 ≤ a ∧ a < 0x405028 := by
  unfold resultWrites
  refine ((((unchanged_storeInt _ _ _ (by decide)).trans (unchanged_storeInt _ _ _ (by decide))).trans
    (unchanged_storeInt _ _ _ (by decide))).trans (unchanged_storeInt _ _ _ (by decide))) |>.mono fun a written => ?_
  simp only [BitVec.toNat_ofNat] at written
  omega

/-- The total of the blocks is at least the number of entries. -/
private theorem length_le_total : ∀ sizes : List Nat, sizes.length ≤ (sizes.map (2 ^ ·)).sum
  | [] => by simp
  | k :: sizes => by
    have := length_le_total sizes
    have := Nat.one_le_two_pow (n := k)
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

/-- The cursor rounded up to 8 is unchanged by a second rounding. -/
private theorem alignUp8Aligned {p : Nat} (aligned : p % 8 = 0) : alignUp8 p = p := by
  unfold alignUp8
  omega

/-- Every run of `stack_offsets` from `0x400120` for the input `sizes` of 2 to 96 entries under `SortedEntry`, in
an executable that places the body, the allocator functions and the panic rows and meets the two sort contracts,
either returns to `0x400449` in `SortedReturned`, when the arena has room for both blocks, or reaches the first
`ud2` at `0x400580`, when it has not. -/
theorem stackOffsetsOutcomeUnderSortContracts {e : Executable} (placed : FixtureAt e)
    (insertion : InsertionSortContract (step1 e)) (driftsort : DriftsortMainContract (step1 e))
    (s : MachineData) (cursor : Nat) (sizes : List Nat) (entry : SortedEntry s cursor sizes) :
    Eventually (step1 e) (fun t =>
      alignUp8 cursor + 16 * sizes.length ≤ 0x78000000 ∧ SortedReturned s cursor sizes t ∨
        0x78000000 < alignUp8 cursor + 16 * sizes.length ∧ t.pc = 0x400580) ⟨s, 0x400120⟩ := by
  obtain ⟨body, alloc, zeroed, memset, panic⟩ := placed
  obtain ⟨rsp, returnSlot, stack, rdi, result, length, range, input, inputBelow, exponents, total, nextSlot, arena,
    arenaPresent, memsetGot, memcpyGot, direction⟩ := entry
  obtain ⟨aligned, above, below⟩ := alignUp8Bounds cursor
  unfold memcpySlot at inputBelow
  have bytes : 24 ≤ sortStackBytes sizes.length ∧ sortStackBytes sizes.length ≤ 7648 := by
    unfold sortStackBytes insertionSortStackBytes driftsortMainStackBytes; split <;> (try split) <;> omega
  -- Every stack byte the run touches lies in the window that `stack` makes present.
  have stackWithin : ∀ (a len : Nat), 0x10010fa8 - sortStackBytes sizes.length ≤ a →
      a + len ≤ 0x10010ff8 → (s.dmem.loadInt (BitVec.ofNat 64 a) len).isSome := fun a len low high =>
    presentWithin stack (by simp only [BitVec.toNat_ofNat]; omega)
  have rdx : s.regs.rdx = .ofNat sizes.length := by
    apply UInt64.toNat_inj.mp
    rw [length, UInt64.toNat_ofNat']
    omega
  refine prologueReachesAllocCall body s sizes.length rsp rdx ⟨by omega, by omega⟩
    (stackWithin 0x10010f98 96 (by omega) (by omega)) _ fun status => ?_
  have slotAddressA : (prologueState s sizes.length status).regs.rsp.toBitVec - 8 = 0x10010fa8#64 := by
    simp only [prologueState]; decide
  have nextA : (prologueState s sizes.length status).dmem.loadInt 0x405000#64 8 = some (cursor : Int) := by
    simp only [prologueState, prologueWrites]
    keep_loads
    exact nextSlot
  have slotA : ((prologueState s sizes.length status).dmem.loadInt
      ((prologueState s sizes.length status).regs.rsp.toBitVec - 8) 8).isSome := by
    rw [slotAddressA]
    exact (keepsPresent_prologueWrites s).loadInt_isSome (stackWithin 0x10010fa8 8 (by omega) (by omega))
  refine eventually_trans _ _ _ _ (bodyAllocCallReturns body alloc _ cursor nextA arena.2 rfl slotA
    (by simp only [prologueState]; decide)) fun ⟨t, pc⟩ ⟨atReturn, rspT, frameT, resultT⟩ => ?_
  obtain rfl : pc = 0x400150 := atReturn
  have sizeA : (prologueState s sizes.length status).regs.rdi.toNat = 8 * sizes.length := by
    simp only [prologueState, UInt64.toNat_ofNat']; omega
  have memA : (prologueState s sizes.length status).dmem = prologueWrites s := rfl
  rw [sizeA, slotAddressA, memA] at resultT
  have rspT' : t.regs.rsp = 0x10010fb0 := rspT
  by_cases fits1 : alignUp8 cursor + 8 * sizes.length ≤ 0x78000000
  · rw [ite_eq_left fits1] at resultT
    obtain ⟨raxT, memT⟩ := resultT
    -- The memory after the first call: the return slot and `NEXT` written.
    have unchangedT : Unchanged s.dmem t.dmem fun a =>
        0x10010fa8 ≤ a ∧ a < 0x10010ff8 ∨ 0x405000 ≤ a ∧ a < 0x405008 := by
      rw [memT]
      refine (((unchanged_prologueWrites s).trans (unchanged_storeInt _ _ _ (by decide))).trans
        (unchanged_storeInt _ _ _ (by decide))).mono fun a written => ?_
      simp only [BitVec.toNat_ofNat] at written
      omega
    have keepsT : KeepsPresent s.dmem t.dmem := by
      rw [memT]
      exact ((keepsPresent_prologueWrites s).trans (keepsPresent_storeInt _ _ _ _)).trans
        (keepsPresent_storeInt _ _ _ _)
    have rbxT : t.regs.rbx = .ofNat sizes.length := congrArg (·.regs.rbx) frameT
    refine allocReturnFills body t (alignUp8 cursor) sizes.length raxT rbxT rspT' range (by omega) fits1
      (fun j hj => keepsT.loadInt_isSome (arenaPresent j (by omega) (by omega)))
      (keepsT.loadInt_isSome (stackWithin 0x10010fb8 24 (by omega) (by omega))) _
      fun rax rcx rdx rsi status2 dmem filled raxValue => ?_
    obtain ⟨orderFilled, keepsFilled, unchangedFilled⟩ := filled
    have unchangedW := (unchangedT.trans unchangedFilled).trans
      (unchanged_closureWrites dmem t.regs.r15 t.regs.rbx rax)
    have keepsW := (keepsT.trans keepsFilled).trans (keepsPresent_closureWrites dmem t.regs.r15 t.regs.rbx rax)
    have r15T : t.regs.r15 = s.regs.rsi := congrArg (·.regs.r15) frameT
    have nNat : (UInt64.ofNat sizes.length).toBitVec.toNat = sizes.length := by
      rw [UInt64.toBitVec_ofNat', BitVec.toNat_ofNat]; omega
    refine sortCallReturns body insertion driftsort
      (fillState t (alignUp8 cursor) rax rcx rdx rsi status2 (closureWrites dmem t.regs.r15 t.regs.rbx rax))
      (alignUp8 cursor) sizes rbxT rfl rspT' range ((congrArg (·.df) frameT).trans direction) (by omega) fits1
      (orderFilled.unchanged (by simp only [List.length_range]; omega) (unchanged_closureWrites _ _ _ _)
        fun x low high => by simp only [List.length_range] at high; omega)
      (by
        have inputW : WordsAt (closureWrites dmem t.regs.r15 t.regs.rbx rax) s.regs.rsi.toNat sizes :=
          input.unchanged (by omega) unchangedW fun x low high => by omega
        show WordsAt (closureWrites dmem t.regs.r15 t.regs.rbx rax) t.regs.r15.toNat sizes
        rwa [show t.regs.r15.toNat = s.regs.rsi.toNat by rw [r15T]])
      (by show t.regs.r15.toNat + _ ≤ memcpySlot; rw [r15T]; unfold memcpySlot; omega)
      (by
        simp only [fillState, closureWrites]
        keep_loads
        rw [loadStoreWord, UInt64.toNat_toBitVec])
      (by
        simp only [fillState, closureWrites]
        keep_loads
        rw [loadStoreWord, rbxT, nNat])
      (by
        simp only [fillState, closureWrites]
        rw [loadStoreWord, raxValue]
        rfl)
      (fun long => by
        change (closureWrites dmem t.regs.r15 t.regs.rbx rax).loadInt _ 8 = _
        rw [unchangedW.loadInt (by simp [memcpySlot]) fun x low high => by
          simp only [BitVec.toNat_ofNat, memcpySlot] at low high; omega]
        exact memcpyGot long)
      (keepsW.loadInt_isSome (stackWithin _ _ (by omega) (by omega))) _ fun x back => ?_
    obtain ⟨rbxX, rbpX, r12X, r13X, r14X, r15X, rspX, dfX, orderX, keepsX, unchangedX⟩ := back
    have unchangedSX := unchangedW.trans unchangedX
    have keepsSX := keepsW.trans keepsX
    have rspX' : x.regs.rsp = 0x10010fb0 := rspX.trans rspT'
    have q8 : alignUp8 (alignUp8 cursor + 8 * sizes.length) = alignUp8 cursor + 8 * sizes.length :=
      alignUp8Aligned (by omega)
    have r12T : t.regs.r12 = .ofNat (8 * sizes.length) := congrArg (·.regs.r12) frameT
    refine eventually_trans _ _ _ _ (bodyZeroedCallReturns body zeroed memset x
      (alignUp8 cursor + 8 * sizes.length) sizes.length
      (by rw [r12X]; show t.regs.r12.toNat = _; rw [r12T, UInt64.toNat_ofNat']; omega)
      (by
        rw [unchangedX.loadInt (by decide) fun a low high => by simp only [BitVec.toNat_ofNat] at low high; omega]
        show (closureWrites dmem t.regs.r15 t.regs.rbx rax).loadInt _ 8 = _
        rw [(unchanged_closureWrites _ _ _ _).loadInt (by decide) fun a low high => by
            simp only [BitVec.toNat_ofNat] at low high; omega,
          unchangedFilled.loadInt (by decide) fun a low high => by
            simp only [BitVec.toNat_ofNat] at low high; omega,
          memT, loadStoreNat _ _ _ (by omega)])
      ⟨by omega, fits1⟩ (by rw [q8]; omega)
      (by
        rw [rspX', show (0x10010fb0 : UInt64).toBitVec - 8 = 0x10010fa8#64 by decide]
        exact keepsSX.loadInt_isSome (stackWithin _ _ (by omega) (by omega)))
      (by rw [rspX']; decide)
      (fun _ => by
        rw [unchangedSX.loadInt (by decide) fun a low high => by simp only [BitVec.toNat_ofNat] at low high; omega]
        exact memsetGot)
      (fun fits j hj => by
        rw [q8] at fits ⊢
        refine Option.isSome_iff_exists.mp (keepsSX.loadInt_isSome ?_)
        rw [show alignUp8 cursor + 8 * sizes.length + 8 * j = alignUp8 cursor + 8 * (sizes.length + j) by omega]
        exact arenaPresent _ (by omega) (by omega))
      (fun _ => by rw [rspX', q8]; left; simp only [UInt64.reduceToNat]; omega))
      fun ⟨t2, pc2⟩ ⟨atReturn2, rsp2, frame2, result2⟩ => ?_
    obtain rfl : pc2 = 0x400223 := atReturn2
    rw [q8, rspX', show (0x10010fb0 : UInt64).toBitVec - 8 = 0x10010fa8#64 by decide] at result2
    have rsp2' : t2.regs.rsp = 0x10010fb0 := rsp2.trans rspX'
    by_cases fits2 : alignUp8 cursor + 16 * sizes.length ≤ 0x78000000
    · rw [ite_eq_left (by omega)] at result2
      obtain ⟨rax2, next2, bytes2⟩ := result2
      -- The zeroed call writes the block of the offsets, its return slot and `NEXT`.
      have unchanged2 : Unchanged x.dmem t2.dmem fun a =>
          alignUp8 cursor + 8 * sizes.length ≤ a ∧ a < alignUp8 cursor + 8 * sizes.length + 8 * sizes.length ∨
            0x10010fa8 ≤ a ∧ a < 0x10010fb0 ∨ 0x405000 ≤ a ∧ a < 0x405008 := fun a outside => by
        rw [bytes2, ite_eq_right fun inside => outside (.inl inside),
          keepByte (by simp only [BitVec.toNat_ofNat]; omega) (by decide),
          keepByte (by simp only [BitVec.toNat_ofNat]; omega) (by decide)]
      have keeps2 : KeepsPresent x.dmem t2.dmem := fun a present => by
        rw [bytes2]
        split
        · rfl
        · exact storeKeepsPresent (storeKeepsPresent present _ _ _) _ _ _
      have zero2 : WordsAt t2.dmem (alignUp8 cursor + 8 * sizes.length) (List.replicate sizes.length 0) :=
        wordsAt_replicate_zero (by omega) fun a low high => by rw [bytes2, ite_eq_left ⟨low, high⟩]
      have unchangedS2 := unchangedSX.trans unchanged2
      have keepsS2 := keepsSX.trans keeps2
      have r15X : x.regs.r15 = s.regs.rsi := r15X.trans r15T
      have r15_2 : t2.regs.r15 = s.regs.rsi := (congrArg (·.regs.r15) frame2).trans r15X
      have pNat : (UInt64.ofNat (alignUp8 cursor)).toNat = alignUp8 cursor := by
        rw [UInt64.toNat_ofNat']; omega
      have placedTotal : (placed sizes).2 = (sizes.map (2 ^ ·)).sum := by
        rw [placed, place_total, order_total sizes (blockOrder_perm sizes)]; simp
      have two : 2 ≤ (placed sizes).2 := by have := length_le_total sizes; omega
      refine zeroedReturnWritesOffsets body t2 (alignUp8 cursor) (alignUp8 cursor + 8 * sizes.length) sizes rax2
        ((congrArg (·.regs.rbx) frame2).trans (rbxX.trans rbxT))
        ((congrArg (·.regs.r12) frame2).trans (r12X.trans r12T))
        ((congrArg (·.regs.r13) frame2).trans r13X) ⟨by omega, by omega⟩ (by omega) (by omega) (by omega)
        (by rw [r15_2]; omega)
        (orderX.unchanged (by rw [blockOrder_length]; omega) unchanged2 fun a low high => by
          rw [blockOrder_length] at high; omega)
        (by rw [r15_2]; exact input.unchanged (by omega) unchangedS2 fun a low high => by omega)
        zero2 (by omega) (by rw [r15_2]; omega) exponents total _
        fun rcx3 rdx3 rsi3 rdi3 r83 status3 dmem3 rdxValue offsets keeps3 frame3 => ?_
      have unchangedP : Unchanged (prologueWrites s) dmem3 fun a =>
          0x10010fa8 - sortStackBytes sizes.length ≤ a ∧ a < 0x10010fd0 ∨ 0x405000 ≤ a ∧ a < 0x405008 ∨
            alignUp8 cursor ≤ a ∧ a < alignUp8 cursor + 16 * sizes.length := by
        have first : Unchanged (prologueWrites s) t.dmem fun a =>
            0x10010fa8 ≤ a ∧ a < 0x10010fb0 ∨ 0x405000 ≤ a ∧ a < 0x405008 := by
          rw [memT]
          exact ((unchanged_storeInt _ _ _ (by decide)).trans (unchanged_storeInt _ _ _ (by decide))).mono
            fun a written => by simp only [BitVec.toNat_ofNat] at written; omega
        exact (((((first.trans unchangedFilled).trans (unchanged_closureWrites _ _ _ _)).trans unchangedX).trans
          unchanged2).trans frame3).mono fun a written => by omega
      have saved : ∀ a : Nat, 0x10010fd0 ≤ a → a + 8 ≤ 0x10010ff8 →
          dmem3.loadInt (BitVec.ofNat 64 a) 8 = (prologueWrites s).loadInt (BitVec.ofNat 64 a) 8 :=
        fun a low high => unchangedP.loadInt (by simp only [BitVec.toNat_ofNat]; omega) fun b l h => by
          simp only [BitVec.toNat_ofNat] at l h; omega
      have unchangedS3 := unchangedS2.trans frame3
      have rdxT : rdx3 = .ofNat (placed sizes).2 := by
        apply UInt64.toNat_inj.mp
        rw [rdxValue, UInt64.toNat_ofNat']
        omega
      have r14Chain : t2.regs.r14 = 0x405008 :=
        (congrArg (·.regs.r14) frame2).trans (r14X.trans ((congrArg (·.regs.r14) frameT).trans rdi))
      refine totalReachesReturn body (loopState t2 rcx3 rdx3 rsi3 rdi3 r83 status3 dmem3)
        (alignUp8 cursor + 8 * sizes.length) sizes.length (placed sizes).2 (s.regs.rbx.toBitVec.toNat : Int)
        (s.regs.r12.toBitVec.toNat : Int) (s.regs.r13.toBitVec.toNat : Int) (s.regs.r14.toBitVec.toNat : Int)
        (s.regs.r15.toBitVec.toNat : Int) rax2 ((congrArg (·.regs.rbx) frame2).trans (rbxX.trans rbxT)) r14Chain
        rsp2' rdxT two (by omega) ((keepsS2.trans keeps3).loadInt_isSome result)
        (by
          simp only [loopState]; rw [saved _ (by omega) (by omega)]; simp only [prologueWrites]
          exact loadStoreWord _ _ _)
        (by
          simp only [loopState]; rw [saved _ (by omega) (by omega)]; simp only [prologueWrites]; keep_loads
          exact loadStoreWord _ _ _)
        (by
          simp only [loopState]; rw [saved _ (by omega) (by omega)]; simp only [prologueWrites]; keep_loads
          exact loadStoreWord _ _ _)
        (by
          simp only [loopState]; rw [saved _ (by omega) (by omega)]; simp only [prologueWrites]; keep_loads
          exact loadStoreWord _ _ _)
        (by
          simp only [loopState]; rw [saved _ (by omega) (by omega)]; simp only [prologueWrites]; keep_loads
          exact loadStoreWord _ _ _)
        (by
          simp only [loopState]
          rw [unchangedS3.loadInt (by decide) fun b l h => by simp only [BitVec.toNat_ofNat] at l h; omega]
          exact returnSlot) _ fun rcxF statusF rcxEq => Or.inl ⟨fits2, ?_⟩
      have logBound : log2Ceil (placed sizes).2 < 2 ^ 64 := by
        have := (Nat.log2_lt (n := (placed sizes).2 - 1) (k := 64) (by omega)).mpr (by omega)
        simp only [log2Ceil, bitLength, show (placed sizes).2 - 1 ≠ 0 by omega, ↓reduceIte]
        omega
      have frameResult := unchanged_resultWrites dmem3 (alignUp8 cursor + 8 * sizes.length) sizes.length rcxF
      have rbpChain : t2.regs.rbp = s.regs.rbp :=
        (congrArg (·.regs.rbp) frame2).trans (rbpX.trans (congrArg (·.regs.rbp) frameT))
      have dfChain : t2.df = s.df := (congrArg (·.df) frame2).trans (dfX.trans (congrArg (·.df) frameT))
      refine ⟨rfl, rfl, restored _, rbpChain, restored _, restored _, restored _, restored _, dfChain, ?_, ?_, ?_, ?_,
        ?_, aligned, above, fits2, ?_, ?_⟩
      · simp only [loopState, resultWrites]
        keep_loads
        rw [loadStoreWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      · simp only [loopState, resultWrites]
        keep_loads
        rw [loadStoreWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      · simp only [loopState, resultWrites]
        keep_loads
        rw [loadStoreWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      · simp only [loopState, resultWrites]
        rw [loadStoreWord, rcxEq, stackOffsets_eq, UInt64.toBitVec_ofNat', BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt logBound]
      · have placedLength : (placed sizes).1.length = sizes.length := by
          rw [← placedPrefix_all]; exact placedPrefix_length _ _
        rw [stackOffsets_eq]
        exact offsets.unchanged (by rw [placedLength]; omega) frameResult fun a low high => by
          rw [placedLength] at high
          omega
      · simp only [loopState]
        rw [frameResult.loadInt (by decide) fun a l h => by simp only [BitVec.toNat_ofNat] at l h; omega,
          frame3.loadInt (by decide) fun a l h => by simp only [BitVec.toNat_ofNat] at l h; omega, next2]
        congr 2
        omega
      · exact (unchangedS3.trans frameResult).mono fun a written => by omega
    · rw [ite_eq_right (by omega)] at result2
      obtain ⟨rax2, mem2⟩ := result2
      refine eventually_weaken _ _ _ _ (fun u ⟨_, _, reached⟩ => Or.inr ⟨by omega, by rw [reached]⟩)
        (bodyZeroedNullReachesUd2 body panic t2 rax2 ?_)
      rw [mem2, rsp2', show (0x10010fb0 : UInt64).toBitVec - 24 = 0x10010f98#64 by decide]
      exact storeKeepsLoadSome (keepsSX.loadInt_isSome (stackWithin 0x10010f98 24 (by omega) (by omega))) _ _ _
  · rw [ite_eq_right fits1] at resultT
    obtain ⟨raxT, memT⟩ := resultT
    refine eventually_weaken _ _ _ _ (fun u ⟨_, _, reached⟩ => Or.inr ⟨by omega, by rw [reached]⟩)
      (bodyAllocNullReachesUd2 body panic t raxT ?_)
    rw [memT, rspT', show (0x10010fb0 : UInt64).toBitVec - 24 = 0x10010f98#64 by decide]
    exact storeKeepsLoadSome ((keepsPresent_prologueWrites s).loadInt_isSome
      (stackWithin 0x10010f98 24 (by omega) (by omega))) _ _ _

/-- `stack_offsets` returns for the input `sizes` of 2 to 96 entries in `SortedReturned`, with the offsets and the
log size of `stackOffsets sizes`, under `SortedEntry` and the two sort contracts, when the arena has room for both
blocks. -/
theorem stackOffsetsReturnsUnderSortContracts {e : Executable} (placed : FixtureAt e)
    (insertion : InsertionSortContract (step1 e)) (driftsort : DriftsortMainContract (step1 e))
    (s : MachineData) (cursor : Nat) (sizes : List Nat) (entry : SortedEntry s cursor sizes)
    (fits : alignUp8 cursor + 16 * sizes.length ≤ 0x78000000) :
    Eventually (step1 e) (SortedReturned s cursor sizes) ⟨s, 0x400120⟩ :=
  eventually_weaken _ _ _ _ (fun _ reached => reached.elim And.right fun exhausted => absurd fits (by omega))
    (stackOffsetsOutcomeUnderSortContracts placed insertion driftsort s cursor sizes entry)

/-! ## A state that meets the premises -/

/-- A store of `n` zero bytes at `a`, which ends at or below `2 ^ 64`, makes them present. -/
private theorem storedPresent (m : DataMem) (a : BitVec 64) (n : Nat) (fits : a.toNat + n ≤ 2 ^ 64) :
    ((m.storeInt a n 0).loadInt a n).isSome :=
  loadInt_isSome.mpr fun i hi => by
    have offset : (a + BitVec.ofNat 64 i - a).toNat = i := by
      rw [BitVec.add_comm a, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      omega
    rw [storeIntGet _ _ _ _ _ (by omega), offset, ite_eq_left hi,
      List.getElem?_eq_getElem (by rw [Int.toBytes_length]; exact hi)]
    rfl

/-- The witness memory for `n` zero sizes: the stack from the bottom of the sort's window to `0x10011000` present,
the arena's `2 n` qwords at `0x20000000` present, the result buffer present, and then, by `writeWords`, the return
address `0x400449` at `0x10010ff8`, `0x20000000` in `NEXT`, `memcpy`'s and `memset`'s entries in their GOT slots and
the `n` zero sizes at `0x403d70`, the inputs of the fixture's cases. -/
private def sortedWitnessMemory (n : Nat) : DataMem :=
  writeWords (writeWords (writeWords (writeWords
    ((((∅ : DataMem).storeInt (BitVec.ofNat 64 (0x10010fa8 - sortStackBytes n)) (sortStackBytes n + 88) 0).storeInt
      0x20000000#64 (16 * n) 0).storeInt 0x405008#64 32 0) 0x10010ff8 [0x400449]) 0x405000 [0x20000000])
    memcpySlot [memcpyEntry, 0x400640]) 0x403d70 (List.replicate n 0)

/-- The witness state for `n` zero sizes: RSP `0x10010ff8`, RDI `0x405008`, RSI `0x403d70`, RDX `n`, DF clear and
`sortedWitnessMemory n`. -/
private def sortedWitnessState (n : Nat) : MachineData where
  regs := { rsp := 0x10010ff8, rdi := 0x405008, rsi := 0x403d70, rdx := .ofNat n }
  dmem := sortedWitnessMemory n
  df := false

/-- The premises of `stackOffsetsReturnsUnderSortContracts` other than the sort contracts hold together, for each
length `n` from 2 to 96: with `fixtureText`, the cursor `0x20000000` (the runtime's `HEAP_START`), the input of `n`
zero sizes at `0x403d70` and the state `sortedWitnessState n`, `SortedEntry` holds with room for both blocks. The
sort contracts are premises about the code at `0x401fc0` and `0x4006e0`, which `fixtureText` does not hold;
`insertionSortContractSatisfiable` and `driftsortMainContractSatisfiable` show that they are not contradictory. -/
theorem sortedPremisesSatisfiable : ∀ n, 2 ≤ n → n ≤ 96 →
    ∃ (e : Executable) (s : MachineData) (cursor : Nat) (sizes : List Nat),
      FixtureAt e ∧ SortedEntry s cursor sizes ∧ sizes.length = n ∧
      alignUp8 cursor + 16 * sizes.length ≤ 0x78000000 := by
  intro n low high
  have bytes : 24 ≤ sortStackBytes n ∧ sortStackBytes n ≤ 7648 := by
    unfold sortStackBytes insertionSortStackBytes driftsortMainStackBytes; split <;> (try split) <;> omega
  -- The stores at the bottom, then the four `writeWords` layers, each apart from the later ones.
  let base : DataMem := (((∅ : DataMem).storeInt (BitVec.ofNat 64 (0x10010fa8 - sortStackBytes n))
    (sortStackBytes n + 88) 0).storeInt 0x20000000#64 (16 * n) 0).storeInt 0x405008#64 32 0
  have layers : sortedWitnessMemory n = writeWords (writeWords (writeWords (writeWords base 0x10010ff8 [0x400449])
      0x405000 [0x20000000]) memcpySlot [memcpyEntry, 0x400640]) 0x403d70 (List.replicate n 0) := rfl
  have keepsBase : KeepsPresent base (sortedWitnessMemory n) := by
    rw [layers]
    exact (((keepsPresent_writeWords _ _ _).trans (keepsPresent_writeWords _ _ _)).trans
      (keepsPresent_writeWords _ _ _)).trans (keepsPresent_writeWords _ _ _)
  have after : ∀ {m : DataMem} {p : Nat} {xs : List Nat}, WordsAt m p xs → p + 8 * xs.length ≤ 2 ^ 64 →
      ∀ (q : Nat) (ys : List Nat), q + 8 * ys.length ≤ 2 ^ 64 →
      (p + 8 * xs.length ≤ q ∨ q + 8 * ys.length ≤ p) → WordsAt (writeWords m q ys) p xs :=
    fun words fits q ys written apart =>
      words.unchanged fits (unchanged_writeWords _ q ys written) fun _ _ _ _ => by omega
  have input : WordsAt (sortedWitnessMemory n) 0x403d70 (List.replicate n 0) := by
    rw [layers]; exact wordsAt_writeWords _ _ _ (by simp; omega) (by simp)
  have gots : WordsAt (sortedWitnessMemory n) memcpySlot [memcpyEntry, 0x400640] := by
    rw [layers]
    exact after (wordsAt_writeWords _ _ _ (by simp [memcpySlot]) (by simp [memcpyEntry])) (by simp [memcpySlot]) _ _
      (by simp; omega) (by simp [memcpySlot]; omega)
  have next : WordsAt (sortedWitnessMemory n) 0x405000 [0x20000000] := by
    rw [layers]
    exact after (after (wordsAt_writeWords _ _ _ (by simp) (by simp)) (by simp) _ _ (by simp [memcpySlot])
      (by simp [memcpySlot])) (by simp) _ _ (by simp; omega) (by simp; omega)
  have returnSlot : WordsAt (sortedWitnessMemory n) 0x10010ff8 [0x400449] := by
    rw [layers]
    exact after (after (after (wordsAt_writeWords _ _ _ (by simp) (by simp)) (by simp) _ _ (by simp) (by simp))
      (by simp) _ _ (by simp [memcpySlot]) (by simp [memcpySlot])) (by simp) _ _ (by simp; omega) (by simp; omega)
  have stackBase : (base.loadInt (BitVec.ofNat 64 (0x10010fa8 - sortStackBytes n)) (sortStackBytes n + 88)).isSome :=
    storeKeepsLoadSome (storeKeepsLoadSome (storedPresent _ _ _ (by simp only [BitVec.toNat_ofNat]; omega)) _ _ _)
      _ _ _
  have arenaBase : (base.loadInt 0x20000000#64 (16 * n)).isSome :=
    storeKeepsLoadSome (storedPresent _ _ _ (by simp only [BitVec.toNat_ofNat]; omega)) _ _ _
  have resultBase : (base.loadInt 0x405008#64 32).isSome := storedPresent _ _ _ (by decide)
  have nNat : (UInt64.ofNat n).toNat = n := by rw [UInt64.toNat_ofNat']; omega
  have returnSlotW : (sortedWitnessMemory n).loadInt 0x10010ff8#64 8 = some 0x400449 := by
    simpa using returnSlot 0 (by simp)
  have stackW : ((sortedWitnessMemory n).loadInt (BitVec.ofNat 64 (0x10010fa8 - sortStackBytes
      (List.replicate n 0).length)) (sortStackBytes (List.replicate n 0).length + 80)).isSome := by
    simp only [List.length_replicate]
    exact keepsBase.loadInt_isSome (presentWithin stackBase (by simp only [BitVec.toNat_ofNat]; omega))
  have totalW : ((List.replicate n 0).map (2 ^ ·)).sum < 2 ^ 64 := by
    have ones : ∀ k, (List.replicate k 1).sum = k := fun k => by
      induction k with
      | zero => rfl
      | succ k ih => rw [List.replicate_succ, List.sum_cons, ih]; omega
    simp only [List.map_replicate, Nat.pow_zero, ones]
    omega
  have nextW : (sortedWitnessMemory n).loadInt 0x405000#64 8 = some ((0x20000000 : Nat) : Int) := by
    simpa using next 0 (by simp)
  have arenaW : ∀ j < 2 * (List.replicate n 0).length, alignUp8 0x20000000 + 8 * (j + 1) ≤ 0x78000000 →
      ((sortedWitnessMemory n).loadInt (BitVec.ofNat 64 (alignUp8 0x20000000 + 8 * j)) 8).isSome := by
    intro j hj _
    simp only [List.length_replicate] at hj
    exact keepsBase.loadInt_isSome (presentWithin arenaBase (by
      simp only [BitVec.toNat_ofNat, show alignUp8 0x20000000 = 0x20000000 from rfl]; omega))
  have memsetW : (sortedWitnessMemory n).loadInt 0x404d10#64 8 = some ((0x400640 : Int64).toBitVec.toNat : Int) := by
    simpa [memcpySlot] using gots 1 (by simp)
  have memcpyW : (sortedWitnessMemory n).loadInt (BitVec.ofNat 64 memcpySlot) 8 = some (memcpyEntry : Int) := by
    simpa using gots 0 (by simp)
  have inputBelowW : (0x403d70 : UInt64).toNat + 8 * (List.replicate n 0).length ≤ memcpySlot := by
    simp only [List.length_replicate, memcpySlot, UInt64.reduceToNat]; omega
  exact ⟨fixtureText, sortedWitnessState n, 0x20000000, List.replicate n 0, fixtureTextAt,
    { stackPointer := rfl, returnSlot := returnSlotW, stack := stackW, resultPointer := rfl,
      result := keepsBase.loadInt_isSome resultBase, length := by rw [List.length_replicate]; exact nNat,
      lengthRange := by simp only [List.length_replicate]; omega, input := input, inputBelow := inputBelowW,
      exponents := by simp, total := totalW, nextSlot := nextW, arena := by decide, arenaPresent := arenaW,
      memsetGot := memsetW, memcpyGot := fun _ => memcpyW, direction := rfl },
    by simp, by simp only [List.length_replicate, show alignUp8 0x20000000 = 0x20000000 from rfl]; omega⟩

end StackOffsetsX64.BodySorted
