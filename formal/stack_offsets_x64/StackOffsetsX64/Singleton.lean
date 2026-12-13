module

public import StackOffsetsX64.BodyCalls
import StackOffsetsX64.MachineSteps
import all Kraken.Mem

/-!
# The runs of `stack_offsets` on the empty input and on a one-entry input

For the input `[k]`, a single entry with the exponent `k` below 64, the body of `stack_offsets` allocates `order`
(8 bytes) and `offsets` (8 bytes), skips the sort, writes the offset 0 and returns the vector of one offset with the
log size `k`, the base-2 log of the total `2 ^ k`. The run takes the rows of `Body.bodyCode` from `0x400120` to
`0x40014b`, the call of `__rust_alloc` (`BodyCalls.bodyAllocCallReturns`), the rows from `0x400150` to `0x40021b`
without the sort, the call of `__rust_alloc_zeroed` (`BodyCalls.bodyZeroedCallReturns`) and the rows from `0x400223`
to the `ret` at `0x400291`. For `k = 0` the source of the `bsr` at `0x400269` is zero and RCX keeps its value `0x7f`
(`Body.bodyBsrZero`); otherwise `Body.bodyBsrNonzero` gives the index of the top bit.

* `singletonOutcome`: from `0x400120` under `SingletonEntry`, the run returns to `0x400449` in `SingletonReturned`
  when the cursor rounded up to 8 leaves 16 bytes below `0x78000000`, and otherwise reaches the first `ud2` at
  `0x400580` (`BodyCalls.bodyAllocNullReachesUd2`, `BodyCalls.bodyZeroedNullReachesUd2`).
* `singletonReturns`: the run returns to `0x400449` in `SingletonReturned` when the blocks fit.
* `singletonReturnsKeepsDf`: that run returns with DF as at the entry.
* `singletonPremisesSatisfiable`: for every `k` below 64, one state with `fixtureText` meets `SingletonEntry` with
  room for both blocks.

`SingletonReturned` gives the block of the result with no further premise: it is aligned, starts at or above the
entry cursor and ends at the new `NEXT`, and every byte outside the stack frame, `NEXT` with the result buffer, and
the two blocks is unchanged. That the block is apart from every live object of the caller needs the runtime's
invariant that no live object lies at or above the cursor, which no theorem states and `SingletonEntry` does not
assume.

For the empty input the body branches at `0x400136` to `0x40016e`, sets RAX to 8, the dangling data pointer of an
empty `Vec<u64>`, and RCX, the log size, to 0, and jumps to the result's stores at `0x400275` and the epilogue: it
allocates nothing and reads neither the input nor `NEXT`.

* `emptyReturns`: from `0x400120` under `EmptyEntry`, in any executable that places the body, the run returns to
  `0x400449` in `EmptyReturned`, with the capacity 0, the data pointer 8, the length 0 and the log size 0 written,
  DF as at the entry, and every byte outside the five saved registers and the result buffer unchanged.
* `emptyPremisesSatisfiable`: one state with `Body.bodyText` meets `EmptyEntry`.

The premises are explicit and local to this entry: the fixture's RSP `0x10010ff8` with the return address `0x400449`
above the 96 present bytes below it, the result pointer `0x405008` in RDI with its 32 bytes present, the length 1 in
RDX, the input word at RSI holding `k` below the GOT slot, the cursor in `NEXT` from `0x20000000` to `0x78000000`, the
arena qwords from the rounded cursor present, and `memset`'s address in the GOT slot. For the empty input they are
fewer: RSP and the return address, the 40 bytes below RSP present, the result pointer with its 32 bytes present, and
the length 0 in RDX. Neither list follows from the loader or from `_start`. An exponent of 64 or more, and the input
lengths of the production callers, 2 and more, which take the sort, are outside this module.
-/

@[expose] public section

namespace StackOffsetsX64.Singleton

open Allocator MachineSteps BodyCalls
open PanicPaths (PanicAt callPush framePush)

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

/-- An eight-byte store at `start` keeps the byte at `a` outside its eight bytes. -/
private theorem keepByte {m : DataMem} {start a : BitVec 64} {v : Int}
    (apart : a.toNat < start.toNat ∨ start.toNat + 8 ≤ a.toNat) (fits : start.toNat + 8 ≤ 2 ^ 64) :
    (m.storeInt start 8 v).get? a = m.get? a :=
  storeKeepsByte m start a v (by have := a.isLt; rw [BitVec.toNat_sub]; omega)

/-- An eight-byte store of zero at `start` makes each of its eight bytes zero. -/
private theorem zeroByte {m : DataMem} {start a : BitVec 64}
    (inside : start.toNat ≤ a.toNat ∧ a.toNat < start.toNat + 8) (fits : start.toNat + 8 ≤ 2 ^ 64) :
    (m.storeInt start 8 0).get? a = some 0 := by
  have offset : (a - start).toNat = a.toNat - start.toNat := by rw [BitVec.toNat_sub]; omega
  have zeros : ∀ i < 8, (Int.toBytes 8 0)[i]? = some 0 := by decide
  rw [storeIntGet _ _ _ _ _ (by decide), offset, ite_eq_left (by omega)]
  exact zeros _ (by omega)

/-- The eight-byte load at `a` after an eight-byte store of a word `x` at `a` reads `x` unsigned. -/
private theorem loadStoreWord (m : DataMem) (a x : BitVec 64) :
    (m.storeInt a 8 x.toInt).loadInt a 8 = some (x.toNat : Int) := by
  rw [loadStoreSame]
  have bytes : ((List.range 8).map fun i => (Int.toBytes 8 x.toInt)[i]?) = (Int.toBytes 8 x.toInt).map some :=
    List.ext_getElem (by simp [Int.toBytes_length]) fun i _ _ => by simp
  rw [bytes, List.mapM_map, show (id ∘ some : UInt8 → Option UInt8) = pure from rfl, List.mapM_pure, List.map_id']
  change some (Int.ofBytes (Int.toBytes 8 x.toInt)) = _
  rw [ofBytes_toBytes, Int.take, BitVec.toInt_eq_toNat_cond, Option.some.injEq]
  have := x.isLt
  have pow : (2 : Int) ^ (8 * 8) = 18446744073709551616 := by decide
  rw [pow]
  split <;> omega

/-- The low byte of a word that a load of eight bytes reads. -/
private theorem loadLowByte {m : DataMem} {a : BitVec 64} {v : Int} (word : m.loadInt a 8 = some v) :
    m.loadInt a 1 = some (v % 256) := by
  simp only [Mem.loadInt, Mem.loadBytes] at word ⊢
  rw [show List.range 8 = 0 :: List.range' 1 7 from rfl] at word
  rw [show List.range 1 = [0] from rfl]
  simp at word ⊢
  cases low : m[a]? with
  | none => simp [low] at word
  | some b =>
    cases high : List.mapM (fun i => m[a + BitVec.ofNat 64 i]?) (List.range' 1 7) with
    | none => simp [low, high] at word
    | some bs =>
      simp only [low, high, Option.bind_some, Function.comp_apply, Option.map_some, Option.some.injEq,
        Int.ofBytes_cons] at word ⊢
      simp only [Int.ofBytes, List.foldr_nil]
      have := (UInt8.toNat_lt b : _ < 256)
      omega

/-! ## Steps -/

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
present, through the stores since. -/
local macro "mem_present" present:term : tactic => `(tactic| (
  split
  rotate_left
  · rename_i none
    refine absurd none (Option.isSome_iff_ne_none.mp ?_)
    repeat apply storeKeepsLoadSome
    first | exact $present | exact presentWithin $present (by decide)
  simp only [Kraken.Effects.All]))


/-- Resolves a load whose eight bytes `known` gives, through the stores since at addresses apart from them. -/
local macro "mem_load" known:ident : tactic => `(tactic| (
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

/-! ## The prologue, to the call of `__rust_alloc` -/

/-- Memory after the prologue's pushes of R15, R14, R13, R12 and RBX below the entry RSP `0x10010ff8`. -/
private def prologueWrites (s : MachineData) : DataMem :=
  ((((s.dmem.storeInt 0x10010ff0#64 8 s.regs.r15.toBitVec.toInt).storeInt 0x10010fe8#64 8
    s.regs.r14.toBitVec.toInt).storeInt 0x10010fe0#64 8 s.regs.r13.toBitVec.toInt).storeInt 0x10010fd8#64 8
    s.regs.r12.toBitVec.toInt).storeInt 0x10010fd0#64 8 s.regs.rbx.toBitVec.toInt

/-- The state at the call of `__rust_alloc` at `0x40014b` for one entry: the five registers pushed, 32 bytes
reserved, the length 1 in RBX, the result pointer in R14, the input pointer in R15, the size 8 in R12 and RDI and the
alignment 8 in RSI. -/
private def prologueState (s : MachineData) (status : StatusFlags) : MachineData :=
  { s with
    regs := { s.regs with
      rsp := 0x10010fb0
      rbx := 1
      r12 := 8
      r14 := s.regs.rdi
      r15 := s.regs.rsi
      rsi := 8
      rdi := 8 }
    status
    dmem := prologueWrites s }

/-- The prologue of the body for one entry, from `0x400120` to the call of `__rust_alloc` at `0x40014b`. -/
private theorem prologueReachesAllocCall {e : Executable} (body : Body.BodyAt e) (s : MachineData)
    (rsp : s.regs.rsp = 0x10010ff8) (length : s.regs.rdx = 1) (stack : (s.dmem.loadInt 0x10010f98#64 96).isSome)
    (post : MachineState → Prop)
    (next : ∀ status, Eventually (step1 e) post ⟨prologueState s status, 0x40014b⟩) :
    Eventually (step1 e) post ⟨s, 0x400120⟩ := by
  obtain ⟨⟨rax, rbx, rcx, rdx, rsi, rdi, rsp', rbp, r8, r9, r10, r11, r12, r13, r14, r15⟩, zmms, status, df, dmem⟩ := s
  simp only at rsp length stack
  subst rsp length
  row_step body 0
  mem_present stack
  row_step body 1
  mem_present stack
  row_step body 2
  mem_present stack
  row_step body 3
  mem_present stack
  row_step body 4
  mem_present stack
  row_step body 5
  refine forgetStatus fun _ => ?_
  row_step body 6
  row_step body 7
  row_step body 8
  intro _
  row_step body 9
  row_step body 10
  row_step body 11
  row_step body 12
  row_step body 13
  exact next _

/-! ## From the return of `__rust_alloc` to the call of `__rust_alloc_zeroed` -/

/-- Memory after the body fills `order` for one entry and stores the sort closure's captures: zero, the index of the
one entry, at the block `p`, and the input pointer, the length 1 and the address of that pair at RSP + 8, + 16 and
+ 24. -/
private def orderWrites (u : MachineData) (p : Nat) : DataMem :=
  (((u.dmem.storeInt (BitVec.ofNat 64 p) 8 0).storeInt 0x10010fb8#64 8 u.regs.r15.toBitVec.toInt).storeInt
    0x10010fc0#64 8 1).storeInt 0x10010fc8#64 8 0x10010fb8

/-- The state at `0x40021b`, the row before the call of `__rust_alloc_zeroed`, for one entry: the block `p` in R13,
`order` filled, the closure's captures stored, RAX their address and RCX the count 1. -/
private def orderState (u : MachineData) (p : Nat) (status : StatusFlags) : MachineData :=
  { u with
    regs := { u.regs with
      rax := 0x10010fb8
      rcx := 1
      r13 := .ofNat p }
    status
    dmem := orderWrites u p }

/-- The block `p` is not null when it lies in the arena. -/
private theorem blockNonzero {p : Nat} (low : 0x20000000 ≤ p) (high : p ≤ 0x78000000) :
    (UInt64.ofNat p).toBitVec ≠ 0 := by
  intro zero
  rw [← BitVec.toNat_inj, UInt64.toBitVec_ofNat', BitVec.toNat_ofNat] at zero
  have : BitVec.toNat (0 : BitVec 64) = 0 := rfl
  omega

/-- From the return of `__rust_alloc` at `0x400150` with a block `p` in the arena, the body for one entry fills
`order`, stores the closure's captures, skips the sort, and reaches `0x40021b`. -/
private theorem allocReturnReachesZeroedCall {e : Executable} (body : Body.BodyAt e) (u : MachineData) (p : Nat)
    (rax : u.regs.rax = .ofNat p) (rbx : u.regs.rbx = 1) (rsp : u.regs.rsp = 0x10010fb0)
    (low : 0x20000000 ≤ p) (high : p ≤ 0x78000000)
    (block : (u.dmem.loadInt (BitVec.ofNat 64 p) 8).isSome) (stack : (u.dmem.loadInt 0x10010f98#64 96).isSome)
    (post : MachineState → Prop)
    (next : ∀ status, Eventually (step1 e) post ⟨orderState u p status, 0x40021b⟩) :
    Eventually (step1 e) post ⟨u, 0x400150⟩ := by
  obtain ⟨⟨rax', rbx', rcx, rdx, rsi, rdi, rsp', rbp, r8, r9, r10, r11, r12, r13, r14, r15⟩, zmms, status, df, dmem⟩ :=
    u
  simp only at rax rbx rsp block stack
  subst rax rbx rsp
  refine stepThen (testSelf64Step (body.executes (i := 15) rfl) _ _ fun status zf => ?_)
  refine stepThen (jccStep (body.executes (i := 16) rfl) (body.labelAt "so_4002df" 0x4002df (by decide)) _ _ ?_)
  have notTaken : status.zf = false := Bool.eq_false_iff.mpr fun taken => blockNonzero low high (zf.mp taken)
  simp only [CondCode.interp, notTaken, Bool.cond_false, Int64.reduceOfNat, Int64.reduceAdd]
  body_step body 17
  body_step body 18
  body_step body 19
  intro _
  body_step body 20
  body_step body 21
  body_step body 22
  intro _
  body_step body 23
  rw [@Kraken.Labels.label!_of_label? e.labels _ _ (body.labelAt "so_4001f0" 0x4001f0 (by decide))]
  simp only [Int64.reduceOfNat, Int64.reduceAdd, Int64.reduceSub]
  body_step body 52
  mem_present block
  body_step body 53
  body_step body 54
  body_step body 55
  body_step body 56
  mem_present stack
  body_step body 57
  mem_present stack
  body_step body 58
  body_step body 59
  mem_present stack
  body_step body 60
  body_step body 61
  exact next _

/-! ## From the return of `__rust_alloc_zeroed` to the `bsr` -/

/-- One shifted left by `k` below 64 is `2 ^ k`. -/
private theorem shiftedOne {k : Nat} (small : k < 64) : (1#64 <<< k).toNat = 2 ^ k := by
  have below : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) small
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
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

/-- The state at the `bsr` at `0x400269` for the input `[k]`: zero, the offset of the one entry, stored at the block
`p + 8`, the total `2 ^ k` in R8, the total less one in RDX, the default `0x7f` in RCX, and RSI 8 and RDI 0 from the
loop. -/
private def bsrState (w : MachineData) (p k : Nat) (status : StatusFlags) : MachineData :=
  { w with
    regs := { w.regs with
      rcx := 0x7f
      rdx := .ofBitVec ((1#64 <<< k) - 1)
      rsi := 8
      rdi := 0
      r8 := .ofBitVec (1#64 <<< k) }
    status
    dmem := w.dmem.storeInt (BitVec.ofNat 64 (p + 8)) 8 0 }

/-- From the return of `__rust_alloc_zeroed` at `0x400223` with the block `p + 8`, for the input `[k]` with
`order` holding the index 0 at `p`, the body reads the exponent, stores the offset 0, sums the total `2 ^ k` and
reaches the `bsr` at `0x400269`. -/
private theorem zeroedReturnReachesBsr {e : Executable} (body : Body.BodyAt e) (w : MachineData) (p k : Nat)
    (rax : w.regs.rax = .ofNat (p + 8)) (rbx : w.regs.rbx = 1) (r12 : w.regs.r12 = 8)
    (r13 : w.regs.r13 = .ofNat p) (low : 0x20000000 ≤ p) (high : p + 16 ≤ 0x78000000) (exponent : k < 64)
    (order : w.dmem.loadInt (BitVec.ofNat 64 p) 8 = some 0)
    (input : w.dmem.loadInt w.regs.r15.toBitVec 1 = some (k : Int))
    (offsets : (w.dmem.loadInt (BitVec.ofNat 64 (p + 8)) 8).isSome)
    (post : MachineState → Prop) (next : ∀ status, Eventually (step1 e) post ⟨bsrState w p k status, 0x400269⟩) :
    Eventually (step1 e) post ⟨w, 0x400223⟩ := by
  obtain ⟨⟨rax', rbx', rcx, rdx, rsi, rdi, rsp, rbp, r8, r9, r10, r11, r12', r13', r14, r15⟩, zmms, status, df, dmem⟩ :=
    w
  simp only at rax rbx r12 r13 order input offsets
  subst rax rbx r12 r13
  refine stepThen (testSelf64Step (body.executes (i := 64) rfl) _ _ fun status zf => ?_)
  refine stepThen (jccStep (body.executes (i := 65) rfl) (body.labelAt "so_4002df" 0x4002df (by decide)) _ _ ?_)
  have notTaken : status.zf = false :=
    Bool.eq_false_iff.mpr fun taken => blockNonzero (p := p + 8) (by omega) (by omega) (zf.mp taken)
  simp only [CondCode.interp, notTaken, Bool.cond_false, Int64.reduceOfNat, Int64.reduceAdd]
  body_step body 66
  intro _
  body_step body 67
  intro _
  body_step body 68
  split
  rotate_left
  · rename_i none
    simp [order] at none
  rename_i v loaded
  rw [order] at loaded
  cases loaded
  simp only [Kraken.Effects.All]
  body_step body 69
  body_step body 70
  body_step body 71
  split
  rotate_left
  · rename_i none
    simp [input] at none
  rename_i v loaded
  rw [input] at loaded
  cases loaded
  simp only [Kraken.Effects.All]
  have byte : BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofInt 8 (k : Int))) = BitVec.ofNat 64 k := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    omega
  simp only [byte]
  body_step body 72
  refine stepThen (shlStep body _ (by simp only [UInt64.toNat]; simp only [BitVec.toNat_ofNat]; omega) _
    fun status => ?_)
  body_step body 74
  mem_present offsets
  have small : k % 2 ^ 64 = k := Nat.mod_eq_of_lt (by omega)
  simp only [UInt64.toNat, BitVec.toNat_ofNat, small]
  body_step body 75
  body_step body 76
  body_step body 77
  body_step body 78
  refine stepThen (cmp64RIStep (body.executes (i := 79) rfl) _ _ fun status cf _ => ?_)
  have noBorrow : status.cf = false := by
    rw [Bool.eq_false_iff]
    intro borrow
    have := cf.mp borrow
    simp only [Reg64s.get64, shiftedOne exponent] at this
    have := Nat.two_pow_pos k
    have one : (Int64.toBitVec 1).toNat = 1 := rfl
    omega
  row_step body 80
  simp only [noBorrow]
  body_step body 81
  have decremented : (-1 : Int64).toBitVec + 1#64 <<< k + BitVec.ofNat 64 false.toNat = (1#64 <<< k) - 1 := by
    have one : (-1 : Int64).toBitVec = 18446744073709551615#64 := rfl
    rw [one]
    generalize 1#64 <<< k = x
    bv_omega
  simp only [decremented]
  exact next _

/-! ## From the `bsr` to the return -/

/-- Memory after the body writes the result for the input `[k]` through RDI `0x405008`: the capacity 1, the data
pointer `p + 8`, the length 1 and the log size in RCX. -/
private def resultWrites (m : DataMem) (p : Nat) (log : UInt64) : DataMem :=
  (((m.storeInt 0x405008#64 8 1).storeInt 0x405010#64 8 (BitVec.ofNat 64 (p + 8)).toInt).storeInt 0x405018#64 8
    1).storeInt 0x405020#64 8 log.toBitVec.toInt

/-- The log size that the rows `xor $-64,%rcx` and `add $0x41,%rcx` compute from the result `c` of the `bsr`. -/
private def logSize (c : UInt64) : UInt64 := .ofBitVec (65 + (c.toBitVec ^^^ (-64 : Int64).toBitVec))

/-- The state at the return address `0x400449` after the body's epilogue from `x` at `0x40026d`: the log size in
RCX, RBX and R12 to R15 popped from the values `vbx` to `v15` that the stack holds, RSP `0x10011000` and the result
written. -/
private def returnState (x : MachineData) (p : Nat) (vbx v12 v13 v14 v15 : Int) (status : StatusFlags) : MachineData :=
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
    dmem := resultWrites x.dmem p (logSize x.regs.rcx) }

/-- From `0x40026d`, after the `bsr`, the body computes the log size, writes the result through RDI `0x405008`,
restores RBX and R12 to R15 from the stack and returns to `0x400449`. -/
private theorem logReachesReturn {e : Executable} (body : Body.BodyAt e) (x : MachineData) (p : Nat)
    (vbx v12 v13 v14 v15 : Int)
    (rax : x.regs.rax = .ofNat (p + 8)) (rbx : x.regs.rbx = 1) (r14 : x.regs.r14 = 0x405008)
    (rsp : x.regs.rsp = 0x10010fb0) (result : (x.dmem.loadInt 0x405008#64 32).isSome)
    (savedRbx : x.dmem.loadInt 0x10010fd0#64 8 = some vbx) (savedR12 : x.dmem.loadInt 0x10010fd8#64 8 = some v12)
    (savedR13 : x.dmem.loadInt 0x10010fe0#64 8 = some v13) (savedR14 : x.dmem.loadInt 0x10010fe8#64 8 = some v14)
    (savedR15 : x.dmem.loadInt 0x10010ff0#64 8 = some v15)
    (returnSlot : x.dmem.loadInt 0x10010ff8#64 8 = some 0x400449)
    (post : MachineState → Prop)
    (next : ∀ status, post ⟨returnState x p vbx v12 v13 v14 v15 status, 0x400449⟩) :
    Eventually (step1 e) post ⟨x, 0x40026d⟩ := by
  obtain ⟨⟨rax', rbx', rcx, rdx, rsi, rdi, rsp', rbp, r8, r9, r10, r11, r12, r13, r14', r15⟩, zmms, status, df, dmem⟩ :=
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

/-! ## From the return of `__rust_alloc_zeroed` to the return of the body -/

/-- The log size for the input `[k]` with `k` from 1 to 63: the `bsr` of `2 ^ k - 1` gives `k - 1`, and the two rows
after it give `k`. -/
private theorem logSizePositive : ∀ k : Fin 64, k.val ≠ 0 →
    logSize (.ofBitVec (63#64 - ((1#64 <<< k.val) - 1).clz)) = .ofNat k.val := by
  decide +kernel

/-- The state at the return address `0x400449` for the input `[k]`, from the state `w` at `0x400223` with the
`offsets` block `p + 8`: RAX the block, RCX the log size `k`, RDX `2 ^ k - 1`, RSI 8, RDI 0, R8 `2 ^ k`, RBX and R12
to R15 popped from the values `vbx` to `v15` that the stack holds, RSP `0x10011000`, the offset 0 stored at the
block and the result written. -/
private def singletonState (w : MachineData) (p k : Nat) (vbx v12 v13 v14 v15 : Int) (status : StatusFlags) :
    MachineData :=
  { w with
    regs := { w.regs with
      rcx := .ofNat k
      rdx := .ofBitVec ((1#64 <<< k) - 1)
      rsi := 8
      rdi := 0
      r8 := .ofBitVec (1#64 <<< k)
      rbx := .ofBitVec (.ofInt 64 vbx)
      r12 := .ofBitVec (.ofInt 64 v12)
      r13 := .ofBitVec (.ofInt 64 v13)
      r14 := .ofBitVec (.ofInt 64 v14)
      r15 := .ofBitVec (.ofInt 64 v15)
      rsp := 0x10011000 }
    status
    dmem := resultWrites (w.dmem.storeInt (BitVec.ofNat 64 (p + 8)) 8 0) p (.ofNat k) }

/-- The rest of the body for the input `[k]`, from the return of `__rust_alloc_zeroed` at `0x400223` with the block
`p + 8` to the return to `0x400449`, through `zeroedReturnReachesBsr`, the `bsr` (`Body.bodyBsrZero` for `k = 0`,
where its source `2 ^ k - 1` is zero and RCX keeps `0x7f`, `Body.bodyBsrNonzero` otherwise) and
`logReachesReturn`. -/
private theorem zeroedReturnReturns {e : Executable} (body : Body.BodyAt e) (w : MachineData) (p k : Nat)
    (vbx v12 v13 v14 v15 : Int)
    (rax : w.regs.rax = .ofNat (p + 8)) (rbx : w.regs.rbx = 1) (r12 : w.regs.r12 = 8)
    (r13 : w.regs.r13 = .ofNat p) (r14 : w.regs.r14 = 0x405008) (rsp : w.regs.rsp = 0x10010fb0)
    (low : 0x20000000 ≤ p) (high : p + 16 ≤ 0x78000000) (exponent : k < 64)
    (order : w.dmem.loadInt (BitVec.ofNat 64 p) 8 = some 0)
    (input : w.dmem.loadInt w.regs.r15.toBitVec 1 = some (k : Int))
    (offsets : (w.dmem.loadInt (BitVec.ofNat 64 (p + 8)) 8).isSome)
    (result : (w.dmem.loadInt 0x405008#64 32).isSome)
    (savedRbx : w.dmem.loadInt 0x10010fd0#64 8 = some vbx) (savedR12 : w.dmem.loadInt 0x10010fd8#64 8 = some v12)
    (savedR13 : w.dmem.loadInt 0x10010fe0#64 8 = some v13) (savedR14 : w.dmem.loadInt 0x10010fe8#64 8 = some v14)
    (savedR15 : w.dmem.loadInt 0x10010ff0#64 8 = some v15)
    (returnSlot : w.dmem.loadInt 0x10010ff8#64 8 = some 0x400449)
    (post : MachineState → Prop)
    (next : ∀ status, post ⟨singletonState w p k vbx v12 v13 v14 v15 status, 0x400449⟩) :
    Eventually (step1 e) post ⟨w, 0x400223⟩ := by
  refine zeroedReturnReachesBsr body w p k rax rbx r12 r13 low high exponent order input offsets _ fun status => ?_
  have keeps : ∀ {a : BitVec 64} {v : Option Int}, a.toNat + 8 ≤ 0x20000000 → w.dmem.loadInt a 8 = v →
      (w.dmem.storeInt (BitVec.ofNat 64 (p + 8)) 8 0).loadInt a 8 = v := fun below known => by
    rw [storeKeepsLoad _ _ _ _ (by simp only [BitVec.toNat_ofNat]; omega), known]
  have present : ((w.dmem.storeInt (BitVec.ofNat 64 (p + 8)) 8 0).loadInt 0x405008#64 32).isSome :=
    storeKeepsLoadSome result _ _ _
  have reachesReturn := fun x (sameRax : x.regs.rax = w.regs.rax) (sameRbx : x.regs.rbx = w.regs.rbx)
      (sameR14 : x.regs.r14 = w.regs.r14) (sameRsp : x.regs.rsp = w.regs.rsp)
      (sameMem : x.dmem = w.dmem.storeInt (BitVec.ofNat 64 (p + 8)) 8 0) =>
    logReachesReturn body x p vbx v12 v13 v14 v15 (sameRax.trans rax) (sameRbx.trans rbx) (sameR14.trans r14)
      (sameRsp.trans rsp) (by rw [sameMem]; exact present) (by rw [sameMem]; exact keeps (by decide) savedRbx)
      (by rw [sameMem]; exact keeps (by decide) savedR12) (by rw [sameMem]; exact keeps (by decide) savedR13)
      (by rw [sameMem]; exact keeps (by decide) savedR14) (by rw [sameMem]; exact keeps (by decide) savedR15)
      (by rw [sameMem]; exact keeps (by decide) returnSlot)
  by_cases zero : k = 0
  · subst zero
    refine stepThen ((Body.bodyBsrZero body _ (by simp only [bsrState]; decide) _).mpr fun status => ?_)
    refine reachesReturn _ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) _ fun status => ?_
    have log : logSize 0x7f = .ofNat 0 := by decide
    have reached := next status
    simp only [singletonState, returnState, bsrState] at reached ⊢
    rwa [log]
  · have nonzero : (UInt64.ofBitVec ((1#64 <<< k) - 1) : UInt64) ≠ 0 := by
      intro isZero
      have := congrArg (fun x : UInt64 => x.toNat) isZero
      simp only [UInt64.toNat_ofBitVec, BitVec.toNat_sub, shiftedOne exponent] at this
      have := Nat.pow_lt_pow_right (by decide : 1 < 2) exponent
      have := Nat.one_lt_two_pow zero
      have : BitVec.toNat (1 : BitVec 64) = 1 := rfl
      have : UInt64.toNat 0 = 0 := rfl
      omega
    refine stepThen ((Body.bodyBsrNonzero body _ nonzero _).mpr fun status => ?_)
    refine reachesReturn _ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) _ fun status => ?_
    have log := logSizePositive ⟨k, exponent⟩ zero
    have reached := next status
    simp only [singletonState, returnState, bsrState, UInt64.toBitVec_ofBitVec] at reached ⊢
    rwa [log]

/-! ## The run from the entry -/

/-- The premises on the state `s` at the entry of `stack_offsets` for the input `[k]`, at the fixture's addresses
(`Admission.stockFixtureEntryAbi`), with the cursor `cursor` in `NEXT`. -/
structure SingletonEntry (s : MachineData) (cursor k : Nat) : Prop where
  /-- RSP is the fixture's entry RSP, which fixes the addresses of the frame and keeps it apart from `NEXT`, the
  result buffer and the arena. -/
  stackPointer : s.regs.rsp = 0x10010ff8
  /-- The eight bytes at RSP hold the return address `0x400449`, which the `ret` at `0x400291` reads. -/
  returnSlot : s.dmem.loadInt 0x10010ff8#64 8 = some 0x400449
  /-- The 96 bytes below RSP are present: the frame, the two calls' return slots and a panic path's stores, which
  the run writes. -/
  stack : (s.dmem.loadInt 0x10010f98#64 96).isSome
  /-- RDI is the result buffer `0x405008`, the fixture's, apart from `NEXT`, the stack and the arena. -/
  resultPointer : s.regs.rdi = 0x405008
  /-- The 32 bytes of the result buffer are present, so that the body's four stores there write. -/
  result : (s.dmem.loadInt 0x405008#64 32).isSome
  /-- RDX is the length 1, which selects the path without the sort. -/
  length : s.regs.rdx = 1
  /-- The exponent is below 64, so that `shl %cl,%r8` shifts by `k` itself, the total is `2 ^ k` and the log size is
  `k`; the Rust shift masks larger exponents. -/
  exponent : k < 64
  /-- The input word at RSI holds `k`, which the body reads. -/
  input : s.dmem.loadInt s.regs.rsi.toBitVec 8 = some (k : Int)
  /-- The input word ends at or below the GOT slot of `memset`, as the fixture's case inputs do, so that it lies apart
  from the stack, `NEXT` and the two blocks, which the run writes before the body reads the word. -/
  inputBelow : s.regs.rsi.toNat + 8 ≤ 0x404d10
  /-- The eight bytes of `NEXT` hold the cursor, which `__rust_alloc` reads. -/
  nextSlot : s.dmem.loadInt 0x405000#64 8 = some (cursor : Int)
  /-- The cursor lies in the arena, from `HEAP_START` to `HEAP_END`, as the allocator call theorems require; the
  lower bound keeps the blocks apart from `NEXT`, the result buffer and the GOT slot. -/
  arena : 0x20000000 ≤ cursor ∧ cursor ≤ 0x78000000
  /-- Each of the two qwords from the cursor rounded up to 8 that ends at or below `0x78000000` is present, so that
  the body's store into `order` and `memset`'s into `offsets` write. -/
  arenaPresent : ∀ j < 2, alignUp8 cursor + 8 * (j + 1) ≤ 0x78000000 →
    (s.dmem.loadInt (BitVec.ofNat 64 (alignUp8 cursor + 8 * j)) 8).isSome
  /-- The GOT slot at `0x404d10` holds `memset`'s address, which the tail jump of `__rust_alloc_zeroed` reads. -/
  gotSlot : s.dmem.loadInt 0x404d10#64 8 = some ((0x400640 : Int64).toBitVec.toNat : Int)

/-- `stack_offsets` has returned to `0x400449` from `s` for the input `[k]`, with the cursor `cursor` in `NEXT` at
the entry. Let `p` be the cursor rounded up to 8, where `order` lies, and `p + 8` the block of the result vector.
RSP is eight bytes up, and RBX, RBP and R12 to R15 hold their entry values. The result buffer at `0x405008` holds
the capacity 1, the data pointer `p + 8`, the length 1 and the log size `k`. The block is aligned, `p` is at or
above the entry cursor, and the block ends at the new `NEXT`, `p + 16`, which is at most `0x78000000`; its eight
bytes and those of `order` are zero. Every byte outside the stack frame `[0x10010fa8, 0x10010ff8)`, from the calls'
return slot to the entry RSP, which covers every stack byte the run writes, `NEXT` with the result buffer
`[0x405000, 0x405028)` and the two blocks `[p, p + 16)` is unchanged. -/
def SingletonReturned (s : MachineData) (cursor k : Nat) (t : MachineState) : Prop :=
  t.pc = 0x400449 ∧ t.data.regs.rsp = 0x10011000 ∧
    t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧ t.data.regs.r12 = s.regs.r12 ∧
    t.data.regs.r13 = s.regs.r13 ∧ t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15 ∧
    t.data.dmem.loadInt 0x405008#64 8 = some 1 ∧
    t.data.dmem.loadInt 0x405010#64 8 = some ((alignUp8 cursor + 8 : Nat) : Int) ∧
    t.data.dmem.loadInt 0x405018#64 8 = some 1 ∧
    t.data.dmem.loadInt 0x405020#64 8 = some (k : Int) ∧
    (alignUp8 cursor + 8) % 8 = 0 ∧ cursor ≤ alignUp8 cursor ∧ alignUp8 cursor + 16 ≤ 0x78000000 ∧
    t.data.dmem.loadInt 0x405000#64 8 = some ((alignUp8 cursor + 16 : Nat) : Int) ∧
    (∀ a : BitVec 64, alignUp8 cursor ≤ a.toNat → a.toNat < alignUp8 cursor + 16 → t.data.dmem.get? a = some 0) ∧
    ∀ a : BitVec 64, ¬(0x10010fa8 ≤ a.toNat ∧ a.toNat < 0x10010ff8) → ¬(0x405000 ≤ a.toNat ∧ a.toNat < 0x405028) →
      ¬(alignUp8 cursor ≤ a.toNat ∧ a.toNat < alignUp8 cursor + 16) → t.data.dmem.get? a = s.dmem.get? a

/-- The cursor rounded up to 8 is unchanged by a second rounding. -/
private theorem alignUp8Aligned {p : Nat} (aligned : p % 8 = 0) : alignUp8 p = p := by
  unfold alignUp8
  omega

/-- A word restored from the eight bytes that a push stored. -/
private theorem restored (x : UInt64) : UInt64.ofBitVec (BitVec.ofInt 64 (x.toNat : Int)) = x := by
  rw [BitVec.ofInt_natCast, ← UInt64.toNat_toBitVec, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- Rewrites the bytes of stores apart from the address at hand away, each side condition by `omega` on the
bounds in context. -/
local macro "keep_bytes" : tactic => `(tactic|
  repeat rw [keepByte (by simp only [BitVec.toNat_ofNat] at *; omega) (by simp only [BitVec.toNat_ofNat]; omega)])

/-- Rewrites the eight-byte loads of stores apart from the load at hand away. -/
local macro "keep_loads" : tactic => `(tactic|
  repeat rw [storeKeepsLoad _ _ _ _
    (by first | decide | (simp only [BitVec.toNat_ofNat, UInt64.toNat_toBitVec] at *; omega))])

/-- Discharges a bound on the address of a byte of a load, by `omega` after unfolding the address. -/
local macro "address_bound" : tactic => `(tactic|
  (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, UInt64.toNat_toBitVec] at *; omega))

/-- The state that `zeroedReturnReturns` reaches meets `SingletonReturned`, given the memory `t2` at the return of
`__rust_alloc_zeroed`: outside the stack frame below the pushes, `NEXT` and the two blocks it is the memory after the
prologue, `prologueWrites s`; `order` holds zero; `NEXT` holds `p + 16`; and RBP is the entry's. -/
private theorem singletonStateReturned (s : MachineData) (cursor k : Nat) (t2 : MachineData) (status : StatusFlags)
    (arena : 0x20000000 ≤ cursor) (fits : alignUp8 cursor + 16 ≤ 0x78000000) (exponent : k < 64)
    (keep : ∀ a : BitVec 64, ¬(0x10010fa8 ≤ a.toNat ∧ a.toNat < 0x10010fd0) →
      ¬(0x405000 ≤ a.toNat ∧ a.toNat < 0x405008) → ¬(alignUp8 cursor ≤ a.toNat ∧ a.toNat < alignUp8 cursor + 16) →
      t2.dmem.get? a = (prologueWrites s).get? a)
    (order : ∀ a : BitVec 64, alignUp8 cursor ≤ a.toNat → a.toNat < alignUp8 cursor + 8 → t2.dmem.get? a = some 0)
    (next : t2.dmem.loadInt 0x405000#64 8 = some ((alignUp8 cursor + 16 : Nat) : Int))
    (rbp : t2.regs.rbp = s.regs.rbp) :
    SingletonReturned s cursor k ⟨singletonState t2 (alignUp8 cursor) k s.regs.rbx.toNat s.regs.r12.toNat
      s.regs.r13.toNat s.regs.r14.toNat s.regs.r15.toNat status, 0x400449⟩ := by
  obtain ⟨aligned, above, -⟩ := alignUp8Bounds cursor
  have written : (singletonState t2 (alignUp8 cursor) k s.regs.rbx.toNat s.regs.r12.toNat s.regs.r13.toNat
      s.regs.r14.toNat s.regs.r15.toNat status).dmem =
      resultWrites (t2.dmem.storeInt (BitVec.ofNat 64 (alignUp8 cursor + 8)) 8 0) (alignUp8 cursor) (.ofNat k) :=
    rfl
  refine ⟨rfl, rfl, restored _, rbp, restored _, restored _, restored _, restored _, ?_, ?_, ?_, ?_, by omega, above,
    fits, ?_, fun a low high => ?_, fun a stackFrame resultBuffer blocks => ?_⟩
  all_goals simp only [written, resultWrites]
  · keep_loads
    exact loadStoreNat _ _ 1 (by decide)
  · keep_loads
    rw [loadStoreWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · keep_loads
    exact loadStoreNat _ _ 1 (by decide)
  · rw [loadStoreWord, UInt64.toNat_toBitVec, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  · keep_loads
    exact next
  · keep_bytes
    by_cases offsets : alignUp8 cursor + 8 ≤ a.toNat
    · exact zeroByte (by simp only [BitVec.toNat_ofNat]; omega) (by simp only [BitVec.toNat_ofNat]; omega)
    · keep_bytes
      exact order a low (by omega)
  · keep_bytes
    rw [keep a (by omega) (by omega) blocks, prologueWrites]
    keep_bytes

/-- `singletonOutcome` with DF at the return to `0x400449` as at the entry: the body and the allocator functions
leave it unchanged (`ScratchFrame` keeps it). -/
private theorem singletonOutcomeKeepsDf {e : Executable} (placed : FixtureAt e) (s : MachineData) (cursor k : Nat)
    (entry : SingletonEntry s cursor k) :
    Eventually (step1 e) (fun t => alignUp8 cursor + 16 ≤ 0x78000000 ∧ SingletonReturned s cursor k t ∧
      t.data.df = s.df ∨ 0x78000000 < alignUp8 cursor + 16 ∧ t.pc = 0x400580) ⟨s, 0x400120⟩ := by
  obtain ⟨body, alloc, zeroed, memset, panic⟩ := placed
  obtain ⟨rsp, returnSlot, stack, rdi, result, length, exponent, input, inputBelow, nextSlot, arena, arenaPresent,
    gotSlot⟩ := entry
  obtain ⟨aligned, above, below⟩ := alignUp8Bounds cursor
  refine prologueReachesAllocCall body s rsp length stack _ fun status => ?_
  have nextA : (prologueState s status).dmem.loadInt 0x405000#64 8 = some (cursor : Int) := by
    simp only [prologueState, prologueWrites]
    keep_loads
    exact nextSlot
  have slotA : ((prologueState s status).dmem.loadInt ((prologueState s status).regs.rsp.toBitVec - 8) 8).isSome := by
    simp only [prologueState, prologueWrites]
    repeat apply storeKeepsLoadSome
    exact presentWithin stack (by decide)
  refine eventually_trans _ _ _ _ (bodyAllocCallReturns body alloc _ cursor nextA arena.2 rfl slotA
    (by simp only [prologueState]; decide))
    fun ⟨t, pc⟩ ⟨atReturn, rspT, frameT, resultT⟩ => ?_
  obtain rfl : pc = 0x400150 := atReturn
  have sizeA : (prologueState s status).regs.rdi.toNat = 8 := rfl
  have slotAddressA : (prologueState s status).regs.rsp.toBitVec - 8 = 0x10010fa8#64 := by
    simp only [prologueState]; decide
  have memA : (prologueState s status).dmem = prologueWrites s := rfl
  rw [sizeA, slotAddressA, memA] at resultT
  have rspT' : t.regs.rsp = 0x10010fb0 := rspT
  by_cases fits1 : alignUp8 cursor + 8 ≤ 0x78000000
  · rw [ite_eq_left fits1] at resultT
    obtain ⟨raxT, memT⟩ := resultT
    have blockT : (t.dmem.loadInt (BitVec.ofNat 64 (alignUp8 cursor)) 8).isSome := by
      rw [memT]
      repeat apply storeKeepsLoadSome
      simpa using arenaPresent 0 (by decide) (by omega)
    have stackT : (t.dmem.loadInt 0x10010f98#64 96).isSome := by
      rw [memT, prologueWrites]
      repeat apply storeKeepsLoadSome
      exact stack
    refine allocReturnReachesZeroedCall body t (alignUp8 cursor) raxT (congrArg (·.regs.rbx) frameT) rspT
      (by omega) (by omega) blockT stackT _ fun status2 => ?_
    have memB : (orderState t (alignUp8 cursor) status2).dmem = orderWrites t (alignUp8 cursor) := rfl
    have rspB : (orderState t (alignUp8 cursor) status2).regs.rsp = 0x10010fb0 := rspT'
    have alignedNext : alignUp8 (alignUp8 cursor + 8) = alignUp8 cursor + 8 := alignUp8Aligned (by omega)
    have nextB : (orderState t (alignUp8 cursor) status2).dmem.loadInt 0x405000#64 8 =
        some ((alignUp8 cursor + 8 : Nat) : Int) := by
      rw [memB, orderWrites]
      keep_loads
      rw [memT]
      exact loadStoreNat _ _ _ (by omega)
    have slotB : ((orderState t (alignUp8 cursor) status2).dmem.loadInt
        ((orderState t (alignUp8 cursor) status2).regs.rsp.toBitVec - 8) 8).isSome := by
      rw [memB, rspB, orderWrites, memT, prologueWrites]
      repeat apply storeKeepsLoadSome
      exact presentWithin stack (by decide)
    have r12B : (orderState t (alignUp8 cursor) status2).regs.r12.toNat = 8 * 1 := by
      show t.regs.r12.toNat = 8
      rw [congrArg (·.regs.r12) frameT]
      rfl
    refine eventually_trans _ _ _ _ (bodyZeroedCallReturns body zeroed memset _ (alignUp8 cursor + 8) 1 r12B nextB
      ⟨by omega, by omega⟩ (by omega) slotB (by rw [rspB]; decide) (fun _ => ?_) (fun _ j hj => ?_)
      (fun _ => ?_)) fun ⟨t2, pc2⟩ ⟨atReturn2, rsp2, frame2, result2⟩ => ?_
    · rw [memB, orderWrites]
      keep_loads
      rw [memT]
      keep_loads
      rw [prologueWrites]
      keep_loads
      exact gotSlot
    · rename_i fits2
      obtain rfl : j = 0 := by omega
      rw [alignedNext] at fits2 ⊢
      refine Option.isSome_iff_exists.mp ?_
      rw [memB, orderWrites, memT]
      repeat apply storeKeepsLoadSome
      simpa using arenaPresent 1 (by decide) (by omega)
    · rw [rspB, alignedNext]
      left
      simp only [UInt64.reduceToNat]
      omega
    obtain rfl : pc2 = 0x400223 := atReturn2
    have slotAddressB : (orderState t (alignUp8 cursor) status2).regs.rsp.toBitVec - 8 = 0x10010fa8#64 := by
      rw [rspB]; decide
    rw [alignedNext, slotAddressB, memB] at result2
    have rsp2' : t2.regs.rsp = 0x10010fb0 := rsp2.trans rspB
    by_cases fits2 : alignUp8 cursor + 8 + 8 * 1 ≤ 0x78000000
    · rw [ite_eq_left fits2] at result2
      obtain ⟨rax2, next2, bytes2⟩ := result2
      have keepOrder : ∀ a : BitVec 64, ¬(0x10010fa8 ≤ a.toNat ∧ a.toNat < 0x10010fb0) →
          ¬(0x405000 ≤ a.toNat ∧ a.toNat < 0x405008) →
          ¬(alignUp8 cursor + 8 ≤ a.toNat ∧ a.toNat < alignUp8 cursor + 16) →
          t2.dmem.get? a = (orderWrites t (alignUp8 cursor)).get? a := fun a slot next block => by
        rw [bytes2, ite_eq_right (by omega)]
        keep_bytes
      have keep : ∀ a : BitVec 64, ¬(0x10010fa8 ≤ a.toNat ∧ a.toNat < 0x10010fd0) →
          ¬(0x405000 ≤ a.toNat ∧ a.toNat < 0x405008) →
          ¬(alignUp8 cursor ≤ a.toNat ∧ a.toNat < alignUp8 cursor + 16) →
          t2.dmem.get? a = (prologueWrites s).get? a := fun a slot next blocks => by
        rw [keepOrder a (by omega) next (by omega), orderWrites]
        keep_bytes
        rw [memT]
        keep_bytes
      have order : ∀ a : BitVec 64, alignUp8 cursor ≤ a.toNat → a.toNat < alignUp8 cursor + 8 →
          t2.dmem.get? a = some 0 := fun a low high => by
        rw [keepOrder a (by omega) (by omega) (by omega), orderWrites]
        keep_bytes
        exact zeroByte (by simp only [BitVec.toNat_ofNat]; omega) (by simp only [BitVec.toNat_ofNat]; omega)
      have saved : ∀ (a : BitVec 64), 0x10010fd0 ≤ a.toNat → a.toNat + 8 ≤ 0x10011000 →
          t2.dmem.loadInt a 8 = (prologueWrites s).loadInt a 8 := fun a low high =>
        loadInt_congr fun i hi => keep _ (by address_bound) (by address_bound) (by address_bound)
      have r15eq : t2.regs.r15 = s.regs.rsi :=
        (congrArg (·.regs.r15) frame2).trans (congrArg (·.regs.r15) frameT)
      have word : t2.dmem.loadInt s.regs.rsi.toBitVec 8 = some (k : Int) := by
        rw [loadInt_congr fun i hi => keep _ (by address_bound) (by address_bound) (by address_bound),
          prologueWrites]
        keep_loads
        exact input
      have input2 : t2.dmem.loadInt t2.regs.r15.toBitVec 1 = some (k : Int) := by
        rw [r15eq, loadLowByte word]
        congr 1
        omega
      have offsets2 : (t2.dmem.loadInt (BitVec.ofNat 64 (alignUp8 cursor + 8)) 8).isSome :=
        loadInt_isSome.mpr fun i hi => by
          rw [bytes2, ite_eq_left (by address_bound)]
          rfl
      have result2' : (t2.dmem.loadInt 0x405008#64 32).isSome :=
        loadInt_isSome.mpr fun i hi => by
          rw [keep _ (by address_bound) (by address_bound) (by address_bound), prologueWrites]
          repeat apply storeKeepsPresent
          exact loadInt_isSome.mp result i hi
      have order2 : t2.dmem.loadInt (BitVec.ofNat 64 (alignUp8 cursor)) 8 = some 0 := by
        rw [loadInt_congr fun i hi => keepOrder _ (by address_bound) (by address_bound) (by address_bound),
          orderWrites]
        keep_loads
        exact loadStoreNat _ _ 0 (by decide)
      refine zeroedReturnReturns body t2 (alignUp8 cursor) k s.regs.rbx.toNat s.regs.r12.toNat s.regs.r13.toNat
        s.regs.r14.toNat s.regs.r15.toNat rax2
        ((congrArg (·.regs.rbx) frame2).trans (congrArg (·.regs.rbx) frameT))
        ((congrArg (·.regs.r12) frame2).trans (congrArg (·.regs.r12) frameT)) (congrArg (·.regs.r13) frame2)
        (((congrArg (·.regs.r14) frame2).trans (congrArg (·.regs.r14) frameT)).trans rdi) rsp2' (by omega)
        (by omega) exponent order2 input2 offsets2 result2' ?_ ?_ ?_ ?_ ?_ ?_ _
        fun status3 => Or.inl ⟨by omega, singletonStateReturned s cursor k t2 status3 arena.1 (by omega) exponent
          keep order (by rw [next2, show alignUp8 cursor + 8 + 8 * 1 = alignUp8 cursor + 16 by omega]) ?_,
          (congrArg (·.df) frame2).trans (congrArg (·.df) frameT)⟩
      all_goals first
        | exact (congrArg (·.regs.rbp) frame2).trans (congrArg (·.regs.rbp) frameT)
        | rw [saved _ (by decide) (by decide), prologueWrites]
          keep_loads
          first | exact returnSlot | rw [loadStoreWord, UInt64.toNat_toBitVec]
    · rw [ite_eq_right fits2] at result2
      obtain ⟨rax2, mem2⟩ := result2
      refine eventually_weaken _ _ _ _ (fun u ⟨_, _, reached⟩ => Or.inr ⟨by omega, by rw [reached]⟩)
        (bodyZeroedNullReachesUd2 body panic t2 rax2 ?_)
      rw [mem2, rsp2', orderWrites, memT, prologueWrites]
      repeat apply storeKeepsLoadSome
      exact presentWithin stack (by decide)
  · rw [ite_eq_right fits1] at resultT
    obtain ⟨raxT, memT⟩ := resultT
    refine eventually_weaken _ _ _ _ (fun u ⟨_, _, reached⟩ => Or.inr ⟨by omega, by rw [reached]⟩)
      (bodyAllocNullReachesUd2 body panic t raxT ?_)
    rw [memT, rspT', prologueWrites]
    repeat apply storeKeepsLoadSome
    exact presentWithin stack (by decide)

/-- Every run of `stack_offsets` from `0x400120` for the input `[k]` under `SingletonEntry` either returns to
`0x400449` in `SingletonReturned`, when the arena has room for both blocks, or reaches the first `ud2` at
`0x400580`, when it has not: `__rust_alloc` or `__rust_alloc_zeroed` returns null and the body calls
`panic_nounwind_fmt`. -/
theorem singletonOutcome {e : Executable} (placed : FixtureAt e) (s : MachineData) (cursor k : Nat)
    (entry : SingletonEntry s cursor k) :
    Eventually (step1 e) (fun t => alignUp8 cursor + 16 ≤ 0x78000000 ∧ SingletonReturned s cursor k t ∨
      0x78000000 < alignUp8 cursor + 16 ∧ t.pc = 0x400580) ⟨s, 0x400120⟩ :=
  eventually_weaken _ _ _ _ (fun _ reached => reached.imp (fun ⟨fits, returned, _⟩ => ⟨fits, returned⟩) id)
    (singletonOutcomeKeepsDf placed s cursor k entry)

/-- `stack_offsets` returns for the input `[k]` when the arena has room for both blocks. -/
theorem singletonReturns {e : Executable} (placed : FixtureAt e) (s : MachineData) (cursor k : Nat)
    (entry : SingletonEntry s cursor k) (fits : alignUp8 cursor + 16 ≤ 0x78000000) :
    Eventually (step1 e) (SingletonReturned s cursor k) ⟨s, 0x400120⟩ :=
  eventually_weaken _ _ _ _ (fun _ reached => reached.elim And.right fun exhausted => absurd fits (by omega))
    (singletonOutcome placed s cursor k entry)

/-- The run of `singletonReturns` returns to `0x400449` with DF as at the entry, so DF is clear at the return when
it is clear at the entry, as the System V ABI requires at a call. -/
theorem singletonReturnsKeepsDf {e : Executable} (placed : FixtureAt e) (s : MachineData) (cursor k : Nat)
    (entry : SingletonEntry s cursor k) (fits : alignUp8 cursor + 16 ≤ 0x78000000) :
    Eventually (step1 e) (fun t => SingletonReturned s cursor k t ∧ t.data.df = s.df) ⟨s, 0x400120⟩ :=
  eventually_weaken _ _ _ _ (fun _ reached => reached.elim (fun ⟨_, returned, df⟩ => ⟨returned, df⟩)
    fun exhausted => absurd fits (by omega)) (singletonOutcomeKeepsDf placed s cursor k entry)

/-! ## A state that meets the premises -/

/-- A store of `n` bytes makes the `n` bytes it writes present. -/
private theorem storedPresent (m : DataMem) (a : BitVec 64) (n : Nat) (v : Int) (fits : n ≤ 2 ^ 64) :
    ((m.storeInt a n v).loadInt a n).isSome :=
  loadInt_isSome.mpr fun i hi => by
    have offset : (a + BitVec.ofNat 64 i - a).toNat = i := by
      rw [BitVec.add_comm a, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      omega
    rw [storeIntGet _ _ _ _ _ fits, offset, ite_eq_left hi,
      List.getElem?_eq_getElem (by rw [Int.toBytes_length]; exact hi)]
    rfl

/-- A store of `n` bytes keeps an eight-byte load apart from them. -/
private theorem storeKeepsWordLoad (m : DataMem) (start a : BitVec 64) (n : Nat) (v : Int)
    (apart : a.toNat + 8 ≤ start.toNat ∨ start.toNat + n ≤ a.toNat) (fits : start.toNat + n ≤ 2 ^ 64)
    (below : a.toNat + 8 ≤ 2 ^ 64) : (m.storeInt start n v).loadInt a 8 = m.loadInt a 8 :=
  loadInt_congr fun i hi => by
    have offset : (a + BitVec.ofNat 64 i - start).toNat = (2 ^ 64 - start.toNat + (a.toNat + i)) % 2 ^ 64 := by
      rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega),
        Nat.mod_eq_of_lt (a := a.toNat + i) (by omega)]
    rw [storeIntGet _ _ _ _ _ (by omega), ite_eq_right (by rw [offset]; omega)]

/-- Rewrites the eight-byte loads of the witness memory's stores apart from the load at hand away. -/
local macro "keep_witness_loads" : tactic => `(tactic|
  repeat rw [storeKeepsWordLoad _ _ _ _ _ (by decide) (by decide) (by decide)])

/-- The witness memory for the input `[k]`: the 104 bytes below `0x10011000` present, with the return address
`0x400449` at `0x10010ff8`; `NEXT` and the result buffer present, with `0x20000000` in `NEXT`; `memset`'s address in
the GOT slot; `k` at `0x403d80`, the input of the fixture's case 1; and the 16 bytes at `0x20000000` present. -/
private def singletonWitnessMemory (k : Nat) : DataMem :=
  ((((((((∅ : DataMem).storeInt 0x10010f98#64 104 0).storeInt 0x10010ff8#64 8 0x400449).storeInt 0x405000#64 40
    0).storeInt 0x405000#64 8 0x20000000).storeInt 0x404d10#64 8 0x400640).storeInt 0x403d80#64 8 k).storeInt
    0x20000000#64 16 0)

/-- The witness state for the input `[k]`: RSP `0x10010ff8`, RDI `0x405008`, RSI `0x403d80`, RDX 1 and
`singletonWitnessMemory k`. -/
private def singletonWitnessState (k : Nat) : MachineData where
  regs := { rsp := 0x10010ff8, rdi := 0x405008, rsi := 0x403d80, rdx := 1 }
  dmem := singletonWitnessMemory k

/-- The premises of `singletonReturns` hold together for every exponent `k` below 64, `0` and `63` included: with
`fixtureText`, the cursor `0x20000000` (the runtime's `HEAP_START`) and the state with RSP `0x10010ff8`, RDI
`0x405008`, RSI `0x403d80` (the input of the fixture's case 1), RDX 1, and memory holding the 104 bytes below
`0x10011000` with the return address at the top, `NEXT` and the result buffer, the GOT slot of `memset`, `k` at
`0x403d80` and the 16 bytes at `0x20000000`. -/
theorem singletonPremisesSatisfiable : ∀ k < 64, ∃ (e : Executable) (s : MachineData) (cursor : Nat),
    FixtureAt e ∧ SingletonEntry s cursor k ∧ alignUp8 cursor + 16 ≤ 0x78000000 := by
  intro k exponent
  refine ⟨fixtureText, singletonWitnessState k, 0x20000000, fixtureTextAt, ⟨rfl, ?_, ?_, rfl, ?_, rfl, exponent, ?_,
    by simp only [singletonWitnessState]; decide, ?_, by decide, fun j hj _ => ?_, ?_⟩, by decide⟩
  all_goals simp only [singletonWitnessState, singletonWitnessMemory]
  · keep_witness_loads
    exact loadStoreNat _ _ 0x400449 (by decide)
  · iterate 6 apply storeKeepsLoadSome
    exact presentWithin (storedPresent _ _ 104 0 (by decide)) (by decide)
  · iterate 4 apply storeKeepsLoadSome
    exact presentWithin (storedPresent _ _ 40 0 (by decide)) (by decide)
  · keep_witness_loads
    exact loadStoreNat _ _ k (by omega)
  · keep_witness_loads
    exact loadStoreNat _ _ 0x20000000 (by decide)
  · have rounded : alignUp8 0x20000000 = 0x20000000 := rfl
    exact presentWithin (storedPresent _ _ 16 0 (by decide)) (by simp only [rounded, BitVec.toNat_ofNat]; omega)
  · keep_witness_loads
    exact loadStoreNat _ _ 0x400640 (by decide)

/-! ## The empty input -/

/-- The premises on the state `s` at the entry of `stack_offsets` for the empty input, at the fixture's addresses
(`Admission.stockFixtureEntryAbi`, case 0). -/
structure EmptyEntry (s : MachineData) : Prop where
  /-- RSP is the fixture's entry RSP, which fixes the addresses of the five saved registers and keeps them apart from
  the result buffer. -/
  stackPointer : s.regs.rsp = 0x10010ff8
  /-- The eight bytes at RSP hold the return address `0x400449`, which the `ret` at `0x400291` reads. -/
  returnSlot : s.dmem.loadInt 0x10010ff8#64 8 = some 0x400449
  /-- The 40 bytes below RSP are present, so that the five pushes write. -/
  stack : (s.dmem.loadInt 0x10010fd0#64 40).isSome
  /-- RDI is the result buffer `0x405008`, the fixture's, apart from the stack. -/
  resultPointer : s.regs.rdi = 0x405008
  /-- The 32 bytes of the result buffer are present, so that the body's four stores there write. -/
  result : (s.dmem.loadInt 0x405008#64 32).isSome
  /-- RDX is the length 0, which selects the branch at `0x400136` to `0x40016e`. -/
  length : s.regs.rdx = 0

/-- `stack_offsets` has returned to `0x400449` from `s` for the empty input. RSP is eight bytes up, RBX, RBP and R12
to R15 hold their entry values, and DF is as at the entry. The result buffer at `0x405008` holds the capacity 0, the
data pointer 8, `NonNull::dangling` for `u64`, the length 0 and the log size 0. Every byte outside the five saved
registers `[0x10010fd0, 0x10010ff8)` and the result buffer `[0x405008, 0x405028)` is unchanged: the run allocates
nothing, and `NEXT` at `0x405000` keeps its bytes. -/
def EmptyReturned (s : MachineData) (t : MachineState) : Prop :=
  t.pc = 0x400449 ∧ t.data.regs.rsp = 0x10011000 ∧
    t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧ t.data.regs.r12 = s.regs.r12 ∧
    t.data.regs.r13 = s.regs.r13 ∧ t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15 ∧
    t.data.df = s.df ∧
    t.data.dmem.loadInt 0x405008#64 8 = some 0 ∧ t.data.dmem.loadInt 0x405010#64 8 = some 8 ∧
    t.data.dmem.loadInt 0x405018#64 8 = some 0 ∧ t.data.dmem.loadInt 0x405020#64 8 = some 0 ∧
    ∀ a : BitVec 64, ¬(0x10010fd0 ≤ a.toNat ∧ a.toNat < 0x10010ff8) → ¬(0x405008 ≤ a.toNat ∧ a.toNat < 0x405028) →
      t.data.dmem.get? a = s.dmem.get? a

/-- Memory after the body's run for the empty input: the five pushes of `prologueWrites`, then the capacity 0, the
data pointer 8, the length 0 and the log size 0 written through RDI `0x405008`. -/
private def emptyWrites (s : MachineData) : DataMem :=
  ((((prologueWrites s).storeInt 0x405008#64 8 0).storeInt 0x405010#64 8 8).storeInt 0x405018#64 8 0).storeInt
    0x405020#64 8 0

/-- The state at the return address `0x400449` for the empty input: RAX the data pointer 8, RCX the log size 0, RBX
and R12 to R15 popped from the words that the pushes stored, RSP `0x10011000` and the result written. -/
private def emptyState (s : MachineData) (status : StatusFlags) : MachineData :=
  { s with
    regs := { s.regs with
      rax := 8
      rcx := 0
      rbx := .ofBitVec (.ofInt 64 s.regs.rbx.toNat)
      r12 := .ofBitVec (.ofInt 64 s.regs.r12.toNat)
      r13 := .ofBitVec (.ofInt 64 s.regs.r13.toNat)
      r14 := .ofBitVec (.ofInt 64 s.regs.r14.toNat)
      r15 := .ofBitVec (.ofInt 64 s.regs.r15.toNat)
      rsp := 0x10011000 }
    status
    dmem := emptyWrites s }

/-- Discharges the absent case of a store whose eight bytes lie in the `n` bytes that `present` makes present,
through the stores since, by `presentWithin` alone. -/
local macro "mem_within" present:term : tactic => `(tactic| (
  split
  rotate_left
  · rename_i none
    refine absurd none (Option.isSome_iff_ne_none.mp ?_)
    repeat apply storeKeepsLoadSome
    exact presentWithin $present (by decide)
  simp only [Kraken.Effects.All]))

/-- Resolves a pop of a word that a push stored, through the stores since at addresses apart from it. -/
local macro "pop_load" : tactic => `(tactic| (
  split
  rotate_left
  · rename_i none
    repeat rw [storeKeepsLoad _ _ _ _ (by decide)] at none
    rw [loadStoreWord] at none
    cases none
  rename_i v loaded
  repeat rw [storeKeepsLoad _ _ _ _ (by decide)] at loaded
  rw [loadStoreWord] at loaded
  cases loaded
  simp only [Kraken.Effects.All]))

/-- The body's run for the empty input, from `0x400120` to the return to `0x400449`: the prologue, the branch at
`0x400136` to `0x40016e`, `mov $0x8,%eax` and `xor %ecx,%ecx`, the jump to the result's stores at `0x400275` and the
epilogue. -/
private theorem emptyReachesReturn {e : Executable} (body : Body.BodyAt e) (s : MachineData)
    (rsp : s.regs.rsp = 0x10010ff8) (returnSlot : s.dmem.loadInt 0x10010ff8#64 8 = some 0x400449)
    (stack : (s.dmem.loadInt 0x10010fd0#64 40).isSome) (rdi : s.regs.rdi = 0x405008)
    (result : (s.dmem.loadInt 0x405008#64 32).isSome) (length : s.regs.rdx = 0)
    (post : MachineState → Prop) (next : ∀ status, post ⟨emptyState s status, 0x400449⟩) :
    Eventually (step1 e) post ⟨s, 0x400120⟩ := by
  obtain ⟨⟨rax, rbx, rcx, rdx, rsi, rdi', rsp', rbp, r8, r9, r10, r11, r12, r13, r14, r15⟩, zmms, status, df, dmem⟩ := s
  simp only at rsp length stack rdi result returnSlot
  subst rsp length rdi
  row_step body 0
  mem_within stack
  row_step body 1
  mem_within stack
  row_step body 2
  mem_within stack
  row_step body 3
  mem_within stack
  row_step body 4
  mem_within stack
  row_step body 5
  refine forgetStatus fun _ => ?_
  row_step body 6
  row_step body 7
  refine stepThen (testSelf64Step (body.executes (i := 8) rfl) _ _ fun status zf => ?_)
  refine stepThen (jccStep (body.executes (i := 9) rfl) (body.labelAt "so_40016e" 0x40016e (by decide)) _ _ ?_)
  have taken : status.zf = true := zf.mpr rfl
  simp only [CondCode.interp, taken, Bool.cond_true]
  row_step body 24
  row_step body 25
  intro _
  row_step body 26
  rw [@Kraken.Labels.label!_of_label? e.labels _ _ (body.labelAt "so_400275" 0x400275 (by decide))]
  simp only [Int64.reduceOfNat, Int64.reduceAdd, Int64.reduceSub]
  row_step body 85
  mem_within result
  row_step body 86
  mem_within result
  row_step body 87
  mem_within result
  row_step body 88
  mem_within result
  body_step body 89
  body_step body 90
  pop_load
  body_step body 91
  pop_load
  body_step body 92
  pop_load
  body_step body 93
  pop_load
  body_step body 94
  pop_load
  body_step body 95
  mem_load returnSlot
  exact .done _ (next _)

/-- The state that `emptyReachesReturn` reaches meets `EmptyReturned`. -/
private theorem emptyStateReturned (s : MachineData) (status : StatusFlags) :
    EmptyReturned s ⟨emptyState s status, 0x400449⟩ := by
  refine ⟨rfl, rfl, restored _, rfl, restored _, restored _, restored _, restored _, rfl, ?_, ?_, ?_, ?_,
    fun a stackFrame resultBuffer => ?_⟩
  all_goals simp only [emptyState, emptyWrites]
  · keep_loads
    exact loadStoreNat _ _ 0 (by decide)
  · keep_loads
    exact loadStoreNat _ _ 8 (by decide)
  · keep_loads
    exact loadStoreNat _ _ 0 (by decide)
  · exact loadStoreNat _ _ 0 (by decide)
  · keep_bytes
    rw [prologueWrites]
    keep_bytes

/-- Every run of `stack_offsets` from `0x400120` for the empty input under `EmptyEntry`, in any executable that
places the body, returns to `0x400449` in `EmptyReturned`: the vector with capacity 0, the dangling data pointer 8 and
length 0, and the log size 0, with no allocation. -/
theorem emptyReturns {e : Executable} (body : Body.BodyAt e) (s : MachineData) (entry : EmptyEntry s) :
    Eventually (step1 e) (EmptyReturned s) ⟨s, 0x400120⟩ :=
  emptyReachesReturn body s entry.stackPointer entry.returnSlot entry.stack entry.resultPointer entry.result
    entry.length _ (emptyStateReturned s)

/-- The witness state for the empty input: RSP `0x10010ff8`, RDI `0x405008`, RDX 0, and memory holding the 48
bytes below `0x10011000`, with the return address `0x400449` at the top, and the result buffer. -/
private def emptyWitnessState : MachineData where
  regs := { rsp := 0x10010ff8, rdi := 0x405008 }
  dmem := (((∅ : DataMem).storeInt 0x10010fd0#64 48 0).storeInt 0x10010ff8#64 8 0x400449).storeInt 0x405008#64 32 0

/-- The premises of `emptyReturns` hold together: with `Body.bodyText` and the state with RSP `0x10010ff8`, RDI
`0x405008`, RDX 0, and memory holding the 48 bytes below `0x10011000`, with the return address at the top, and the
result buffer. -/
theorem emptyPremisesSatisfiable : ∃ (e : Executable) (s : MachineData), Body.BodyAt e ∧ EmptyEntry s := by
  refine ⟨Body.bodyText, emptyWitnessState, Body.bodyTextAt, ⟨rfl, ?_, ?_, rfl, ?_, rfl⟩⟩
  all_goals simp only [emptyWitnessState]
  · keep_witness_loads
    exact loadStoreNat _ _ 0x400449 (by decide)
  · iterate 2 apply storeKeepsLoadSome
    exact presentWithin (storedPresent _ _ 48 0 (by decide)) (by decide)
  · exact storedPresent _ _ 32 0 (by decide)

end StackOffsetsX64.Singleton
