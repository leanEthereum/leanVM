module

public import StackOffsetsX64.AllocatorContracts
public import StackOffsetsX64.PanicPaths
import StackOffsetsX64.MachineSteps

/-!
# The body's calls of `__rust_alloc` and `__rust_alloc_zeroed`

The body of `stack_offsets` calls `__rust_alloc` at `0x40014b` for the index buffer `order` and `__rust_alloc_zeroed`
at `0x40021e` for the result buffer `offsets` (`Body.bodyCallTargets`), each with the size `8 * n` that
`lea 0(,%rbx,8),%r12` at `0x40013b` computes. A null result branches, through `test %rax,%rax` and the `je` at
`0x400153` or `0x400226`, to the call of `panic_nounwind_fmt` at `0x4002df`. Here the body's rows meet the runs of
the callees:

* `fixtureText` places the body, `__rust_alloc`, `__rust_alloc_zeroed`, `memset` and the panic rows in one
  executable, and `fixtureTextAt` proves every placement (`FixtureAt`). The first `ud2` at `0x400580` lies between
  `__rust_alloc` and `__rust_alloc_zeroed`, so the panic rows interleave with the allocator's.
* `bodyAllocCallReturns`: from the call at `0x40014b`, the run reaches `0x400150`, after `__rust_alloc` returns
  (`rustAllocReturns`), in `AllocCallReturned`.
* `bodyZeroedCallReturns`: from `mov %r12,%rdi` at `0x40021b`, the run reaches `0x400223`, after
  `__rust_alloc_zeroed` and `memset` return (`rustAllocZeroedReturns`), in `ZeroedCallReturned`. Every path to the
  call passes `0x40021b`: the fall-through from `0x400215` for one entry, and the jumps at `0x4002bd` and `0x4002d2`
  after either sort. The theorem starts from any state there, so it applies after a sort as well, given the state
  that the sort leaves.
* `bodyCallPremisesSatisfiable`: one state with `fixtureText` meets every premise of both call theorems, with a
  block that fits.
* `bodyAllocNullReachesUd2` and `bodyZeroedNullReachesUd2`: from `0x400150` or `0x400223` with RAX zero, the run
  takes the branch to `0x4002df` and reaches `0x400580`, the first `ud2`, in the state that
  `PanicPaths.bodyNounwindFmtCallReachesUd2` gives.

Each call stores its return address at RSP - 8, which the states after the calls keep: memory after
`bodyAllocCallReturns` is the entry memory with that word and `NEXT` stored, and after `bodyZeroedCallReturns` each
byte is given, so the stack bytes, the cursor and the arena bounds that the next call needs follow from them. The
premises are explicit and local to the call: the cursor in `NEXT` at most `0x78000000` (and, for
`__rust_alloc_zeroed`, at least `0x20000000`, the runtime's `HEAP_START`, which keeps the block apart from `NEXT`), the
eight bytes below RSP present and apart from `NEXT` (and, for `__rust_alloc_zeroed`, from the GOT slot and the
block), the alignment 8 in RSI for `__rust_alloc`, and for `__rust_alloc_zeroed` the size `8 * count` in R12, a
block end below `2 ^ 64`, the GOT slot of `memset` and the block's bytes present.

Not proved here: that the body reaches these rows, from its entry or after a sort, in states that meet the
premises, and what it does after the calls return.
-/

@[expose] public section

namespace StackOffsetsX64.BodyCalls

open Allocator MachineSteps
open PanicPaths (PanicAt callPush framePush panicText)

/-! ## The body, the allocator and the panic rows together -/

/-- The body, `__rust_alloc`, `__rust_alloc_zeroed`, `memset` and the panic rows placed in `e`. -/
abbrev FixtureAt (e : Executable) : Prop :=
  Body.BodyAt e ∧ RustAllocAt e ∧ RustAllocZeroedAt e ∧ MemsetAt e ∧ PanicAt e

/-- The body, the three allocator functions and the panic rows in one executable at `0x400120`, at their linked
addresses, with zero bytes in place of the code and padding between them, which the rows do not model. The panic
rows are `panicText`'s directives split after the `ud2` at `0x400580` (its first directive) and before
`capacity_overflow` at `0x4006a0` (after the gap that follows the `ud2`), since `__rust_alloc_zeroed` and `memset`
lie between them. -/
def fixtureText : Executable :=
  ⟨0x400120, Body.bodyText.program ++ allocatorGap 0x4002e4 0x400520 ++ rustAllocText.program ++
    allocatorGap 0x400575 0x400580 ++ panicText.program.take 1 ++ allocatorGap 0x400582 0x400590 ++
    rustAllocZeroedText.program ++ allocatorGap 0x4005d8 0x400640 ++ memsetText.program ++
    allocatorGap 0x40069e 0x4006a0 ++ panicText.program.drop 2⟩

/-- `fixtureText` places the body, `__rust_alloc`, `__rust_alloc_zeroed`, `memset` and the panic rows. The first
four placements follow from each part's own (`Body.bodyTextAt`, `rustAllocTextAt`, `rustAllocZeroedTextAt`,
`memsetTextAt`) by `TextLookup.RowsAt.append`, which checks the addresses of the parts, not the rows again; the
panic rows, which interleave with the allocator's, are checked in `fixtureText` itself by `decide +kernel`. -/
theorem fixtureTextAt : FixtureAt fixtureText := by
  refine ⟨?_, ?_, ?_, ?_, TextLookup.DirectivesAt.of_check (by decide +kernel)⟩
  · have placed := TextLookup.RowsAt.append (start := 0x400120) (mid := 0x400120) (stop := 0x4002e4) (ds₁ := [])
      (ds₂ := Body.bodyText.program)
      (ds₃ := allocatorGap 0x4002e4 0x400520 ++ rustAllocText.program ++ allocatorGap 0x400575 0x400580 ++
        panicText.program.take 1 ++ allocatorGap 0x400582 0x400590 ++ rustAllocZeroedText.program ++
        allocatorGap 0x4005d8 0x400640 ++ memsetText.program ++ allocatorGap 0x40069e 0x4006a0 ++
        panicText.program.drop 2)
      Body.bodyTextAt (by decide +kernel)
    simpa only [fixtureText, List.nil_append, List.append_assoc] using placed
  · have placed := TextLookup.RowsAt.append (start := 0x400120) (mid := 0x400520) (stop := 0x400575)
      (ds₁ := Body.bodyText.program ++ allocatorGap 0x4002e4 0x400520) (ds₂ := rustAllocText.program)
      (ds₃ := allocatorGap 0x400575 0x400580 ++ panicText.program.take 1 ++ allocatorGap 0x400582 0x400590 ++
        rustAllocZeroedText.program ++ allocatorGap 0x4005d8 0x400640 ++ memsetText.program ++
        allocatorGap 0x40069e 0x4006a0 ++ panicText.program.drop 2)
      rustAllocTextAt (by decide +kernel)
    simpa only [fixtureText, List.append_assoc] using placed
  · have placed := TextLookup.RowsAt.append (start := 0x400120) (mid := 0x400590) (stop := 0x4005d8)
      (ds₁ := Body.bodyText.program ++ allocatorGap 0x4002e4 0x400520 ++ rustAllocText.program ++
        allocatorGap 0x400575 0x400580 ++ panicText.program.take 1 ++ allocatorGap 0x400582 0x400590)
      (ds₂ := rustAllocZeroedText.program)
      (ds₃ := allocatorGap 0x4005d8 0x400640 ++ memsetText.program ++ allocatorGap 0x40069e 0x4006a0 ++
        panicText.program.drop 2)
      rustAllocZeroedTextAt (by decide +kernel)
    simpa only [fixtureText, List.append_assoc] using placed
  · have placed := TextLookup.RowsAt.append (start := 0x400120) (mid := 0x400640) (stop := 0x40069e)
      (ds₁ := Body.bodyText.program ++ allocatorGap 0x4002e4 0x400520 ++ rustAllocText.program ++
        allocatorGap 0x400575 0x400580 ++ panicText.program.take 1 ++ allocatorGap 0x400582 0x400590 ++
        rustAllocZeroedText.program ++ allocatorGap 0x4005d8 0x400640)
      (ds₂ := memsetText.program) (ds₃ := allocatorGap 0x40069e 0x4006a0 ++ panicText.program.drop 2)
      memsetTextAt (by decide +kernel)
    simpa only [fixtureText, List.append_assoc] using placed

/-! ## The calls -/

/-- A write of RDI and a call's push of its return address change only RDI, RSP and memory, all in the scratch
set. -/
private theorem scratchFramePush (s : MachineData) (rdi : UInt64) (ra : Int64) :
    ScratchFrame s (callPush { s with regs := { s.regs with rdi } } ra) :=
  rfl

/-- The return slot of a call, eight bytes below RSP, starts at RSP - 8 without wrapping. -/
private theorem slotBelow (s : MachineData) (low : 8 ≤ s.regs.rsp.toNat) :
    (s.regs.rsp - 8).toNat = s.regs.rsp.toNat - 8 ∧ s.regs.rsp.toNat < 2 ^ 64 := by
  refine ⟨?_, s.regs.rsp.toNat_lt_size⟩
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simpa using low)]
  rfl

/-- The state at `0x400150` after the body's call of `__rust_alloc` at `0x40014b` from `s`, with the cursor
`cursor` in `NEXT`: RSP as at the call, only the scratch registers, the flags and memory changed (`ScratchFrame`),
and memory that of `s` with the return address `0x400150` stored at RSP - 8 and, when the cursor rounded up to 8
plus the size in RDI ends at or below `0x78000000`, `NEXT` set to that end, with RAX the rounded cursor; otherwise
RAX zero and `NEXT` unchanged. -/
def AllocCallReturned (s : MachineData) (cursor : Nat) (t : MachineState) : Prop :=
  t.pc = 0x400150 ∧ t.data.regs.rsp = s.regs.rsp ∧ ScratchFrame s t.data ∧
    if alignUp8 cursor + s.regs.rdi.toNat ≤ 0x78000000 then
      t.data.regs.rax = .ofNat (alignUp8 cursor) ∧
        t.data.dmem = (s.dmem.storeInt (s.regs.rsp.toBitVec - 8) 8 (0x400150 : Int64).toBitVec.toInt).storeInt
          0x405000#64 8 (alignUp8 cursor + s.regs.rdi.toNat : Nat)
    else
      t.data.regs.rax = 0 ∧
        t.data.dmem = s.dmem.storeInt (s.regs.rsp.toBitVec - 8) 8 (0x400150 : Int64).toBitVec.toInt

/-- The body's call of `__rust_alloc` returns. For an executable that places the body and `__rust_alloc`, from a
state `s` at the call at `0x40014b` in which the eight bytes of `NEXT` at `0x405000` hold `cursor`, at most
`0x78000000`, RSI holds the alignment 8 (`mov $0x8,%esi` at `0x400143`), and the eight bytes below RSP, where the
call stores its return address, are present, end at RSP without wrapping, and lie apart from `NEXT`: running from
`0x40014b` eventually reaches `AllocCallReturned`, that is `0x400150` with RSP as at the call, the return address
`0x400150` at RSP - 8, and either RAX the cursor rounded up to 8 and `NEXT` that plus the size in RDI, or, when that
end lies above `0x78000000`, RAX zero and `NEXT` unchanged. -/
theorem bodyAllocCallReturns {e : Executable} (body : Body.BodyAt e) (alloc : RustAllocAt e) (s : MachineData)
    (cursor : Nat) (nextSlot : s.dmem.loadInt 0x405000#64 8 = some (cursor : Int)) (arena : cursor ≤ 0x78000000)
    (align : s.regs.rsi = 8) (stack : (s.dmem.loadInt (s.regs.rsp.toBitVec - 8) 8).isSome)
    (slotApart : 8 ≤ s.regs.rsp.toNat ∧ (s.regs.rsp.toNat ≤ 0x405000 ∨ 0x405010 ≤ s.regs.rsp.toNat)) :
    Eventually (step1 e) (AllocCallReturned s cursor) ⟨s, 0x40014b⟩ := by
  obtain ⟨_, slot⟩ := Option.isSome_iff_exists.mp stack
  refine stepThen (callRelStep (body.executes (i := 14) rfl) s slot _ ?_)
  simp only [Int64.reduceOfNat, Int64.reduceAdd]
  obtain ⟨below, bound⟩ := slotBelow s slotApart.1
  refine eventually_weaken _ _ _ _ (fun t returned => ?_) (rustAllocReturns alloc (callPush s 0x400150) cursor
    ?_ arena align 0x400150 ?_ fun _ => ?_)
  · obtain ⟨pc, rsp, frame, result⟩ := returned
    exact ⟨pc, by rw [rsp]; simp [callPush], (scratchFramePush s s.regs.rdi _).trans frame, result⟩
  · change (s.dmem.storeInt (s.regs.rsp - 8).toBitVec 8 _).loadInt _ 8 = _
    rw [storeKeepsLoad _ _ _ _ (by simp only [UInt64.toNat_toBitVec, below, BitVec.toNat_ofNat]; omega), nextSlot]
  · change (s.dmem.storeInt (s.regs.rsp - 8).toBitVec 8 _).loadInt (s.regs.rsp - 8).toBitVec 8 = _
    rw [loadStoreSame]; rfl
  · simp only [callPush, below]
    omega

/-- The state at `0x400223` after the body's rows `mov %r12,%rdi` at `0x40021b` and the call of
`__rust_alloc_zeroed` at `0x40021e` from `s`, with the cursor `cursor` in `NEXT` and the size `8 * count` in R12:
RSP as at `0x40021b`, only the scratch registers, the flags and memory changed (`ScratchFrame`), and, when the block
of `8 * count` bytes at the cursor rounded up to 8 ends at or below `0x78000000`, RAX the block, the eight bytes of
`NEXT` the block's end, and each byte of memory zero in the block and otherwise that of `s` with the return address
`0x400223` stored at RSP - 8 and `NEXT` set to the block's end; otherwise RAX zero and memory that of `s` with the
return address stored. -/
def ZeroedCallReturned (s : MachineData) (cursor count : Nat) (t : MachineState) : Prop :=
  t.pc = 0x400223 ∧ t.data.regs.rsp = s.regs.rsp ∧ ScratchFrame s t.data ∧
    if alignUp8 cursor + 8 * count ≤ 0x78000000 then
      t.data.regs.rax = .ofNat (alignUp8 cursor) ∧
        t.data.dmem.loadInt 0x405000#64 8 = some ((alignUp8 cursor + 8 * count : Nat) : Int) ∧
        ∀ a : BitVec 64, t.data.dmem.get? a =
          if alignUp8 cursor ≤ a.toNat ∧ a.toNat < alignUp8 cursor + 8 * count then some 0
          else ((s.dmem.storeInt (s.regs.rsp.toBitVec - 8) 8 (0x400223 : Int64).toBitVec.toInt).storeInt
            0x405000#64 8 (alignUp8 cursor + 8 * count : Nat)).get? a
    else
      t.data.regs.rax = 0 ∧
        t.data.dmem = s.dmem.storeInt (s.regs.rsp.toBitVec - 8) 8 (0x400223 : Int64).toBitVec.toInt

/-- The body's call of `__rust_alloc_zeroed` returns a zeroed block or null. For an executable that places the body,
`__rust_alloc_zeroed` and `memset`, from any state `s` at `0x40021b`, the row before the call, in which R12 holds
the size `8 * count`, the eight bytes of `NEXT` at `0x405000` hold a `cursor` from `0x20000000`, the runtime's
`HEAP_START`, to `0x78000000`, so that the block lies above `NEXT` and the GOT slot, the cursor rounded up to 8 plus
the size is below `2 ^ 64` (`noWrap`), and the eight bytes below RSP, where the call stores its return address, are
present, end at RSP without wrapping and lie apart from the GOT slot at `0x404d10` and from `NEXT`; and, when the
block fits below `0x78000000`, the GOT slot holds `memset`'s address `0x400640`, each of the block's `count` qwords
is present and the return slot lies apart from the block: running from `0x40021b` eventually reaches
`ZeroedCallReturned`, that is `0x400223` with RSP as at `0x40021b`, the return address `0x400223` at RSP - 8, and
either RAX the rounded cursor, the eight bytes of `NEXT` the block's end, the block's bytes zero and every other
byte unchanged, or, when the block does not fit, RAX zero. -/
theorem bodyZeroedCallReturns {e : Executable} (body : Body.BodyAt e) (zeroed : RustAllocZeroedAt e)
    (memset : MemsetAt e) (s : MachineData) (cursor count : Nat) (size : s.regs.r12.toNat = 8 * count)
    (nextSlot : s.dmem.loadInt 0x405000#64 8 = some (cursor : Int))
    (arena : 0x20000000 ≤ cursor ∧ cursor ≤ 0x78000000)
    (noWrap : alignUp8 cursor + 8 * count < 2 ^ 64)
    (stack : (s.dmem.loadInt (s.regs.rsp.toBitVec - 8) 8).isSome)
    (slotApart : 8 ≤ s.regs.rsp.toNat ∧ (s.regs.rsp.toNat ≤ 0x404d10 ∨ 0x405010 ≤ s.regs.rsp.toNat))
    (gotSlot : alignUp8 cursor + 8 * count ≤ 0x78000000 →
      s.dmem.loadInt 0x404d10#64 8 = some ((0x400640 : Int64).toBitVec.toNat : Int))
    (blockPresent : alignUp8 cursor + 8 * count ≤ 0x78000000 →
      ∀ j < count, ∃ v, s.dmem.loadInt (BitVec.ofNat 64 (alignUp8 cursor + 8 * j)) 8 = some v)
    (blockApart : alignUp8 cursor + 8 * count ≤ 0x78000000 →
      s.regs.rsp.toNat ≤ alignUp8 cursor ∨ alignUp8 cursor + 8 * count + 8 ≤ s.regs.rsp.toNat) :
    Eventually (step1 e) (ZeroedCallReturned s cursor count) ⟨s, 0x40021b⟩ := by
  refine stepThen (movRR64Step (body.executes (i := 62) rfl) s _ ?_)
  simp only [Int64.reduceOfNat, Int64.reduceAdd, Reg64s.set64, Reg64s.get64, UInt64.ofBitVec_toBitVec]
  obtain ⟨_, slot⟩ := Option.isSome_iff_exists.mp stack
  refine stepThen (callRelStep (body.executes (i := 63) rfl) { s with regs := { s.regs with rdi := s.regs.r12 } }
    slot _ ?_)
  simp only [Int64.reduceOfNat, Int64.reduceAdd]
  obtain ⟨below, bound⟩ := slotBelow s slotApart.1
  have pushed : (callPush { s with regs := { s.regs with rdi := s.regs.r12 } } 0x400223).regs.rsp.toBitVec =
      s.regs.rsp.toBitVec - 8 := rfl
  obtain ⟨aligned, above, -⟩ := alignUp8Bounds cursor
  refine eventually_weaken _ _ _ _ (fun t returned => ?_) (rustAllocZeroedReturns zeroed memset
    (callPush { s with regs := { s.regs with rdi := s.regs.r12 } } 0x400223) cursor count size ?_
    ⟨by omega, arena.2⟩ noWrap 0x400223 ?_ (fun fits => ?_) (fun fits j hj => ?_) (fun _ => by omega)
    (fun fits => ?_))
  · obtain ⟨pc, rsp, frame, result⟩ := returned
    exact ⟨pc, by rw [rsp]; simp [callPush], (scratchFramePush s s.regs.r12 _).trans frame, result⟩
  · change (s.dmem.storeInt (s.regs.rsp - 8).toBitVec 8 _).loadInt _ 8 = _
    rw [storeKeepsLoad _ _ _ _ (by simp only [UInt64.toNat_toBitVec, below, BitVec.toNat_ofNat]; omega), nextSlot]
  · rw [pushed]
    exact loadStoreSame _ _ _
  · change (s.dmem.storeInt (s.regs.rsp - 8).toBitVec 8 _).loadInt _ 8 = _
    rw [storeKeepsLoad _ _ _ _ (by simp only [UInt64.toNat_toBitVec, below, BitVec.toNat_ofNat]; omega),
      gotSlot fits]
  · obtain ⟨v, present⟩ := blockPresent fits j hj
    refine Option.isSome_iff_exists.mp (loadInt_isSome.mpr fun i hi => ?_)
    exact storeKeepsPresent (loadInt_isSome.mp (by rw [present]; rfl) i hi) _ _ _
  · have := blockApart fits
    simp only [callPush, below]
    omega

/-- The premises of `bodyAllocCallReturns` and `bodyZeroedCallReturns` hold together, with `FixtureAt`: for
`fixtureText`, the state with R12 8 (one entry), RSI 8, RSP `0x10011000` and `Allocator.witnessMemory`, the cursor
`0x20000000` (the runtime's `HEAP_START`) and one qword meet every premise of both theorems, with a block that
fits. -/
theorem bodyCallPremisesSatisfiable :
    ∃ (e : Executable) (s : MachineData) (cursor count : Nat),
      FixtureAt e ∧ s.regs.r12.toNat = 8 * count ∧ s.regs.rsi = 8 ∧
      s.dmem.loadInt 0x405000#64 8 = some (cursor : Int) ∧ (0x20000000 ≤ cursor ∧ cursor ≤ 0x78000000) ∧
      alignUp8 cursor + 8 * count < 2 ^ 64 ∧ (s.dmem.loadInt (s.regs.rsp.toBitVec - 8) 8).isSome ∧
      (8 ≤ s.regs.rsp.toNat ∧ (s.regs.rsp.toNat ≤ 0x404d10 ∨ 0x405010 ≤ s.regs.rsp.toNat)) ∧
      s.dmem.loadInt 0x404d10#64 8 = some ((0x400640 : Int64).toBitVec.toNat : Int) ∧
      (∀ j < count, ∃ v, s.dmem.loadInt (BitVec.ofNat 64 (alignUp8 cursor + 8 * j)) 8 = some v) ∧
      (s.regs.rsp.toNat ≤ alignUp8 cursor ∨ alignUp8 cursor + 8 * count + 8 ≤ s.regs.rsp.toNat) ∧
      alignUp8 cursor + 8 * count ≤ 0x78000000 := by
  obtain ⟨next, stack, got, qword⟩ := witnessMemoryLoads
  refine ⟨fixtureText, { regs := { r12 := 8, rsi := 8, rsp := 0x10011000 }, dmem := witnessMemory },
    0x20000000, 1, fixtureTextAt, by decide, rfl, next, by decide, by decide, ?_, by decide, got,
    fun j hj => ?_, by decide, by decide⟩
  · have slot : (0x10011000 : UInt64).toBitVec - 8 = 0x10010ff8#64 := by decide
    simp only [slot, stack, Option.isSome_some]
  · obtain rfl : j = 0 := by omega
    exact ⟨0, qword⟩

/-! ## Null results -/

/-- From a body row `test %rax,%rax` followed by `je so_4002df`, with RAX zero, the run takes the branch, with ZF
set, and reaches the first `ud2` through `panic_nounwind_fmt`. -/
private theorem nullCheckReachesUd2 {e : Executable} (body : Body.BodyAt e) (panic : PanicAt e) {test : Int64}
    {i : Nat} (testRow : Body.bodyCode[i]? = some (test, ⟨⸨dir| test %rax,%rax⸩, 3⟩))
    (jeRow : Body.bodyCode[i + 1]? = some (test + .ofNat 3, ⟨⸨dir| je so_4002df⸩, 6⟩))
    (t : MachineData) (null : t.regs.rax = 0)
    (stack : (t.dmem.loadInt (t.regs.rsp.toBitVec - 24) 24).isSome) :
    Eventually (step1 e) (fun u => ∃ status : StatusFlags, status.zf = true ∧
      u = ⟨callPush (framePush (callPush { t with status } 0x4002e4)) 0x4006d9, 0x400580⟩) ⟨t, test⟩ := by
  refine stepThen (testSelf64Step (body.executes testRow) t _ fun status zf => ?_)
  refine stepThen (jccStep (body.executes jeRow) (body.labelAt "so_4002df" 0x4002df (by decide)) _ _ ?_)
  have taken : status.zf = true := zf.mpr (by simp [Reg64s.get64, null])
  simp only [CondCode.interp, taken, Bool.cond_true]
  exact eventually_weaken _ _ _ _ (fun u reached => ⟨status, taken, reached⟩)
    (PanicPaths.bodyNounwindFmtCallReachesUd2 body panic { t with status } stack)

/-- A null result of `__rust_alloc` panics. For an executable that places the body and the panic rows, from a state
`t` at `0x400150`, where the call of `__rust_alloc` returns, with RAX zero and the 24 bytes below RSP present: the
`je` at `0x400153` branches to the call of `panic_nounwind_fmt` at `0x4002df`, and the run reaches the first `ud2` at
`0x400580` in the state that `PanicPaths.bodyNounwindFmtCallReachesUd2` gives from `t` with flags that
`test %rax,%rax` leaves, ZF set; Kraken leaves some of the others unconstrained. -/
theorem bodyAllocNullReachesUd2 {e : Executable} (body : Body.BodyAt e) (panic : PanicAt e) (t : MachineData)
    (null : t.regs.rax = 0) (stack : (t.dmem.loadInt (t.regs.rsp.toBitVec - 24) 24).isSome) :
    Eventually (step1 e) (fun u => ∃ status : StatusFlags, status.zf = true ∧
      u = ⟨callPush (framePush (callPush { t with status } 0x4002e4)) 0x4006d9, 0x400580⟩) ⟨t, 0x400150⟩ :=
  nullCheckReachesUd2 body panic (i := 15) rfl rfl t null stack

/-- A null result of `__rust_alloc_zeroed` panics: as `bodyAllocNullReachesUd2`, from `0x400223`, where the call of
`__rust_alloc_zeroed` returns, through the `je` at `0x400226`. -/
theorem bodyZeroedNullReachesUd2 {e : Executable} (body : Body.BodyAt e) (panic : PanicAt e) (t : MachineData)
    (null : t.regs.rax = 0) (stack : (t.dmem.loadInt (t.regs.rsp.toBitVec - 24) 24).isSome) :
    Eventually (step1 e) (fun u => ∃ status : StatusFlags, status.zf = true ∧
      u = ⟨callPush (framePush (callPush { t with status } 0x4002e4)) 0x4006d9, 0x400580⟩) ⟨t, 0x400223⟩ :=
  nullCheckReachesUd2 body panic (i := 64) rfl rfl t null stack

end StackOffsetsX64.BodyCalls
