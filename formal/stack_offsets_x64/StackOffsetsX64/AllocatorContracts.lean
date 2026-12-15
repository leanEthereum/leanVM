module

public import StackOffsetsX64.Allocator
import StackOffsetsX64.MachineSteps

/-!
# The contract of `__rust_alloc_zeroed` for the body's requests

`StackOffsetsX64.Allocator` runs `__rust_alloc_zeroed` to its tail jump into `memset`, and `memset`'s qword path
to its return, apart. Here the two runs compose, for the requests that the body of `stack_offsets` makes: `8 * n`
bytes (`lea 0(,%rbx,8),%r12` at `0x40013b`) for `n` entries of eight bytes.

* `alignUp8Bounds`: the block that both allocators return, the cursor rounded up to 8, is aligned and lies in
  `[cursor, cursor + 8)`, so it starts at or above the cursor; `alignUp8Aligned`: a multiple of 8 rounds to
  itself.
* `rustAllocZeroedReturns`: `__rust_alloc_zeroed` returns, to the address at RSP, either the block at the rounded
  cursor, with `NEXT` the end of its `8 * count` bytes, those bytes zero and every byte outside the block and `NEXT`
  as before, or null with memory unchanged when the block would end above `0x78000000`. The state after the call is
  `RustAllocZeroedReturned`, which gives each byte of memory.
* `rustAllocZeroedPremisesSatisfiable`: one state meets every premise of `rustAllocZeroedReturns` together, with a
  block that fits.

The premises are explicit: the cursor in `NEXT`, the GOT slot of `memset`, the return address at RSP, the block's
bytes present, the block apart from `NEXT`, and the return slot apart from `NEXT` and from the block.
`__rust_alloc` needs no composition: its run, `rustAllocReturns`, already ends at its return, and `alignUp8Bounds`
applies to the block it returns.

Not proved here: who owns the block once returned (a statement in separation logic, from the cursor's ownership of
the arena), and the body's calls of the two allocators.
-/

@[expose] public section

namespace StackOffsetsX64.Allocator

open MachineSteps

/-- The cursor rounded up to 8 is a multiple of 8 and lies in `[cursor, cursor + 8)`. -/
theorem alignUp8Bounds (cursor : Nat) :
    alignUp8 cursor % 8 = 0 ∧ cursor ≤ alignUp8 cursor ∧ alignUp8 cursor < cursor + 8 := by
  unfold alignUp8
  omega

/-- A multiple of 8 is its own rounding up to 8. -/
theorem alignUp8Aligned {p : Nat} (aligned : p % 8 = 0) : alignUp8 p = p := by
  unfold alignUp8
  omega

/-- `ScratchFrame` is transitive: the registers outside the scratch set that two runs keep, their composition
keeps. -/
theorem ScratchFrame.trans {s t u : MachineData} (first : ScratchFrame s t) (second : ScratchFrame t u) :
    ScratchFrame s u := by
  unfold ScratchFrame at *
  rw [second]
  conv => lhs; rw [first]

/-- The bytes after `count` eight-byte stores of zero from `dst` (`fillWords`): zero in `[dst, dst + 8 * count)`,
when that range ends at or below `2 ^ 64`, and as before elsewhere. -/
private theorem fillWordsZeroGet (m : DataMem) (dst : BitVec 64) (count : Nat) (inRange : dst.toNat + 8 * count ≤ 2 ^ 64)
    (address : BitVec 64) :
    (fillWords m dst 0#64 count).get? address =
      if dst.toNat ≤ address.toNat ∧ address.toNat < dst.toNat + 8 * count then some 0 else m.get? address := by
  induction count with
  | zero =>
    simp only [fillWords]
    rw [ite_eq_right (by omega)]
  | succ k ih =>
    simp only [fillWords]
    rw [storeIntGet _ _ _ _ _ (by decide), ih (by omega)]
    have start : (dst + BitVec.ofNat 64 (8 * k)).toNat = dst.toNat + 8 * k := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have offset : (address - (dst + BitVec.ofNat 64 (8 * k))).toNat =
        (2 ^ 64 - (dst.toNat + 8 * k) + address.toNat) % 2 ^ 64 := by
      rw [BitVec.toNat_sub, start]
    have := address.isLt
    rw [offset]
    by_cases inside : (2 ^ 64 - (dst.toNat + 8 * k) + address.toNat) % 2 ^ 64 < 8
    · rw [ite_eq_left inside, ite_eq_left (by omega)]
      have zeros : ∀ i < 8, (Int.toBytes 8 (0#64).toInt)[i]? = some 0 := by decide
      exact zeros _ inside
    · rw [ite_eq_right inside]
      by_cases below : dst.toNat ≤ address.toNat ∧ address.toNat < dst.toNat + 8 * k
      · rw [ite_eq_left below, ite_eq_left (by omega)]
      · rw [ite_eq_right below, ite_eq_right (by omega)]

/-- `__rust_alloc_zeroed` has returned to `returnAddress`, from `s` with the cursor `cursor`, for a request of
`8 * count` bytes: RSP eight bytes up, only the scratch registers, the flags and memory changed (`ScratchFrame`),
and either, when the request rounded up from the cursor ends at or below `0x78000000`, RAX the rounded cursor, the
eight bytes of `NEXT` the end of the block, and memory that of `s` with `NEXT` set to that end and then each byte of
the block `[rounded cursor, end)` zero, or RAX zero and memory unchanged. -/
def RustAllocZeroedReturned (s : MachineData) (cursor count : Nat) (returnAddress : Int64) (t : MachineState) :
    Prop :=
  t.pc = returnAddress ∧ t.data.regs.rsp = s.regs.rsp + 8 ∧ ScratchFrame s t.data ∧
    if alignUp8 cursor + 8 * count ≤ 0x78000000 then
      t.data.regs.rax = .ofNat (alignUp8 cursor) ∧
        t.data.dmem.loadInt 0x405000#64 8 = some ((alignUp8 cursor + 8 * count : Nat) : Int) ∧
        ∀ a : BitVec 64, t.data.dmem.get? a =
          if alignUp8 cursor ≤ a.toNat ∧ a.toNat < alignUp8 cursor + 8 * count then some 0
          else (s.dmem.storeInt 0x405000#64 8 (alignUp8 cursor + 8 * count : Nat)).get? a
    else t.data.regs.rax = 0 ∧ t.data.dmem = s.dmem

/-- `__rust_alloc_zeroed` returns a zeroed block or null. For an executable that places `__rust_alloc_zeroed` and
`memset`, from a state `s` with the size `8 * count` in RDI, when the eight bytes of `NEXT` at `0x405000` hold a
nonzero `cursor` at most `0x78000000` (the runtime's cursor starts at `0x20000000`), `cursor` rounded up to 8 plus
the size is below `2 ^ 64` (`noWrap`: the function does not check it; Rust's `Layout` keeps the size at most
`isize::MAX`), and the eight bytes at RSP hold `returnAddress`; and, when the block fits below `0x78000000`, the
GOT slot at `0x404d10` holds `memset`'s address `0x400640`, each of the block's `count` qwords is present, the
block lies apart from the eight bytes of `NEXT`, and the return slot at RSP lies apart from `NEXT` and from the
block: running from `0x400590` eventually reaches
`RustAllocZeroedReturned`, that is `returnAddress` with RSP eight bytes up, and either RAX the rounded cursor, the
eight bytes of `NEXT` the end of the block, the block's bytes zero and every byte outside the block and `NEXT`
unchanged, or, when the block does not fit, RAX zero and memory unchanged. -/
theorem rustAllocZeroedReturns {e : Executable} (zeroed : RustAllocZeroedAt e) (memset : MemsetAt e)
    (s : MachineData) (cursor count : Nat) (size : s.regs.rdi.toNat = 8 * count)
    (nextSlot : s.dmem.loadInt 0x405000#64 8 = some (cursor : Int))
    (arena : 0 < cursor ∧ cursor ≤ 0x78000000)
    (noWrap : alignUp8 cursor + 8 * count < 2 ^ 64)
    (returnAddress : Int64)
    (returnSlot : s.dmem.loadInt s.regs.rsp.toBitVec 8 = some (returnAddress.toBitVec.toNat : Int))
    (gotSlot : alignUp8 cursor + 8 * count ≤ 0x78000000 →
      s.dmem.loadInt 0x404d10#64 8 = some ((0x400640 : Int64).toBitVec.toNat : Int))
    (blockPresent : alignUp8 cursor + 8 * count ≤ 0x78000000 →
      ∀ j < count, ∃ v, s.dmem.loadInt (BitVec.ofNat 64 (alignUp8 cursor + 8 * j)) 8 = some v)
    (nextApart : alignUp8 cursor + 8 * count ≤ 0x78000000 →
      alignUp8 cursor + 8 * count ≤ 0x405000 ∨ 0x405008 ≤ alignUp8 cursor)
    (slotApart : alignUp8 cursor + 8 * count ≤ 0x78000000 →
      s.regs.rsp.toNat + 8 ≤ 2 ^ 64 ∧ (s.regs.rsp.toNat + 8 ≤ 0x405000 ∨ 0x405008 ≤ s.regs.rsp.toNat) ∧
        (s.regs.rsp.toNat + 8 ≤ alignUp8 cursor ∨ alignUp8 cursor + 8 * count ≤ s.regs.rsp.toNat)) :
    Eventually (step1 e) (RustAllocZeroedReturned s cursor count returnAddress) ⟨s, 0x400590⟩ := by
  refine eventually_trans _ _ _ _ (rustAllocZeroedReachesMemsetOrReturnsNull zeroed s cursor nextSlot arena
    (by rw [size]; exact noWrap) (by rw [size]; exact gotSlot) returnAddress (fun _ => returnSlot)) ?_
  rintro ⟨t, pc⟩ ⟨frame, left⟩
  rw [size] at left
  by_cases fits : alignUp8 cursor + 8 * count ≤ 0x78000000
  · rw [ite_eq_left fits] at left
    obtain ⟨rfl, rdi, rsi, rdx, rsp, dmem⟩ := left
    obtain ⟨aligned, -, -⟩ := alignUp8Bounds cursor
    obtain ⟨slotEnd, slotNext, blockApart⟩ := slotApart fits
    have block : t.regs.rdi.toNat = alignUp8 cursor := by
      rw [rdi, UInt64.toNat_ofNat']
      omega
    have qword : ∀ j, t.regs.rdi.toBitVec + BitVec.ofNat 64 (8 * j) = BitVec.ofNat 64 (alignUp8 cursor + 8 * j) :=
      fun j => by rw [rdi, UInt64.toBitVec_ofNat', BitVec.ofNat_add]
    have stored : t.dmem.loadInt t.regs.rsp.toBitVec 8 = some (returnAddress.toBitVec.toNat : Int) := by
      rw [dmem, rsp, storeKeepsLoad _ _ _ _ (by simp only [BitVec.toNat_ofNat, UInt64.toNat_toBitVec]; omega),
        returnSlot]
    refine eventually_weaken _ _ _ _ (fun u returned => ?_) (memsetFills memset t count (by omega)
      (by rw [rdx, size]) (by omega) (fun j hj => ?_) returnAddress stored (fun k hk => by rw [block, rsp]; omega))
    · obtain ⟨pcAt, rspAt, raxAt, memoryAt, frameAt⟩ := returned
      refine ⟨pcAt, by rw [rspAt, rsp], frame.trans frameAt, ?_⟩
      rw [ite_eq_left fits]
      have word : BitVec.replicate 8 (t.regs.rsi.toBitVec.setWidth 8) = 0#64 := by rw [rsi]; decide
      have bytes : ∀ a : BitVec 64, u.data.dmem.get? a =
          if alignUp8 cursor ≤ a.toNat ∧ a.toNat < alignUp8 cursor + 8 * count then some 0
          else (s.dmem.storeInt 0x405000#64 8 (alignUp8 cursor + 8 * count : Nat)).get? a := fun a => by
        rw [memoryAt, word, fillWordsZeroGet _ _ _ (by rw [UInt64.toNat_toBitVec, block]; omega),
          UInt64.toNat_toBitVec, block, dmem]
      refine ⟨by rw [raxAt, rdi], ?_, bytes⟩
      have outside := nextApart fits
      rw [loadInt_congr (m' := s.dmem.storeInt 0x405000#64 8 (alignUp8 cursor + 8 * count : Nat)) fun i hi => by
        rw [bytes, ite_eq_right (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)],
        loadStoreNat _ _ _ (by omega)]
    · obtain ⟨v, present⟩ := blockPresent fits j hj
      refine Option.isSome_iff_exists.mp (loadInt_isSome.mpr fun i hi => ?_)
      rw [dmem, qword]
      exact storeKeepsPresent (loadInt_isSome.mp (by rw [present]; rfl) i hi) _ _ _
  · rw [ite_eq_right fits] at left
    obtain ⟨rfl, rax, rsp, dmem⟩ := left
    exact .done _ ⟨rfl, rsp, frame, by rw [ite_eq_right fits]; exact ⟨rax, dmem⟩⟩

/-- The premises of `rustAllocZeroedReturns` hold together: for `allocatorText`, the state with RDI 8 (one qword),
RSP `0x10010ff8` and `witnessMemory`, the cursor `0x20000000` (the runtime's `HEAP_START`) and the return address
`0x400449` meet every premise, with a block that fits. -/
theorem rustAllocZeroedPremisesSatisfiable :
    ∃ (e : Executable) (s : MachineData) (cursor count : Nat) (returnAddress : Int64),
      (RustAllocZeroedAt e ∧ MemsetAt e) ∧ s.regs.rdi.toNat = 8 * count ∧
      s.dmem.loadInt 0x405000#64 8 = some (cursor : Int) ∧ (0 < cursor ∧ cursor ≤ 0x78000000) ∧
      alignUp8 cursor + 8 * count < 2 ^ 64 ∧
      s.dmem.loadInt s.regs.rsp.toBitVec 8 = some (returnAddress.toBitVec.toNat : Int) ∧
      (alignUp8 cursor + 8 * count ≤ 0x78000000 →
        s.dmem.loadInt 0x404d10#64 8 = some ((0x400640 : Int64).toBitVec.toNat : Int)) ∧
      (alignUp8 cursor + 8 * count ≤ 0x78000000 →
        ∀ j < count, ∃ v, s.dmem.loadInt (BitVec.ofNat 64 (alignUp8 cursor + 8 * j)) 8 = some v) ∧
      (alignUp8 cursor + 8 * count ≤ 0x78000000 →
        alignUp8 cursor + 8 * count ≤ 0x405000 ∨ 0x405008 ≤ alignUp8 cursor) ∧
      (alignUp8 cursor + 8 * count ≤ 0x78000000 →
        s.regs.rsp.toNat + 8 ≤ 2 ^ 64 ∧ (s.regs.rsp.toNat + 8 ≤ 0x405000 ∨ 0x405008 ≤ s.regs.rsp.toNat) ∧
          (s.regs.rsp.toNat + 8 ≤ alignUp8 cursor ∨ alignUp8 cursor + 8 * count ≤ s.regs.rsp.toNat)) ∧
      alignUp8 cursor + 8 * count ≤ 0x78000000 := by
  obtain ⟨next, stack, got, qword⟩ := witnessMemoryLoads
  refine ⟨allocatorText, { regs := { rdi := 8, rsp := 0x10010ff8 }, dmem := witnessMemory }, 0x20000000, 1,
    0x400449, ⟨allocatorTextAt.2.2.1, allocatorTextAt.2.2.2⟩, by decide, next, by decide, by decide, stack,
    fun _ => got, fun _ j hj => ?_, fun _ => by decide, fun _ => by decide, by decide⟩
  obtain rfl : j = 0 := by omega
  exact ⟨0, qword⟩

end StackOffsetsX64.Allocator
