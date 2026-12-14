module

public import Kraken.X64.OmniSemantics
public import StackOffsetsX64.TextLookup
import all Kraken.Mem

/-!
# Steps of instruction forms and facts about memory

Lemmas about the steps of instruction forms and about memory, for the runs of this project's modules. Helpers that
only this module uses are private.

* Register views: `get_low64`, `get_low32` and the private `get_low8` read a 64-, 32- or 8-bit view of a register,
  and `set_low64`, `set_low32`, `set_low8` write one, in terms of `Reg64s.get64` and `Reg64s.set64`. The `set`
  lemmas hold by `rfl`, so `simp` uses them without leaving them in the proof terms.
* Flags: `borrows` and the private `differenceZero` and `isZero` give the carry and zero flags that Kraken computes
  as decisions about the operands, and the private `flagIff` turns such a flag equation into an equivalence.
* Steps: for one instruction form each, a lemma of the shape `step1 e ⟨s, pc⟩ P` from `P` at the state after the
  instruction, for any executable that executes that instruction at `pc` (`TextLookup.Executes`). A lemma whose
  instruction writes the status flags takes `P` for every value of the flags, with the flags that the run reads
  given as equivalences (`testSelf64Step`, `cmp64RRStep`, `cmp64RIStep`, `or8RRStep`, `shrImm64Step`,
  `testImm8Step`, `decStep`). A lemma whose instruction reads or writes memory, `call` and `ret` included, takes the
  bytes it touches as a premise: Kraken requires them present. The forms with a computed address
  (`storeScaledStep`, `storeDispStep`, `loadIndexStep`, `loadByteScaledStep`) take the address that Kraken computes
  from the signed values of the registers, which `scaledAddress` turns into the unsigned sum modulo `2 ^ 64`.
* Runs: `stepThen` continues a run after one step, and `forgetStatus` takes a run for every value of the flags to
  the flags at hand.
* Memory: `storeIntGet` gives each byte after a store, `storeKeepsByte`, `storeKeepsLoad` and `storeKeepsPresent` what
  an eight-byte store leaves alone, `loadStoreSame` and `loadStoreNat` the load of the bytes just stored,
  `loadInt_congr` that a load depends only on the bytes it reads, `loadUnionAt` the load of the bytes of a list
  placed over a memory, `loadInt_isSome` when a load returns a value (through the private `mapM_isSome`),
  `toIntSmall` the signed value of a word below `2 ^ 63`, `keepByte`, `zeroByte` and `loadStoreWord` what an
  eight-byte store leaves or writes, `restored` a register word read back from its unsigned value, `loadWordLowByte`
  the low byte of a word, `outsideRange` and `insideRange` whether an address lies among the bytes of a range modulo
  `2 ^ 64`, `presentWithin` and `storeKeepsLoadSome` when a load returns a value, and `storedPresent` that a store
  makes its bytes present.
* Tactics: `address_bound` discharges a bound on the address of a byte of a load; `row_step` and `body_step` step a
  row of a `TextLookup.RowsAt` placement and unfold its directive; `mem_present` and `mem_load` discharge the absent
  case of a store or a load; and `keep_loads` rewrites loads through stores apart from them.
-/

@[expose] public section

namespace StackOffsetsX64.MachineSteps

open TextLookup (Executes)

/-! ## Register views -/

/-- The 64-bit view of a register is the register. -/
theorem get_low64 (regs : Reg64s) (r : Reg64) : regs.get (.low r .W64) = regs.get64 r := by
  simp [Reg64s.get, Reg.base, Reg.offset, BitVec.take, BitVec.drop, Width.bits]

/-- The 32-bit view of a register is its low 32 bits. -/
theorem get_low32 (regs : Reg64s) (r : Reg64) :
    regs.get (.low r .W32) = (regs.get64 r).setWidth 32 := by
  simp only [Reg64s.get, Reg.base, Reg.offset, BitVec.take, BitVec.drop, Width.bits]
  ext i hi
  simp

/-- The 8-bit view of a register is its low byte. -/
private theorem get_low8 (regs : Reg64s) (r : Reg64) :
    regs.get (.low r .W8) = (regs.get64 r).setWidth 8 := by
  simp only [Reg64s.get, Reg.base, Reg.offset, BitVec.take, BitVec.drop, Width.bits]
  ext i hi
  simp

/-- A write to the 64-bit view of a register writes the register. -/
theorem set_low64 (regs : Reg64s) (r : Reg64) (v : BitVec 64) :
    regs.set (.low r .W64) v = regs.set64 r v := rfl

/-- A write to the 32-bit view of a register writes the value zero-extended to 64 bits. -/
theorem set_low32 (regs : Reg64s) (r : Reg64) (v : BitVec 32) :
    regs.set (.low r .W32) v = regs.set64 r (v.setWidth 64) := rfl

/-- A write to the 8-bit view of a register replaces its low byte. -/
theorem set_low8 (regs : Reg64s) (r : Reg64) (v : BitVec 8) :
    regs.set (.low r .W8) v = regs.set64 r ((regs.get64 r).replaceLow v) := rfl

/-! ## Flags -/

/-- The borrow of `a - b`, as Kraken's carry flag computes it, is `a < b` unsigned. -/
theorem borrows (a b : BitVec 64) :
    ((a - b).unsigned != a.unsigned - b.unsigned) = decide (a.toNat < b.toNat) := by
  have aBound := a.isLt
  have bBound := b.isLt
  by_cases lt : a.toNat < b.toNat <;> simp [lt, BitVec.unsigned] <;> omega

/-- `a - b` is zero exactly when `a = b`. -/
private theorem differenceZero (a b : BitVec 64) : (a - b == BitVec.zero 64) = decide (a = b) := by
  by_cases eq : a = b
  · simp [eq]
  · have : a - b ≠ 0#64 := by bv_omega
    simp [eq, this, BitVec.zero_eq]

/-- The zero test of a word, as a decision. -/
private theorem isZero (x : BitVec 64) : (x == 0#64) = decide (x = 0#64) := by
  by_cases zero : x = 0#64 <;> simp [zero]

/-- A flag that is the decision of `P` is set exactly when `P` holds. -/
private theorem flagIff {b : Bool} {P : Prop} [Decidable P] (h : b = decide P) : b = true ↔ P := by
  rw [h]
  exact decide_eq_true_iff

/-! ## Steps of the instruction forms -/

/-- Unfolds one instruction's interpretation down to its effects. -/
local macro "interpret" : tactic => `(tactic| simp only [Directives.interp, Directive.interp, Instr.interp,
  Operation.interp, Operand.interp, RegOrMem.interp, RelRegOrMem.interp, AddrExpr.interp, ConstExpr.interp!,
  MachineData.load, MachineData.store, MachineData.set, MachineData.setReg, get_low64, get_low32, get_low8,
  set_low64, set_low32, set_low8, Kraken.Effects.All, Kraken.Effects.All_require_read_access,
  Kraken.Effects.All_require_write_access, Width.bits, Width.bytes])

/-- `interpret`, then the address that a memory operand computes, as the signed sum of its parts. -/
local macro "interpret_address" : tactic => `(tactic| (interpret; try simp only [BitVec.toAddressSize, BitVec.signed,
  BitVec.take, AddressSize.address_size, BitVec.extractLsb'_eq_self, BitVec.zeroExtend_eq_setWidth,
  BitVec.setWidth_eq]))

/-- Reduces a base-plus-index address with scale one and displacement zero to the sum of the registers. -/
local macro "addressing" : tactic => `(tactic| simp only [BitVec.toAddressSize, BitVec.signed, BitVec.take,
  AddressSize.address_size, Width.bits, BitVec.extractLsb'_eq_self, Int.cast_ofNat_Int, Int.mul_one,
  BitVec.ofInt_add, BitVec.ofInt_toInt, show Int64.toInt 0 = 0 by decide, show BitVec.ofInt 64 0 = 0#64 by decide,
  BitVec.add_zero, BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq])

section Forms

variable {e : Executable} {pc : Int64} {n : Nat}

/-- The step of `mov %r,%d` on 64-bit registers. -/
theorem movRR64Step {d r : Reg64}
    (h : Executes e pc ⟨.instr (.regular .W64 .W64 (.mov (.reg (.low d .W64)) (.regOrMem (.reg (.low r .W64))))), n⟩)
    (s : MachineData) (P : MachineState → Prop)
    (post : P ⟨{ s with regs := s.regs.set64 d (s.regs.get64 r) }, pc + .ofNat n⟩) : step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret; exact post

/-- The step of `mov %r,%d` on 32-bit registers: the low 32 bits of `r`, zero-extended, into `d`. -/
theorem movRR32Step {d r : Reg64}
    (h : Executes e pc ⟨.instr (.regular .W64 .W32 (.mov (.reg (.low d .W32)) (.regOrMem (.reg (.low r .W32))))), n⟩)
    (s : MachineData) (P : MachineState → Prop)
    (post : P ⟨{ s with regs := s.regs.set64 d (((s.regs.get64 r).setWidth 32).setWidth 64) }, pc + .ofNat n⟩) :
    step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret; exact post

/-- The step of `xor %r,%r` on a 32-bit register: the register zero, the flags any value. -/
theorem xorSelf32Step {r : Reg64}
    (h : Executes e pc ⟨.instr (.regular .W64 .W32 (.xor (.reg (.low r .W32)) (.regOrMem (.reg (.low r .W32))))), n⟩)
    (s : MachineData) (P : MachineState → Prop)
    (post : ∀ status : StatusFlags, P ⟨{ s with regs := s.regs.set64 r 0, status }, pc + .ofNat n⟩) :
    step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret; intro af; simpa using post _

/-- The step of a 64-bit load `mov disp(%rip),%d` from the address `a` that the displacement gives, when the
eight bytes at `a` hold `v`. -/
theorem loadRipStep {d : Reg64} {disp : Int64} {a : BitVec 64} {v : Int}
    (h : Executes e pc ⟨.instr (.regular .W64 .W64
      (.mov (.reg (.low d .W64)) (.regOrMem (.mem ⟨some .rip, none, .int64 disp⟩)))), n⟩)
    (address : BitVec.ofInt 64 ((pc + .ofNat n).toInt + 0 + disp.toInt) = a)
    (s : MachineData) (slot : s.dmem.loadInt a 8 = some v) (P : MachineState → Prop)
    (post : P ⟨{ s with regs := s.regs.set64 d (BitVec.ofInt 64 v) }, pc + .ofNat n⟩) : step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret; simp only [BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq, address, slot]; exact post

/-- The step of a 64-bit store `mov %r,disp(%rip)` to the address `a` that the displacement gives, when the
eight bytes at `a` are present. -/
theorem storeRipStep {r : Reg64} {disp : Int64} {a : BitVec 64} {old : Int}
    (h : Executes e pc ⟨.instr (.regular .W64 .W64
      (.mov (.mem ⟨some .rip, none, .int64 disp⟩) (.regOrMem (.reg (.low r .W64))))), n⟩)
    (address : BitVec.ofInt 64 ((pc + .ofNat n).toInt + 0 + disp.toInt) = a)
    (s : MachineData) (slot : s.dmem.loadInt a 8 = some old) (P : MachineState → Prop)
    (post : P ⟨{ s with dmem := s.dmem.storeInt a 8 (s.regs.get64 r).toInt }, pc + .ofNat n⟩) :
    step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret; simp only [BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq, address, slot]; exact post

/-- The step of a conditional jump `jcc` to the label `name`, bound to `target`: `target` when the condition
holds, the next row otherwise. -/
theorem jccStep {aw w : Width} {cc : CondCode} {name : Label} {target : Int64}
    (h : Executes e pc ⟨.instr (.regular aw w (.jcc cc name)), n⟩) (label : e.labels.label? name = some target)
    (s : MachineData) (P : MachineState → Prop)
    (post : P ⟨s, bif cc.interp s.status then target else pc + .ofNat n⟩) : step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret
  rw [@Kraken.Labels.label!_of_label? e.labels _ _ label]
  revert post; cases cc.interp s.status <;> exact id

/-- The step of `sub %r,%d` on 64-bit registers, the flags any value. -/
theorem sub64RRStep {d r : Reg64}
    (h : Executes e pc ⟨.instr (.regular .W64 .W64 (.sub (.reg (.low d .W64)) (.regOrMem (.reg (.low r .W64))))), n⟩)
    (s : MachineData) (P : MachineState → Prop)
    (post : ∀ status : StatusFlags,
      P ⟨{ s with regs := s.regs.set64 d (s.regs.get64 d - s.regs.get64 r), status }, pc + .ofNat n⟩) :
    step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret; exact post _

/-- The step of `add %r,%d` on 64-bit registers, the flags any value. -/
theorem add64RRStep {d r : Reg64}
    (h : Executes e pc ⟨.instr (.regular .W64 .W64 (.add (.reg (.low d .W64)) (.regOrMem (.reg (.low r .W64))))), n⟩)
    (s : MachineData) (P : MachineState → Prop)
    (post : ∀ status : StatusFlags,
      P ⟨{ s with regs := s.regs.set64 d (s.regs.get64 r + s.regs.get64 d), status }, pc + .ofNat n⟩) :
    step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret; exact post _

/-- The step of `add $k,%d` on a 64-bit register, the flags any value. -/
theorem addImm64Step {d : Reg64} {k : Int64}
    (h : Executes e pc ⟨.instr (.regular .W64 .W64 (.add (.reg (.low d .W64)) (.imm (.int64 k)))), n⟩)
    (s : MachineData) (P : MachineState → Prop)
    (post : ∀ status : StatusFlags,
      P ⟨{ s with regs := s.regs.set64 d (k.toBitVec + s.regs.get64 d), status }, pc + .ofNat n⟩) :
    step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret; simpa using post _

/-- The step of `test %r,%r` on a 64-bit register: the zero flag set exactly when the register is zero. -/
theorem testSelf64Step {r : Reg64}
    (h : Executes e pc ⟨.instr (.regular .W64 .W64 (.test (.reg (.low r .W64)) (.regOrMem (.reg (.low r .W64))))), n⟩)
    (s : MachineData) (P : MachineState → Prop)
    (post : ∀ status : StatusFlags, (status.zf = true ↔ s.regs.get64 r = 0) →
      P ⟨{ s with status }, pc + .ofNat n⟩) :
    step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret; intro af
  exact post _ (flagIff (by simp only [StatusFlags.from_result, BitVec.and_self, BitVec.zero_eq, isZero]; rfl))

/-- The step of `cmovcc %r,%d` on 64-bit registers: `r` into `d` when the condition holds. -/
theorem cmovStep {cc : CondCode} {d r : Reg64}
    (h : Executes e pc ⟨.instr (.regular .W64 .W64 (.cmovcc cc (.low d .W64) (.reg (.low r .W64)))), n⟩)
    (s : MachineData) (P : MachineState → Prop)
    (post : P ⟨{ s with
      regs := s.regs.set64 d (bif cc.interp s.status then s.regs.get64 r else s.regs.get64 d) }, pc + .ofNat n⟩) :
    step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret; revert post; cases cc.interp s.status <;> exact id

/-- The step of `cmp %b,%a` on 64-bit registers: the carry flag set exactly when `a < b` unsigned, the zero flag
exactly when `a = b`. -/
theorem cmp64RRStep {a b : Reg64}
    (h : Executes e pc ⟨.instr (.regular .W64 .W64 (.cmp (.reg (.low a .W64)) (.regOrMem (.reg (.low b .W64))))), n⟩)
    (s : MachineData) (P : MachineState → Prop)
    (post : ∀ status : StatusFlags,
      (status.cf = true ↔ (s.regs.get64 a).toNat < (s.regs.get64 b).toNat) →
      (status.zf = true ↔ s.regs.get64 a = s.regs.get64 b) → P ⟨{ s with status }, pc + .ofNat n⟩) :
    step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret
  exact post _ (flagIff (borrows _ _)) (flagIff (by simp only [StatusFlags.from_result, differenceZero]))

/-- The step of `cmp $k,%a` on a 64-bit register: the carry flag set exactly when `a < k` unsigned, the zero flag
exactly when `a = k`. -/
theorem cmp64RIStep {a : Reg64} {k : Int64}
    (h : Executes e pc ⟨.instr (.regular .W64 .W64 (.cmp (.reg (.low a .W64)) (.imm (.int64 k)))), n⟩)
    (s : MachineData) (P : MachineState → Prop)
    (post : ∀ status : StatusFlags,
      (status.cf = true ↔ (s.regs.get64 a).toNat < k.toBitVec.toNat) →
      (status.zf = true ↔ s.regs.get64 a = k.toBitVec) → P ⟨{ s with status }, pc + .ofNat n⟩) :
    step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret
  refine post _ (flagIff ?_) (flagIff ?_)
  · simp only [StatusFlags.from_result, Int64.toBitVec, BitVec.truncate, BitVec.setWidth_eq]
    exact borrows _ _
  · simp only [StatusFlags.from_result, differenceZero, BitVec.truncate_eq_setWidth, BitVec.setWidth_eq]

/-- The step of `setcc %r` on an 8-bit register: the low byte of `r` one when the condition holds, else zero. -/
theorem setccStep {cc : CondCode} {r : Reg64}
    (h : Executes e pc ⟨.instr (.regular .W64 .W8 (.setcc cc (.reg (.low r .W8)))), n⟩)
    (s : MachineData) (P : MachineState → Prop)
    (post : P ⟨{ s with
      regs := s.regs.set64 r ((s.regs.get64 r).replaceLow (BitVec.ofNat 8 (cc.interp s.status).toNat)) },
      pc + .ofNat n⟩) :
    step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret; exact post

/-- The step of `or %r,%d` on 8-bit registers: the zero flag set exactly when the result is zero. -/
theorem or8RRStep {d r : Reg64}
    (h : Executes e pc ⟨.instr (.regular .W64 .W8 (.or (.reg (.low d .W8)) (.regOrMem (.reg (.low r .W8))))), n⟩)
    (s : MachineData) (P : MachineState → Prop)
    (post : ∀ status : StatusFlags,
      (status.zf = true ↔ (s.regs.get64 d).setWidth 8 ||| (s.regs.get64 r).setWidth 8 = 0) →
      P ⟨{ s with regs := s.regs.set64 d ((s.regs.get64 d).replaceLow
        ((s.regs.get64 d).setWidth 8 ||| (s.regs.get64 r).setWidth 8)), status }, pc + .ofNat n⟩) :
    step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret; intro af
  exact post _ (flagIff (by simp only [StatusFlags.from_result, Bool.beq_eq_decide_eq]; rfl))

/-- The step of `ret`, when the eight bytes at RSP hold the return address `ra`: RSP eight up, at `ra`. -/
theorem retStep {ra : Int64}
    (h : Executes e pc ⟨.instr (.regular .W64 .W64 .ret), n⟩)
    (s : MachineData) (slot : s.dmem.loadInt s.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int))
    (P : MachineState → Prop)
    (post : P ⟨{ s with regs := { s.regs with rsp := s.regs.rsp + 8 } }, ra⟩) : step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret
  simp only [Reg64s.get64, slot]
  simpa [Kraken.Effects.All, Reg64s.set64] using post

/-- The step of `call` to the numeric displacement `rel`, when the eight bytes below RSP are present: the return
address `pc + n`, the next row's, stored at RSP - 8, RSP lowered by 8, at `pc + n + rel`. -/
theorem callRelStep {rel : Int64} {old : Int}
    (h : Executes e pc ⟨.instr (.regular .W64 .W64 (.call (.rel (.int64 rel)))), n⟩)
    (s : MachineData) (slot : s.dmem.loadInt (s.regs.rsp.toBitVec - 8) 8 = some old) (P : MachineState → Prop)
    (post : P ⟨{ s with
      regs := { s.regs with rsp := s.regs.rsp - 8 }
      dmem := s.dmem.storeInt (s.regs.rsp.toBitVec - 8) 8 (pc + .ofNat n).toBitVec.toInt }, pc + .ofNat n + rel⟩) :
    step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret
  have rsp : s.regs.get64 .rsp - Width.W64.bytesv = s.regs.rsp.toBitVec - 8 := rfl
  simp only [rsp, slot]
  exact post

/-- The step of `shr $k,%d` on a 64-bit register, for a count of 32: the zero flag set exactly when the result is
zero. -/
theorem shrImm64Step {d : Reg64} {k : Int64}
    (h : Executes e pc ⟨.instr (.regular .W64 .W64 (.shr (.reg (.low d .W64)) (.imm8 (.int64 k)))), n⟩)
    (count : (k.toBitVec.take 8).toNat &&& 63 = 32) (s : MachineData) (P : MachineState → Prop)
    (post : ∀ status : StatusFlags, (status.zf = true ↔ (s.regs.get64 d).toNat / 2 ^ 32 = 0) →
      P ⟨{ s with regs := s.regs.set64 d (s.regs.get64 d >>> 32), status }, pc + .ofNat n⟩) :
    step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret
  simp only [ShiftCountExpr.interpMasked, ShiftCountExpr.interp, ConstExpr.interp!, count]
  intro af of
  refine post _ (flagIff ?_)
  simp only [StatusFlags.from_result, Bool.beq_eq_decide_eq, BitVec.zero_eq]
  rw [decide_eq_decide, show BitVec.ushiftRight (s.regs.get64 d) 32 = s.regs.get64 d >>> 32 from rfl,
    ← BitVec.toNat_inj, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  simp

/-- The step of `and $k,%d` on a 32-bit register, the flags any value. -/
theorem andImm32Step {d : Reg64} {k : Int64}
    (h : Executes e pc ⟨.instr (.regular .W64 .W32 (.and (.reg (.low d .W32)) (.imm (.int64 k)))), n⟩)
    (s : MachineData) (P : MachineState → Prop)
    (post : ∀ status : StatusFlags,
      P ⟨{ s with
        regs := s.regs.set64 d (((s.regs.get64 d).setWidth 32 &&& k.toBitVec.truncate 32).setWidth 64)
        status }, pc + .ofNat n⟩) :
    step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret; intro af; exact post _

/-- The step of `mov $k,%d` on a 32-bit register: the low 32 bits of `k`, zero-extended. -/
theorem movImm32Step {d : Reg64} {k : Int64}
    (h : Executes e pc ⟨.instr (.regular .W64 .W32 (.mov (.reg (.low d .W32)) (.imm (.int64 k)))), n⟩)
    (s : MachineData) (P : MachineState → Prop)
    (post : P ⟨{ s with regs := s.regs.set64 d ((k.toBitVec.truncate 32).setWidth 64) }, pc + .ofNat n⟩) :
    step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret; exact post

/-- The step of `mov $k,%d` on a 64-bit register. -/
theorem movImm64Step {d : Reg64} {k : Int64}
    (h : Executes e pc ⟨.instr (.regular .W64 .W64 (.mov (.reg (.low d .W64)) (.imm (.int64 k)))), n⟩)
    (s : MachineData) (P : MachineState → Prop)
    (post : P ⟨{ s with regs := s.regs.set64 d k.toBitVec }, pc + .ofNat n⟩) :
    step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret; simpa using post

/-- The step of `lea (%b,%i,1),%d`: the sum of `b` and `i` into `d`. -/
theorem leaIndexStep {d b i : Reg64}
    (h : Executes e pc ⟨.instr (.regular .W64 .W64
      (.lea (.low d .W64) ⟨some (.reg b), some ⟨i, .W8⟩, .int64 0⟩)), n⟩)
    (s : MachineData) (P : MachineState → Prop)
    (post : P ⟨{ s with regs := s.regs.set64 d (s.regs.get64 b + s.regs.get64 i) }, pc + .ofNat n⟩) :
    step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret
  addressing
  exact post

/-- The step of `jmp *disp(%rip)` through the slot `a` that the displacement gives, when the eight bytes at `a`
hold `target`. -/
theorem jmpRipStep {disp : Int64} {a : BitVec 64} {target : Int64}
    (h : Executes e pc ⟨.instr (.regular .W64 .W64 (.jmp (.mem ⟨some .rip, none, .int64 disp⟩))), n⟩)
    (address : BitVec.ofInt 64 ((pc + .ofNat n).toInt + 0 + disp.toInt) = a)
    (s : MachineData) (slot : s.dmem.loadInt a 8 = some (target.toBitVec.toNat : Int)) (P : MachineState → Prop)
    (post : P ⟨s, target⟩) : step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret; simp only [BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq, address, slot]
  simpa [Kraken.Effects.All] using post

/-- The step of `or %r,%d` on 32-bit registers, the flags any value. -/
theorem orRR32Step {d r : Reg64}
    (h : Executes e pc ⟨.instr (.regular .W64 .W32 (.or (.reg (.low d .W32)) (.regOrMem (.reg (.low r .W32))))), n⟩)
    (s : MachineData) (P : MachineState → Prop)
    (post : ∀ status : StatusFlags,
      P ⟨{ s with
        regs := s.regs.set64 d (((s.regs.get64 d).setWidth 32 ||| (s.regs.get64 r).setWidth 32).setWidth 64)
        status }, pc + .ofNat n⟩) :
    step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret; intro af; exact post _

/-- The step of `test $k,%r` on an 8-bit register: the zero flag set exactly when the low byte of `r` and `k` have
no bit in common. -/
theorem testImm8Step {r : Reg64} {k : Int64}
    (h : Executes e pc ⟨.instr (.regular .W64 .W8 (.test (.reg (.low r .W8)) (.imm (.int64 k)))), n⟩)
    (s : MachineData) (P : MachineState → Prop)
    (post : ∀ status : StatusFlags,
      (status.zf = true ↔ (s.regs.get64 r).setWidth 8 &&& k.toBitVec.truncate 8 = 0) →
      P ⟨{ s with status }, pc + .ofNat n⟩) :
    step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret; intro af
  exact post _ (flagIff (by simp only [StatusFlags.from_result, Bool.beq_eq_decide_eq]; rfl))

/-- The step of `movzbl %r,%d`: the low byte of `r`, zero-extended, into `d`. -/
theorem movzx8Step {d r : Reg64}
    (h : Executes e pc ⟨.instr (.regular .W64 .W32 (.movzx (.reg (.low d .W32)) (.reg (.low r .W8)))), n⟩)
    (s : MachineData) (P : MachineState → Prop)
    (post : P ⟨{ s with regs := s.regs.set64 d ((((s.regs.get64 r).setWidth 8).setWidth 32).setWidth 64) },
      pc + .ofNat n⟩) :
    step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret; exact post

/-- The step of `imul %r,%d` on 64-bit registers, the flags any value. -/
theorem imul64RRStep {d r : Reg64}
    (h : Executes e pc
      ⟨.instr (.regular .W64 .W64 (.imul none (.reg (.low d .W64)) (.regOrMem (.reg (.low r .W64))))), n⟩)
    (s : MachineData) (P : MachineState → Prop)
    (post : ∀ status : StatusFlags,
      P ⟨{ s with regs := s.regs.set64 d (s.regs.get64 d * s.regs.get64 r), status }, pc + .ofNat n⟩) :
    step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret; intro sf zf af pf; exact post _

/-- The step of `nop`. -/
theorem nopStep {k : Nat}
    (h : Executes e pc ⟨.instr (.regular .W64 .W64 (.nop k)), n⟩)
    (s : MachineData) (P : MachineState → Prop) (post : P ⟨s, pc + .ofNat n⟩) : step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret; exact post

/-- The step of a 64-bit store `mov %r,(%b,%i,1)`, when the eight bytes at `b + i` are present. -/
theorem storeIndex64Step {r b i : Reg64} {old : Int}
    (h : Executes e pc ⟨.instr (.regular .W64 .W64
      (.mov (.mem ⟨some (.reg b), some ⟨i, .W8⟩, .int64 0⟩) (.regOrMem (.reg (.low r .W64))))), n⟩)
    (s : MachineData) (slot : s.dmem.loadInt (s.regs.get64 b + s.regs.get64 i) 8 = some old)
    (P : MachineState → Prop)
    (post : P ⟨{ s with dmem := s.dmem.storeInt (s.regs.get64 b + s.regs.get64 i) 8 (s.regs.get64 r).toInt },
      pc + .ofNat n⟩) :
    step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret; addressing
  simp only [slot]
  exact post

/-- The address `b + scale i + k` that Kraken computes from signed values is the unsigned sum modulo `2 ^ 64`. -/
theorem scaledAddress (b i : BitVec 64) (scale k : Nat) (disp : Int64) (small : disp.toInt = k) :
    BitVec.ofInt 64 (b.toInt + i.toInt * (scale : Int) + disp.toInt) =
      BitVec.ofNat 64 (b.toNat + scale * i.toNat + k) := by
  rw [small, BitVec.ofInt_add, BitVec.ofInt_add, BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt,
    BitVec.ofInt_natCast, BitVec.ofInt_natCast, BitVec.ofNat_add, BitVec.ofNat_add, BitVec.ofNat_mul,
    BitVec.ofNat_toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.setWidth_eq, BitVec.mul_comm]

/-- The step of a 64-bit store `mov %r,disp(%b,%i,8)` to the address `a` that it computes, when the eight bytes at
`a` are present. -/
theorem storeScaledStep {r b i : Reg64} {disp : Int64} {a : BitVec 64} {old : Int}
    (h : Executes e pc ⟨.instr (.regular .W64 .W64
      (.mov (.mem ⟨some (.reg b), some ⟨i, .W64⟩, .int64 disp⟩) (.regOrMem (.reg (.low r .W64))))), n⟩)
    (s : MachineData)
    (address : BitVec.ofInt 64 ((s.regs.get64 b).toInt + (s.regs.get64 i).toInt * ((8 : Nat) : Int) + disp.toInt) = a)
    (slot : s.dmem.loadInt a 8 = some old) (P : MachineState → Prop)
    (post : P ⟨{ s with dmem := s.dmem.storeInt a 8 (s.regs.get64 r).toInt }, pc + .ofNat n⟩) :
    step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret_address; simp only [address, slot]; exact post

/-- The step of a 64-bit store `mov %r,disp(%b)` to the address `a` that it computes, when the eight bytes at `a` are
present. -/
theorem storeDispStep {r b : Reg64} {disp : Int64} {a : BitVec 64} {old : Int}
    (h : Executes e pc ⟨.instr (.regular .W64 .W64
      (.mov (.mem ⟨some (.reg b), none, .int64 disp⟩) (.regOrMem (.reg (.low r .W64))))), n⟩)
    (s : MachineData) (address : BitVec.ofInt 64 ((s.regs.get64 b).toInt + 0 + disp.toInt) = a)
    (slot : s.dmem.loadInt a 8 = some old) (P : MachineState → Prop)
    (post : P ⟨{ s with dmem := s.dmem.storeInt a 8 (s.regs.get64 r).toInt }, pc + .ofNat n⟩) :
    step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret_address; simp only [address, slot]; exact post

/-- The step of `and %r,%d` on 64-bit registers, the flags any value. -/
theorem and64RRStep {d r : Reg64}
    (h : Executes e pc
      ⟨.instr (.regular .W64 .W64 (.and (.reg (.low d .W64)) (.regOrMem (.reg (.low r .W64))))), n⟩)
    (s : MachineData) (P : MachineState → Prop)
    (post : ∀ status : StatusFlags,
      P ⟨{ s with regs := s.regs.set64 d (s.regs.get64 d &&& s.regs.get64 r), status }, pc + .ofNat n⟩) :
    step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret_address; intro af; exact post _

/-- The step of a relative `jmp` to the label `name`, bound to `target`. -/
theorem jmpLabelStep {name : Label} {target : Int64}
    (h : Executes e pc ⟨.instr (.regular .W64 .W64
      (.jmp (.rel (.sub (.label name) .after_current_instruction)))), n⟩)
    (label : e.labels.label? name = some target) (s : MachineData) (P : MachineState → Prop)
    (post : P ⟨s, target⟩) :
    step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret_address
  simp only [@Kraken.Labels.label!_of_label? e.labels _ _ label, Int64.add_sub_cancel_left,
    Int64.ofBitVec_toBitVec]
  exact post

/-- The step of a 64-bit load `mov disp(%b,%i,1),%d` from the address `a` that it computes, when the eight bytes at
`a` hold `v`. -/
theorem loadIndexStep {d b i : Reg64} {disp : Int64} {a : BitVec 64} {v : Int}
    (h : Executes e pc ⟨.instr (.regular .W64 .W64
      (.mov (.reg (.low d .W64)) (.regOrMem (.mem ⟨some (.reg b), some ⟨i, .W8⟩, .int64 disp⟩)))), n⟩)
    (s : MachineData)
    (address : BitVec.ofInt 64 ((s.regs.get64 b).toInt + (s.regs.get64 i).toInt * ((1 : Nat) : Int) + disp.toInt) = a)
    (slot : s.dmem.loadInt a 8 = some v) (P : MachineState → Prop)
    (post : P ⟨{ s with regs := s.regs.set64 d (BitVec.ofInt 64 v) }, pc + .ofNat n⟩) : step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret_address; simp only [address, slot]; exact post

/-- The step of `movzbl disp(%b,%i,8),%d`: the byte at the address `a` that it computes, zero-extended, when it
holds `v`. -/
theorem loadByteScaledStep {d b i : Reg64} {disp : Int64} {a : BitVec 64} {v : Int}
    (h : Executes e pc ⟨.instr (.regular .W64 .W32
      (.movzx (.reg (.low d .W32)) (.mem (w := .W8) ⟨some (.reg b), some ⟨i, .W64⟩, .int64 disp⟩))), n⟩)
    (s : MachineData)
    (address : BitVec.ofInt 64 ((s.regs.get64 b).toInt + (s.regs.get64 i).toInt * ((8 : Nat) : Int) + disp.toInt) = a)
    (slot : s.dmem.loadInt a 1 = some v) (P : MachineState → Prop)
    (post : P ⟨{ s with regs := s.regs.set64 d (((BitVec.ofInt 8 v).setWidth 32).setWidth 64) }, pc + .ofNat n⟩) :
    step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret_address; simp only [address, slot]; exact post

/-- The step of `lea disp(%b),%d`: `b` plus the displacement. -/
theorem leaDispStep {d b : Reg64} {disp : Int64}
    (h : Executes e pc ⟨.instr (.regular .W64 .W64 (.lea (.low d .W64) ⟨some (.reg b), none, .int64 disp⟩)), n⟩)
    (s : MachineData) (P : MachineState → Prop)
    (post : P ⟨{ s with regs := s.regs.set64 d (s.regs.get64 b + disp.toBitVec) }, pc + .ofNat n⟩) :
    step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret_address
  have sum : BitVec.ofInt 64 ((s.regs.get64 b).toInt + 0 + disp.toInt) = s.regs.get64 b + disp.toBitVec := by
    rw [Int.add_zero, BitVec.ofInt_add, BitVec.ofInt_toInt, Int64.toInt, BitVec.ofInt_toInt]
  rw [sum]; exact post

/-- The step of `inc %d` on a 64-bit register, the flags any value. -/
theorem incStep {d : Reg64}
    (h : Executes e pc ⟨.instr (.regular .W64 .W64 (.inc (.reg (.low d .W64)))), n⟩)
    (s : MachineData) (P : MachineState → Prop)
    (post : ∀ status : StatusFlags, P ⟨{ s with regs := s.regs.set64 d (s.regs.get64 d + 1), status },
      pc + .ofNat n⟩) :
    step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret_address; exact post _

/-- The step of `dec %d` on a 64-bit register: the zero flag set exactly when the result is zero. -/
theorem decStep {d : Reg64}
    (h : Executes e pc ⟨.instr (.regular .W64 .W64 (.dec (.reg (.low d .W64)))), n⟩)
    (s : MachineData) (P : MachineState → Prop)
    (post : ∀ status : StatusFlags, (status.zf = true ↔ s.regs.get64 d - 1 = 0) →
      P ⟨{ s with regs := s.regs.set64 d (s.regs.get64 d - 1), status }, pc + .ofNat n⟩) :
    step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret_address
  exact post _ (by simp only [StatusFlags.from_result, beq_iff_eq, BitVec.zero_eq]; rfl)

end Forms

/-! ## Runs -/

/-- A run reaches `post` from `s` when every state that one step from `s` can reach runs to `post`. -/
theorem stepThen {e : Executable} {post : MachineState → Prop} {s : MachineState}
    (h : step1 e s (Eventually (step1 e) post)) : Eventually (step1 e) post s :=
  .step s _ h fun _ h => h

/-- A run from a state holds for its flags when it holds for every value of the flags. -/
theorem forgetStatus {e : Executable} {post : MachineState → Prop} {regs : Reg64s} {zmms : RegZmms}
    {status : StatusFlags} {df : Bool} {dmem : DataMem} {pc : Int64}
    (next : ∀ status : StatusFlags, Eventually (step1 e) post ⟨⟨regs, zmms, status, df, dmem⟩, pc⟩) :
    Eventually (step1 e) post ⟨⟨regs, zmms, status, df, dmem⟩, pc⟩ :=
  next status

/-! ## Memory -/

/-- An eight-byte store at `start` leaves the byte at `address` unchanged when `address` is not among the eight
bytes from `start`, modulo `2 ^ 64`. -/
theorem storeKeepsByte (m : DataMem) (start address : BitVec 64) (value : Int)
    (outside : 8 ≤ (address - start).toNat) : (m.storeInt start 8 value).get? address = m.get? address := by
  change (m ∪ (Int.toBytes 8 value).At start)[address]? = m[address]?
  rw [Std.ExtHashMap.getElem?_union, get?_At]
  · rw [List.getElem?_eq_none (by simpa [Int.toBytes_length] using outside)]
    rfl
  · simp [Int.toBytes_length]

/-- The byte at `address` after a store of `n` bytes of `value` at `start`: byte `address - start` of `value`, least
significant first, when `address` is among the `n` bytes from `start`, modulo `2 ^ 64`, and the byte before the
store otherwise. -/
theorem storeIntGet (m : DataMem) (start address : BitVec 64) (n : Nat) (value : Int) (fits : n ≤ 2 ^ 64) :
    (m.storeInt start n value).get? address =
      if (address - start).toNat < n then (Int.toBytes n value)[(address - start).toNat]? else m.get? address := by
  change (m ∪ (Int.toBytes n value).At start)[address]? = _
  rw [Std.ExtHashMap.getElem?_union, get?_At _ _ _ (by simpa [Int.toBytes_length] using fits)]
  split
  · rw [List.getElem?_eq_getElem (by simpa [Int.toBytes_length])]
    rfl
  · rw [List.getElem?_eq_none (by rw [Int.toBytes_length]; omega)]
    rfl

/-- An eight-byte store at `start` leaves the eight-byte load at `address` unchanged when the two ranges are
apart and the higher one ends below `2 ^ 64`. -/
theorem storeKeepsLoad (m : DataMem) (start address : BitVec 64) (value : Int)
    (apart : address.toNat + 8 ≤ start.toNat ∧ start.toNat + 8 ≤ 2 ^ 64 ∨
      start.toNat + 8 ≤ address.toNat ∧ address.toNat + 8 ≤ 2 ^ 64) :
    (m.storeInt start 8 value).loadInt address 8 = m.loadInt address 8 := by
  simp only [Mem.loadInt, Mem.loadBytes]
  congr 2
  apply List.map_congr_left
  intro i hi
  apply storeKeepsByte
  have below : i < 8 := List.mem_range.mp hi
  have := address.isLt
  have := start.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- A store keeps every byte that is present present. -/
theorem storeKeepsPresent {m : DataMem} {address : BitVec 64} (present : (m.get? address).isSome)
    (start : BitVec 64) (n : Nat) (value : Int) : ((m.storeInt start n value).get? address).isSome := by
  simp only [Mem.storeInt, Mem.storeBytes, Std.ExtHashMap.get?_eq_getElem?] at present ⊢
  change (m ∪ _)[_]?.isSome = true
  rw [Std.ExtHashMap.getElem?_union]
  simp [present]

/-- The eight-byte load at `a` after an eight-byte store of `v` at `a` reads the bytes of `v`. -/
theorem loadStoreSame (m : DataMem) (a : BitVec 64) (v : Int) :
    (m.storeInt a 8 v).loadInt a 8 =
      (((List.range 8).map fun i => (Int.toBytes 8 v)[i]?).mapM id).map Int.ofBytes := by
  simp only [Mem.loadInt, Mem.loadBytes]
  congr 2
  apply List.map_congr_left
  intro i hi
  have below : i < 8 := List.mem_range.mp hi
  change (m ∪ (Int.toBytes 8 v).At a)[a + BitVec.ofNat 64 i]? = _
  rw [Std.ExtHashMap.getElem?_union, get?_At _ _ _ (by simp [Int.toBytes_length])]
  have offset : (a + BitVec.ofNat 64 i - a).toNat = i := by
    rw [BitVec.add_comm a, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega
  rw [offset, List.getElem?_eq_getElem (by simp [Int.toBytes_length]; omega)]
  rfl

private theorem rangeGet (l : List UInt8) (n : Nat) (h : l.length = n) :
    ((List.range n).map fun i => l[i]?) = l.map some := by
  subst h
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

/-- The eight-byte load at `a` after an eight-byte store of a natural number `v` below `2 ^ 64` at `a` reads `v`. -/
theorem loadStoreNat (m : DataMem) (a : BitVec 64) (v : Nat) (small : v < 2 ^ 64) :
    (m.storeInt a 8 v).loadInt a 8 = some (v : Int) := by
  rw [loadStoreSame, rangeGet _ _ (Int.toBytes_length _ _), List.mapM_map,
    show (id ∘ some : UInt8 → Option UInt8) = pure from rfl, List.mapM_pure, List.map_id']
  change some (Int.ofBytes (Int.toBytes 8 v)) = _
  rw [ofBytes_toBytes, Int.take]
  congr 1
  omega

/-- Two memories whose `n` bytes from `a` agree give the same load of `n` bytes at `a`. -/
theorem loadInt_congr {m m' : DataMem} {a : BitVec 64} {n : Nat}
    (same : ∀ i < n, m.get? (a + BitVec.ofNat 64 i) = m'.get? (a + BitVec.ofNat 64 i)) :
    m.loadInt a n = m'.loadInt a n := by
  simp only [Mem.loadInt, Mem.loadBytes]
  congr 2
  exact List.map_congr_left fun i hi => same i (List.mem_range.mp hi)

/-- A memory with the list `l` placed over `m` from `base` returns `l`'s bytes: the load of `n` bytes from
`base + offset`, within `l`, reads the `n` bytes of `l` from `offset`. -/
theorem loadUnionAt (m : DataMem) (l : List UInt8) (base : BitVec 64) (offset n : Nat)
    (inList : offset + n ≤ l.length) (fits : l.length ≤ 2 ^ 64) :
    (m ∪ l.At base).loadInt (base + BitVec.ofNat 64 offset) n = some (Int.ofBytes ((l.drop offset).take n)) := by
  have bytes : ((List.range n).map fun i => (m ∪ l.At base).get? (base + BitVec.ofNat 64 offset + BitVec.ofNat 64 i)) =
      ((l.drop offset).take n).map some := by
    have length : ((List.range n).map fun i =>
        (m ∪ l.At base).get? (base + BitVec.ofNat 64 offset + BitVec.ofNat 64 i)).length =
          (((l.drop offset).take n).map some).length := by
      simp only [List.length_map, List.length_range, List.length_take, List.length_drop]
      omega
    refine List.ext_getElem length fun i inRange _ => ?_
    have below : offset + i < l.length := by
      simp only [List.length_map, List.length_range] at inRange
      omega
    have hit := get?_At_idx l base (offset + i) (by omega) fits
    rw [Std.ExtHashMap.get?_eq_getElem?] at hit
    rw [List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop,
      BitVec.add_assoc, ← BitVec.ofNat_add, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_union, hit,
      List.getElem?_eq_getElem below]
    rfl
  simp only [Mem.loadInt, Mem.loadBytes]
  rw [bytes, List.mapM_map, show (id ∘ some : UInt8 → Option UInt8) = pure from rfl, List.mapM_pure, List.map_id']
  rfl

/-- `mapM` over a list succeeds exactly when `f` succeeds on every element. -/
private theorem mapM_isSome {α β : Type} (f : α → Option β) : ∀ {l : List α},
    (l.mapM f).isSome ↔ ∀ x ∈ l, (f x).isSome
  | [] => by simp
  | x :: l => by
    rw [List.mapM_cons]
    cases h : f x <;> simp [h, ← mapM_isSome f (l := l)]
    cases l.mapM f <;> simp

/-- A load of `n` bytes at `a` returns a value exactly when each of the bytes from `a` is present. -/
theorem loadInt_isSome {m : DataMem} {a : BitVec 64} {n : Nat} :
    (m.loadInt a n).isSome ↔ ∀ i < n, (m.get? (a + BitVec.ofNat 64 i)).isSome := by
  simp only [Mem.loadInt, Mem.loadBytes, Option.isSome_map, List.mapM_map, Function.comp_def, id, mapM_isSome,
    List.mem_range]

/-- The signed value of a word below `2 ^ 63` is its unsigned value. -/
theorem toIntSmall (x : BitVec 64) (small : x.toNat < 2 ^ 63) : x.toInt = x.toNat := by
  rw [BitVec.toInt_eq_toNat_cond]; simp; omega

/-- An eight-byte store at `start` keeps the byte at `a` outside its eight bytes. -/
theorem keepByte {m : DataMem} {start a : BitVec 64} {v : Int}
    (apart : a.toNat < start.toNat ∨ start.toNat + 8 ≤ a.toNat) (fits : start.toNat + 8 ≤ 2 ^ 64) :
    (m.storeInt start 8 v).get? a = m.get? a :=
  storeKeepsByte m start a v (by have := a.isLt; rw [BitVec.toNat_sub]; omega)

/-- An eight-byte store of zero at `start` makes each of its eight bytes zero. -/
theorem zeroByte {m : DataMem} {start a : BitVec 64}
    (inside : start.toNat ≤ a.toNat ∧ a.toNat < start.toNat + 8) (fits : start.toNat + 8 ≤ 2 ^ 64) :
    (m.storeInt start 8 0).get? a = some 0 := by
  have offset : (a - start).toNat = a.toNat - start.toNat := by rw [BitVec.toNat_sub]; omega
  have zeros : ∀ i < 8, (Int.toBytes 8 0)[i]? = some 0 := by decide
  rw [storeIntGet _ _ _ _ _ (by decide), offset, ite_eq_left (by omega)]
  exact zeros _ (by omega)

/-- The eight-byte load at `a` after an eight-byte store of a word `x` at `a` reads `x` unsigned. -/
theorem loadStoreWord (m : DataMem) (a x : BitVec 64) :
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

/-- A register word read back from its unsigned value, as a pop restores the word that a push stored. -/
theorem restored (x : UInt64) : UInt64.ofBitVec (BitVec.ofInt 64 (x.toNat : Int)) = x := by
  rw [BitVec.ofInt_natCast, ← UInt64.toNat_toBitVec, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- An address outside the `length` bytes from `base`, which end at or below `2 ^ 64`, is not among them modulo
`2 ^ 64`. -/
theorem outsideRange (a : BitVec 64) (base : UInt64) (length : Nat)
    (fits : base.toNat + length ≤ 2 ^ 64)
    (out : a.toNat < base.toNat ∨ base.toNat + length ≤ a.toNat) :
    ¬ (a - base.toBitVec).toNat < length := by
  rw [BitVec.toNat_sub]
  change ¬ (2 ^ 64 - base.toNat + a.toNat) % 2 ^ 64 < length
  have := a.isLt
  have := base.toNat_lt
  rcases out with low | high
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [show 2 ^ 64 - base.toNat + a.toNat = (a.toNat - base.toNat) + 2 ^ 64 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

/-- An address among the `length` bytes from `base` is among them modulo `2 ^ 64`. -/
theorem insideRange (a : BitVec 64) (base : UInt64) (length : Nat)
    (low : base.toNat ≤ a.toNat) (high : a.toNat < base.toNat + length) :
    (a - base.toBitVec).toNat < length := by
  rw [BitVec.toNat_sub]
  change (2 ^ 64 - base.toNat + a.toNat) % 2 ^ 64 < length
  have := a.isLt
  have := base.toNat_lt
  rw [show 2 ^ 64 - base.toNat + a.toNat = (a.toNat - base.toNat) + 2 ^ 64 by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega

/-- The low byte of a word that a load of eight bytes reads: the load of one byte at the same address. -/
theorem loadWordLowByte {m : DataMem} {a : BitVec 64} {v : Int} (word : m.loadInt a 8 = some v) :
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

/-- Discharges a bound on the address of a byte of a load, by `omega` after unfolding the address. -/
macro "address_bound" : tactic => `(tactic|
  (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, UInt64.toNat_toBitVec, UInt64.reduceToNat] at *; omega))

/-- A load of `len` bytes at `a` returns a value when the `n` bytes from `base` are present and contain the `len`
bytes from `a`. -/
theorem presentWithin {m : DataMem} {base a : BitVec 64} {n len : Nat} (present : (m.loadInt base n).isSome)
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
theorem storeKeepsLoadSome {m : DataMem} {a : BitVec 64} {n : Nat} (present : (m.loadInt a n).isSome)
    (b : BitVec 64) (k : Nat) (v : Int) : ((m.storeInt b k v).loadInt a n).isSome :=
  loadInt_isSome.mpr fun i hi => storeKeepsPresent (loadInt_isSome.mp present i hi) b k v

/-- A store of `n` bytes makes the `n` bytes it writes present. -/
theorem storedPresent (m : DataMem) (a : BitVec 64) (n : Nat) (v : Int) (fits : n ≤ 2 ^ 64) :
    ((m.storeInt a n v).loadInt a n).isSome :=
  loadInt_isSome.mpr fun i hi => by
    have offset : (a + BitVec.ofNat 64 i - a).toNat = i := by
      rw [BitVec.add_comm a, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      omega
    rw [storeIntGet _ _ _ _ _ fits, offset, ite_eq_left hi,
      List.getElem?_eq_getElem (by rw [Int.toBytes_length]; exact hi)]
    rfl

/-! ## Tactics for runs of rows -/

/-- Steps the body's row at index `i` and unfolds Kraken's semantics of its directive, folding the constants. -/
macro "row_step" placed:ident i:num : tactic => `(tactic| (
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
macro "body_step" placed:ident i:num : tactic => `(tactic| (
  row_step $placed $i
  try simp only [BitVec.reduceSub, BitVec.zero_eq, beq_self_eq_true, Bool.not_true, Bool.not_false,
    Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte]))

/-- Discharges the absent case of a store or load whose eight bytes lie in the `n` bytes that `present` makes
present, through the stores since. `presentWithin` comes first: at a fixed address it is decided at once, while
`exact` against a window of another length unfolds both loads before it fails. -/
macro "mem_present" present:term : tactic => `(tactic| (
  split
  rotate_left
  · rename_i none
    refine absurd none (Option.isSome_iff_ne_none.mp ?_)
    repeat apply storeKeepsLoadSome
    first | exact presentWithin $present (by decide) | exact $present
  simp only [Kraken.Effects.All]))

/-- Resolves a load whose eight bytes the rewrite `known` gives, through the stores since at addresses apart from
them. -/
macro "mem_load" known:term : tactic => `(tactic| (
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
macro "keep_loads" : tactic => `(tactic|
  repeat rw [storeKeepsLoad _ _ _ _
    (by first | decide | (simp only [BitVec.toNat_ofNat, UInt64.toNat_toBitVec] at *; omega))])

end StackOffsetsX64.MachineSteps
