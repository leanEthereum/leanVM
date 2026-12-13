module

public import StackOffsetsX64.Body
import StackOffsetsX64.MachineSteps

/-!
# Pieces of the body's runs that more than one run uses

The runs of `stack_offsets` for the empty input, for one entry (`StackOffsetsX64.Singleton`) and for 2 to 96 entries
(`StackOffsetsX64.BodySorted`) step the same rows of `Body.bodyCode` in places. Their shared pieces:

* `prologueWrites`: the memory after the prologue's five pushes below the entry RSP `0x10010ff8`.
* `logSize`: the log size that the rows after the `bsr` at `0x400269` compute from its result.
* `shlStep`: the step of `shl %cl,%r8` at `0x400249` for a count below 64.
* `prologueState` and `prologueReachesAllocCall`: the prologue for `n` entries, from `0x400120` to the call of
  `__rust_alloc` at `0x40014b`.
* `resultWrites`, `returnState` and `logReachesReturn`: for `n` entries, from `0x40026d`, after the `bsr`, the log
  size, the result's stores through RDI `0x405008`, the epilogue and the return to `0x400449`.
-/

@[expose] public section

namespace StackOffsetsX64.BodySteps

open MachineSteps

/-- Memory after the prologue's pushes of R15, R14, R13, R12 and RBX below the entry RSP `0x10010ff8`. -/
def prologueWrites (s : MachineData) : DataMem :=
  ((((s.dmem.storeInt 0x10010ff0#64 8 s.regs.r15.toBitVec.toInt).storeInt 0x10010fe8#64 8
    s.regs.r14.toBitVec.toInt).storeInt 0x10010fe0#64 8 s.regs.r13.toBitVec.toInt).storeInt 0x10010fd8#64 8
    s.regs.r12.toBitVec.toInt).storeInt 0x10010fd0#64 8 s.regs.rbx.toBitVec.toInt

/-- The log size that the rows `xor $-64,%rcx` and `add $0x41,%rcx` compute from the result `c` of the `bsr`. -/
def logSize (c : UInt64) : UInt64 := .ofBitVec (65 + (c.toBitVec ^^^ (-64 : Int64).toBitVec))

/-- The step of `shl %cl,%r8` at `0x400249` for a count below 64 in RCX: R8 shifted left by RCX, the flags any
value; Kraken leaves the flags unchanged for a zero count. -/
theorem shlStep {e : Executable} (body : Body.BodyAt e) (s : MachineData) (count : s.regs.rcx.toNat < 64)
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

/-- The state at the call of `__rust_alloc` at `0x40014b` for `n` entries: the five registers pushed, 32 bytes
reserved, the length in RBX, the result pointer in R14, the input pointer in R15, the size `8 n` in R12 and RDI and
the alignment 8 in RSI. -/
def prologueState (s : MachineData) (n : Nat) (status : StatusFlags) : MachineData :=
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

/-- The prologue of the body for `n` entries, from `0x400120` to the call of `__rust_alloc` at `0x40014b`, in
`prologueState`. RSP is the fixture's entry RSP `0x10010ff8`, which fixes the addresses that `prologueWrites` names.
RDX is `n`, with `1 ≤ n`, so that the `je` at `0x400136` after `test %rdx,%rdx` does not branch to the empty input's
path, and `n < 2 ^ 61`, so that `lea 0(,%rbx,8),%r12` computes `8 n` without wrapping. The 40 bytes below RSP are
present, so that the five pushes write. -/
theorem prologueReachesAllocCall {e : Executable} (body : Body.BodyAt e) (s : MachineData) (n : Nat)
    (rsp : s.regs.rsp = 0x10010ff8) (length : s.regs.rdx = .ofNat n) (range : 1 ≤ n ∧ n < 2 ^ 61)
    (stack : (s.dmem.loadInt 0x10010fd0#64 40).isSome) (post : MachineState → Prop)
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

/-- Memory after the body writes the result for `n` entries through RDI `0x405008`: the capacity `n`, the data
pointer `q`, the length `n` and the log size `log`. -/
def resultWrites (m : DataMem) (q n : Nat) (log : UInt64) : DataMem :=
  (((m.storeInt 0x405008#64 8 (BitVec.ofNat 64 n).toInt).storeInt 0x405010#64 8 (BitVec.ofNat 64 q).toInt).storeInt
    0x405018#64 8 (BitVec.ofNat 64 n).toInt).storeInt 0x405020#64 8 log.toBitVec.toInt

/-- The state at the return address `0x400449` after the body's epilogue from `x` at `0x40026d`: the log size in
RCX, RBX and R12 to R15 popped from the values `vbx` to `v15` that the stack holds, RSP `0x10011000` and the result
written. -/
def returnState (x : MachineData) (q n : Nat) (vbx v12 v13 v14 v15 : Int) (status : StatusFlags) :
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
theorem logReachesReturn {e : Executable} (body : Body.BodyAt e) (x : MachineData) (q n : Nat)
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

end StackOffsetsX64.BodySteps
