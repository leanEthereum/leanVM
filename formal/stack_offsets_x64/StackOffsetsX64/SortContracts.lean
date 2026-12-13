module

public import StackOffsetsX64.WordArrays
import StackOffsetsX64.MachineSteps

/-!
# The contracts of the two sort functions that `stack_offsets` calls, as premises

The body of `stack_offsets` sorts its `order` vector by calling one of two linked functions: for the lengths 2 to
20, `insertion_sort_shift_left` at `0x401fc0` (the call at `0x4002b8`), and for the lengths 21 and more
`driftsort_main` at `0x4006e0` (the call at `0x4002cd`), which runs `drift::sort`, `stable::quicksort`,
`sort4_stable`, `bidirectional_merge`, `median3_rec` and `memcpy`. No theorem here proves what these functions do.
Their contracts are premises: `InsertionSortContract step` and `DriftsortMainContract step` state that every run
of `step` from the function's entry, in a state that meets the call's premises, returns to the caller with the
array sorted. A theorem that takes `InsertionSortContract (step1 e)` holds for an executable `e` only if the code
that `e` holds at `0x401fc0` meets the contract, which no theorem shows for the linked code.

The contracts range over any list `xs` of distinct indices below `sizes.length`, not only over `List.range n`,
which is what the body passes: the sort's internal pieces act on sub-slices that hold other such lists. The
postcondition is `SortReturned`: the function returns to the address at RSP, with RSP eight up, the callee-saved
registers RBX, RBP and R12 to R15 and DF as at the entry, the array at RDI holding `xs.mergeSort (keyLe sizes)`,
every present byte still present, and every byte outside the array and the stack window below RSP unchanged. By
`WordArrays.eq_mergeSort_of_perm_of_pairwise`, a function whose result is a `keyLt`-sorted permutation of `xs`
meets it.

The stack window is a named constant, from the frames of the linked code: `insertionSortStackBytes`, 24 bytes for
the three pushes of `insertion_sort_shift_left`, and `driftsortMainStackBytes n`. These bounds are read from the
disassembly and the recursion depth of the Rust source, not derived in Lean. The contracts state the bytes that
the function may have changed at its return, not the bytes it touches at each step before: a footprint and a stack
bound of every prefix of the run need a safety judgment of every prefix, which Kraken does not define, and are not
stated. A stronger postcondition with such a judgment can replace `SortReturned` without changing the premises.

* `insertionSortContractSatisfiable` and `driftsortMainContractSatisfiable`: each contract holds for a step
  relation, `sortOracleStep`, that sorts the array in one step, and one state meets its call's premises. So
  neither contract is contradictory. The witness is not the linked code.
-/

@[expose] public section

namespace StackOffsetsX64.SortContracts

open WordArrays

/-! ## Stack bounds -/

/-- The stack bytes below its entry RSP that `insertion_sort_shift_left` writes: its three pushes, of RBP, R14 and
RBX. It calls no function on the path that returns. -/
def insertionSortStackBytes : Nat := 24

/-- A bound on the stack bytes below its entry RSP that `driftsort_main` and the functions it calls write, for the
length `n`, from the frames of the linked code (the pushes, the stack adjustment and the return slots of the
calls). `driftsort_main` uses 4136 bytes (four pushes, its 4096-byte scratch, a push of RAX), `drift::sort` 808,
each level of `stable::quicksort` 120, `bidirectional_merge` 72, `sort4_stable` 56, each level of `median3_rec` 56,
each call eight more. For `n ≤ 64` the sort is eager: `drift::sort` calls `stable::quicksort` at the limit 0 on at
most 32 elements, which sorts them with the small sort, so the deepest chain is `driftsort_main`, `drift::sort`,
`stable::quicksort`, `bidirectional_merge`: 5160 bytes. For `65 ≤ n ≤ 96` the quicksort limit is 12, so up to 13
levels of `stable::quicksort`, then the eager `drift::sort` of the fallback, a `stable::quicksort` and a leaf:
7648 bytes. -/
def driftsortMainStackBytes (n : Nat) : Nat := if n ≤ 64 then 5160 else 7648

/-! ## The call and the return -/

/-- The ranges `[a, a + la)` and `[b, b + lb)` of addresses are apart. -/
def Apart (a la b lb : Nat) : Prop := a + la ≤ b ∨ b + lb ≤ a

/-- The premises that both sort functions take at their entry `s`, with the array `xs` at RDI to sort by the key
of `sizes`, held at `sizesAt`, the return address `ret` and the stack window of `stackBytes` bytes below RSP. -/
structure SortCall (s : MachineData) (sizesAt : Nat) (sizes xs : List Nat) (ret : Int64) (stackBytes : Nat) :
    Prop where
  /-- The array to sort, at RDI. -/
  order : WordsAt s.dmem s.regs.rdi.toNat xs
  /-- RSI holds the array's length. -/
  length : s.regs.rsi.toNat = xs.length
  /-- The entries are distinct indices into `sizes`: the comparison reads `sizes` at each, and the index breaks
  ties, so that the sorted result is unique. -/
  indices : xs.Nodup ∧ ∀ x ∈ xs, x < sizes.length
  /-- The sizes, which the comparison reads. -/
  sizesWords : WordsAt s.dmem sizesAt sizes
  /-- DF is clear, as the System V ABI requires at a call. -/
  direction : s.df = false
  /-- The eight bytes at RSP hold the return address, which the function's `ret` reads. -/
  returnSlot : s.dmem.loadInt s.regs.rsp.toBitVec 8 = some (ret.toBitVec.toNat : Int)
  /-- The stack window below RSP lies above address 0 and its bytes are present, so that the function's stores there
  write. -/
  window : stackBytes ≤ s.regs.rsp.toNat ∧
    (s.dmem.loadInt (BitVec.ofNat 64 (s.regs.rsp.toNat - stackBytes)) stackBytes).isSome
  /-- The return slot ends at or below `2 ^ 64`. -/
  stackFits : s.regs.rsp.toNat + 8 ≤ 2 ^ 64
  /-- The array ends at or below `2 ^ 64`. -/
  orderFits : s.regs.rdi.toNat + 8 * xs.length ≤ 2 ^ 64
  /-- The sizes end at or below `2 ^ 64`. -/
  sizesFits : sizesAt + 8 * sizes.length ≤ 2 ^ 64
  /-- The array lies apart from the sizes, which the function must not overwrite. -/
  orderApartSizes : Apart s.regs.rdi.toNat (8 * xs.length) sizesAt (8 * sizes.length)
  /-- The array lies apart from the stack window and the return slot. -/
  orderApartStack : Apart s.regs.rdi.toNat (8 * xs.length) (s.regs.rsp.toNat - stackBytes) (stackBytes + 8)
  /-- The sizes lie apart from the stack window and the return slot. -/
  sizesApartStack : Apart sizesAt (8 * sizes.length) (s.regs.rsp.toNat - stackBytes) (stackBytes + 8)

/-- A sort function has returned from `s` to `ret`: RSP eight up; RBX, RBP, R12 to R15 and DF as at the entry; the
array at RDI holds `xs.mergeSort (keyLe sizes)`, the indices of `xs` sorted by the key; every byte present at the
entry is present; and every byte outside the array and the `stackBytes` bytes below RSP is unchanged. -/
def SortReturned (s : MachineData) (sizes xs : List Nat) (ret : Int64) (stackBytes : Nat) (t : MachineState) :
    Prop :=
  t.pc = ret ∧ t.data.regs.rsp = s.regs.rsp + 8 ∧
    t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧ t.data.regs.r12 = s.regs.r12 ∧
    t.data.regs.r13 = s.regs.r13 ∧ t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15 ∧
    t.data.df = s.df ∧
    WordsAt t.data.dmem s.regs.rdi.toNat (xs.mergeSort (keyLe sizes)) ∧
    KeepsPresent s.dmem t.data.dmem ∧
    Unchanged s.dmem t.data.dmem fun a =>
      s.regs.rdi.toNat ≤ a ∧ a < s.regs.rdi.toNat + 8 * xs.length ∨
        s.regs.rsp.toNat - stackBytes ≤ a ∧ a < s.regs.rsp.toNat

/-! ## `insertion_sort_shift_left` -/

/-- The premises of `insertion_sort_shift_left` at its entry `s`, as the body calls it at `0x4002b8`: RDI the array,
RSI its length, RDX the sizes and RCX their length, which the comparison checks each index against. The offset 1
is folded into the linked code. -/
structure InsertionSortCall (s : MachineData) (sizes xs : List Nat) (ret : Int64) : Prop
    extends SortCall s s.regs.rdx.toNat sizes xs ret insertionSortStackBytes where
  /-- RCX holds the length of `sizes`, the bound of the comparison's two bounds checks. -/
  sizesLength : s.regs.rcx.toNat = sizes.length
  /-- The length is 2 to 20: the function reads the second entry first, and the body calls it only up to 20
  entries. -/
  lengthRange : 2 ≤ xs.length ∧ xs.length ≤ 20

/-- The contract of `insertion_sort_shift_left` at `0x401fc0`, a premise: every run of `step` from the entry, in a
state that meets `InsertionSortCall`, reaches `SortReturned` with the stack window `insertionSortStackBytes`. -/
def InsertionSortContract (step : MachineState → (MachineState → Prop) → Prop) : Prop :=
  ∀ (s : MachineData) (sizes xs : List Nat) (ret : Int64), InsertionSortCall s sizes xs ret →
    Eventually step (SortReturned s sizes xs ret insertionSortStackBytes) ⟨s, 0x401fc0⟩

/-! ## `driftsort_main` -/

/-- The GOT slot of `memcpy`, through which `drift::sort` and `stable::quicksort` call it. -/
def memcpySlot : Nat := 0x404d08

/-- The entry of `memcpy`, which its GOT slot holds in the linked image. -/
def memcpyEntry : Nat := 0x4005e0

/-- The premises of `driftsort_main` at its entry `s`, as the body calls it at `0x4002cd`: RDI the array, RSI its
length, and RDX the address of the comparison's closure, which holds `captures`, the address of the two words
that the closure captures, the address `sizesAt` of the sizes and their length. -/
structure DriftsortMainCall (s : MachineData) (captures sizesAt : Nat) (sizes xs : List Nat) (ret : Int64) :
    Prop extends SortCall s sizesAt sizes xs ret (driftsortMainStackBytes xs.length) where
  /-- The closure at RDX holds the address of the captured words. -/
  closure : s.dmem.loadInt s.regs.rdx.toBitVec 8 = some (captures : Int)
  /-- The first captured word is the address of the sizes. -/
  capturedPointer : s.dmem.loadInt (BitVec.ofNat 64 captures) 8 = some (sizesAt : Int)
  /-- The second captured word is the length of the sizes, the bound of the comparison's bounds checks. -/
  capturedLength : s.dmem.loadInt (BitVec.ofNat 64 (captures + 8)) 8 = some (sizes.length : Int)
  /-- The closure and the captured words end at or below `2 ^ 64` and lie apart from the array and from the stack
  window and the return slot, so that the function does not overwrite them. -/
  closureApart : s.regs.rdx.toNat + 8 ≤ 2 ^ 64 ∧ captures + 16 ≤ 2 ^ 64 ∧
    Apart s.regs.rdx.toNat 8 s.regs.rdi.toNat (8 * xs.length) ∧ Apart captures 16 s.regs.rdi.toNat (8 * xs.length) ∧
    Apart s.regs.rdx.toNat 8 (s.regs.rsp.toNat - driftsortMainStackBytes xs.length)
      (driftsortMainStackBytes xs.length + 8) ∧
    Apart captures 16 (s.regs.rsp.toNat - driftsortMainStackBytes xs.length) (driftsortMainStackBytes xs.length + 8)
  /-- The GOT slot of `memcpy` holds its entry, which the calls through it read. -/
  memcpyGot : s.dmem.loadInt (BitVec.ofNat 64 memcpySlot) 8 = some (memcpyEntry : Int)
  /-- The GOT slot lies apart from the array and from the stack window. -/
  memcpyGotApart : Apart memcpySlot 8 s.regs.rdi.toNat (8 * xs.length) ∧
    Apart memcpySlot 8 (s.regs.rsp.toNat - driftsortMainStackBytes xs.length) (driftsortMainStackBytes xs.length + 8)
  /-- The length is 21 to 96: the body calls `driftsort_main` from 21 entries, and the stub admits at most 96.
  For these lengths `driftsort_main` takes its stack scratch and allocates nothing. -/
  lengthRange : 21 ≤ xs.length ∧ xs.length ≤ 96

/-- The contract of `driftsort_main` at `0x4006e0`, with the functions it calls, a premise: every run of `step` from
the entry, in a state that meets `DriftsortMainCall`, reaches `SortReturned` with the stack window
`driftsortMainStackBytes` of the length. -/
def DriftsortMainContract (step : MachineState → (MachineState → Prop) → Prop) : Prop :=
  ∀ (s : MachineData) (captures sizesAt : Nat) (sizes xs : List Nat) (ret : Int64),
    DriftsortMainCall s captures sizesAt sizes xs ret →
      Eventually step (SortReturned s sizes xs ret (driftsortMainStackBytes xs.length)) ⟨s, 0x4006e0⟩

/-! ## Witnesses -/

/-- The word at `a`, or zero when absent. -/
def readWord (m : DataMem) (a : Nat) : Nat := ((m.loadInt (BitVec.ofNat 64 a) 8).getD 0).toNat

/-- The state after a sort function's return, computed in one step: the array at RDI, of the length in RSI, sorted
by the key of the `sizesLength s` words at `sizesAt s`, RSP eight up, at the address that RSP held. -/
def sortOracle (sizesAt sizesLength : MachineData → Nat) (s : MachineState) : MachineState :=
  ⟨{ s.data with
      regs := { s.data.regs with rsp := s.data.regs.rsp + 8 }
      dmem := writeWords s.data.dmem s.data.regs.rdi.toNat
        ((readWords s.data.dmem s.data.regs.rdi.toNat s.data.regs.rsi.toNat).mergeSort
          (keyLe (readWords s.data.dmem (sizesAt s.data) (sizesLength s.data)))) },
    Int64.ofNat (readWord s.data.dmem s.data.regs.rsp.toNat)⟩

/-- The step relation that moves every state to `sortOracle` of it, deterministically. -/
def sortOracleStep (sizesAt sizesLength : MachineData → Nat) (s : MachineState) (post : MachineState → Prop) :
    Prop :=
  post (sortOracle sizesAt sizesLength s)

/-- `sortOracle` meets `SortReturned` from every state that meets `SortCall` with the sizes it reads. -/
private theorem sortOracleReturned {s : MachineData} {sizesAt : Nat} {sizes xs : List Nat} {ret : Int64}
    {stackBytes : Nat} (call : SortCall s sizesAt sizes xs ret stackBytes) (address length : MachineData → Nat)
    (sizesAddress : address s = sizesAt) (sizesLength : length s = sizes.length) (pc : Int64) :
    SortReturned s sizes xs ret stackBytes (sortOracle address length ⟨s, pc⟩) := by
  obtain ⟨order, orderLength, ⟨-, inRange⟩, sizesWords, -, returnSlot, -, -, orderFits, sizesFits, -, -, -⟩ :=
    call
  have xsRead : readWords s.dmem s.regs.rdi.toNat s.regs.rsi.toNat = xs := by
    rw [orderLength]
    exact order.readWords
  have sizesRead : readWords s.dmem (address s) (length s) = sizes := by
    rw [sizesAddress, sizesLength]
    exact sizesWords.readWords
  have sortedLength := List.length_mergeSort (le := keyLe sizes) xs
  have fits : s.regs.rdi.toNat + 8 * (xs.mergeSort (keyLe sizes)).length ≤ 2 ^ 64 := by omega
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, keepsPresent_writeWords _ _ _, ?_⟩
  · have slot : BitVec.ofNat 64 s.regs.rsp.toNat = s.regs.rsp.toBitVec := by simp
    simp only [sortOracle, readWord, slot, returnSlot, Option.getD_some, Int.toNat_natCast]
    exact Int64.toBitVec_inj.mp (by simp)
  · simp only [sortOracle, xsRead, sizesRead]
    exact wordsAt_writeWords _ _ _ fits fun x mem => by
      have := inRange x ((List.mergeSort_perm _ _).mem_iff.mp mem)
      omega
  · simp only [sortOracle, xsRead, sizesRead]
    exact (unchanged_writeWords _ _ _ fits).mono fun a inside => .inl (by omega)

/-- A word array survives a later `writeWords` apart from it. -/
private theorem wordsAtAfter {m : DataMem} {p : Nat} {xs : List Nat} (words : WordsAt m p xs)
    (fits : p + 8 * xs.length ≤ 2 ^ 64) (q : Nat) (ys : List Nat) (written : q + 8 * ys.length ≤ 2 ^ 64)
    (apart : Apart p (8 * xs.length) q (8 * ys.length)) : WordsAt (writeWords m q ys) p xs :=
  words.unchanged fits (unchanged_writeWords m q ys written) fun _ _ _ _ => by unfold Apart at apart; omega

/-- Proves a word array of a witness memory, a chain of `writeWords`: through the later writes apart from it, to
the write that holds it. -/
local macro "words_at" : tactic => `(tactic| (
  repeat (first
    | (refine wordsAtAfter ?_ (by simp [memcpySlot]) _ _ (by simp [memcpySlot]) ?_; rotate_left; unfold Apart;
       decide)
    | exact wordsAt_writeWords _ _ _ (by simp [memcpySlot]) (by simp [memcpyEntry] <;> omega))))

/-- A store of `n` zero bytes at `a`, which ends at or below `2 ^ 64`, makes them present. -/
private theorem storedPresent (m : DataMem) (a : BitVec 64) (n : Nat) (fits : a.toNat + n ≤ 2 ^ 64) :
    ((m.storeInt a n 0).loadInt a n).isSome :=
  MachineSteps.loadInt_isSome.mpr fun i hi => by
    have offset : (a + BitVec.ofNat 64 i - a).toNat = i := by
      rw [BitVec.add_comm a, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      omega
    rw [MachineSteps.storeIntGet _ _ _ _ _ (by omega), offset, ite_eq_left hi,
      List.getElem?_eq_getElem (by rw [Int.toBytes_length]; exact hi)]
    rfl

/-- The witness memory of `insertion_sort_shift_left`: the 24 bytes below `0x10000` zero, the array `[1, 0]` at
`0x1000`, the sizes `[0, 0]` at `0x2000` and the return address `0x4002bd` at `0x10000`. -/
private def insertionWitnessMemory : DataMem :=
  writeWords (writeWords (writeWords ((∅ : DataMem).storeInt (BitVec.ofNat 64 (0x10000 - 24)) 24 0) 0x1000 [1, 0])
    0x2000 [0, 0]) 0x10000 [0x4002bd]

/-- The witness state of `insertion_sort_shift_left`. -/
private def insertionWitnessState : MachineData where
  regs := { rdi := 0x1000, rsi := 2, rdx := 0x2000, rcx := 2, rsp := 0x10000 }
  dmem := insertionWitnessMemory
  df := false

/-- The contract of `insertion_sort_shift_left` is not contradictory: it holds for `sortOracleStep` with the sizes
at RDX and their length in RCX, and one state meets `InsertionSortCall`: RDI `0x1000` with the array `[1, 0]`,
RSI 2, RDX `0x2000` with the sizes `[0, 0]`, RCX 2, RSP `0x10000` with the return address `0x4002bd` and the 24
bytes below it present, DF clear. -/
theorem insertionSortContractSatisfiable :
    InsertionSortContract (sortOracleStep (fun s => s.regs.rdx.toNat) (fun s => s.regs.rcx.toNat)) ∧
      ∃ (s : MachineData) (sizes xs : List Nat) (ret : Int64), InsertionSortCall s sizes xs ret := by
  refine ⟨fun s sizes xs ret call => .step _ _ rfl fun t reached => ?_, ?_⟩
  · subst reached
    exact .done _ (sortOracleReturned call.toSortCall _ _ rfl call.sizesLength _)
  have order : WordsAt insertionWitnessMemory 0x1000 [1, 0] := by
    unfold insertionWitnessMemory; words_at
  have sizes : WordsAt insertionWitnessMemory 0x2000 [0, 0] := by
    unfold insertionWitnessMemory; words_at
  have returnSlot : WordsAt insertionWitnessMemory 0x10000 [0x4002bd] := by
    unfold insertionWitnessMemory; words_at
  have window : (insertionWitnessMemory.loadInt (BitVec.ofNat 64 (0x10000 - 24)) 24).isSome := by
    unfold insertionWitnessMemory
    exact (keepsPresent_writeWords _ _ _).loadInt_isSome ((keepsPresent_writeWords _ _ _).loadInt_isSome
      ((keepsPresent_writeWords _ _ _).loadInt_isSome (storedPresent _ _ _ (by decide))))
  exact ⟨insertionWitnessState, [0, 0], [1, 0], 0x4002bd,
    ⟨⟨order, rfl, by decide, sizes, rfl, returnSlot 0 (by decide), ⟨by decide, window⟩, by decide, by decide,
      by decide, by unfold Apart; decide, by unfold Apart; decide, by unfold Apart; decide⟩, rfl, by decide⟩⟩

/-- The witness memory of `driftsort_main`: the 5160 bytes below `0x10000` zero, the array `List.range 21` at
`0x1000`, 21 zero sizes at `0x2000`, the closure at `0x3000` holding `0x3008`, the captured words `0x2000` and 21
there, `memcpy`'s entry in its GOT slot, and the return address `0x4002d2` at `0x10000`. -/
private def driftsortWitnessMemory : DataMem :=
  writeWords (writeWords (writeWords (writeWords (writeWords
    ((∅ : DataMem).storeInt (BitVec.ofNat 64 (0x10000 - 5160)) 5160 0) 0x1000 (List.range 21)) 0x2000
    (List.replicate 21 0)) 0x3000 [0x3008, 0x2000, 21]) memcpySlot [memcpyEntry]) 0x10000 [0x4002d2]

/-- The witness state of `driftsort_main`. -/
private def driftsortWitnessState : MachineData where
  regs := { rdi := 0x1000, rsi := 21, rdx := 0x3000, rsp := 0x10000 }
  dmem := driftsortWitnessMemory
  df := false

/-- The contract of `driftsort_main` is not contradictory: it holds for `sortOracleStep` with the sizes and their
length read through the closure at RDX, and one state meets `DriftsortMainCall`: RDI `0x1000` with the array
`List.range 21`, RSI 21, RDX `0x3000` with the closure, 21 zero sizes at `0x2000`, `memcpy`'s entry in its GOT
slot, RSP `0x10000` with the return address `0x4002d2` and the 5160 bytes below it present, DF clear. -/
theorem driftsortMainContractSatisfiable :
    DriftsortMainContract (sortOracleStep (fun s => readWord s.dmem (readWord s.dmem s.regs.rdx.toNat))
      (fun s => readWord s.dmem (readWord s.dmem s.regs.rdx.toNat + 8))) ∧
      ∃ (s : MachineData) (captures sizesAt : Nat) (sizes xs : List Nat) (ret : Int64),
        DriftsortMainCall s captures sizesAt sizes xs ret := by
  refine ⟨fun s captures sizesAt sizes xs ret call => .step _ _ rfl fun t reached => ?_, ?_⟩
  · subst reached
    have closure : readWord s.dmem s.regs.rdx.toNat = captures := by
      simp [readWord, call.closure]
    refine .done _ (sortOracleReturned call.toSortCall _ _ ?_ ?_ _)
    · show readWord s.dmem (readWord s.dmem s.regs.rdx.toNat) = sizesAt
      rw [closure]
      simp [readWord, call.capturedPointer]
    · show readWord s.dmem (readWord s.dmem s.regs.rdx.toNat + 8) = sizes.length
      rw [closure]
      simp [readWord, call.capturedLength]
  have order : WordsAt driftsortWitnessMemory 0x1000 (List.range 21) := by
    unfold driftsortWitnessMemory; words_at
  have sizes : WordsAt driftsortWitnessMemory 0x2000 (List.replicate 21 0) := by
    unfold driftsortWitnessMemory; words_at
  have closure : WordsAt driftsortWitnessMemory 0x3000 [0x3008, 0x2000, 21] := by
    unfold driftsortWitnessMemory; words_at
  have memcpy : WordsAt driftsortWitnessMemory memcpySlot [memcpyEntry] := by
    unfold driftsortWitnessMemory; words_at
  have returnSlot : WordsAt driftsortWitnessMemory 0x10000 [0x4002d2] := by
    unfold driftsortWitnessMemory; words_at
  have window : (driftsortWitnessMemory.loadInt (BitVec.ofNat 64 (0x10000 - 5160)) 5160).isSome := by
    unfold driftsortWitnessMemory
    repeat refine (keepsPresent_writeWords _ _ _).loadInt_isSome ?_
    exact storedPresent _ _ _ (by decide)
  exact ⟨driftsortWitnessState, 0x3008, 0x2000, List.replicate 21 0, List.range 21, 0x4002d2,
    ⟨⟨order, rfl, ⟨List.nodup_range, fun x mem => by simpa using mem⟩, sizes, rfl, returnSlot 0 (by decide),
      ⟨by decide, window⟩, by decide, by decide, by decide, by unfold Apart; decide, by unfold Apart; decide,
      by unfold Apart; decide⟩,
    closure 0 (by decide), closure 1 (by decide), closure 2 (by decide), by unfold Apart; decide,
    memcpy 0 (by decide), by unfold Apart; decide, by decide⟩⟩

end StackOffsetsX64.SortContracts
