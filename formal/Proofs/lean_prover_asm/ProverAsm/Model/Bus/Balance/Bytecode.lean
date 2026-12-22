module

public import ProverAsm.Model.Bus.Balance.Equiv
public import Spec.Prover.Columns
import Mathlib.Tactic.IntervalCases

/-!
# The bytecode the bus reads

The prover's layout is `buildLayout (bytecodeWords prog) …` (`witness?`), so the bytecode the bus
reads is the program's sixteen slots of `2^logSize` words, slot by slot, the first three slots
zero (`instructionSlots`), as `Program::new` stacks it (`crates/isa`). `proveBalance_eq_busFast`'s
hypotheses on the bytecode hold of every witness (`witness_bytecode_length`,
`witness_bytecode_zero`), and `proveBalance_eq_busFast_witness` drops them.
-/

@[expose] public section

namespace ProverAsm.Model.Bus.Balance

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol.Verifier
  LeanVM.Prover

/-- `log2Strict` of a power of two. -/
theorem log2Strict_two_pow (n : Nat) : log2Strict (2 ^ n) = some n := by
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  have hand : 2 ^ n &&& (2 ^ n - 1) = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow]
    simp only [Nat.zero_testBit, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    by_cases h : n = i <;> simp [h]
  have hbl : bitLength (2 ^ n) = n + 1 := by
    simp [bitLength, Nat.log2_two_pow]
  simp [log2Strict, hpos, hand, hbl]

/-- One slot's words: slot `s` of every instruction. -/
private def slotWords (prog : LeanIsaProgram) (s : Fin 16) : List K :=
  (List.finRange (2 ^ prog.logSize)).map fun i ↦ (instructionSlots (prog.instructions i))[s]

private theorem bytecodeWords_eq (prog : LeanIsaProgram) :
    bytecodeWords prog = (List.finRange 16).flatMap (slotWords prog) := rfl

/-- The bytecode has sixteen slots of `2^logSize` words. -/
theorem length_bytecodeWords (prog : LeanIsaProgram) :
    (bytecodeWords prog).length = 2 ^ prog.logSize * 2 ^ busBits := by
  rw [bytecodeWords_eq, List.length_flatMap]
  simp only [slotWords, List.length_map, List.length_finRange, List.map_const',
    List.sum_replicate_nat, busBits]
  omega

/-- The bytecode's first three slots are zero: every instruction's slots `0` to `2` are. -/
theorem bytecodeWords_zero (prog : LeanIsaProgram) :
    ∀ i < 3 * 2 ^ prog.logSize, (bytecodeWords prog).getD i 0 = 0 := by
  intro i hi
  have hsplit : List.finRange 16 = (List.finRange 16).take 3 ++ (List.finRange 16).drop 3 :=
    (List.take_append_drop 3 _).symm
  have hhead : ∀ x ∈ ((List.finRange 16).take 3).flatMap (slotWords prog), x = 0 := by
    intro x hx
    obtain ⟨s, hs, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    have hs3 : s.1 < 3 := by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hs
      simp only [List.getElem_take, List.getElem_finRange, Fin.val_cast]
      simp only [List.length_take, List.length_finRange] at hk
      omega
    obtain ⟨s, hs16⟩ := s
    simp only at hs3
    interval_cases s <;> rfl
  have hlen : (((List.finRange 16).take 3).flatMap (slotWords prog)).length = 3 * 2 ^ prog.logSize := by
    rw [List.length_flatMap]
    simp only [slotWords, List.length_map, List.length_finRange, List.map_const',
      List.sum_replicate_nat, List.length_take, show min 3 16 = 3 from rfl]
  rw [bytecodeWords_eq, hsplit, List.flatMap_append, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega), Option.getD_some]
  exact hhead _ (List.getElem_mem _)

/-- The layout `buildLayout` derives from a program's bytecode holds that bytecode, at the
program's log-size. -/
theorem buildLayout_bytecodeWords {prog : LeanIsaProgram} {logMemory : Nat} {rows : List Nat}
    {layout : Layout} (h : buildLayout (bytecodeWords prog) logMemory rows = some layout) :
    layout.bytecode = bytecodeWords prog ∧ layout.logBytecode = prog.logSize := by
  have hlog : log2Strict (bytecodeWords prog).length = some (prog.logSize + busBits) := by
    rw [length_bytecodeWords, ← Nat.pow_add, log2Strict_two_pow]
  unfold buildLayout at h
  rw [hlog] at h
  simp only at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    exact ⟨rfl, Nat.add_sub_cancel _ _⟩
  · exact absurd h (by simp)

/-- The prover's layout holds the program's bytecode at its log-size. -/
theorem witness_layout {prog : LeanIsaProgram} {input : PublicInput} {t : Execution prog}
    {W : Witness} (h : witness? prog input t = some W) :
    W.layout.bytecode = bytecodeWords prog ∧ W.layout.logBytecode = prog.logSize := by
  unfold witness? at h
  split at h
  · dsimp only at h
    split at h
    · split at h
      · obtain ⟨layout, hl, rfl⟩ := Option.map_eq_some_iff.1 h
        exact buildLayout_bytecodeWords hl
      · exact absurd h (by simp)
    · exact absurd h (by simp)
  · exact absurd h (by simp)

/-- `proveBalance_eq_busFast`'s length hypothesis, of every witness. -/
theorem witness_bytecode_length {prog : LeanIsaProgram} {input : PublicInput}
    {t : Execution prog} {W : Witness} (h : witness? prog input t = some W) :
    W.layout.bytecode.length = 2 ^ W.layout.logBytecode * 2 ^ busBits := by
  obtain ⟨hb, hl⟩ := witness_layout h
  rw [hb, hl, length_bytecodeWords]

/-- `proveBalance_eq_busFast`'s zero-slot hypothesis, of every witness. -/
theorem witness_bytecode_zero {prog : LeanIsaProgram} {input : PublicInput}
    {t : Execution prog} {W : Witness} (h : witness? prog input t = some W) :
    ∀ i < 3 * 2 ^ W.layout.logBytecode, W.layout.bytecode.getD i 0 = 0 := by
  obtain ⟨hb, hl⟩ := witness_layout h
  rw [hb, hl]
  exact bytecodeWords_zero prog

/-- **`prove_balance` is the bus phase of the prover's witness**: `proveBalance_eq_busFast` at the
layout and the columns `witness?` gives, with no hypothesis left. -/
theorem proveBalance_eq_busFast_witness {prog : LeanIsaProgram} {input : PublicInput}
    {t : Execution prog} {W : Witness} (h : witness? prog input t = some W) :
    (proveBalance
      (frameworkPush W.layout.logMemory W.layout.logBytecode ++ W.layout.push.map tableBlock)
      (frameworkPull W.layout.logMemory W.layout.logBytecode ++ W.layout.pull.map tableBlock)
      (W.layout.count.map tableBlock) W.cols W.layout.bytecode.toArray
      [ownersOf 3 W.layout.push, ownersOf 3 W.layout.pull, ownersOf 0 W.layout.count] tableSpans
      (specLeaves W.layout W.cols)).bind (fun _ ↦ .ret ()) = busFast W.layout W.cols :=
  proveBalance_eq_busFast W.layout W.cols (witness_bytecode_length h) (witness_bytecode_zero h)

end ProverAsm.Model.Bus.Balance

end
