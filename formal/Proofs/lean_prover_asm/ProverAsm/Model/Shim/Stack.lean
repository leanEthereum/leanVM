module

public import ProverAsm.Model.Shim.Ops
public import ProverAsm.Model.Execute.Decode
public import ProverAsm.Model.Execute.GInj
public import Spec.LeanIsa
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# `Program::new`'s stacked bytecode is the specification's

`stackBytecode_map` (the main fact): the stacked bytecode `isa::Program::new` builds
(`stackBytecode`, word `(3 + i) · n + pc` the tuple word `i` of instruction `pc`, the other words
zero), read as `K` words, is `bytecodeWords prog` of the statement's program, for instructions
`ops` whose statement encoding is the program's (`Op.toIsa`). `Program::new`'s check passes on it
(`programNew_okOr`). `logBytecode_eq`: `log2_strict(prog.len())` is the program's `logSize`.
-/

namespace ProverAsm.Model.Shim

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Arithmetization
open ProverAsm.Model.Execute

@[expose] public section

/-! ## Lookups -/

/-- With distinct keys, `lookup` finds exactly the entries. -/
theorem lookup_eq_some_iff {β : Type} {l : List (Nat × β)} (hd : l.Pairwise fun a b ↦ a.1 ≠ b.1)
    {pc : Nat} {v : β} : l.lookup pc = some v ↔ (pc, v) ∈ l := by
  induction l with
  | nil => simp
  | cons e es ih =>
    obtain ⟨k, w⟩ := e
    rw [List.pairwise_cons] at hd
    by_cases h : pc = k
    · subst h
      have hn : ∀ v, (pc, v) ∉ es := fun v hv ↦ hd.1 _ hv rfl
      simp [hn, eq_comm]
    · have hb : (pc == k) = false := beq_false_of_ne h
      simp [List.lookup, hb, ih hd.2, h]

/-! ## Writes into an array -/

/-- **A run of writes** to an array: with distinct indices, word `j` is the one written at `j`, or
the array's own. -/
theorem foldl_setIfInBounds_getElem? :
    ∀ (ws : List (Nat × Nat)) (a : Array Nat) (j : Nat), (ws.Pairwise fun x y ↦ x.1 ≠ y.1) →
      (ws.foldl (fun a w ↦ a.setIfInBounds w.1 w.2) a)[j]? =
        if j < a.size then some ((ws.lookup j).getD (a[j]?.getD 0)) else none
  | [], a, j, _ => by
    simp only [List.foldl_nil, List.lookup_nil, Option.getD_none]
    by_cases h : j < a.size
    · rw [ite_eq_left h, Array.getElem?_eq_getElem h, Option.getD_some]
    · rw [ite_eq_right h]; exact Array.getElem?_eq_none (by omega)
  | (q, w) :: rest, a, j, hd => by
    rw [List.foldl_cons, foldl_setIfInBounds_getElem? rest _ j (List.pairwise_cons.mp hd).2,
      Array.size_setIfInBounds, Array.getElem?_setIfInBounds]
    by_cases hj : j < a.size
    · rw [ite_eq_left hj, ite_eq_left hj]
      congr 1
      by_cases hq : q = j
      · subst hq
        have hnone : rest.lookup q = none := by
          rw [List.lookup_eq_none_iff]
          intro p hp
          simpa using (List.pairwise_cons.mp hd).1 p hp
        simp [hnone, hj]
      · have hne : (j == q) = false := by simpa using Ne.symm hq
        simp [List.lookup_cons, hne, hq]
    · rw [ite_eq_right hj, ite_eq_right hj]

theorem foldl_setIfInBounds_size (ws : List (Nat × Nat)) (a : Array Nat) :
    (ws.foldl (fun a w ↦ a.setIfInBounds w.1 w.2) a).size = a.size := by
  induction ws generalizing a with
  | nil => rfl
  | cons w ws ih => rw [List.foldl_cons, ih, Array.size_setIfInBounds]

/-! ## The stacked words -/

theorem index_div_mod {n s pc : Nat} (hn : 0 < n) (h : pc < n) :
    (s * n + pc) / n = s ∧ (s * n + pc) % n = pc := by
  rw [Nat.div_mod_unique hn]
  exact ⟨by rw [Nat.mul_comm]; omega, h⟩

theorem stackWrites_pairwise {n : Nat} (hn : 0 < n) (tuples : List (List Nat)) :
    (stackWrites n tuples).Pairwise fun x y ↦ x.1 ≠ y.1 := by
  unfold stackWrites
  rw [List.pairwise_flatMap]
  refine ⟨fun pc hpc ↦ ?_, ?_⟩
  · rw [List.pairwise_map]
    refine List.pairwise_lt_range.imp fun {i i'} hii' heq ↦ ?_
    have hpc' := List.mem_range.mp hpc
    have := (index_div_mod (s := opcodeSlot + i) hn hpc').1
    have h2 := (index_div_mod (s := opcodeSlot + i') hn hpc').1
    simp only at heq
    rw [heq] at this
    omega
  · refine List.Pairwise.imp_of_mem (fun {pc pc'} hpc hpc' hlt x hx y hy heq ↦ ?_)
      List.pairwise_lt_range
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    obtain ⟨i', -, rfl⟩ := List.mem_map.mp hy
    have h1 := (index_div_mod (s := opcodeSlot + i) hn (List.mem_range.mp hpc)).2
    have h2 := (index_div_mod (s := opcodeSlot + i') hn (List.mem_range.mp hpc')).2
    simp only at heq
    rw [heq] at h1
    omega

/-- **The stacked bytecode's word `s · n + pc`**: tuple word `s - 3` of instruction `pc` for a slot
`3 ≤ s < 15`, zero for another of the sixteen. -/
theorem stackBytecode_getElem? {tuples : List (List Nat)} {n s pc : Nat} (hn : tuples.length = n)
    (hs : s < 16) (hpc : pc < n) :
    (stackBytecode tuples)[s * n + pc]? =
      some (if 3 ≤ s ∧ s < 15 then (tuples.getD pc []).getD (s - 3) 0 else 0) := by
  subst hn
  have hn : 0 < tuples.length := by omega
  unfold stackBytecode
  rw [foldl_setIfInBounds_getElem? _ _ _ (stackWrites_pairwise hn tuples), Array.size_replicate]
  have hj : s * tuples.length + pc < tuples.length <<< busBits := by
    rw [Nat.shiftLeft_eq, busBits]
    have : (s + 1) * tuples.length ≤ 2 ^ 4 * tuples.length := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul] at this
    omega
  rw [ite_eq_left hj]
  congr 1
  by_cases hin : 3 ≤ s ∧ s < 15
  · rw [ite_eq_left hin]
    have hmem : (s * tuples.length + pc, (tuples.getD pc []).getD (s - 3) 0) ∈
        stackWrites tuples.length tuples := by
      unfold stackWrites
      refine List.mem_flatMap.mpr ⟨pc, List.mem_range.mpr hpc, List.mem_map.mpr ⟨s - 3,
        List.mem_range.mpr (by omega), ?_⟩⟩
      rw [show opcodeSlot + (s - 3) = s by unfold opcodeSlot; omega]
    rw [(lookup_eq_some_iff (stackWrites_pairwise hn tuples)).mpr hmem]
    rfl
  · rw [ite_eq_right hin]
    have hnone : (stackWrites tuples.length tuples).lookup (s * tuples.length + pc) = none := by
      cases hl : (stackWrites tuples.length tuples).lookup (s * tuples.length + pc) with
      | none => rfl
      | some v =>
        exfalso
        have hm := (lookup_eq_some_iff (stackWrites_pairwise hn tuples)).mp hl
        unfold stackWrites at hm
        obtain ⟨pc', hpc', hm⟩ := List.mem_flatMap.mp hm
        obtain ⟨i, hi, hq⟩ := List.mem_map.mp hm
        have heq := congrArg Prod.fst hq
        simp only at heq
        have h2 := (index_div_mod (s := opcodeSlot + i) hn (List.mem_range.mp hpc')).1
        have h3 := (index_div_mod (s := s) hn hpc).1
        rw [heq] at h2
        have := List.mem_range.mp hi
        unfold opcodeSlot at h2
        omega
    rw [hnone, Option.getD_none]
    simp [hj]

/-! ## An instruction's tuple -/

theorem gPowWord_lt : ∀ k < 6, gPowWord k = 2 ^ k := by decide +kernel

theorem gPowWord_zero : gPowWord 0 = 1 := gPowWord_lt 0 (by omega)
theorem gPowWord_one : gPowWord 1 = 2 := gPowWord_lt 1 (by omega)
theorem gPowWord_two : gPowWord 2 = 4 := gPowWord_lt 2 (by omega)
theorem gPowWord_three : gPowWord 3 = 8 := gPowWord_lt 3 (by omega)
theorem gPowWord_four : gPowWord 4 = 16 := gPowWord_lt 4 (by omega)
theorem gPowWord_five : gPowWord 5 = 32 := gPowWord_lt 5 (by omega)

/-- An instruction's tuple passes the verifier's check of its slots. -/
theorem encode_valid (op : Op) : ∃ t, encode op = some t ∧
    instructionValid (fun s ↦ if 3 ≤ s then t.getD (s - 3) 0 else 0) = true := by
  cases op with
  | xor a b c =>
    refine ⟨_, rfl, ?_⟩
    simp [instructionValid, List.range, List.range.loop, gPowWord_zero]
  | mul a b c =>
    refine ⟨_, rfl, ?_⟩
    simp [instructionValid, List.range, List.range.loop, gPowWord_one]
  | jump a b c =>
    refine ⟨_, rfl, ?_⟩
    simp [instructionValid, List.range, List.range.loop, gPowWord_four]
  | set o k =>
    refine ⟨_, rfl, ?_⟩
    simp [instructionValid, List.range, List.range.loop, gPowWord_two]
  | deref o1 o2 o3 mode =>
    refine ⟨_, rfl, ?_⟩
    cases mode <;> simp [instructionValid, List.range, List.range.loop, gPowWord_three]
  | keccak m tail b8 cap out x flags =>
    have hv := (decodeFlags_word flags).2
    simp only [encode, hv, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    simp [instructionValid, List.range, List.range.loop, gPowWord_five, hv]

theorem isPowerOfTwo_two_pow : ∀ n : Nat, (2 ^ n).isPowerOfTwo
  | 0 => Nat.isPowerOfTwo_one
  | n + 1 => by
    rw [Nat.pow_succ]; exact Nat.isPowerOfTwo_mul_two_of_isPowerOfTwo (isPowerOfTwo_two_pow n)


theorem kOf_gPowWord (e : Nat) : kOf (gPowWord e) = g ^ e := kOf_lane _

theorem getD_ge {t : List Nat} {i : Nat} (h : t.length ≤ i) : t.getD i 0 = 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem busBits_eq : busBits = 4 := rfl

theorem kOf_zero : kOf 0 = 0 := rfl

theorem kOf_one : kOf 1 = 1 := rfl

/-- **An instruction's tuple is the specification's bus entry**: `encode`'s twelve words, read as
`K` words, are `busEntry` of the statement's encoding (`Op.toIsa`). -/
theorem encode_slots (op : Op) : ∃ t, encode op = some t ∧ t.length = 12 ∧
    ∀ (i : Nat) (hi : i < 13), kOf (t.getD i 0) = (busEntry op.toIsa)[i] := by
  cases op with
  | xor a b c =>
    refine ⟨[gPowWord 0, gPowWord a, gPowWord b, gPowWord c, 0, 0, 0, 0, 0, 0, 0, 0], rfl, rfl,
      fun i hi ↦ ?_⟩
    interval_cases i <;> simp [Op.toIsa, busEntry, kOf_gPowWord, kOf_zero, Opcode.busCode]
  | mul a b c =>
    refine ⟨[gPowWord 1, gPowWord a, gPowWord b, gPowWord c, 0, 0, 0, 0, 0, 0, 0, 0], rfl, rfl,
      fun i hi ↦ ?_⟩
    interval_cases i <;> simp [Op.toIsa, busEntry, kOf_gPowWord, kOf_zero, Opcode.busCode]
  | jump a b c =>
    refine ⟨[gPowWord 4, gPowWord a, gPowWord b, gPowWord c, 0, 0, 0, 0, 0, 0, 0, 0], rfl, rfl,
      fun i hi ↦ ?_⟩
    interval_cases i <;> simp [Op.toIsa, busEntry, kOf_gPowWord, kOf_zero, Opcode.busCode]
  | set o k =>
    refine ⟨[gPowWord 2, gPowWord o, k.c0.lane.toNat, k.c1.lane.toNat, k.c2.lane.toNat, 0, 0, 0,
      0, 0, 0, 0], rfl, rfl, fun i hi ↦ ?_⟩
    interval_cases i <;>
      simp [Op.toIsa, busEntry, kOf_gPowWord, kOf_zero, Opcode.busCode, kOf_lane, E.limb]
  | deref o1 o2 o3 mode =>
    cases mode <;>
    · refine ⟨[gPowWord 3, gPowWord o1, gPowWord o2, gPowWord o3, _, _, 0, 0, 0, 0, 0, 0], rfl,
        rfl, fun i hi ↦ ?_⟩
      interval_cases i <;>
        simp [Op.toIsa, busEntry, kOf_gPowWord, kOf_zero, kOf_one, Opcode.busCode, derefFlags]
  | keccak m tail b8 cap out x flags =>
    have hv := (decodeFlags_word flags).2
    refine ⟨[gPowWord 5, gPowWord m[0], gPowWord m[1], gPowWord m[2], gPowWord m[3],
      gPowWord tail, gPowWord b8, gPowWord cap, gPowWord out, gPowWord x[0], gPowWord x[1],
      (keccakFlagWord flags).lane.toNat], ?_, rfl, fun i hi ↦ ?_⟩
    · simp only [encode, hv, ↓reduceIte]; rfl
    · interval_cases i <;>
        simp [Op.toIsa, busEntry, kOf_gPowWord, kOf_zero, Opcode.busCode, kOf_lane, quad, pair]

/-! ## The stacked bytecode is `bytecodeWords` -/

theorem flatMap_getElem? {α β : Type} (l : List α) (f : α → List β) (m : Nat)
    (hf : ∀ a ∈ l, (f a).length = m) :
    ∀ i r, r < m → (l.flatMap f)[i * m + r]? = l[i]?.bind fun a ↦ (f a)[r]?
  | 0, r, hr => by
    cases l with
    | nil => simp
    | cons a l =>
      rw [List.flatMap_cons, Nat.zero_mul, Nat.zero_add,
        List.getElem?_append_left (by rw [hf a (by simp)]; exact hr)]
      rfl
  | i + 1, r, hr => by
    cases l with
    | nil => simp
    | cons a l =>
      rw [List.flatMap_cons, show (i + 1) * m + r = (f a).length + (i * m + r) by
          rw [hf a (by simp)]; rw [Nat.add_mul, Nat.one_mul]; omega,
        List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        flatMap_getElem? l f m (fun a' ha' ↦ hf a' (by simp [ha'])) i r hr]
      rfl

theorem length_bytecodeWords (prog : LeanIsaProgram) :
    (bytecodeWords prog).length = 2 ^ prog.logSize * 16 := by
  unfold bytecodeWords
  simp [List.length_flatMap]
  omega

theorem bytecodeWords_getElem? (prog : LeanIsaProgram) {s pc : Nat} (hs : s < 16)
    (hpc : pc < 2 ^ prog.logSize) :
    (bytecodeWords prog)[s * 2 ^ prog.logSize + pc]? =
      some (instructionSlots (prog.instructions ⟨pc, hpc⟩))[s] := by
  unfold bytecodeWords
  rw [flatMap_getElem? _ _ (2 ^ prog.logSize) (fun a _ ↦ by simp) s pc hpc]
  simp [hs, hpc]

theorem instr_eq {ops : List Op} {prog : LeanIsaProgram}
    (hmap : ops.map Op.toIsa = (List.finRange (2 ^ prog.logSize)).map prog.instructions)
    {pc : Nat} (hpc : pc < 2 ^ prog.logSize) (hpc' : pc < ops.length) :
    prog.instructions ⟨pc, hpc⟩ = (ops[pc]'hpc').toIsa := by
  have h1 := List.getElem_of_eq hmap (show pc < (ops.map Op.toIsa).length by simpa using hpc')
  simp only [List.getElem_map, List.getElem_finRange] at h1
  simpa using h1.symm

/-- The sixteen slots of an instruction's tuple, read as `K` words, are `instructionSlots` of its
encoding. -/
theorem slot_eq {op : Op} {t : List Nat} (hlen : t.length = 12)
    (key : ∀ (i : Nat) (hi : i < 13), kOf (t.getD i 0) = (busEntry op.toIsa)[i]) :
    ∀ s (hs : s < 16), kOf (if 3 ≤ s ∧ s < 15 then t.getD (s - 3) 0 else 0) =
      (instructionSlots op.toIsa)[s] := by
  have h12 : kOf (t.getD 12 0) = kOf 0 := by
    rw [getD_ge (by omega)]
  intro s hs
  have k12 := key 12 (by omega)
  rw [h12, kOf_zero] at k12
  have k0 := key 0 (by omega)
  have k1 := key 1 (by omega)
  have k2 := key 2 (by omega)
  have k3 := key 3 (by omega)
  have k4 := key 4 (by omega)
  have k5 := key 5 (by omega)
  have k6 := key 6 (by omega)
  have k7 := key 7 (by omega)
  have k8 := key 8 (by omega)
  have k9 := key 9 (by omega)
  have k10 := key 10 (by omega)
  have k11 := key 11 (by omega)
  have k12' : (busEntry op.toIsa)[12] = 0 := k12.symm
  clear h12 k12 key
  interval_cases s <;> simp [instructionSlots, kOf_zero, k12'] at k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 ⊢ <;> assumption

/-- **The stacked bytecode `Program::new` builds is the specification's**: of instructions `ops`
whose statement encoding is `prog`'s, read as `K` words, `bytecodeWords prog`. -/
theorem stackBytecode_map {ops : List Op} {prog : LeanIsaProgram}
    (hmap : ops.map Op.toIsa = (List.finRange (2 ^ prog.logSize)).map prog.instructions) :
    (stackBytecode (ops.map fun op ↦ (encode op).getD [])).map kOf =
      (bytecodeWords prog).toArray := by
  have hlen : ops.length = 2 ^ prog.logSize := by simpa using congrArg List.length hmap
  have hsize : (stackBytecode (ops.map fun op ↦ (encode op).getD [])).size =
      2 ^ prog.logSize * 16 := by
    unfold stackBytecode
    rw [foldl_setIfInBounds_size, Array.size_replicate, List.length_map, hlen, Nat.shiftLeft_eq]
    rfl
  apply Array.ext_getElem?
  intro j
  rw [Array.getElem?_map, show (bytecodeWords prog).toArray[j]? = (bytecodeWords prog)[j]? from
    List.getElem?_toArray ..]
  by_cases hj : j < 2 ^ prog.logSize * 16
  · obtain ⟨s, pc, hs, hpc, rfl⟩ : ∃ s pc, s < 16 ∧ pc < 2 ^ prog.logSize ∧
        j = s * 2 ^ prog.logSize + pc := by
      have hpos : 0 < 2 ^ prog.logSize := Nat.two_pow_pos _
      refine ⟨j / 2 ^ prog.logSize, j % 2 ^ prog.logSize, ?_, Nat.mod_lt _ hpos, ?_⟩
      · rw [Nat.div_lt_iff_lt_mul hpos]; omega
      · have := Nat.div_add_mod j (2 ^ prog.logSize); rw [Nat.mul_comm] at this; omega
    have hpc' : pc < ops.length := by omega
    have hL : (ops.map fun op ↦ (encode op).getD []).length = 2 ^ prog.logSize := by simp [hlen]
    have hst := stackBytecode_getElem? (tuples := ops.map fun op ↦ (encode op).getD []) hL hs hpc
    rw [hst, bytecodeWords_getElem? prog hs hpc]
    obtain ⟨t, het, hl, key⟩ := encode_slots (ops[pc]'hpc')
    have hget : (ops.map fun op ↦ (encode op).getD []).getD pc [] = t := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpc', het]
    simp only [Option.map_some, hget]
    rw [instr_eq hmap hpc hpc']
    exact congrArg some (slot_eq hl key s hs)
  · rw [Array.getElem?_eq_none (by omega), List.getElem?_eq_none (by
      rw [length_bytecodeWords]; omega)]
    rfl

/-- `log2_strict_usize(program.prog.len())`. -/
def log2Strict (n : Nat) : Nat := Nat.log2 n

theorem log2Strict_eq {ops : List Op} {prog : LeanIsaProgram}
    (hmap : ops.map Op.toIsa = (List.finRange (2 ^ prog.logSize)).map prog.instructions) :
    log2Strict ops.length = prog.logSize := by
  have hlen : ops.length = 2 ^ prog.logSize := by simpa using congrArg List.length hmap
  rw [hlen]; exact Nat.log2_two_pow

/-! ## `Program::new`'s check -/

theorem instructionValid_congr {f g : Nat → Nat} (h : ∀ k < 16, f k = g k) :
    instructionValid f = instructionValid g := by
  have hz : ∀ first, (List.range 16).all (fun s ↦ s < first || f s == 0) =
      (List.range 16).all (fun s ↦ s < first || g s == 0) := by
    intro first
    refine Bool.eq_iff_iff.mpr ?_
    simp only [List.all_eq_true, List.mem_range]
    constructor <;> intro H s hs <;> simpa [h s hs] using H s hs
  simp only [instructionValid, hz, h 0 (by omega), h 1 (by omega), h 2 (by omega),
    h 3 (by omega), h 7 (by omega), h 8 (by omega), h 14 (by omega)]

/-- **`Program::new`'s checks pass** on the instructions of a program of `2^n < 2^30`, with the
stacked bytecode. -/
theorem programNew_okOr {ops : List Op} {n : Nat} (hn : ops.length = 2 ^ n) (hlog : n < 30) :
    OkOr (programNew ops) (stackBytecode (ops.map fun op ↦ (encode op).getD [])) := by
  unfold programNew encodeAll
  have hm := OkOr.mapM (f := fun op ↦ match encode op with
      | some t => (Pure.pure t : Dec (List Nat))
      | none => fail badProgram) (g := fun op ↦ (encode op).getD []) ops fun op _ ↦ by
    obtain ⟨t, ht, -⟩ := encode_valid op
    rw [ht]
    exact OkOr.pure t
  refine hm.bind ?_
  suffices hv : bytecodeValid (stackBytecode (ops.map fun op ↦ (encode op).getD [])) = true by
    simp only [hv, ↓reduceIte]; exact OkOr.pure _
  have hL : (ops.map fun op ↦ (encode op).getD []).length = 2 ^ n := by simp [hn]
  have hsize : (stackBytecode (ops.map fun op ↦ (encode op).getD [])).size = 2 ^ n * 16 := by
    unfold stackBytecode
    rw [foldl_setIfInBounds_size, Array.size_replicate, hL, Nat.shiftLeft_eq]
    rfl
  have hsh : (2 ^ n * 16) >>> busBits = 2 ^ n := by
    rw [busBits_eq, Nat.shiftRight_eq_div_pow]; omega
  unfold bytecodeValid
  simp only [hsize, hsh]
  simp only [Nat.shiftLeft_eq, busBits_eq]
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range]
  refine ⟨⟨⟨isPowerOfTwo_two_pow n, trivial⟩, Nat.pow_le_pow_right (by omega) (by omega)⟩, ?_⟩
  intro pc hpc
  have hpc' : pc < ops.length := by omega
  obtain ⟨t, het, hl, -⟩ := encode_slots (ops[pc]'hpc')
  obtain ⟨t', het', hv⟩ := encode_valid (ops[pc]'hpc')
  rw [het] at het'
  cases het'
  rw [← hv]
  refine instructionValid_congr fun k hk ↦ ?_
  have := stackBytecode_getElem? (tuples := ops.map fun op ↦ (encode op).getD []) hL hk hpc
  have hget : (ops.map fun op ↦ (encode op).getD []).getD pc [] = t := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpc', het]
  rw [hget] at this
  rw [Array.getD_eq_getD_getElem?, this]
  simp only [Option.getD_some]
  by_cases h3 : 3 ≤ k
  · by_cases h15 : k < 15
    · rw [ite_eq_left ⟨h3, h15⟩, ite_eq_left h3]
    · rw [ite_eq_right (by omega), ite_eq_left h3, getD_ge (by omega)]
  · rw [ite_eq_right (by omega), ite_eq_right h3]

end

end ProverAsm.Model.Shim
