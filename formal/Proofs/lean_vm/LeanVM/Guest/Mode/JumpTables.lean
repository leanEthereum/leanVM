module

import all LeanVM.Guest.Data.Functions
public import LeanVM.Core.Memory.Walk
public import LeanVM.Guest.Data.Pows
public import LeanVM.Guest.Data.FrameSizes
public import LeanVM.Guest.Data.Functions
import LeanVM.Guest.Bytecode
public import LeanVM.Guest.JumpTable
public import LeanVM.Guest.JumpTable.Keys
import LeanVM.Guest.OffsetWord
import LeanVM.Guest.Exec

/-!
# `__jump_tables` for the mode walk

`__jump_tables` (function `0`, from pc `0`) has no walk: it is straight-line `SET`s, which the
walk's environment (`Mode.Env`, its table `Data.jtTrie` over the cells from `jtLo`, `main`'s cells
`Data.mainCells`, up to `jtHi`, past the slots `Data.jtSlots`, `Data.powTree` naming its words) reads
as written before `main` starts. `jtSlots`,
the kernel's check of its code: instruction `i` sets cell `jtLo + i` to the word `g^t` of the
table's target `t` there (`f0_slot`), and the instructions are exactly the cells from `jtLo` to
`jtHi` (`jt_span`). So a run of it writes every cell of the walk's jump table run (`jtRng`) with
the words `EnvOk` asks for, the state `Inv` starts `main` from.

`Data.jtTrie` maps a slot `s` to the exponent `t` of the target `g^t` the checker expects there.
`JumpTable.jtOk` checks, at every entry `(s, t)` of the trie, that instruction `s - Data.mainCells` of
`__jump_tables` is `SET s, k0, 0, 0` with `Data.powTree` giving `k0 ↦ t`, from the kernel's walks of the trie's keys
(`JumpTable.Keys`) and of the code (`f0_slot`). So the table the checks read is the one `__jump_tables` writes
(`JumpTable.jt_of_jumpTables`).
-/

namespace LeanVM.Guest.Mode

open LeanVM.Core LeanVM.Guest LeanVM.Guest.Exec LeanVM.Core.Memory

@[expose] public section

/-- Instruction `i` of `__jump_tables` sets cell `jtLo + i` to the word of the table's target there. -/
noncomputable def slotOk (i : ℕ) : OffsetInstruction → Bool
  | .set o k0 k1 k2 => o == Data.mainCells + i && k1 == 0 && k2 == 0 &&
      match Data.jtTrie.get (Data.mainCells + i) with
      | some t => Data.powTree.find k0 == some t
      | none => false
  | _ => false

private theorem nat_beq (a b : ℕ) : Nat.beq a b = (a == b) :=
  Bool.eq_iff_iff.mpr (by simp)

/-- `slotOk` on the kernel's own operations. -/
private noncomputable def slotOkR (i : ℕ) : OffsetInstruction → Bool
  | .set o k0 k1 k2 => Nat.beq o (Nat.add Data.mainCells i) && Nat.beq k1 0 && Nat.beq k2 0 &&
      Option.rec false (fun t ↦ Option.rec false (Nat.beq · t) (Data.powTree.find k0))
        (Data.jtTrie.get (Nat.add Data.mainCells i))
  | _ => false

private theorem slotOkR_eq : slotOkR = slotOk := by
  funext i ins
  cases ins with
  | set o k0 k1 k2 =>
    simp only [slotOkR, slotOk, nat_beq, Nat.add_eq]
    cases Data.jtTrie.get (Data.mainCells + i) <;> cases Data.powTree.find k0 <;> simp
  | _ => rfl

/-- `walkOk chk j l && k (j + l.length)`, by the recursor: the walk of one chunk, `k` the walk of
the chunks after it. -/
private noncomputable def walkR (chk : ℕ → OffsetInstruction → Bool) (l : List OffsetInstruction)
    (k : ℕ → Bool) (j : ℕ) : Bool :=
  List.rec (motive := fun _ ↦ ℕ → Bool) k (fun x _ r j ↦ chk j x && r (Nat.succ j)) l j

/-- `walkOk chk j cs.flatten`, chunk by chunk. -/
private noncomputable def walkChunksR (chk : ℕ → OffsetInstruction → Bool) (cs : List (List OffsetInstruction))
    (j : ℕ) : Bool :=
  List.rec (motive := fun _ ↦ ℕ → Bool) (fun _ ↦ true) (fun c _ r j ↦ walkR chk c r j) cs j

private theorem walkR_eq (chk : ℕ → OffsetInstruction → Bool) (k : ℕ → Bool) :
    ∀ (l : List OffsetInstruction) (j : ℕ), walkR chk l k j = (walkOk chk j l && k (j + l.length))
  | [], j => by simp [walkR, walkOk]
  | x :: l, j => by
    show (chk j x && walkR chk l k (j + 1)) = _
    rw [walkR_eq chk k l (j + 1), walkOk, Bool.and_assoc, List.length_cons, Nat.add_assoc,
      Nat.add_comm 1]

private theorem walkChunksR_eq (chk : ℕ → OffsetInstruction → Bool) :
    ∀ (cs : List (List OffsetInstruction)) (j : ℕ), walkChunksR chk cs j = walkOk chk j cs.flatten
  | [], _ => rfl
  | c :: cs, j => by
    show walkR chk c (walkChunksR chk cs) j = _
    rw [walkR_eq, walkChunksR_eq chk cs, List.flatten_cons, walkOk_append]

/-- **`__jump_tables` writes the jump table, slot by slot**, by one kernel walk of its chunks
(`slotOkR`). -/
theorem jtSlots : walkOk slotOk 0 Data.f0.code = true := by
  have h : walkChunksR slotOkR Data.f0.chunks 0 = true := by decide +kernel
  rwa [walkChunksR_eq, slotOkR_eq] at h

/-- Its cells are the walk's jump table run's: one per slot. -/
theorem jt_span : Data.f0.instructionCount = Data.jtSlots := by
  decide

/-- The jump table's cells are small offsets. -/
theorem jt_lt : Data.mainCells + Data.jtSlots < 2 ^ 28 := by
  decide

/-- Instruction `i` of `__jump_tables` sets cell `jtLo + i` to `g^t`, `t` the table's target. -/
theorem f0_slot {i : ℕ} (hi : i < Data.f0.instructionCount) :
    ∃ k0 t, Data.f0.instructionAt i = .set (Data.mainCells + i) k0 0 0 ∧
      Data.jtTrie.get (Data.mainCells + i) = some t ∧ Data.powTree.find k0 = some t := by
  have hc := CompiledFunction.getElem?_code
    (CompiledFunction.wellChunked_of_mem (List.mem_cons_self : Data.f0 ∈ Data.functions)) hi
  have hw := walkOk_get jtSlots hc
  rw [Nat.zero_add] at hw
  rcases h : Data.f0.instructionAt i with _ | _ | ⟨o, k0, k1, k2⟩ | _ | _ | _ | _ <;>
    rw [h] at hw <;> simp only [slotOk, Bool.false_eq_true] at hw
  simp only [Bool.and_eq_true, beq_iff_eq] at hw
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hw⟩ := hw
  split at hw
  · rename_i t ht
    exact ⟨k0, t, rfl, ht, beq_iff_eq.mp hw⟩
  · cases hw

end

end LeanVM.Guest.Mode

namespace LeanVM.Guest.JumpTable

open LeanVM.Core LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Core.Memory

@[expose] public section

/-- **Every entry of the jump table is checked.** -/
theorem jtOk : allEntries entryOk Data.jtTrie 1 0 = true := by
  refine allEntries_of_get _ _ _ fun s t hs => ?_
  have hk := allEntries_get jtKeys hs
  rw [Nat.one_mul, Nat.add_zero] at hk ⊢
  simp only [keysOk, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hk
  obtain ⟨k0, t', hins, ht', hfind⟩ := Mode.f0_slot hk.2
  rw [Nat.add_sub_cancel' hk.1] at hins ht'
  rw [hs, Option.some.injEq] at ht'
  subst ht'
  unfold entryOk
  rw [Nat.blt_eq.mpr hk.2, Bool.true_and, hins]
  simp [hfind]

/-- The jump table the checker reads is what `__jump_tables` wrote. -/
theorem jt_of_jumpTables {κ : ℕ} {L : MemoryImage κ} (h : End.JumpTables L) (hpows : Data.powTree.Ok) :
    ∀ s t, Data.jtTrie.get s = some t → L.read (addressOfIndex s) = some (ofK (addressOfIndex
        t)) := by
  intro s t hs
  have he := allEntries_get jtOk hs
  rw [Nat.one_mul, Nat.add_zero] at he
  unfold entryOk at he
  rw [Bool.and_eq_true] at he
  obtain ⟨hlt, he⟩ := he
  have hlen : s - Data.mainCells < Data.f0.instructionCount := by simpa using hlt
  obtain ⟨o, k0, k1, k2, hins, hmem⟩ := End.f0_instr hlen
  rw [hins] at he
  simp only [Bool.and_eq_true, beq_iff_eq] at he
  obtain ⟨⟨⟨ho, hk1⟩, hk2⟩, hf⟩ := he
  subst ho hk1 hk2
  have := h _ hmem
  rwa [imm_of_ofBits (PowTree.find_ok hpows hf)] at this

end
end LeanVM.Guest.JumpTable
