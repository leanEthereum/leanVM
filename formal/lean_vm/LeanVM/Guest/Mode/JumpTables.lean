module

public import LeanVM.Guest.JumpTable.Entries
import all LeanVM.Guest.Data.Functions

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
-/

namespace LeanVM.Guest.Mode

open LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Memory

@[expose] public section

/-- Instruction `i` of `__jump_tables` sets cell `jtLo + i` to the word of the table's target there. -/
noncomputable def slotOk (i : ℕ) : OffsetInstruction → Bool
  | .set o k0 k1 => o == Data.mainCells + i && k1 == 0 &&
      match Data.jtTrie.get (Data.mainCells + i) with
      | some t => Data.powTree.find k0 == some t
      | none => false
  | _ => false

private theorem nat_beq (a b : ℕ) : Nat.beq a b = (a == b) :=
  Bool.eq_iff_iff.mpr (by simp)

/-- `PowTree.find` on the kernel's own tests, branching by `Bool.rec`. -/
private noncomputable def findR (t : Exec.PowTree) (k : ℕ) : Option ℕ :=
  Exec.PowTree.rec (motive := fun _ ↦ Option ℕ) none
    (fun k' e _ _ fl fr ↦ Bool.rec (Bool.rec fr fl (Nat.blt k k')) (some e) (Nat.beq k k')) t

private theorem findR_eq (t : Exec.PowTree) (k : ℕ) : findR t k = t.find k := by
  induction t with
  | leaf => rfl
  | node k' e l r ihl ihr =>
    show Bool.rec (Bool.rec (findR r k) (findR l k) (Nat.blt k k')) (some e) (Nat.beq k k') =
      bif k == k' then some e else bif Nat.blt k k' then l.find k else r.find k
    rw [ihl, ihr, nat_beq]
    cases k == k' <;> cases Nat.blt k k' <;> rfl

/-- `slotOk` on the kernel's own operations, `PowTree.find` by `findR`. -/
private noncomputable def slotOkR (i : ℕ) : OffsetInstruction → Bool
  | .set o k0 k1 => Nat.beq o (Nat.add Data.mainCells i) && Nat.beq k1 0 &&
      Option.rec false (fun t ↦ Option.rec false (Nat.beq · t) (findR Data.powTree k0))
        (Data.jtTrie.get (Nat.add Data.mainCells i))
  | _ => false

private theorem slotOkR_eq : slotOkR = slotOk := by
  funext i ins
  cases ins with
  | set o k0 k1 =>
    simp only [slotOkR, slotOk, findR_eq, nat_beq, Nat.add_eq]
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
    ∃ k0 t, Data.f0.instructionAt i = .set (Data.mainCells + i) k0 0 ∧
      Data.jtTrie.get (Data.mainCells + i) = some t ∧ Data.powTree.find k0 = some t := by
  have hc := CompiledFunction.getElem?_code
    (CompiledFunction.wellChunked_of_mem (List.mem_cons_self : Data.f0 ∈ Data.functions)) hi
  have hw := walkOk_get jtSlots hc
  rw [Nat.zero_add] at hw
  rcases h : Data.f0.instructionAt i with _ | _ | ⟨o, k0, k1⟩ | _ | _ | _ <;>
    rw [h] at hw <;> simp only [slotOk, Bool.false_eq_true] at hw
  simp only [Bool.and_eq_true, beq_iff_eq] at hw
  obtain ⟨⟨rfl, rfl⟩, hw⟩ := hw
  split at hw
  · rename_i t ht
    exact ⟨k0, t, rfl, ht, beq_iff_eq.mp hw⟩
  · cases hw

end

end LeanVM.Guest.Mode
