module

public import ProverX64V3Clmul.Shim.Drop.Trace.Spec
import ProverAsm.Runtime.Ranges
import ProverAsm.Heavy

/-!
# The trace's blocks after its 224 bytes move

`caps_moved`: in a memory with the trace's 224 bytes at another address and the bytes of its blocks (`traceBlocks`) as they were, the trace has the same blocks, and
`CapOk` holds there. The headers of a table's chunks are read in the block of the chunks' `Vec`, because their number is at most its capacity.
-/

namespace ProverX64V3Clmul.Shim.Drop.Trace

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open NativeRustcX64.Sym (addr_add)

public section

theorem word_moved {d d' : DataMem} {a a' : BitVec 64} {n o : Nat} (he : ∀ i < n, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i))
    (ho : o + 8 ≤ n) : wordOf d' (off a' o) 8 = wordOf d (off a o) 8 := by
  unfold wordOf
  congr 1
  refine List.map_congr_left fun i hi ↦ ?_
  rw [List.mem_range] at hi
  rw [addr_add, addr_add, he _ (by omega)]

theorem owned_moved {d d' : DataMem} {a a' : BitVec 64} {n : Nat} (he : ∀ i < n, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i))
    (hn : 16 ≤ n) (e : Nat) : ownedBlock d' a' e = ownedBlock d a e := by
  have h0 := word_moved he (o := 0) (by omega)
  rw [show off a' 0 = a' from BitVec.add_zero a', show off a 0 = a from BitVec.add_zero a] at h0
  unfold ownedBlock
  rw [h0, word_moved he (o := 8) (by omega)]

/-- **A table's blocks after its 32 bytes move.** -/
theorem rows_moved {d d' : DataMem} {a a' : BitVec 64} {sz : Nat} (hc : ncOf d a ≤ wordOf d a 8)
    (he : ∀ i < 32, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i))
    (hag : ∀ q, InRegions (rowsBlocks d a sz) q → d'.get? q = d.get? q) : rowsBlocks d' a' sz = rowsBlocks d a sz := by
  unfold rowsBlocks
  dsimp only
  rw [owned_moved he (by omega), word_moved he (o := 8) (by omega), word_moved he (o := 16) (by omega)]
  congr 1
  refine List.flatMap_congr fun i hi ↦ ?_
  rw [List.mem_range] at hi
  have h0 : wordOf d a 8 ≠ 0 := by
    unfold ncOf at hc
    omega
  refine owned_moved (n := 24) (fun t ht ↦ ?_) (by omega) sz
  rw [addr_add]
  refine hag _ ⟨(cpOf d a, 24 * wordOf d a 8), ?_, ProverAsm.Runtime.inRange_add ?_⟩
  · unfold rowsBlocks
    exact List.mem_append_left _ (by rw [ownedBlock_ne h0]; exact List.mem_singleton_self _)
  · unfold ncOf at hc
    dsimp only
    omega

/-- **The trace after its 224 bytes move.** -/
theorem caps_moved {d d' : DataMem} {T T' : BitVec 64} (h : CapOk d T) (he : ∀ i < 224, d'.get? (T' + BitVec.ofNat 64 i) = d.get? (T + BitVec.ofNat 64 i))
    (hag : ∀ q, InRegions (traceBlocks d T) q → d'.get? q = d.get? q) : CapOk d' T' ∧ traceBlocks d' T' = traceBlocks d T := by
  have sub : ∀ {o k : Nat}, o + k ≤ 224 → ∀ i < k, d'.get? (off T' o + BitVec.ofNat 64 i) = d.get? (off T o + BitVec.ofNat 64 i) := fun {o k} ho i hi ↦ by
    rw [addr_add, addr_add]
    exact he _ (by omega)
  have h0 : ∀ x : BitVec 64, off x 0 = x := BitVec.add_zero
  refine ⟨fun j hj ↦ ?_, ?_⟩
  · have hs := sub (o := 32 * j) (k := 32) (by omega)
    have h8 := word_moved hs (o := 0) (by omega)
    rw [h0, h0] at h8
    have := h j hj
    unfold ncOf at this ⊢
    rw [word_moved hs (o := 16) (by omega), h8]
    exact this
  have e0 : ∀ (d : DataMem) (T : BitVec 64), traceBlocks d T = rowsBlocks d (ra T 0) 24 ++ rowsBlocks d (ra T 1) 24 ++ rowsBlocks d (ra T 2) 16 ++
      rowsBlocks d (ra T 3) 24 ++ rowsBlocks d (ra T 4) 24 ++ rowsBlocks d (ra T 5) 176 ++ ownedBlock d (off T 192) 4 := fun d T ↦ by
    rw [ra_zero]
    rfl
  have row : ∀ j < 6, ∀ sz, (∀ b ∈ rowsBlocks d (ra T j) sz, b ∈ traceBlocks d T) → rowsBlocks d' (ra T' j) sz = rowsBlocks d (ra T j) sz :=
    fun j hj sz hm ↦ rows_moved (h j hj).1 (sub (o := 32 * j) (by omega)) fun q ⟨b, hb, hq⟩ ↦ hag q ⟨b, hm b hb, hq⟩
  rw [e0 d' T', row 0 (by decide) 24 fun b hb ↦ ?_, row 1 (by decide) 24 fun b hb ↦ ?_, row 2 (by decide) 16 fun b hb ↦ ?_,
    row 3 (by decide) 24 fun b hb ↦ ?_, row 4 (by decide) 24 fun b hb ↦ ?_, row 5 (by decide) 176 fun b hb ↦ ?_,
    owned_moved (sub (o := 192) (k := 24) (by omega)) (by omega) 4, e0 d T]
  all_goals
    rw [e0]
    simp only [List.mem_append, hb, true_or, or_true]

end

#guard_axioms caps_moved

end ProverX64V3Clmul.Shim.Drop.Trace
