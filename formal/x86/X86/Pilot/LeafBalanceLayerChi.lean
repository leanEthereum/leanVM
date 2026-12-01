module

public import X86.Pilot.LeafBalanceLayerPs
public import X86.Pilot.LeafBalanceRowsM

/-!
# `prove_balance`: the round's cut from a layer's start

`toCS`: `CS` at round 0 from `LC`, the words `chi`'s vector and `λ` leave in the frame, the spare buffers and `Own`
with `chi`'s block. `Own.cons`: a block apart from every owned one joins them.
-/

namespace X86.Pilot.LeafBalanceLayer

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts X86.Pilot.LeafBalanceCongr
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)

@[expose] public section

theorem nz_cons (a : BitVec 64 × Nat) (l : List (BitVec 64 × Nat)) : nz (a :: l) = nz [a] ++ nz l := by
  simp only [nz, List.filter_cons, List.filter_nil]
  split <;> simp

theorem nz_append (l l' : List (BitVec 64 × Nat)) : nz (l ++ l') = nz l ++ nz l' := List.filter_append ..

theorem nz_flatMap {α : Type} (l : List α) (f : α → List (BitVec 64 × Nat)) :
    nz (l.flatMap f) = l.flatMap fun a => nz (f a) := List.filter_flatMap

theorem nz_perm_mid (X P : BitVec 64 × Nat) (T F F' : List (BitVec 64 × Nat)) (h : nz F' = nz F) :
    (nz (X :: (T ++ P :: F))).Perm (nz (T ++ P :: X :: F')) := by
  rw [nz_cons X, nz_append T, nz_cons P F, nz_append T, nz_cons P (X :: F'), nz_cons X F', h]
  exact List.perm_iff_count.mpr fun a => by simp only [List.count_append]; omega

theorem nz_zero {a : BitVec 64 × Nat} (h : a.2 = 0) : nz [a] = [] := by simp [nz, h]

section
variable [XHostV] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K : Nat} {m : MachineData}

omit [XHostV] in
/-- **A block joins the owned ones**: live, data memory, new since the entry, apart from them and from the slot, the
stack, the registry and the prover state's 280 bytes, none of the transcript's bytes nor of the prover state's vectors'
blocks. -/
theorem Own.cons {d : DataMem} {rs : List (BitVec 64 × Nat)} (h : Own K m d rs) {p : BitVec 64} {n : Nat}
    (hl : n ≠ 0 → live d p = some n ∧ Mapped d p n ∧ NoWrap p n)
    (hnew : ∀ i < n, m.dmem.get? (at' p i) = none ∨ PsBlk m (at' p i))
    (hsep : ∀ r ∈ rs ++ [(outOf m, 312), Stack K m, (base, size), (psR m, 280)], n ≠ 0 → r.2 ≠ 0 →
      Apart p n r.1 r.2)
    (hps : ∀ i < n, ¬PsBytes d (psR m) (at' p i)) (hpc : ∀ i < n, ¬PsCap d (psR m) (at' p i)) :
    Own K m d ((p, n) :: rs) := by
  refine ⟨fun r hr h0 => ?_, fun r hr => ?_, ?_, fun r hr => ?_, fun r hr => ?_⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact hl h0
    · exact h.live r hr h0
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact hnew
    · exact h.new r hr
  · rw [List.cons_append, List.pairwise_cons]
    exact ⟨fun r hr ha hb => hsep r hr ha hb, h.sep⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact hps
    · exact h.ps r hr
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact hpc
    · exact h.pc r hr

omit [XHostV] [AllocModel] in
/-- A range inside another, apart from a third. -/
theorem apart_in {a b b' : BitVec 64} {n k k' : Nat} (h : Apart a n b k) (h1 : b.toNat ≤ b'.toNat)
    (h2 : b'.toNat + k' ≤ b.toNat + k) : Apart a n b' k' := by
  unfold Apart at *; omega

end

end

end X86.Pilot.LeafBalanceLayer
