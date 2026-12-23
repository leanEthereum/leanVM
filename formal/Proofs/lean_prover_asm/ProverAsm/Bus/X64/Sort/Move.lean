module

public import ProverAsm.Bus.X64.Sort.Kit

/-!
# Elements moved in memory

An element is its bytes: `Moves At sz` says `At` holds at any address whose `sz` bytes are the bytes of an address
where it held. `UsizeAt`, `PairAt`, `TripleAt` and `UsizeEAt` move. Two elements of a slice whose bytes are swapped
(`ElemsAt.swap`), each element kept elsewhere, are the slice's list with the two swapped.
-/

namespace ProverAsm.Bus.X64.Sort

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Statement.Commit ProverAsm.Contract.Sort

@[expose] public section

/-- `At` reads only an element's `sz` bytes, wherever they are. -/
def Moves {α : Type} (At : DataMem → BitVec 64 → α → Prop) (sz : Nat) : Prop :=
  ∀ d d' a a' x, At d a x → (∀ i < sz, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) → At d' a' x

/-- What moves stays in place. -/
theorem Moves.local {α : Type} {At : DataMem → BitVec 64 → α → Prop} {sz : Nat} (h : Moves At sz) : Local At sz :=
  fun d d' a x hx he => h d d' a a x hx he

theorem usizeAt_moves : Moves UsizeAt 8 := fun _ _ _ _ _ h he =>
  ⟨h.1, fun i hi => by
    have hl : i < 8 := by
      simp only [toUInt64_eq, NativeRustcX64.Hasher.wordBytes_ofBitVec, List.length_map, List.length_range] at hi
      exact hi
    rw [he i hl]
    exact h.2 i hi⟩

theorem pairAt_moves : Moves PairAt 16 := fun _ _ a a' _ h he =>
  ⟨usizeAt_moves _ _ _ _ _ h.1 fun i hi => he i (by omega),
    usizeAt_moves _ _ _ _ _ h.2 fun i hi => by simp only [off, addr_add]; exact he _ (by omega)⟩

theorem tripleAt_moves : Moves TripleAt 24 := fun _ _ a a' _ h he =>
  ⟨usizeAt_moves _ _ _ _ _ h.1 fun i hi => he i (by omega),
    usizeAt_moves _ _ _ _ _ h.2.1 fun i hi => by simp only [off, addr_add]; exact he _ (by omega),
    usizeAt_moves _ _ _ _ _ h.2.2 fun i hi => by simp only [off, addr_add]; exact he _ (by omega)⟩

/-- An element's bytes are data memory. -/
def ElemMapped {α : Type} (At : DataMem → BitVec 64 → α → Prop) (sz : Nat) : Prop :=
  ∀ d a x, At d a x → Mapped d a sz

theorem usizeAt_mapped : ElemMapped UsizeAt 8 := fun _ _ _ h i hi => by
  rw [(bytes_of_usizeAt h) i hi]; rfl

theorem pairAt_mapped : ElemMapped PairAt 16 := fun d a _ h i hi => by
  rcases Nat.lt_or_ge i 8 with h' | h'
  · exact usizeAt_mapped _ _ _ h.1 i h'
  · have := usizeAt_mapped _ _ _ h.2 (i - 8) (by omega)
    simp only [off, addr_add] at this
    rwa [show 8 + (i - 8) = i by omega] at this

theorem tripleAt_mapped : ElemMapped TripleAt 24 := fun d a _ h i hi => by
  rcases (by omega : i < 8 ∨ 8 ≤ i ∧ i < 16 ∨ 16 ≤ i) with h' | h' | h'
  · exact usizeAt_mapped _ _ _ h.1 i h'
  · have := usizeAt_mapped _ _ _ h.2.1 (i - 8) (by omega)
    simp only [off, addr_add] at this
    rwa [show 8 + (i - 8) = i by omega] at this
  · have := usizeAt_mapped _ _ _ h.2.2 (i - 16) (by omega)
    simp only [off, addr_add] at this
    rwa [show 16 + (i - 16) = i by omega] at this

theorem usizeEAt_moves : Moves UsizeEAt 32 := fun _ _ a a' _ h he =>
  ⟨usizeAt_moves _ _ _ _ _ h.1 fun i hi => he i (by omega), fun i hi => by
    have hi' : i < 24 := by rw [LayoutTables.E_toBytes_length] at hi; exact hi
    have := h.2 i hi
    rw [off, addr_add] at this ⊢
    rw [he _ (by omega)]
    exact this⟩

theorem usizeEAt_mapped : ElemMapped UsizeEAt 32 := fun d a _ h i hi => by
  rcases Nat.lt_or_ge i 8 with h' | h'
  · exact usizeAt_mapped _ _ _ h.1 i h'
  · have := h.2 (i - 8) (by rw [LayoutTables.E_toBytes_length]; omega)
    rw [off, addr_add, show 8 + (i - 8) = i by omega] at this
    rw [this]; rfl

/-- **A slice's bytes are data memory.** -/
theorem ElemsAt.mapped {α : Type} {At : DataMem → BitVec 64 → α → Prop} {sz : Nat} (hm : ElemMapped At sz)
    {d : DataMem} {v : BitVec 64} {xs : List α} (h : ElemsAt At sz d v xs) : Mapped d v (sz * xs.length) :=
  fun i hi => by
    have hsz : 0 < sz := Nat.pos_of_ne_zero fun h => by simp [h] at hi
    have hj : i / sz < xs.length := by
      rw [Nat.div_lt_iff_lt_mul hsz]; rw [Nat.mul_comm] at hi; exact hi
    have hb := hm _ _ _ (h (i / sz) hj) (i % sz) (Nat.mod_lt _ hsz)
    rwa [off, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod] at hb

/-- **Two elements swapped in memory**: the bytes of elements `i` and `j` exchanged, every other element's kept. -/
theorem ElemsAt.swap {α : Type} {At : DataMem → BitVec 64 → α → Prop} {sz : Nat} (hm : Moves At sz)
    {d d' : DataMem} {v : BitVec 64} {L : List α} {i j : Nat} (hi : i < L.length) (hj : j < L.length)
    (h : ElemsAt At sz d v L)
    (hij : ∀ t < sz, d'.get? (v + BitVec.ofNat 64 (sz * i + t)) = d.get? (v + BitVec.ofNat 64 (sz * j + t)))
    (hji : ∀ t < sz, d'.get? (v + BitVec.ofNat 64 (sz * j + t)) = d.get? (v + BitVec.ofNat 64 (sz * i + t)))
    (hrest : ∀ r < L.length, r ≠ i → r ≠ j → ∀ t < sz,
      d'.get? (v + BitVec.ofNat 64 (sz * r + t)) = d.get? (v + BitVec.ofNat 64 (sz * r + t))) :
    ElemsAt At sz d' v ((L.set i L[j]).set j L[i]) := fun r hr => by
  simp only [List.length_set] at hr
  simp only [List.getElem_set]
  by_cases hrj : j = r
  · subst hrj
    simp only [↓reduceIte]
    exact hm _ _ _ _ _ (h i hi) fun t ht => by simp only [off, addr_add]; exact hji t ht
  · simp only [hrj, ↓reduceIte]
    by_cases hri : i = r
    · subst hri
      simp only [↓reduceIte]
      exact hm _ _ _ _ _ (h j hj) fun t ht => by simp only [off, addr_add]; exact hij t ht
    · simp only [hri, ↓reduceIte]
      exact hm _ _ _ _ _ (h r hr) fun t ht => by
        simp only [off, addr_add]; exact hrest r hr (Ne.symm hri) (Ne.symm hrj) t ht

end

end ProverAsm.Bus.X64.Sort
