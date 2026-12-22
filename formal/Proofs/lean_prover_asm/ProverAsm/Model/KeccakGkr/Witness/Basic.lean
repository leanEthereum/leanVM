module

public import Spec.Prover.KeccakLayer

/-!
# Buffers, their writes, and the bit transpose

The witness build of `crates/prover/keccak_gkr/src/witness.rs` writes words into buffers, through
loops of stores and through raw pointers from parallel chunks. Here:

* `Buf`, a buffer of 64-bit words by index, and `upd`, one store;
* `Writes T v f`: the buffer effect `f` writes `v p` at every index `p` of its footprint `T` and
  keeps every other index. It composes (`Writes.comp`, `Writes.foldl`, `Writes.range`) with no
  disjointness condition, because every piece writes the same intended contents `v`;
* `Mem`, the two buffers a block writes (the buffer its commits go to, and the extent of its
  rounds), and `MWrites`, `Writes` on both;
* `MWrites.comm`: two effects with disjoint footprints commute;
* `transpose64`, the reference of `witness::transpose64`: bit `c` of row `r` becomes bit `r` of
  row `c` (`bit_transpose64`).
-/

namespace ProverAsm.Model.KeccakGkr.Witness

open LeanVM.Prover.KeccakGkr

@[expose] public section

/-- A buffer of words by index. -/
abbrev Buf := Nat → UInt64

/-- `f` with entry `i` set to `x`: one store. -/
def upd {α : Type} (f : Nat → α) (i : Nat) (x : α) : Nat → α := fun p ↦ if p = i then x else f p

/-! ## Writes -/

/-- The effect `f` writes `v p` at each index `p` of `T` and keeps the others. -/
def Writes {α : Type} (T : Nat → Prop) (v : Nat → α) (f : (Nat → α) → Nat → α) : Prop :=
  ∀ b p, (T p → f b p = v p) ∧ (¬ T p → f b p = b p)

section
variable {α : Type} {T T' : Nat → Prop} {v : Nat → α} {f g : (Nat → α) → Nat → α}

theorem Writes.hit (h : Writes T v f) (b : Nat → α) {p : Nat} (hp : T p) : f b p = v p :=
  (h b p).1 hp

theorem Writes.miss (h : Writes T v f) (b : Nat → α) {p : Nat} (hp : ¬ T p) : f b p = b p :=
  (h b p).2 hp

theorem writes_upd {i : Nat} {x : α} (h : x = v i) : Writes (· = i) v (fun b ↦ upd b i x) :=
  fun b p ↦ ⟨fun hp ↦ by simp [upd, hp, h], fun hp ↦ by simp [upd, hp]⟩

theorem writes_id : Writes (fun _ ↦ False) v (fun b ↦ b) := fun _ _ ↦ ⟨False.elim, fun _ ↦ rfl⟩

theorem Writes.comp (hf : Writes T v f) (hg : Writes T' v g) :
    Writes (fun p ↦ T p ∨ T' p) v (fun b ↦ g (f b)) := by
  intro b p
  simp only
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · by_cases h' : T' p
    · exact hg.hit _ h'
    · rw [hg.miss _ h', hf.hit _ (hp.resolve_right h')]
  · rw [hg.miss _ fun h ↦ hp (Or.inr h), hf.miss _ fun h ↦ hp (Or.inl h)]

theorem Writes.congr (h : Writes T v f) (hT : ∀ p, T p ↔ T' p) : Writes T' v f :=
  fun b p ↦ ⟨fun hp ↦ h.hit b ((hT p).2 hp), fun hp ↦ h.miss b fun h ↦ hp ((hT p).1 h)⟩

/-- A loop whose every step writes `v` on its footprint writes `v` on their union. -/
theorem Writes.foldl {ι : Type} (U : ι → Nat → Prop) (step : (Nat → α) → ι → Nat → α) :
    ∀ l : List ι, (∀ i ∈ l, Writes (U i) v (fun b ↦ step b i)) →
      Writes (fun p ↦ ∃ i ∈ l, U i p) v (fun b ↦ l.foldl step b)
  | [], _ => writes_id.congr fun p ↦ by simp
  | i :: l, h => by
    have := (h i (by simp)).comp (Writes.foldl U step l fun j hj ↦ h j (by simp [hj]))
    refine this.congr fun p ↦ ?_
    simp only [List.mem_cons, exists_eq_or_imp]

/-- `Writes.foldl` over `0, …, n - 1`. -/
theorem Writes.range (U : Nat → Nat → Prop) (step : (Nat → α) → Nat → Nat → α) (n : Nat)
    (h : ∀ i < n, Writes (U i) v (fun b ↦ step b i)) :
    Writes (fun p ↦ ∃ i < n, U i p) v (fun b ↦ (List.range n).foldl step b) :=
  (Writes.foldl U step _ fun i hi ↦ h i (List.mem_range.1 hi)).congr fun p ↦ by simp

/-- `Writes.range` for a loop of stores at distinct indices. -/
theorem writes_range_upd (n : Nat) (idx : Nat → Nat) (x : Nat → α)
    (h : ∀ i < n, x i = v (idx i)) :
    Writes (fun p ↦ ∃ i < n, p = idx i) v
      (fun b ↦ (List.range n).foldl (fun b i ↦ upd b (idx i) (x i)) b) :=
  Writes.range (fun i p ↦ p = idx i) _ n fun i hi ↦ writes_upd (h i hi)

end

/-! ## A block's memory -/

/-- The two buffers a block writes: `col`, where its commits go, and `ext`, the extent its rounds
are stored in. -/
structure Mem where
  col : Buf
  ext : Buf

theorem Mem.ext' {m m' : Mem} (hc : ∀ p, m.col p = m'.col p) (he : ∀ p, m.ext p = m'.ext p) :
    m = m' := by
  cases m; cases m'; simp only [Mem.mk.injEq]; exact ⟨funext hc, funext he⟩

/-- `Writes` on both buffers: `f` writes `vc` on `Tc` in `col` and `ve` on `Te` in `ext`, and
keeps the rest. -/
def MWrites (Tc : Nat → Prop) (vc : Buf) (Te : Nat → Prop) (ve : Buf) (f : Mem → Mem) : Prop :=
  ∀ m p, ((Tc p → (f m).col p = vc p) ∧ (¬ Tc p → (f m).col p = m.col p)) ∧
    ((Te p → (f m).ext p = ve p) ∧ (¬ Te p → (f m).ext p = m.ext p))

section
variable {Tc Tc' Te Te' : Nat → Prop} {vc ve : Buf} {f g : Mem → Mem}

theorem mwrites_id : MWrites (fun _ ↦ False) vc (fun _ ↦ False) ve id :=
  fun _ _ ↦ ⟨⟨False.elim, fun _ ↦ rfl⟩, ⟨False.elim, fun _ ↦ rfl⟩⟩

theorem MWrites.comp (hf : MWrites Tc vc Te ve f) (hg : MWrites Tc' vc Te' ve g) :
    MWrites (fun p ↦ Tc p ∨ Tc' p) vc (fun p ↦ Te p ∨ Te' p) ve (fun m ↦ g (f m)) := by
  intro m p
  obtain ⟨⟨fc1, fc2⟩, ⟨fe1, fe2⟩⟩ := hf m p
  obtain ⟨⟨gc1, gc2⟩, ⟨ge1, ge2⟩⟩ := hg (f m) p
  refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_⟩, ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · by_cases h' : Tc' p
    · exact gc1 h'
    · rw [gc2 h', fc1 (h.resolve_right h')]
  · rw [gc2 fun x ↦ h (Or.inr x), fc2 fun x ↦ h (Or.inl x)]
  · by_cases h' : Te' p
    · exact ge1 h'
    · rw [ge2 h', fe1 (h.resolve_right h')]
  · rw [ge2 fun x ↦ h (Or.inr x), fe2 fun x ↦ h (Or.inl x)]

theorem MWrites.congr (h : MWrites Tc vc Te ve f) (hc : ∀ p, Tc p ↔ Tc' p)
    (he : ∀ p, Te p ↔ Te' p) : MWrites Tc' vc Te' ve f := by
  intro m p
  obtain ⟨⟨c1, c2⟩, ⟨e1, e2⟩⟩ := h m p
  exact ⟨⟨fun x ↦ c1 ((hc p).2 x), fun x ↦ c2 fun y ↦ x ((hc p).1 y)⟩,
    ⟨fun x ↦ e1 ((he p).2 x), fun x ↦ e2 fun y ↦ x ((he p).1 y)⟩⟩

/-- A loop whose every step writes on its footprints writes on their unions. -/
theorem MWrites.foldl {ι : Type} (Uc Ue : ι → Nat → Prop) (step : Mem → ι → Mem) :
    ∀ l : List ι, (∀ i ∈ l, MWrites (Uc i) vc (Ue i) ve (fun m ↦ step m i)) →
      MWrites (fun p ↦ ∃ i ∈ l, Uc i p) vc (fun p ↦ ∃ i ∈ l, Ue i p) ve (fun m ↦ l.foldl step m)
  | [], _ => mwrites_id.congr (fun p ↦ by simp) (fun p ↦ by simp)
  | i :: l, h => by
    have := (h i (by simp)).comp (MWrites.foldl Uc Ue step l fun j hj ↦ h j (by simp [hj]))
    refine this.congr (fun p ↦ ?_) (fun p ↦ ?_) <;>
      simp only [List.mem_cons, exists_eq_or_imp]

/-- `MWrites.foldl` over `0, …, n - 1`. -/
theorem MWrites.range (Uc Ue : Nat → Nat → Prop) (step : Mem → Nat → Mem) (n : Nat)
    (h : ∀ i < n, MWrites (Uc i) vc (Ue i) ve (fun m ↦ step m i)) :
    MWrites (fun p ↦ ∃ i < n, Uc i p) vc (fun p ↦ ∃ i < n, Ue i p) ve
      (fun m ↦ (List.range n).foldl step m) :=
  (MWrites.foldl Uc Ue step _ fun i hi ↦ h i (List.mem_range.1 hi)).congr
    (fun p ↦ by simp) (fun p ↦ by simp)

/-- An effect on `col` alone. -/
theorem mwrites_col {T : Nat → Prop} {h : Buf → Buf} (hw : Writes T vc h) :
    MWrites T vc (fun _ ↦ False) ve (fun m ↦ ⟨h m.col, m.ext⟩) :=
  fun m p ↦ ⟨hw m.col p, ⟨False.elim, fun _ ↦ rfl⟩⟩

/-- An effect on `ext` alone. -/
theorem mwrites_ext {T : Nat → Prop} {h : Buf → Buf} (hw : Writes T ve h) :
    MWrites (fun _ ↦ False) vc T ve (fun m ↦ ⟨m.col, h m.ext⟩) :=
  fun m p ↦ ⟨⟨False.elim, fun _ ↦ rfl⟩, hw m.ext p⟩

/-- **Effects with disjoint footprints commute.** -/
theorem MWrites.comm {vc' ve' : Buf} (hf : MWrites Tc vc Te ve f) (hg : MWrites Tc' vc' Te' ve' g)
    (hc : ∀ p, Tc p → Tc' p → False) (he : ∀ p, Te p → Te' p → False) (m : Mem) :
    f (g m) = g (f m) := by
  refine Mem.ext' (fun p ↦ ?_) (fun p ↦ ?_)
  · by_cases h1 : Tc p
    · rw [(hf _ p).1.1 h1, (hg _ p).1.2 (hc p h1), (hf _ p).1.1 h1]
    · by_cases h2 : Tc' p
      · rw [(hf _ p).1.2 h1, (hg _ p).1.1 h2, (hg _ p).1.1 h2]
      · rw [(hf _ p).1.2 h1, (hg _ p).1.2 h2, (hg _ p).1.2 h2, (hf _ p).1.2 h1]
  · by_cases h1 : Te p
    · rw [(hf _ p).2.1 h1, (hg _ p).2.2 (he p h1), (hf _ p).2.1 h1]
    · by_cases h2 : Te' p
      · rw [(hf _ p).2.2 h1, (hg _ p).2.1 h2, (hg _ p).2.1 h2]
      · rw [(hf _ p).2.2 h1, (hg _ p).2.2 h2, (hg _ p).2.2 h2, (hf _ p).2.2 h1]

end


/-! ## Bits and the bit transpose -/

/-- Bit `i` of `packBits f n` is `f i`, below `n`. -/
theorem testBit_packBits (f : Nat → Bool) : ∀ n i, (packBits f n).testBit i = (decide (i < n) && f i)
  | 0, i => by simp [packBits]
  | n + 1, i => by
    rw [packBits, Nat.testBit_or, testBit_packBits f n i]
    split <;> rename_i hf
    · rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
      rcases Nat.lt_trichotomy i n with h | h | h
      · simp [h, show i < n + 1 by omega, show n ≠ i by omega]
      · subst h; simp [hf]
      · simp [show ¬ i < n by omega, show ¬ i < n + 1 by omega, show n ≠ i by omega]
    · rw [Nat.zero_testBit, Bool.or_false]
      rcases Nat.lt_trichotomy i n with h | h | h
      · simp [h, show i < n + 1 by omega]
      · subst h; simp [hf]
      · simp [show ¬ i < n by omega, show ¬ i < n + 1 by omega]

theorem packBits_lt (f : Nat → Bool) (n : Nat) : packBits f n < 2 ^ n :=
  Nat.lt_pow_two_of_testBit _ fun i hi ↦ by
    rw [testBit_packBits, decide_eq_false (by omega : ¬ i < n), Bool.false_and]

/-- Two words with the same bits are equal. -/
theorem UInt64.eq_of_bits {x y : UInt64}
    (h : ∀ i < 64, x.toBitVec.getLsbD i = y.toBitVec.getLsbD i) : x = y :=
  UInt64.toBitVec_inj.1 (BitVec.eq_of_getLsbD_eq fun i hi ↦ h i hi)

/-- The reference of `witness::transpose64` on `64` rows: bit `r` of row `c` is bit `c` of row
`r`. -/
def transpose64 (a : Nat → UInt64) : Nat → UInt64 :=
  fun c ↦ UInt64.ofNat (packBits (fun r ↦ (a r).toBitVec.getLsbD c) 64)

theorem bit_transpose64 (a : Nat → UInt64) (c : Nat) {r : Nat} (hr : r < 64) :
    (transpose64 a c).toBitVec.getLsbD r = (a r).toBitVec.getLsbD c := by
  simp only [transpose64, UInt64.toBitVec_ofNat', BitVec.getLsbD_ofNat, testBit_packBits]
  simp [hr]

end

end ProverAsm.Model.KeccakGkr.Witness
