/-
  Guest.Functions.FiatShamir.Steps

  A function's permutations as `vc` computes them: the first from the five words loaded through
  its pointer, the next from the output run before it, and its returned run.
-/

module

public import Guest.Functions.FiatShamir.Templates

/-!
# Permutations in `vc`'s form

`vc` substitutes each permutation's output cells by their words, so a function's condition writes
the permutation `keccakF1600 (stateOfCells (cells13 (rate ++ cap)) false)`, `cap` the five words
it loaded through its pointer `fs0` (its first permutation) or the cells `8..12` of the state the
permutation before it wrote (`capOf`). A loop of permutations is a definition by recursion that
the kernel compares with the computed condition (`kernel_rfl`), in these pieces:

* `PermFrom rd fs0 rate st k`: the permutation of the rate words `rate` from the source `st`
  (`none`: the five words loaded through `fs0`; `some S`: the state `S`), `k` of its state;
* `StartOf rd fs0 st k`: the same source as a sponge, `k` of the state it continues
  (`ofCap` of the loaded words, `CapAt`); `permFrom_iff`: a permutation of up to four scalars is
  `Fs.perm` of that sponge with them waiting;
* `RetRun rd S k`: a returned `addr` of a run of the state `S` (`retRun_iff`: `StateAt`).
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Common.Parameters Common.Transcript
open Common.KeccakHash
open Common

@[expose] public section

/-- **A permutation of the rate words `rate`** from the source `st`, as `vc` computes it: from
`none`, the five words loaded through `fs0`; from `some S`, the cells `8..12` of `S`; `k` of the
state it writes. -/
def PermFrom (rd : Reader) (fs0 : E) (rate : List E) (st : Option KeccakState)
    (k : KeccakState → Prop) : Prop :=
  match st with
  | none => ∃ w0, LoadHolds rd fs0 8 w0 ∧ ∃ w1, LoadHolds rd fs0 9 w1 ∧ ∃ w2, LoadHolds rd fs0 10 w2 ∧
      ∃ w3, LoadHolds rd fs0 11 w3 ∧ ∃ w4, LoadHolds rd fs0 12 w4 ∧
        k (keccakF1600 (stateOfCells (cells13 (rate ++ [w0, w1, w2, w3, w4])) false))
  | some S => k (keccakF1600 (stateOfCells (cells13 (rate ++ capOf S)) false))

/-- The state a source continues: `ofCap` of the five words loaded through `fs0`, or `S`. -/
def StartOf (rd : Reader) (fs0 : E) (st : Option KeccakState) (k : KeccakState → Prop) : Prop :=
  match st with
  | none => ∃ ws, CapAt rd fs0 ws ∧ k (ofCap ws)
  | some S => k S

/-- **A permutation of up to four scalars** from a source is `Fs.perm` of the sponge it continues
with them waiting. -/
theorem permFrom_iff {rd : Reader} {fs0 : E} {pend : List (E × ℕ)} (hl : pend.length ≤ 4)
    (st : Option KeccakState) (k : KeccakState → Prop) :
    PermFrom rd fs0 (tagRate pend) st k ↔ StartOf rd fs0 st fun S0 ↦ k (⟨S0, pend⟩ : Fs).perm := by
  rw [tagRate_eq pend hl]
  cases st with
  | none =>
    simp only [PermFrom, StartOf, capAt_iff]
    constructor
    · rintro ⟨w0, h0, w1, h1, w2, h2, w3, h3, w4, h4, hk⟩
      refine ⟨[w0, w1, w2, w3, w4], ⟨w0, w1, w2, w3, w4, rfl, h0, h1, h2, h3, h4⟩, ?_⟩
      rwa [← permOf_ofCap]
    · rintro ⟨_, ⟨w0, w1, w2, w3, w4, rfl, h0, h1, h2, h3, h4⟩, hk⟩
      rw [← permOf_ofCap] at hk
      exact ⟨w0, h0, w1, h1, w2, h2, w3, h3, w4, h4, hk⟩
  | some S =>
    simp only [PermFrom, StartOf]
    rw [← permOf_carried]
    rfl

theorem StartOf.mono {rd : Reader} {fs0 : E} {st : Option KeccakState} {k k' : KeccakState → Prop}
    (h : StartOf rd fs0 st k) (hk : ∀ S, k S → k' S) : StartOf rd fs0 st k' := by
  cases st with
  | none => obtain ⟨ws, hw, h⟩ := h; exact ⟨ws, hw, hk _ h⟩
  | some S => exact hk S h

theorem startOf_congr {rd : Reader} {fs0 : E} (st : Option KeccakState) {k k' : KeccakState → Prop}
    (hk : ∀ S, k S ↔ k' S) : StartOf rd fs0 st k ↔ StartOf rd fs0 st k' :=
  ⟨fun h ↦ h.mono fun S ↦ (hk S).mp, fun h ↦ h.mono fun S ↦ (hk S).mpr⟩

theorem startOf_exists {rd : Reader} {fs0 : E} {α : Type} (st : Option KeccakState)
    (f : α → KeccakState → Prop) : (StartOf rd fs0 st fun S ↦ ∃ a, f a S) ↔ ∃ a, StartOf rd fs0 st (f a) := by
  cases st with
  | none =>
    simp only [StartOf]
    exact ⟨fun ⟨ws, hw, a, h⟩ ↦ ⟨a, ws, hw, h⟩, fun ⟨a, ws, hw, h⟩ ↦ ⟨ws, hw, a, h⟩⟩
  | some S => rfl

theorem startOf_and {rd : Reader} {fs0 : E} (st : Option KeccakState) (P : Prop)
    (f : KeccakState → Prop) : (StartOf rd fs0 st fun S ↦ P ∧ f S) ↔ P ∧ StartOf rd fs0 st f := by
  cases st with
  | none =>
    simp only [StartOf]
    exact ⟨fun ⟨ws, hw, h, h'⟩ ↦ ⟨h, ws, hw, h'⟩, fun ⟨h, ws, hw, h'⟩ ↦ ⟨ws, hw, h, h'⟩⟩
  | some S => rfl

/-- A full queue permutes before the next scalar. -/
theorem absorbAll_full_cons (s : Fs) (h : s.pend.length = 4) (x : E) (xs : List E) (t : ℕ) :
    s.absorbAll (x :: xs) t = (⟨s.perm, []⟩ : Fs).absorbAll (x :: xs) t := by
  have h1 : s.absorb x t = ⟨s.perm, [(x, t)]⟩ := by
    simp only [Fs.absorb, h, rateScalars, ↓reduceIte]
  have h2 : (⟨s.perm, []⟩ : Fs).absorb x t = ⟨s.perm, [(x, t)]⟩ := by
    simp only [Fs.absorb, List.length_nil, rateScalars, OfNat.zero_ne_ofNat, ↓reduceIte,
      List.nil_append]
  rw [Fs.absorbAll_cons, Fs.absorbAll_cons, h1, h2]

/-- Below a full queue, a scalar joins it. -/
theorem absorb_short (S : KeccakState) (pend : List (E × ℕ)) (h : pend.length < 4) (x : E) (t : ℕ) :
    (⟨S, pend⟩ : Fs).absorb x t = ⟨S, pend ++ [(x, t)]⟩ := by
  simp only [Fs.absorb, rateScalars, show pend.length ≠ 4 by omega, ↓reduceIte]

/-- **Through a pointer naming `S`**, the loaded source's state continues `S`'s capacity. -/
theorem StartOf.of_ptrOf {rd : Reader} {fs0 : E} {k : KeccakState → Prop} (h : StartOf rd fs0 none k)
    {S : KeccakState} (hp : PtrOf rd fs0 S) : ∃ S0, capOf S0 = capOf S ∧ k S0 := by
  obtain ⟨ws, hw, h⟩ := h
  rw [hw.eq_capOf hp] at h
  exact ⟨_, capOf_ofCap_capOf S, h⟩

/-- A run from `p·g^j`, read one word at a time. -/
theorem readsAt_cons_pow {rd : Reader} {p x : E} {j : ℕ} {xs : List E} :
    ReadsAt rd (p * gen ^ j) (x :: xs) ↔
      LoadHolds rd p j x ∧ ReadsAt rd (p * gen ^ (j + 1)) xs := by
  simp only [ReadsAt, List.length_cons, Nat.forall_lt_succ_left', List.getElem_cons_zero,
    List.getElem_cons_succ, loadHolds_mul_gen_pow, Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]

theorem readsAt_cons_zero {rd : Reader} {p x : E} {xs : List E} :
    ReadsAt rd p (x :: xs) ↔ LoadHolds rd p 0 x ∧ ReadsAt rd (p * gen ^ (0 + 1)) xs := by
  have h := readsAt_cons_pow (rd := rd) (p := p) (x := x) (xs := xs) (j := 0)
  rwa [pow_zero, mul_one] at h

theorem startOf_some {rd : Reader} {fs0 : E} (S : KeccakState) (k : KeccakState → Prop) :
    StartOf rd fs0 (some S) k ↔ k S := Iff.rfl

theorem readsAt_two_pow {rd : Reader} {p a b : E} {j : ℕ} {xs : List E} :
    ReadsAt rd (p * gen ^ j) (a :: b :: xs) ↔
      LoadHolds rd p j a ∧ LoadHolds rd p (j + 1) b ∧ ReadsAt rd (p * gen ^ (j + 1 + 1)) xs := by
  rw [readsAt_cons_pow, readsAt_cons_pow]

/-- **A returned `addr` of a run of the state `S`**, as `vc` computes it: `k` of the address. -/
def RetRun (rd : Reader) (S : KeccakState) (k : E → Prop) : Prop :=
  ∃ x, IsInK x ∧ (∀ j < 13, ∀ w : E, rd (x.limb 0 * addressOfIndex j) = some w →
    w = (cellsList S).getD j 0) ∧ k x

theorem retRun_iff {rd : Reader} {S : KeccakState} {k : E → Prop} :
    RetRun rd S k ↔ ∃ x, StateAt rd x S ∧ k x := by
  simp only [RetRun, stateAt_iff, and_assoc]

end
end LeanVM.Guest.Functions
