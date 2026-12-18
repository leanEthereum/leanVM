/-
  LeanVM.Protocol.Rpm.Discipline

  The duplex discipline of a computation over a hash and the permutation: every permutation query
  keeps lanes `16..24` of the zero state or of an earlier answer.
-/

module

public import LeanVM.Protocol.WithHash

@[expose] public section

/-!
# The duplex discipline, for any digest

The transfer from the two-oracle random-oracle model to the random-permutation model
(`Common.transfer2`) asks of the honest parties' direct calls of the permutation a *duplex
discipline* (`Common.Duplex`): every call absorbs a non-final block into the initial state or into
the answer of an earlier call, keeping the capacity. On lane states this is `DuplexVm`, for a
computation over a hash to any digests `D` and the permutation (`HashCalls D`): every query `F x`
keeps lanes `16..24` of the zero state or of an earlier answer (`AdmissibleVm`); lane `16` holds
the padding's last byte, lanes `17..24` the capacity.

The proofs carry a postcondition (`DuplexP`): a computation follows the discipline from the
answers `hist`, and each of its outcomes satisfies `Q` with the answers at its end.
-/

namespace LeanVM.RpmVcv

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open OracleComp OracleSpec

/-! ## The discipline -/

/-- **The calls of a computation that hashes to digests `D` and permutes**: the hash, a function
from byte strings to `D` (queries `.inl x`), and Keccak-f[1600] (queries `.inr s`). leanVM's
`KeccakCalls` is at `Digest256`. -/
abbrev HashCalls (D : Type) : OracleSpec (Bytes ⊕ KeccakState) :=
  (Bytes →ₒ D) + (KeccakState →ₒ KeccakState)

/-- A direct call at `x` is admissible after the answers `hist` of earlier direct calls: `x`
keeps lanes `16..24` of the zero state or of an earlier answer. -/
def AdmissibleVm (hist : List KeccakState) (x : KeccakState) : Prop :=
  (∀ i : Fin 25, 16 ≤ i.val → x[i] = 0) ∨ ∃ y ∈ hist, ∀ i : Fin 25, 16 ≤ i.val → x[i] = y[i]

/-- The duplex discipline of an oracle computation (as `Common.Duplex`,
`Proofs/common/Common/Keccak.lean`): along every run, every permutation query is admissible after
the answers of the earlier ones (newest first). -/
def DuplexVm {D α : Type} : OracleComp (HashCalls D) α → List KeccakState → Prop
  | .pure _, _ => True
  | .liftBind (.inr x) k, hist => AdmissibleVm hist x ∧ ∀ y, DuplexVm (k y) (y :: hist)
  | .liftBind _ k, hist => ∀ u, DuplexVm (k u) hist

/-- The duplex discipline with a postcondition: every permutation query is admissible, and every
outcome satisfies `Q` with the answers at the end of its run. -/
def DuplexP {D α : Type} : OracleComp (HashCalls D) α → List KeccakState → (α → List KeccakState → Prop) → Prop
  | .pure a, hist, Q => Q a hist
  | .liftBind (.inr x) k, hist, Q => AdmissibleVm hist x ∧ ∀ y, DuplexP (k y) (y :: hist) Q
  | .liftBind _ k, hist, Q => ∀ u, DuplexP (k u) hist Q

/-- A computation that queries the hash only. -/
def HOnly {D α : Type} : OracleComp (HashCalls D) α → Prop
  | .pure _ => True
  | .liftBind (.inr _) _ => False
  | .liftBind _ k => ∀ u, HOnly (k u)

section Rules

variable {D α β : Type}

theorem duplexP_pure {a : α} {h : List KeccakState} {Q : α → List KeccakState → Prop} (hq : Q a h) :
    DuplexP (pure a : OracleComp (HashCalls D) α) h Q := hq

theorem admissibleVm_mono {h h' : List KeccakState} (hs : h ⊆ h') {x : KeccakState}
    (hx : AdmissibleVm h x) : AdmissibleVm h' x := by
  rcases hx with hx | ⟨y, hy, hx⟩
  · exact Or.inl hx
  · exact Or.inr ⟨y, hs hy, hx⟩

theorem duplexVm_query_bind (t : (HashCalls D).Domain) (k : (HashCalls D).Range t → OracleComp (HashCalls D) α)
    (h : List KeccakState) :
    DuplexVm (liftM ((HashCalls D).query t) >>= k) h ↔
      match t with
      | .inr x => AdmissibleVm h x ∧ ∀ y, DuplexVm (k y) (y :: h)
      | .inl _ => ∀ u, DuplexVm (k u) h := by
  rcases t with x | x <;> exact Iff.rfl

theorem duplexP_query_bind (t : (HashCalls D).Domain) (k : (HashCalls D).Range t → OracleComp (HashCalls D) α)
    (h : List KeccakState) (Q : α → List KeccakState → Prop) :
    DuplexP (liftM ((HashCalls D).query t) >>= k) h Q ↔
      match t with
      | .inr x => AdmissibleVm h x ∧ ∀ y, DuplexP (k y) (y :: h) Q
      | .inl _ => ∀ u, DuplexP (k u) h Q := by
  rcases t with x | x <;> exact Iff.rfl

theorem hOnly_query_bind (t : (HashCalls D).Domain) (k : (HashCalls D).Range t → OracleComp (HashCalls D) α) :
    HOnly (liftM ((HashCalls D).query t) >>= k) ↔
      match t with
      | .inr _ => False
      | .inl _ => ∀ u, HOnly (k u) := by
  rcases t with x | x <;> exact Iff.rfl

/-- The discipline without postcondition is the discipline with the trivial one. -/
theorem duplexVm_iff_duplexP (X : OracleComp (HashCalls D) α) (h : List KeccakState) :
    DuplexVm X h ↔ DuplexP X h fun _ _ ↦ True := by
  induction X using OracleComp.inductionOn generalizing h with
  | pure a => exact Iff.rfl
  | query_bind t k ih =>
    rw [duplexVm_query_bind, duplexP_query_bind]
    rcases t with x | x
    · exact forall_congr' fun u ↦ ih u h
    · exact and_congr Iff.rfl (forall_congr' fun y ↦ ih y _)

/-- A weaker postcondition. -/
theorem DuplexP.mono {X : OracleComp (HashCalls D) α} {h : List KeccakState}
    {Q R : α → List KeccakState → Prop} (hX : DuplexP X h Q) (hQR : ∀ a h', Q a h' → R a h') :
    DuplexP X h R := by
  induction X using OracleComp.inductionOn generalizing h with
  | pure a => exact hQR a h hX
  | query_bind t k ih =>
    rw [duplexP_query_bind] at hX ⊢
    rcases t with x | x
    · exact fun u ↦ ih u (hX u)
    · exact ⟨hX.1, fun y ↦ ih y (hX.2 y)⟩

/-- **The answers only grow**: an outcome's answers contain the answers at the start. -/
theorem DuplexP.grow {X : OracleComp (HashCalls D) α} {h : List KeccakState}
    {Q : α → List KeccakState → Prop} (hX : DuplexP X h Q) :
    DuplexP X h fun a h' ↦ Q a h' ∧ h ⊆ h' := by
  suffices ∀ h₀ : List KeccakState, h₀ ⊆ h → DuplexP X h fun a h' ↦ Q a h' ∧ h₀ ⊆ h' from
    this h (List.Subset.refl h)
  induction X using OracleComp.inductionOn generalizing h with
  | pure a => exact fun h₀ hs ↦ ⟨hX, hs⟩
  | query_bind t k ih =>
    intro h₀ hs
    rw [duplexP_query_bind] at hX ⊢
    rcases t with x | x
    · exact fun u ↦ ih u (hX u) h₀ hs
    · exact ⟨hX.1, fun y ↦ ih y (hX.2 y) h₀ (List.subset_cons_of_subset y hs)⟩

/-- **Sequencing.** -/
theorem DuplexP.bind {X : OracleComp (HashCalls D) α} {f : α → OracleComp (HashCalls D) β}
    {h : List KeccakState} {Q : α → List KeccakState → Prop} {R : β → List KeccakState → Prop}
    (hX : DuplexP X h Q) (hf : ∀ a h', Q a h' → DuplexP (f a) h' R) :
    DuplexP (X >>= f) h R := by
  induction X using OracleComp.inductionOn generalizing h with
  | pure a => simpa using hf a h hX
  | query_bind t k ih =>
    rw [bind_assoc]
    rw [duplexP_query_bind] at hX ⊢
    rcases t with x | x
    · exact fun u ↦ ih u (hX u)
    · exact ⟨hX.1, fun y ↦ ih y (hX.2 y)⟩

/-- **Monotonicity in the earlier answers.** -/
theorem DuplexP.of_subset {X : OracleComp (HashCalls D) α} {h h' : List KeccakState}
    {Q : α → List KeccakState → Prop} (hX : DuplexP X h Q) (hs : h ⊆ h')
    (hQ : ∀ a h₁ h₂, h₁ ⊆ h₂ → Q a h₁ → Q a h₂) : DuplexP X h' Q := by
  induction X using OracleComp.inductionOn generalizing h h' with
  | pure a => exact hQ a h h' hs hX
  | query_bind t k ih =>
    rw [duplexP_query_bind] at hX ⊢
    rcases t with x | x
    · exact fun u ↦ ih u (hX u) hs
    · exact ⟨admissibleVm_mono hs hX.1,
        fun y ↦ ih y (hX.2 y) (List.cons_subset_cons y hs)⟩

/-- **Monotonicity in the earlier answers**, without postcondition. -/
theorem DuplexVm.of_subset {X : OracleComp (HashCalls D) α} {h h' : List KeccakState} (hX : DuplexVm X h)
    (hs : h ⊆ h') : DuplexVm X h' := by
  rw [duplexVm_iff_duplexP] at hX ⊢
  exact hX.of_subset hs fun _ _ _ _ _ ↦ trivial

/-- **Sequencing** without postcondition: a disciplined computation, then disciplined
continuations from no answer. -/
theorem DuplexVm.bind {X : OracleComp (HashCalls D) α} {f : α → OracleComp (HashCalls D) β}
    {h : List KeccakState} (hX : DuplexVm X h) (hf : ∀ a, DuplexVm (f a) []) :
    DuplexVm (X >>= f) h := by
  rw [duplexVm_iff_duplexP] at hX ⊢
  exact hX.bind fun a h' _ ↦ (duplexVm_iff_duplexP _ _).mp ((hf a).of_subset (List.nil_subset _))

/-- A computation that only hashes keeps the discipline, and its answers. -/
theorem HOnly.duplexP {X : OracleComp (HashCalls D) α} (hX : HOnly X) (h : List KeccakState) :
    DuplexP X h fun _ h' ↦ h' = h := by
  induction X using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind t k ih =>
    rw [hOnly_query_bind] at hX
    rw [duplexP_query_bind]
    rcases t with x | x
    · exact fun u ↦ ih u (hX u)
    · exact hX.elim

theorem hOnly_pure (a : α) : HOnly (pure a : OracleComp (HashCalls D) α) := trivial

theorem HOnly.bind {X : OracleComp (HashCalls D) α} {f : α → OracleComp (HashCalls D) β} (hX : HOnly X)
    (hf : ∀ a, HOnly (f a)) : HOnly (X >>= f) := by
  induction X using OracleComp.inductionOn with
  | pure a => simpa using hf a
  | query_bind t k ih =>
    rw [bind_assoc]
    rw [hOnly_query_bind] at hX ⊢
    rcases t with x | x
    · exact fun u ↦ ih u (hX u)
    · exact hX

/-- A hash query queries the hash only. -/
theorem hOnly_query (x : Bytes) :
    HOnly (liftM ((HashCalls D).query (.inl x)) : OracleComp (HashCalls D) D) := by
  have : HOnly (liftM ((HashCalls D).query (.inl x)) >>= pure) :=
    (hOnly_query_bind (.inl x) pure).mpr fun _ ↦ trivial
  simpa using this

theorem hOnly_mapM {γ : Type} (f : γ → OracleComp (HashCalls D) β) (hf : ∀ c, HOnly (f c)) :
    ∀ l : List γ, HOnly (l.mapM f)
  | [] => trivial
  | c :: l => by
    rw [List.mapM_cons]
    exact (hf c).bind fun _ ↦ (hOnly_mapM f hf l).bind fun _ ↦ trivial

end Rules

end LeanVM.RpmVcv

end
