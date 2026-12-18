/-
  LeanVM.Protocol.Compile.Rom.Off

  A log without failure, read off its programmed entries: no entry that is not programmed fails,
  and extraction reads no programmed entry.
-/

module

public import LeanVM.Protocol.Compile.Rom.Extract

/-!
# Off the programmed entries

The failure condition (`Fail`, `LeanVM.Protocol.Compile.Rom.Extract`) does not read the answer of
a programmed hash entry (`HashRefs.prog`): that answer is fixed in advance, and may collide with
or predict anything. What a log without failure gives is therefore a fact of its other entries:

* `not_badH_of_not_fail`: no hash entry that is not programmed fails (`BadH`) with respect to the
  entries before it, the programmed ones among them, which hold earlier answers at their offsets
  as any input does;
* `answersInj_restrictOff`: the answers off the programmed inputs (`restrictOff`) are injective
  (from `answersInjOff_lookH`);
* `extract_restrictOff`: extraction reads the answers off the programmed inputs only, no Merkle
  node's or leaf's input being programmed. So a reader of trees may drop the programmed entries.

Nothing of the kind holds of a programmed entry's own answer.
-/

namespace LeanVM.Protocol.Compile.Rom

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash LeanVM.Protocol.Rom

@[expose] public section

variable {dw : ℕ} {kit : HashKit dw}

/-- **Without failure, no hash entry that is not programmed fails** with respect to the entries
before it. -/
theorem not_badH_of_not_fail {R : HashRefs kit} {ℓ : Log dw} (h : ¬ Fail R ℓ) {j : ℕ}
    (hj : j < ℓ.length) {x : Bytes} {u : Digest dw} (he : ℓ[j] = .inl (x, u))
    (hx : ¬ R.prog x) : ¬ BadH R (ℓ.take j) x u := fun hb ↦
  h ⟨j, hj, by rw [he]; exact ⟨hx, hb⟩⟩

/-- The answers off the inputs that satisfy `S`: none at those inputs. -/
def restrictOff (S : Bytes → Prop) [DecidablePred S] (H : Bytes → Option (Digest dw)) :
    Bytes → Option (Digest dw) :=
  fun x ↦ if S x then none else H x

theorem restrictOff_of_not {S : Bytes → Prop} [DecidablePred S] (H : Bytes → Option (Digest dw))
    {x : Bytes} (hx : ¬ S x) : restrictOff S H x = H x := by
  simp only [restrictOff, hx, ↓reduceIte]

/-- Answers injective off `S` are injective once restricted off `S`. -/
theorem answersInj_restrictOff {S : Bytes → Prop} [DecidablePred S]
    {H : Bytes → Option (Digest dw)} (h : AnswersInjOff S H) : AnswersInj (restrictOff S H) := by
  intro x y v hx hy
  unfold restrictOff at hx hy
  split at hx
  · cases hx
  · split at hy
    · cases hy
    · exact h x y v ‹_› ‹_› hx hy

section Extract

variable (R : HashRefs kit) [DecidablePred R.progM] (H : Bytes → Option (Digest dw))

/-- A climb reads no programmed input. -/
theorem climb_restrictOff : ∀ (path : List (Digest dw)) (n : Digest dw) (q : ℕ),
    Merkle.climb (m := Option) (restrictOff R.progM H) n q path =
      Merkle.climb (m := Option) H n q path
  | [], _, _ => rfl
  | s :: ss, n, q => by
    rw [climb_cons, climb_cons,
      restrictOff_of_not (S := R.progM) H (x := nodeInput n s q) (R.nodeInputOff n s q)]
    congr 1
    funext p
    exact climb_restrictOff ss p (q / 2)

/-- The check of an opening reads no programmed input. -/
theorem openOne_restrictOff (r : Digest dw) (ht w q : ℕ) (o : Merkle.Opening dw) :
    Merkle.openOne (m := Option) (restrictOff R.progM H) r ht w q o = some true ↔
      Merkle.openOne (m := Option) H r ht w q o = some true := by
  rw [openOne_eq_some_true_iff, openOne_eq_some_true_iff,
    restrictOff_of_not (S := R.progM) H (x := o.leaf.flatMap K.toBytes) (R.leafOff o.leaf)]
  simp only [climb_restrictOff]

/-- **Extraction reads no programmed entry**: the word extracted from the answers off the
programmed inputs is the word extracted from all the answers. -/
theorem extract_restrictOff (r : Digest dw) (ht w : ℕ) :
    extract (restrictOff R.progM H) r ht w = extract H r ht w := by
  funext p
  show pickLeaf _ w = pickLeaf _ w
  rw [show (fun o ↦ Merkle.openOne (m := Option) (restrictOff R.progM H) r ht w p o = some true) =
      (fun o ↦ Merkle.openOne (m := Option) H r ht w p o = some true) from
    funext fun o ↦ propext (openOne_restrictOff R H r ht w p o)]

end Extract

end
end LeanVM.Protocol.Compile.Rom
