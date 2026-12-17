module

public import LeanVM.Privacy.LayerTrace

/-!
# Scalar messages of a prover script at fixed challenges

The relation `Emits` reads the actual `Script` constructors. It applies to a part of
the prover containing just scalar sends and challenge draws. It records both lists
in order and requires exact exhaustion. The script fixes how the two interleave.
-/

@[expose] public section

namespace LeanVM.Privacy.Coordinates

open LeanVM.Parameters LeanVM.Prover LeanVM.Prover.KeccakGkr

noncomputable section

variable {α β : Type}

/-- At challenges `xs` the script sends exactly the scalars `ys` and returns `a`. -/
inductive Emits : Script α → List E → List E → α → Prop where
  /-- Nothing remains at the end. -/
  | done (a : α) : Emits (.ret a) [] [] a
  /-- The prover sends the next ordinary field scalar. -/
  | send {s : Script α} {xs ys : List E} {a : α} (y : E) (h : Emits s xs ys a) :
      Emits (.send y s) xs (y :: ys) a
  /-- The next challenge selects a continuation. -/
  | draw {f : E → Script α} {xs ys : List E} {a : α} (x : E) (h : Emits (f x) xs ys a) :
      Emits (.sample f) (x :: xs) ys a

/-- The tape fixes all sent scalars and the result. -/
theorem Emits.unique {s : Script α} {xs ys zs : List E} {a b : α}
    (h : Emits s xs ys a) (g : Emits s xs zs b) : ys = zs ∧ a = b := by
  induction h generalizing zs b with
  | done => cases g; exact ⟨rfl, rfl⟩
  | send y _ ih =>
    cases g with
    | send _ h =>
      obtain ⟨rfl, rfl⟩ := ih h
      exact ⟨rfl, rfl⟩
  | draw x _ ih =>
    cases g with
    | draw _ h => exact ih h

/-- Concatenate the two lists at a script bind. -/
theorem Emits.bind {s : Script α} {f : α → Script β}
    {xs ys us vs : List E} {a : α} {b : β} (h : Emits s xs ys a)
    (g : Emits (f a) us vs b) : Emits (s.bind f) (xs ++ us) (ys ++ vs) b := by
  induction h with
  | done => exact g
  | send y _ ih => exact .send y (ih g)
  | draw x _ ih => exact .draw x (ih g)

/-- Change only the result at the end of the script. -/
theorem Emits.post {s : Script α} (f : α → β) {xs ys : List E} {a : α}
    (h : Emits s xs ys a) :
    Emits (s.bind fun b ↦ .ret (f b)) xs ys (f a) := by
  simpa only [List.append_nil] using
    h.bind (f := fun b ↦ .ret (f b)) (.done (f a))

/-- A list of scalars is sent in its given order. -/
theorem emits_sendList (ys : List E) : Emits (Script.sendList ys) [] ys () := by
  induction ys with
  | nil => exact .done ()
  | cons y _ ih => exact .send y ih

/-- At a draw the challenge list starts with the value read by the continuation. -/
theorem emits_sample (f : E → Script α) (x : E) {xs ys : List E} {a : α}
    (h : Emits (f x) xs ys a) : Emits (Script.sampleE.bind f) (x :: xs) ys a :=
  .draw x h

/-- The position script sends the wires used in the reconstruction. -/
theorem emits_positions (κ : E) (st : PosState) (ys : List E) :
    Emits (sumcheckBy (posRound κ) posFold (List.replicate ys.length none) st)
      ys (posWires κ st ys) (ys, ys.foldl posFold st) := by
  induction ys generalizing st with
  | nil => exact .done _
  | cons y ys ih =>
    rw [List.length_cons, List.replicate_succ, sumcheckBy, posWires, List.foldl_cons]
    refine (emits_sendList _).bind (emits_sample _ y ?_)
    exact (ih (posFold st y)).post (fun r ↦ (y :: r.1, r.2))

/-- The equality script sends the wires used in the reconstruction. -/
theorem emits_packs (κ : E) (w : Array E) (st : PackState) (r xs : List E)
    (h : r.length = xs.length) :
    Emits (sumcheckBy (packRound κ w) packFold (r.map some) st)
      xs (packWires κ w st xs) (xs, xs.foldl packFold st) := by
  induction xs generalizing st r with
  | nil =>
    obtain rfl : r = [] := List.eq_nil_of_length_eq_zero h
    exact .done _
  | cons x xs ih =>
    cases r with
    | nil => simp at h
    | cons r rs =>
      rw [List.map_cons, sumcheckBy, packWires, List.foldl_cons]
      refine (emits_sendList _).bind (emits_sample _ x ?_)
      exact (ih (packFold st x) rs (Nat.succ.inj h)).post (fun t ↦ (x :: t.1, t.2))

end

end LeanVM.Privacy.Coordinates
