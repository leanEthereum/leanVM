module

public import ProverAsm.Model.Shim.Decode
public import Bridge.ProverAsm.Statement.Prove
import Mathlib.Tactic.FinCases

/-!
# The decoder's building blocks on a valid input

What the shim's decoder (`ProverAsm.Model.Shim.Decode`) does on the words the statement's records
spell (`Bridge.ProverAsm.Statement.Layout`): a computation that succeeds with `v` but where an
allocation fails (`OkOr`), and its laws; each word, `KECCAK` flag word, instruction record,
name and value decoded back to what the statement's encoding wrote.
-/

namespace ProverAsm.Model.Shim

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Arithmetization
open ProverAsm.Model.Execute

@[expose] public section

/-! ## Success but for an allocation -/

/-- `m` returns `v`, or `ALLOC_FAILED` where the allocator refuses, on every oracle. -/
def OkOr {α : Type} (m : Dec α) (v : α) : Prop :=
  ∀ o, (∃ o', m o = .ok (v, o')) ∨ m o = .error allocFailed

theorem OkOr.pure {α : Type} (v : α) : OkOr (Pure.pure v : Dec α) v :=
  fun o ↦ .inl ⟨o, rfl⟩

theorem OkOr.bind {α β : Type} {m : Dec α} {a : α} {f : α → Dec β} {b : β} (hm : OkOr m a)
    (hf : OkOr (f a) b) : OkOr (m >>= f) b := by
  intro o
  have hb : (m >>= f) o = (m o).bind fun p ↦ f p.1 p.2 := rfl
  rcases hm o with ⟨o', h⟩ | h
  · rcases hf o' with ⟨o'', h'⟩ | h'
    · exact .inl ⟨o'', by rw [hb, h]; exact h'⟩
    · exact .inr (by rw [hb, h]; exact h')
  · exact .inr (by rw [hb, h]; rfl)

theorem OkOr.bind' {α β : Type} {m : Dec α} {a : α} {f : α → Dec β} {b : β} (hm : OkOr m a)
    (hf : OkOr (f a) b) : OkOr (do let x ← m; f x) b := hm.bind hf

theorem OkOr.reserve : OkOr Shim.reserve () := by
  intro o
  match o with
  | false :: _ => exact .inr rfl
  | true :: o => exact .inl ⟨o, rfl⟩
  | [] => exact .inl ⟨[], rfl⟩

/-- A pure computation that succeeds lifts to one that succeeds. -/
theorem OkOr.lift {α : Type} {e : Except Nat α} {v : α} (h : e = .ok v) :
    OkOr (liftM e : Dec α) v := by
  intro o; subst h; exact .inl ⟨o, rfl⟩

theorem OkOr.liftExcept {α : Type} {e : Except Nat α} {v : α} (h : e = .ok v) :
    OkOr (MonadLift.monadLift e : Dec α) v := by
  intro o; subst h; exact .inl ⟨o, rfl⟩

theorem OkOr.of_eq {α : Type} {m m' : Dec α} {v : α} (h : m = m') (h' : OkOr m' v) : OkOr m v :=
  h ▸ h'

/-- A check that holds. -/
theorem OkOr.check {c : Prop} [Decidable c] (h : ¬ c) (s : Nat) :
    OkOr (if c then (fail s : Dec Unit) else Pure.pure ()) () := by
  rw [ite_eq_right h]; exact OkOr.pure ()

/-- `u32_of` of a word below `2^32`. -/
theorem u32Of_eq {m : Type → Type} [Monad m] [MonadExcept Nat m] {w : Nat} (h : w < 2 ^ 32) :
    (u32Of w : m Nat) = Pure.pure w := by
  unfold u32Of; rw [ite_eq_left h]

/-- `mapM` of a function that succeeds on each element. -/
theorem OkOr.mapM {α β : Type} {f : α → Dec β} {g : α → β} :
    ∀ l : List α, (∀ a ∈ l, OkOr (f a) (g a)) → OkOr (l.mapM f) (l.map g)
  | [], _ => by rw [List.mapM_nil]; exact OkOr.pure _
  | a :: l, h => by
    rw [List.mapM_cons]
    exact (h a (by simp)).bind
      (OkOr.bind (OkOr.mapM l fun a' ha' ↦ h a' (by simp [ha'])) (OkOr.pure _))

/-- `mapM` in `Except` of a function that succeeds on each element. -/
theorem mapM_except_eq {ε α β : Type} {f : α → Except ε β} {g : α → β} :
    ∀ l : List α, (∀ a ∈ l, f a = .ok (g a)) → l.mapM f = .ok (l.map g)
  | [], _ => rfl
  | a :: l, h => by
    rw [List.mapM_cons, h a (by simp), mapM_except_eq l fun a' ha' ↦ h a' (by simp [ha'])]
    rfl

/-! ## Words -/

theorem kOf_lane (x : K) : kOf x.lane.toNat = x := by
  unfold kOf; cases x; simp

/-- A word's limbs decode back to it. -/
theorem eOf_limbWords (x : E) : eOf (ProverAsm.Statement.limbWords x) = x := by
  unfold eOf ProverAsm.Statement.limbWords
  simp only [List.getD_cons_zero, List.getD_cons_succ, kOf_lane]

/-! ## Names -/

private theorem toList_loop (bs : ByteArray) :
    ∀ i r, ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
  intro i r
  induction h : bs.size - i using Nat.strong_induction_on generalizing i r with
  | _ n ih =>
    unfold ByteArray.toList.loop
    split_ifs with hi
    · rw [ih (bs.size - (i + 1)) (by omega) (i + 1) _ rfl]
      have hi' : i < bs.data.toList.length := by simpa using hi
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      conv_rhs => rw [List.drop_eq_getElem_cons hi']
      congr 2
      simp [ByteArray.get!, hi]
    · rw [List.drop_eq_nil_of_le (by simpa using hi), List.append_nil]

/-- `ByteArray.toList` is its array's list. -/
theorem ByteArray.toList_eq (bs : ByteArray) : bs.toList = bs.data.toList := by
  unfold ByteArray.toList; rw [toList_loop]; simp

/-- A string's UTF-8 bytes decode back to it. -/
theorem fromUTF8?_toList (s : String) :
    String.fromUTF8? ⟨s.toUTF8.toList.toArray⟩ = some s := by
  rw [ByteArray.toList_eq, Array.toArray_toList]
  unfold String.fromUTF8?
  split
  · rfl
  · rename_i h; exact absurd s.isValidUTF8 h

theorem length_toUTF8_toList (s : String) : s.toUTF8.toList.length = s.toUTF8.size := by
  rw [ByteArray.toList_eq, Array.length_toList]; rfl

/-- **The names decode from their bytes and byte counts.** -/
theorem decodeNames_eq : ∀ (ns : List String) (acc : List String),
    decodeNames (ns.map (·.toUTF8.size)) (ns.flatMap (·.toUTF8.toList)) acc =
      Pure.pure (acc ++ ns)
  | [], acc => by simp [decodeNames]
  | s :: ns, acc => by
    simp only [List.map_cons, List.flatMap_cons, decodeNames]
    have hlen := length_toUTF8_toList s
    have hc : ¬ (s.toUTF8.toList ++ ns.flatMap (·.toUTF8.toList)).length < s.toUTF8.size := by
      rw [List.length_append, hlen]; omega
    rw [ite_eq_right hc, List.take_left' hlen, fromUTF8?_toList, List.drop_left' hlen]
    dsimp only
    rw [decodeNames_eq ns]
    simp

end

end ProverAsm.Model.Shim
