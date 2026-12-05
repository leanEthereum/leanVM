/-
  LeanVM.Guest.CoreMode.NzrNil

  The residual divisors' check of a function that has none, without a pass over its code.
-/

module

public import LeanVM.Guest.CoreMode.CoreFacts
public import LeanVM.Guest.CoreMode.FaRetK
public import LeanVM.Guest.CoreMode.LenFlat

/-!
# No residual divisors, no pass

`nzrOk` reads the frame walk's residual divisors (`FFun.nzr`) at every offset of the code, which the kernel goes
through even when there are none, as for every function on the core route but a few. `nzrOk_of_or` checks their
absence first (`trieNil`), the pass only when there are some, one walk of the code's chunks up to the last divisor
(`nzrOk_of_preK`, `takeChunks`): the walk's state at an offset depends on the code before it alone.
-/

namespace LeanVM.Guest.CoreMode

@[expose] public section

/-- One past a trie's largest key, `f` naming the keys (`0` for an empty trie): by the recursor. -/
noncomputable def keyEnd {α : Type} (t : Exec.Trie α) : (ℕ → ℕ) → ℕ :=
  Exec.Trie.rec (motive := fun _ ↦ (ℕ → ℕ) → ℕ) (fun _ ↦ 0)
    (fun v _ _ el er f ↦ Nat.max (Nat.max (Option.casesOn (motive := fun _ ↦ ℕ) v 0 fun _ ↦ Nat.succ (f 0))
      (el fun m ↦ f (2 * m + 1))) (er fun m ↦ f (2 * m + 2))) t

/-- The first `n` offsets of the chunks `C`, as chunks: by the recursors (`takeChunks_flatten`). -/
noncomputable def takeChunks {α : Type} (C : List (List α)) : ℕ → List (List α) :=
  List.rec (motive := fun _ ↦ ℕ → List (List α)) (fun _ ↦ [])
    (fun ch _ ih n ↦ Bool.rec (ch :: ih (Nat.sub n (lenR ch))) [ch.take n] (Nat.blt n (lenR ch))) C

end

public section

/-- **`nzrOk`, its residual divisors' absence first.** -/
theorem nzrOk_of_or {Cf : CFun} {res : Exec.Trie (List Mode.Res)} {code : List OffsetInstruction}
    (h : (trieNil Cf.frame.nzr || nzrOk Cf res code) = true) : nzrOk Cf res code = true := by
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · unfold nzrOk
    exact List.all_eq_true.mpr fun i _ ↦ by rw [Check.getF_eq, trieNil_get h]
  · exact h

theorem takeChunks_flatten {α : Type} : ∀ (C : List (List α)) (n : ℕ), (takeChunks C n).flatten = C.flatten.take n
  | [], _ => by simp [takeChunks]
  | ch :: C, n => by
    show (Bool.rec (ch :: takeChunks C (Nat.sub n (lenR ch))) [ch.take n] (Nat.blt n (lenR ch)) :
      List (List α)).flatten = _
    rw [lenR_eq, List.flatten_cons, List.take_append]
    cases h : Nat.blt n ch.length
    · have h' : ch.length ≤ n := Nat.not_lt.mp fun hl ↦ by
        rw [← Nat.blt_eq] at hl
        rw [hl] at h
        cases h
      simp [takeChunks_flatten C, List.take_of_length_le h']
    · have h' : n < ch.length := Nat.blt_eq ▸ h
      simp [Nat.sub_eq_zero_of_le h'.le]

/-- **`nzrOk`, its residual divisors' absence first, else their one walk over the code up to offset `n`**, past
them (`nzrOk_of_K`). -/
theorem nzrOk_of_preK {Cf : CFun} {res : Exec.Trie (List Mode.Res)} {C : List (List OffsetInstruction)} (n : ℕ)
    (h : (trieNil Cf.frame.nzr ||
      (keysAll Cf.frame.nzr (fun i ↦ Nat.blt i n) && nzrOkK Cf res (takeChunks C n))) = true) :
    nzrOk Cf res C.flatten = true := by
  rw [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨hk, hK⟩
  · unfold nzrOk
    exact List.all_eq_true.mpr fun i _ ↦ by rw [Check.getF_eq, trieNil_get h]
  have hP := nzrOk_of_K hK
  rw [takeChunks_flatten] at hP
  unfold nzrOk at hP ⊢
  refine List.all_eq_true.mpr fun i hi ↦ ?_
  rcases hn : Check.getF Cf.frame.nzr i with _ | os
  · rfl
  have hin : i < n := by
    have := keysAll_get hk ((Check.getF_eq _ _).symm.trans hn)
    rwa [Nat.blt_eq] at this
  have hlt : i < (C.flatten.take n).length := by
    rw [List.length_take]
    exact Nat.lt_min.mpr ⟨hin, List.mem_range.mp hi⟩
  have hp := List.all_eq_true.mp hP i (List.mem_range.mpr hlt)
  rw [hn] at hp
  have e : retSt Cf.frame C.flatten i = retSt Cf.frame (C.flatten.take n) i := by
    unfold retSt preF
    rw [List.take_take, Nat.min_eq_left hin.le]
  rw [e]
  exact hp

end

end LeanVM.Guest.CoreMode
