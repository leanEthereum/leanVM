module

public import X86.Pilot.PutModel

/-!
# `cpu::execute::execute_scalars`: the steps' `put` against `Mem::put`'s contract

The model's `putO` is `PutModel.putE` (the same propagation with the binary's stops), so a step's `putS` that succeeds
gives `putE`'s result, which `Mem::put`'s contract asks to be defined, and `MemW.put`'s (`putE_sound`).
-/

namespace X86.Pilot.ExecScalarsPutLink

open X86.Pilot.ExecScalarsModel X86.Pilot.PutModel

@[expose] public section

theorem walkO_eq (v : W2) : ∀ (f e : Nat) (todo : List Nat) (m : MemW),
    MemW.walkO v f e todo m = walkE v f e todo m := by
  intro f
  induction f with
  | zero =>
    intro e todo m
    unfold MemW.walkO walkE
    by_cases he : e = noEdge <;> simp only [he, ↓reduceIte]
  | succ f ih =>
    intro e todo m
    unfold MemW.walkO walkE
    by_cases he : e = noEdge
    · simp only [he, ↓reduceIte]
    · by_cases hn : m.ned ≤ e
      · simp only [he, hn, ↓reduceIte]
      · simp only [he, hn, ↓reduceIte]
        cases hs : m.store (m.edges e).1 v with
        | error x => rfl
        | ok y => obtain ⟨lk, m'⟩ := y; exact ih _ _ _

theorem spreadO_eq (v : W2) : ∀ (f : Nat) (todo : List Nat) (m : MemW),
    MemW.spreadO v f todo m = spreadE v f todo m := by
  intro f
  induction f with
  | zero => intro todo m; cases todo <;> rfl
  | succ f ih =>
    intro todo m
    cases todo with
    | nil => rfl
    | cons c t =>
      simp only [MemW.spreadO, spreadE]
      cases hg : mget m.links (BitVec.ofNat 64 c) with
      | none => exact ih _ _
      | some i =>
        by_cases hi : m.nch ≤ i
        · simp only [hi, ↓reduceIte]
        · simp only [hi, ↓reduceIte, walkO_eq]
          cases walkE v (m.ned + 1) (m.chains i).1 t { m with chains := upd m.chains i (noEdge, noEdge) } with
          | none => rfl
          | some w =>
            cases w with
            | error x => rfl
            | ok y => obtain ⟨t', m'⟩ := y; exact ih _ _

theorem putO_eq (m : MemW) (c : Nat) (v : W2) : m.putO c v = putE m c v := by
  unfold MemW.putO putE
  cases m.store c v with
  | error x => rfl
  | ok y => obtain ⟨lk, m'⟩ := y; simp only [spreadO_eq]

/-- **A step's `put` that succeeds**: `putE` defined with that result, and `MemW.put`'s. -/
theorem putS_ok {m mw : MemW} {c : Nat} {v : W2} (h : m.putS c v = .ok mw) :
    putE m c v = some (.ok mw) ∧ m.put c v = .ok mw := by
  unfold MemW.putS at h
  rw [putO_eq] at h
  cases he : putE m c v with
  | none => rw [he] at h; exact absurd h (by simp [Option.getD])
  | some r =>
    rw [he] at h
    simp only [Option.getD_some] at h
    subst h
    exact ⟨rfl, putE_sound he⟩

end

end X86.Pilot.ExecScalarsPutLink
