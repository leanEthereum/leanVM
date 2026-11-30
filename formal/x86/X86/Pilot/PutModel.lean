module

public import X86.Pilot.ExecScalarsModel

/-!
# `Mem::put`: the propagation as the binary runs it

`MemW.put` bounds both loops by fuel (`ned + 1` turns each) and reads a chain or an edge past its vector as zero. The
binary runs each loop to its end and traps (`ud2`) on a chain index or an edge index past its vector's length.
`walkE`, `spreadE` and `putE` are the model with those stops explicit: `none` where the fuel runs out with work left
or an index is out of range. Where they give a result it is the model's (`putE_sound`).
-/

namespace X86.Pilot.PutModel

open X86.Pilot.ExecScalarsModel

@[expose] public section

/-- `walkChain`: `none` on an edge past `ned`, or the fuel spent before the chain's end. -/
def walkE (v : W2) : Nat → Nat → List Nat → MemW → Option (Except FaultW (List Nat × MemW))
  | f, e, todo, m =>
    if e = noEdge then some (.ok (todo, m)) else
    match f with
    | 0 => none
    | f + 1 =>
      if m.ned ≤ e then none else
      match m.store (m.edges e).1 v with
      | .error x => some (.error x)
      | .ok (lk, m') => walkE v f (m.edges e).2 (if lk then (m.edges e).1 :: todo else todo) m'

/-- `spread`: `none` on a chain index past `nch`, or the fuel spent with cells left. -/
def spreadE (v : W2) : Nat → List Nat → MemW → Option (Except FaultW MemW)
  | _, [], m => some (.ok m)
  | 0, _ :: _, _ => none
  | f + 1, c :: todo, m =>
    match mget m.links (BitVec.ofNat 64 c) with
    | none => spreadE v f todo m
    | some i =>
      if m.nch ≤ i then none else
      match walkE v (m.ned + 1) (m.chains i).1 todo { m with chains := upd m.chains i (noEdge, noEdge) } with
      | none => none
      | some (.error x) => some (.error x)
      | some (.ok (todo', m')) => spreadE v f todo' m'

/-- `Mem::put` as the binary runs it. -/
def putE (m : MemW) (c : Nat) (v : W2) : Option (Except FaultW MemW) :=
  match m.store c v with
  | .error x => some (.error x)
  | .ok (lk, m') => if lk then spreadE v (m'.ned + 1) [c] m' else some (.ok m')

theorem walkE_sound (v : W2) : ∀ (f e : Nat) (todo : List Nat) (m : MemW) (r : Except FaultW (List Nat × MemW)),
    walkE v f e todo m = some r → MemW.walkChain v f e todo m = r := by
  intro f
  induction f with
  | zero =>
    intro e todo m r h
    unfold walkE at h
    by_cases he : e = noEdge
    · simp only [he, ↓reduceIte, Option.some.injEq] at h
      subst h; rfl
    · simp only [he, ↓reduceIte, reduceCtorEq] at h
  | succ f ih =>
    intro e todo m r h
    unfold walkE at h
    by_cases he : e = noEdge
    · simp only [he, ↓reduceIte, Option.some.injEq] at h
      subst h; simp [MemW.walkChain, he]; rfl
    · simp only [he, ↓reduceIte] at h
      by_cases hn : m.ned ≤ e
      · simp only [hn, ↓reduceIte, reduceCtorEq] at h
      · simp only [hn, ↓reduceIte] at h
        rcases hpe : m.edges e with ⟨p, nx⟩
        rw [hpe] at h
        cases hs : m.store p v with
        | error x =>
          simp only [hs, Option.some.injEq] at h
          subst h
          simp [MemW.walkChain, he, hpe, hs]; rfl
        | ok y =>
          obtain ⟨lk, m'⟩ := y
          simp only [hs] at h
          rw [← ih _ _ _ _ h]
          simp [MemW.walkChain, he, hpe, hs]; rfl

theorem spreadE_sound (v : W2) : ∀ (f : Nat) (todo : List Nat) (m : MemW) (r : Except FaultW MemW),
    spreadE v f todo m = some r → MemW.spread v f todo m = r := by
  intro f
  induction f with
  | zero =>
    intro todo m r h
    cases todo with
    | nil => simp only [spreadE, Option.some.injEq] at h; subst h; rfl
    | cons c t => simp only [spreadE, reduceCtorEq] at h
  | succ f ih =>
    intro todo m r h
    cases todo with
    | nil => simp only [spreadE, Option.some.injEq] at h; subst h; rfl
    | cons c t =>
      simp only [spreadE] at h
      cases hg : mget m.links (BitVec.ofNat 64 c) with
      | none =>
        rw [hg] at h
        simp only [MemW.spread, hg]
        exact ih _ _ _ h
      | some i =>
        rw [hg] at h
        by_cases hi : m.nch ≤ i
        · simp only [hi, ↓reduceIte, reduceCtorEq] at h
        · simp only [hi, ↓reduceIte] at h
          cases hw : walkE v (m.ned + 1) (m.chains i).1 t { m with chains := upd m.chains i (noEdge, noEdge) } with
          | none => rw [hw] at h; exact absurd h (by simp)
          | some w =>
            have hw' := walkE_sound v _ _ _ _ _ hw
            rw [hw] at h
            cases w with
            | error x =>
              simp only [Option.some.injEq] at h
              subst h
              simp only [MemW.spread, hg]
              rw [hw']; rfl
            | ok y =>
              obtain ⟨t', m'⟩ := y
              simp only at h
              simp only [MemW.spread, hg]
              rw [hw', ← ih _ _ _ h]; rfl

/-- **Where `putE` gives a result, it is `MemW.put`'s.** -/
theorem putE_sound {m : MemW} {c : Nat} {v : W2} {r : Except FaultW MemW} (h : putE m c v = some r) :
    m.put c v = r := by
  unfold putE at h
  cases hs : m.store c v with
  | error x =>
    rw [hs] at h
    simp only [Option.some.injEq] at h
    subst h
    simp [MemW.put, hs]; rfl
  | ok y =>
    obtain ⟨lk, m'⟩ := y
    rw [hs] at h
    simp only at h
    cases lk with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp [MemW.put, hs]; rfl
    | true =>
      simp only [↓reduceIte] at h
      rw [← spreadE_sound v _ _ _ _ h]
      simp [MemW.put, hs]; rfl

end

end X86.Pilot.PutModel
