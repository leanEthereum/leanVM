module

public import X86.Spec.Alloc

/-!
# The registry pinned through instance-generic steps

A cut proved for every `AllocModel` instance that states some `live d p = some n` pins the registry: run it at the
instance `snap S`, whose registry is `S`'s while the registry's bytes are `S`'s and empty otherwise, from a state whose
registry's bytes are `S`'s; at the next cut `live` is still `some n`, so the registry's bytes are still `S`'s
(`regEq_of_snap`). `snap S` differs from the instance only in `live`: every other statement converts by
definitional unfolding.

`Sub0 m d`, `Sub m p d`: every entry of `d` is one of `m` (or `p`'s); `regInv_sub` gives `RegInv` from it.
-/

namespace X86.Pilot.RegSnap

open X86 X86.Alloc X86.AllocModel

@[expose] public section

variable [AllocModel]

/-- The registry's bytes of `d` as in `S`. -/
def RegEq (S d : DataMem) : Prop :=
  ∀ i < size, d.get? (base + BitVec.ofNat 64 i) = S.get? (base + BitVec.ofNat 64 i)

theorem RegEq.refl (S : DataMem) : RegEq S S := fun _ _ => rfl

theorem RegEq.trans {S d d' : DataMem} (h : RegEq S d) (h' : RegEq d d') : RegEq S d' :=
  fun i hi => (h' i hi).trans (h i hi)

theorem RegEq.live {S d : DataMem} (h : RegEq S d) : live d = live S := live_congr h

open Classical in
/-- The instance with `S`'s registry while the registry's bytes are `S`'s, an empty one otherwise. -/
@[instance_reducible] noncomputable def snap (S : DataMem) : AllocModel where
  base := base
  size := size
  base_nw := base_nw
  live d q := if RegEq S d then live S q else none
  live_congr {d d'} h := by
    have e : RegEq S d' ↔ RegEq S d :=
      ⟨fun h1 i hi => (h i hi).symm.trans (h1 i hi), fun h1 i hi => (h i hi).trans (h1 i hi)⟩
    funext q
    by_cases hd : RegEq S d
    · simp only [hd, e.mpr hd, ↓reduceIte]
    · have hd' : ¬RegEq S d' := fun h' => hd (e.mp h')
      simp only [hd, hd', ↓reduceIte]
  stack := stack
  live_null d := by
    by_cases hd : RegEq S d
    · simp only [hd, ↓reduceIte, live_null]
    · simp only [hd, ↓reduceIte]

open Classical in
theorem snap_live {S d : DataMem} (h : RegEq S d) : @AllocModel.live (snap S) d = live d := by
  funext q
  show (if RegEq S d then live S q else none) = live d q
  simp only [h, ↓reduceIte]
  rw [h.live]

open Classical in
theorem regEq_of_snap {S d : DataMem} {p : BitVec 64} {n : Nat} (h : @AllocModel.live (snap S) d p = some n) :
    RegEq S d := by
  by_cases hd : RegEq S d
  · exact hd
  · have e : (if RegEq S d then live S p else none) = some n := h
    simp only [hd, ↓reduceIte] at e
    exact absurd e (by simp)

/-! ## Entries of a later state among an earlier one's -/

/-- Every entry of `d` is one of `m`. -/
def Sub0 (m d : DataMem) : Prop := ∀ q n, live d q = some n → live m q = some n

/-- Every entry of `d` is one of `m`, or `p`'s. -/
def Sub (m : DataMem) (p : BitVec 64) (d : DataMem) : Prop := ∀ q n, live d q = some n → live m q = some n ∨ q = p

/-- Every entry at a byte of `m`'s data memory as in `m`. -/
def RK (m d : DataMem) : Prop := ∀ q, (m.get? q).isSome → live d q = live m q

theorem Sub0.refl (m : DataMem) : Sub0 m m := fun _ _ h => h

theorem RK.refl (m : DataMem) : RK m m := fun _ _ => rfl

theorem Sub0.keep {m d d' : DataMem} (h : Sub0 m d) (hl : ∀ q, live d' q = live d q) : Sub0 m d' :=
  fun q n e => h q n ((hl q).symm.trans e)

theorem Sub.keep {m d d' : DataMem} {p : BitVec 64} (h : Sub m p d) (hl : ∀ q, live d' q = live d q) : Sub m p d' :=
  fun q n e => h q n ((hl q).symm.trans e)

theorem RK.keep {m d d' : DataMem} (h : RK m d) (hl : ∀ q, live d' q = live d q) : RK m d' :=
  fun q e => (hl q).trans (h q e)

/-- `RegInv` from an entry's state whose entries hold all of a later state's, data memory kept. -/
theorem regInv_sub {d d' : DataMem} (h : RegInv d) (hs : Sub0 d d') (hk : Kept d d') : RegInv d' := fun p n hp => by
  obtain ⟨a, b, c⟩ := h p n (hs p n hp)
  refine ⟨hk p a, fun i hi => hk _ (b i hi), fun q hq hr => ?_⟩
  cases e : live d' q with
  | none => rfl
  | some n' =>
    have := c q hq hr
    rw [hs q n' e] at this
    exact absurd this (by simp)

end

end X86.Pilot.RegSnap
