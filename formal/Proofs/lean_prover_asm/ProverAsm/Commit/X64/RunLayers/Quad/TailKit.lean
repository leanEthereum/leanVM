module

public import ProverAsm.Commit.X64.RunLayers.Quad.TailCuts
public import ProverAsm.Commit.X64.RunLayers.Quad.LoopKit

/-!
# The radix-4 closure: a group's last lanes, the leaves no lane count reaches

A walk of the tail forks at every test of the lane count `r = n - c`, and each of its leaves is
reached by the counts of one regime at most (`TailCuts`). `unreached`: a leaf whose tests `Dead`
refutes for every count of a list is not reached when the ghosts are the readings' values
(`Reads`) for a count of that list. `reads_tB`: at the tail's head, the readings `tB` are the
ghosts' values.
-/

namespace ProverAsm.Commit.X64.RunLayers.Quad

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Commit.X64.RunLayers

set_option Elab.async false

@[expose] public section

/-- **The readings `A` are the ghosts' values** for lane `c`. -/
def Reads (A : Nat → Option Aff) (c : Nat) (g : Nat → BitVec 64) : Prop :=
  ∀ j x, A j = some x → x.2 < 2 ^ 32 ∧ g j = BitVec.ofNat 64 (x.val c)

/-- **An unreached leaf**: its tests refuted for every count of `R`, the ghosts read for a count
`r ∈ R`. -/
theorem unreached [Kraken.Labels] {E : Env} {s : Bool} {R : List Nat} {r c : Nat}
    {cs : List (SBool × Bool)} {A : Bool → Nat → Nat → Option Aff}
    (hd : R.all (fun r => Refutes (A s r) (nzOf s) cs) = true) (hr : r ∈ R)
    (hv : Reads (A s r) c E.vars) (hnz : s = true → E.vars 46 ≠ 0) (hc : c + 2 ^ 32 ≤ 2 ^ 64) :
    ¬CondsOk E cs :=
  not_condsOk (A := A s r) (nz := nzOf s) (c := c) (fun j x h => hv j x h)
    (fun j hj => by
      cases s with
      | false => simp [nzOf] at hj
      | true =>
        simp only [nzOf, ↓reduceIte, List.mem_singleton] at hj
        subst hj
        exact hnz rfl)
    hc (List.all_eq_true.mp hd r hr)

/-- **The tail's head's readings**: `n = c + r`, lane `c`, and without a source its row `0`. -/
theorem reads_tB {s : Bool} {c r : Nat} {g : Nat → BitVec 64} (hr : r < 8)
    (h56 : g 56 = BitVec.ofNat 64 (c + r)) (h58 : g 58 = BitVec.ofNat 64 c)
    (h46 : s = false → g 46 = 0) : Reads (tB s r) c g := by
  intro j x h
  unfold tB at h
  split at h
  · cases h
    exact ⟨by simp only; omega, by simpa [Aff.val] using h56⟩
  · cases h
    exact ⟨by simp only; omega, by simpa [Aff.val] using h58⟩
  · cases s with
    | true => cases h
    | false =>
      cases h
      exact ⟨by simp only; omega, by simpa [Aff.val] using h46 rfl⟩
  · cases h

/-- **A count of the tail**, `r < 8`: either in the list `R` or in its complement in `0 … 7`. -/
theorem mem_or_not {r : Nat} (hr : r < 8) (R : List Nat) :
    r ∈ R ∨ r ∈ (List.range 8).filter (fun x => !R.contains x) := by
  by_cases h : r ∈ R
  · exact .inl h
  · exact .inr (List.mem_filter.mpr ⟨List.mem_range.mpr hr, by simpa using h⟩)

/-- **A reached leaf's count**: in `R`, when its tests refute every other count below `8`. -/
theorem live_of [Kraken.Labels] {E : Env} {s : Bool} {R : List Nat} {r c : Nat}
    {cs : List (SBool × Bool)} {A : Bool → Nat → Nat → Option Aff}
    (hd : ((List.range 8).filter (fun x => !R.contains x)).all
      (fun r => Refutes (A s r) (nzOf s) cs) = true) (hr : r < 8)
    (hv : Reads (A s r) c E.vars) (hnz : s = true → E.vars 46 ≠ 0) (hc : c + 2 ^ 32 ≤ 2 ^ 64)
    (hcs : CondsOk E cs) : r ∈ R :=
  (mem_or_not hr R).resolve_right fun h => unreached hd h hv hnz hc hcs

/-- **A word's value from its reading.** -/
theorem aff_eval [Kraken.Labels] {E : Env} {A : Nat → Option Aff} {nz : List Nat} {c : Nat}
    (hv : Reads A c E.vars) (hnz : ∀ j ∈ nz, E.vars j ≠ 0) (hc : c + 2 ^ 32 ≤ 2 ^ 64) {s : Sym}
    {x : Aff} (h : affS A nz s = some x) : s.eval E = BitVec.ofNat 64 (x.val c) :=
  (affS_sound (fun j y hy => hv j y hy) hnz hc s x h).2

/-- The ghosts known nonzero are. -/
theorem nzOf_ok [Kraken.Labels] {E : Env} {s : Bool} (hnz : s = true → E.vars 46 ≠ 0) :
    ∀ j ∈ nzOf s, E.vars j ≠ 0 := fun j hj => by
  cases s with
  | false => simp [nzOf] at hj
  | true =>
    simp only [nzOf, ↓reduceIte, List.mem_singleton] at hj
    subst hj
    exact hnz rfl

/-- **The readings `A'` after an edge `σ`** from the readings `A`: each ghost of `D` that `A'` reads,
`σ`'s word for it read so. -/
def readsOk (A A' : Nat → Option Aff) (nz : List Nat) (σ : List (Nat × Sym)) (D : List Nat) : Bool :=
  D.all fun j => match A' j with
    | none => true
    | some x => affS A nz (sv σ j) == some x

theorem reads_gOf [Kraken.Labels] {E : Env} {A A' : Nat → Option Aff} {nz : List Nat} {c : Nat}
    {σ : List (Nat × Sym)} {D : List Nat} (hD : ∀ j x, A' j = some x → j ∈ D)
    (hchk : readsOk A A' nz σ D = true) (hv : Reads A c E.vars) (hnz : ∀ j ∈ nz, E.vars j ≠ 0)
    (hc : c + 2 ^ 32 ≤ 2 ^ 64) : Reads A' c (gOf σ E) := by
  intro j x hx
  have := List.all_eq_true.mp hchk j (hD j x hx)
  rw [hx] at this
  exact affS_sound (fun j y hy => hv j y hy) hnz hc (sv σ j) x (beq_iff_eq.mp this)

/-- The ghosts the tail reads. -/
def tD : List Nat := [46, 56, 58, 75, 76, 77, 78, 79, 112, 113, 114]

theorem tB_dom {s : Bool} {r j : Nat} {x : Aff} (h : tB s r j = some x) : j ∈ tD := by
  unfold tB at h
  split at h <;> first | (simp [tD]; done) | cases h

theorem tA_dom {s : Bool} {r j : Nat} {x : Aff} (h : tA s r j = some x) : j ∈ tD := by
  unfold tA at h
  split at h <;> first | (simp [tD]; done) | exact tB_dom h

/-- **The readings kept** by an edge that sets none of the ghosts they read. -/
theorem reads_keep [Kraken.Labels] {E : Env} {A : Nat → Option Aff} {c : Nat} {σ : List (Nat × Sym)}
    (hD : ∀ j x, A j = some x → j ∈ tD) (hk : σ.all (fun q => !tD.contains q.1) = true)
    (hv : Reads A c E.vars) : Reads A c (gOf σ E) := by
  intro j x hx
  rw [gOf_not_mem fun q hq h => by
    have := List.all_eq_true.mp hk q hq
    rw [h] at this
    simp [hD j x hx] at this]
  exact hv j x hx

end

end ProverAsm.Commit.X64.RunLayers.Quad
