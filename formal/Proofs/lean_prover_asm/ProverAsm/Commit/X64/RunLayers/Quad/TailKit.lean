module

public import ProverAsm.Commit.X64.RunLayers.Quad.TailCuts
public import ProverAsm.Commit.X64.RunLayers.Quad.LoopKit

/-!
# The radix-4 closure: a group's last lanes, the leaves no lane count reaches

A walk of the tail forks at every test of the lane count `r = n - c`, and each of its leaves is
reached by the counts of one regime at most (`TailCuts`; `RunLayers/Affine`'s `unreached` and
`live_of`). `reads_tB`: at the tail's head, the readings `tB` are the ghosts' values.
-/

namespace ProverAsm.Commit.X64.RunLayers.Quad

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Commit.X64.RunLayers

set_option Elab.async false

@[expose] public section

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

/-- The ghosts known nonzero are. -/
theorem nzOf_ok [Kraken.Labels] {E : Env} {s : Bool} (hnz : s = true → E.vars 46 ≠ 0) :
    ∀ j ∈ nzOf s, E.vars j ≠ 0 := fun j hj => by
  cases s with
  | false => simp [nzOf] at hj
  | true =>
    simp only [nzOf, ↓reduceIte, List.mem_singleton] at hj
    subst hj
    exact hnz rfl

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
