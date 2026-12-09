/-
  LeanVM.Guest.B1.Whir.OsKeccakRun

  The stacked opening's run's sponges at `open_stacked`'s permutations.
-/

module

public import LeanVM.Guest.B1.Whir.OsKeccak
public import LeanVM.Guest.B1.Whir.CHonInv

/-!
# The run's sponges

`lvSp logN Ls l`: level `l`'s data the template's permutations read on the honest run `Ls` (`osSites`): its rounds'
words, the state after the OOD point's squeezes with the OOD value and the query nonce, the state after the
positions' squeezes. At a non-final level these are the guest's (`MidEqs`); the final level reads its words alone.

`osSites_permD`: the template's permutations write their sponges' words when each level's do, from the
state `A l` at level `l`, level `l + 1` starting at level `l`'s `λ` permutation.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Guest.EndExec

@[expose] public section

variable {σ : Val}

/-- A sponge with nothing waiting permutes its state. -/
theorem Fs.perm_of_pend {F : Fs} (h : F.pend = []) : F.perm = (⟨F.state, []⟩ : Fs).perm := by
  obtain ⟨s, p⟩ := F
  subst h
  rfl

/-- **The levels' permutations write their sponges' words** when each level's do, level `i` from the
state `A i` at its state, each level after the first starting at its predecessor's `λ` permutation. -/
theorem osLevelsSites_permD {c : OsCfg} {D : ℕ → OsLvSp} {σ : Val} : ∀ (lvs : List OsLv) (lvl : ℕ) (s : OsSt)
    (ext : Bool) (A : ℕ → KeccakState),
    (∀ i < lvs.length, ∀ ext, ∀ x ∈ osLevelSites c (lvl + i) (lvs.getD i default)
      (osLevels c lvl (lvs.take i) s).2 ext (A i) (D (lvl + i)), PermD σ x) →
    (∀ i, i + 1 < lvs.length → A (i + 1) = (⟨(D (lvl + i)).Q, []⟩ : Fs).perm) →
    ∀ x ∈ osLevelsSites c D lvl lvs s ext (A 0), PermD σ x
  | [], _, _, _, _, _, _ => fun _ h ↦ absurd h List.not_mem_nil
  | lv :: rest, lvl, s, ext, A, hL, hA => fun x hx ↦ by
    simp only [osLevelsSites, List.mem_append] at hx
    rcases hx with hx | hx
    · exact hL 0 (by simp) ext x hx
    · rcases rest with _ | ⟨lv', rest'⟩
      · simp [osLevelsSites] at hx
      · have e : (⟨(D lvl).Q, []⟩ : Fs).perm = A (0 + 1) := (hA 0 (by simp)).symm
        rw [e] at hx
        refine osLevelsSites_permD (lv' :: rest') (lvl + 1) _ _ (fun i ↦ A (i + 1)) (fun i hi ext y hy ↦ ?_)
          (fun i hi ↦ ?_) x hx
        · have := hL (i + 1) (by simp only [List.length_cons] at hi ⊢; omega) ext y
          rw [show lvl + (i + 1) = lvl + 1 + i by omega] at this
          exact this hy
        · have := hA (i + 1) (by simp only [List.length_cons] at hi ⊢; omega)
          rw [show lvl + (i + 1) = lvl + 1 + i by omega] at this
          exact this

/-- **The template's permutations write their sponges' words** when each level's do, level `l` from
the state `A l`, level `l + 1` starting at level `l`'s `λ` permutation. -/
theorem osSites_permD {c : OsCfg} {D : ℕ → OsLvSp} {σ : Val} (A : ℕ → KeccakState)
    (hL : ∀ l < c.levels.length, ∀ ext, ∀ x ∈ osLevelSites c l (c.levels.getD l default)
      (osLevels c 0 (c.levels.take l) (osHead c).2).2 ext (A l) (D l), PermD σ x)
    (hA : ∀ l, l + 1 < c.levels.length → A (l + 1) = (⟨(D l).Q, []⟩ : Fs).perm) :
    ∀ x ∈ osSites c (A 0) D, PermD σ x :=
  osLevelsSites_permD c.levels 0 (osHead c).2 true A (fun i hi ↦ by rw [Nat.zero_add]; exact hL i hi)
    (fun i hi ↦ by rw [Nat.zero_add]; exact hA i hi)

/-- **Level `l`'s data the permutations read** on the run `Ls`. -/
noncomputable def lvSp (logN : ℕ) (Ls : List LvAt) (l : ℕ) : OsLvSp :=
  let L := Ls.getD l default
  ⟨L.rw, spfState L.S1 (L.nw.x0 :: L.nw.x1 :: L.nw.high) L.nw.n1 (L.mu logN), L.nw.y0, L.nw.nn, (L.F3 logN).state⟩

end
end LeanVM.Guest.B1.Whir
