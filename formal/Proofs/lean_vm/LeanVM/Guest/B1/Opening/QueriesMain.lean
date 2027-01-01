/-
  LeanVM.Guest.B1.Opening.QueriesMain

  `opening_queries`' blocks: they are flat, and a loop iteration's guard and next call.
-/

module

import LeanVM.Core.StmtsAppend
public import LeanVM.Guest.B1.Opening.QueriesFlatC
public import LeanVM.Guest.B1.Opening.Witness
import Mathlib.Logic.Equiv.PartialEquiv

/-!
# `opening_queries`' blocks

* `oqWalkT_flat`, `oqLoop0A_flat`: a walk and a deeper iteration are atoms and matches of atoms;
* `oqGuard_hc`: an iteration's guard is `x·g + N` and its next call's arguments `x·g :: N :: …`;
* `oqLoop1A_flatC`, `oqFirstA_flatC`: a level-0 iteration and `opening_first` add a dispatch;
* `oqsOf_zero`, `oqIterOf_one`, `pairs_getD`: the opened positions, by index.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {rd : Reader}

/-! ## Atoms -/

/-- A list of atoms. -/
theorem allAtoms_atoms (as : List Atom) : AllAtoms (as.map Stmt.atom) := fun x hx ↦ by
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
  exact ⟨a, rfl⟩

theorem allAtoms_map_atom {α : Type} (l : List α) (f : α → Atom) :
    AllAtoms (l.map fun i ↦ Stmt.atom (f i)) := fun x hx ↦ by
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
  exact ⟨_, rfl⟩

theorem oqSlotA_atoms (queries nLast : V) (k : ℕ) : AllAtoms (oqSlotA queries nLast k) :=
  allAtoms_atoms [_, _, _]

theorem oqSlotT_atoms (queries nLast mark : V) (k : ℕ) : AllAtoms (oqSlotT queries nLast mark k) :=
  allAtoms_append (oqSlotA_atoms _ _ _) (allAtoms_atoms [_])

theorem oqSlotZT_atoms (queries nLast : V) (k : ℕ) : AllAtoms (oqSlotZT queries nLast k) :=
  allAtoms_append (oqSlotA_atoms _ _ _) (allAtoms_atoms [_, _])

theorem oqSlotGT_atoms (queries nLast link : V) (k : ℕ) :
    AllAtoms (oqSlotGT queries nLast link k) :=
  allAtoms_append (oqSlotA_atoms _ _ _) (allAtoms_atoms [_, _, _])

theorem oqGuardA_atoms (g : ℕ) : AllAtoms (oqGuardA g) := allAtoms_atoms [_, _, _, _, _]

theorem oqStepT_atoms (A d0 pr l c : ℕ) (bit : Bool) : AllAtoms (oqStepT A d0 pr l c bit) :=
  allAtoms_atoms [_, _]

theorem oqArmT_atoms (s : Oq) (A At : ℕ) (pad : Bool) (d0 pr i a : ℕ) :
    AllAtoms (oqArmT s A At pad d0 pr i a) :=
  allAtoms_append (allAtoms_map_flatten fun _ _ ↦ oqStepT_atoms _ _ _ _ _ _) (allAtoms_atoms [_])

theorem oqCapT_atoms (s : Oq) (A : ℕ) (cap flags : V) (d0 k : ℕ) :
    AllAtoms (oqCapT s A cap flags d0 k) := allAtoms_atoms [_, _, _, _, _, _, _]

theorem oqTieHalfT_atoms (s : Oq) (A : ℕ) (prev : V) (d0 t half : ℕ) :
    AllAtoms (oqTieHalfT s A prev d0 t half) :=
  allAtoms_append (allAtoms_atoms [_, _]) (allAtoms_map_atom _ _)

theorem oqSameHalfT_atoms (s : Oq) (A : ℕ) (prev : V) (d0 half : ℕ) :
    AllAtoms (oqSameHalfT s A prev d0 half) := fun x hx ↦ by
  rcases List.mem_cons.mp hx with rfl | h
  · exact ⟨_, rfl⟩
  · exact allAtoms_map_atom _ _ x h

theorem oqTieT_atoms (s : Oq) (A At : ℕ) (pad : Bool) (prev tabs cap flags : V) (d0 c : ℕ) :
    AllAtoms (oqTieT s A At pad prev tabs cap flags d0 c) := by
  unfold oqTieT
  simp only
  split_ifs
  · exact allAtoms_append (allAtoms_append (allAtoms_atoms [_, _]) (oqCapT_atoms _ _ _ _ _ _))
      (allAtoms_atoms [_])
  · exact allAtoms_append (allAtoms_append (allAtoms_atoms [_, _, _, _]) (oqCapT_atoms _ _ _ _ _ _))
      (allAtoms_atoms [_])
  · exact allAtoms_append (allAtoms_append (allAtoms_append (allAtoms_map_atom _ _)
      (oqSameHalfT_atoms _ _ _ _ _)) (oqSameHalfT_atoms _ _ _ _ _)) (allAtoms_atoms [_])
  · exact allAtoms_append (allAtoms_append (allAtoms_append (allAtoms_append
      (allAtoms_map_atom _ _) (allAtoms_atoms [_, _, _, _, _])) (oqTieHalfT_atoms _ _ _ _ _ _))
      (oqTieHalfT_atoms _ _ _ _ _ _)) (allAtoms_atoms [_])

/-- **A walk is atoms and matches of atoms.** -/
theorem oqWalkT_flat (s : Oq) (query link prev tie tabs cap flags : V) (ld : Bool)
    (lo d0 pr A : ℕ) (pad : Bool) :
    Flat (oqWalkT s query link prev tie tabs cap flags ld lo d0 pr A pad) := by
  intro x hx
  unfold oqWalkT at hx
  simp only [List.mem_append] at hx
  rcases hx with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h
  · exact Or.inl (allAtoms_atoms [_, _, _, _] x h)
  · split at h
    · exact Or.inl (allAtoms_atoms [_] x h)
    · exact absurd h (by simp)
  · exact Or.inl (allAtoms_map_atom _ _ x h)
  · exact Or.inl (allAtoms_atoms [_] x h)
  · exact Or.inl (allAtoms_map_atom _ _ x h)
  · exact Or.inl (allAtoms_atoms [_, _] x h)
  · split at h
    · exact Or.inl (oqPadT_atoms _ x h)
    · exact absurd h (by simp)
  · exact Or.inl (allAtoms_atoms [_] x h)
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp h
    refine Or.inr ⟨_, _, rfl, fun arm ha ↦ ?_⟩
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp ha
    exact oqArmT_atoms _ _ _ _ _ _ _ _
  · rcases List.mem_pair.mp h with rfl | rfl
    · exact Or.inl ⟨_, rfl⟩
    refine Or.inr ⟨_, _, rfl, fun arm ha ↦ ?_⟩
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp ha
    exact oqTieT_atoms _ _ _ _ _ _ _ _ _ _

/-- **A deeper iteration is atoms and matches of atoms.** -/
theorem oqLoop0A_flat (s : Oq) : Flat (oqLoop0A s) := by
  intro x hx
  unfold oqLoop0A at hx
  simp only [List.mem_append] at hx
  rcases hx with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
  · exact Or.inl (allAtoms_atoms [_] x h)
  · exact Or.inl (oqSlotT_atoms _ _ _ _ x h)
  · exact Or.inl (oqRowT_atoms _ _ x h)
  · exact Or.inl (halvesT_atoms _ _ _ x h)
  · exact Or.inl (oqPadT_atoms _ x h)
  · exact Or.inl (oqLeafT_atoms _ _ _ _ _ x h)
  · exact Or.inl (oqSplitsT_atoms _ _ _ x h)
  · exact Or.inl (dotT_atoms _ _ _ _ x h)
  · exact Or.inl (allAtoms_atoms [_] x h)
  · exact oqWalkT_flat _ _ _ _ _ _ _ _ _ _ _ _ _ _ x h
  · exact Or.inl (oqGuardA_atoms _ x h)

/-- **A level-0 iteration is atoms, matches of atoms and a dispatch.** -/
theorem oqLoop1A_flatC (s : Oq) (rows : List FnId) : FlatC (oqLoop1A s rows) := by
  intro x hx
  unfold oqLoop1A at hx
  simp only [List.mem_append] at hx
  rcases hx with (((((h | h) | h) | h) | h) | h) | h
  · exact Or.inl (allAtoms_atoms [_, _, _] x h)
  · exact Or.inl (oqSlotT_atoms _ _ _ _ x h)
  · exact Or.inl (oqSlotGT_atoms _ _ _ _ x h)
  · rw [List.mem_singleton.mp h]
    exact Or.inr (Or.inr (Or.inr ⟨_, _, _, _, rfl⟩))
  · exact flatC_of_flat (oqWalkT_flat _ _ _ _ _ _ _ _ _ _ _ _ _ _) x h
  · exact flatC_of_flat (oqWalkT_flat _ _ _ _ _ _ _ _ _ _ _ _ _ _) x h
  · exact Or.inl (oqGuardA_atoms _ x h)

/-- `opening_first`'s body but its return. -/
def oqFirstA (s : Oq) (row : List FnId) : List Stmt :=
  oqSlotZT (.n oqFQueries) (.n oqFNLast) 8 ⧺
    [.dispatch (.n oqFZeros) row [.n oqFEqw, .n 13] [.n 15, .n 16]] ⧺
    oqWalkT s (.n 13) (.n oqFLinks) (oqPv s oqAf) (.n 9) (.n oqFTabs) (.n oqFCap) (.n oqFFlags)
      true 0 15 (oqBd s oqAf + 4) oqAf true

theorem oqFirstT_eq (s : Oq) (row : List FnId) : oqFirstT s row = oqFirstA s row ⧺ [.ret []] :=
  rfl

theorem oqFirstA_flatC (s : Oq) (row : List FnId) : FlatC (oqFirstA s row) := by
  intro x hx
  unfold oqFirstA at hx
  simp only [List.mem_append] at hx
  rcases hx with (h | h) | h
  · exact Or.inl (oqSlotZT_atoms _ _ _ x h)
  · rw [List.mem_singleton.mp h]
    exact Or.inr (Or.inr (Or.inr ⟨_, _, _, _, rfl⟩))
  · exact flatC_of_flat (oqWalkT_flat _ _ _ _ _ _ _ _ _ _ _ _ _ _) x h

/-- A walk that emits the padding run holds its statements. -/
theorem oqWalkT_mem_pad {s : Oq} {query link prev tie tabs cap flags : V} {ld : Bool}
    {lo d0 pr A : ℕ} {a : Stmt} (h : a ∈ oqPadT (oqBd s (oqAt A ld) + 4)) :
    a ∈ oqWalkT s query link prev tie tabs cap flags ld lo d0 pr A true := by
  unfold oqWalkT
  simp only [↓reduceIte, List.mem_append]
  tauto

/-! ## The guard -/

/-- The next call's arguments. -/
def oqNextArgs (g : ℕ) : List V := (g + 4) :: (List.range 9).map (· + 1) |>.map V.n

/-- **An iteration's guard and next arguments**: on the parameters `x :: N_v :: rest`, a block
holding the guard's atoms from `g` has the guard `x·g + N_v` and the next call's arguments
`x·g :: N_v :: rest`. -/
theorem oqGuard_hc {C : CallRel} {fl : Fn} (hpl : fl.params = oqLoopParams) {Nv : E}
    {rest : List E} {τ : Val} {x : E} (hp : fl.params.map τ = x :: Nv :: rest) {A : List Stmt}
    (hA : BlockOkC C rd τ A) {g : ℕ} (hsub : ∀ a, a ∈ oqGuardA g → a ∈ A) :
    τ (.n (g + 2)) = x * gen + Nv ∧ (oqNextArgs g).map τ = x * gen :: Nv :: rest := by
  rw [hpl] at hp
  simp only [oqLoopParams, List.range, List.range.loop, List.map_cons, List.map_nil,
    List.cons.injEq] at hp
  obtain ⟨h0, h1, hr⟩ := hp
  have a0 : τ (.n g) = word 2 0 := hA.atom (a := .const _ _) (hsub _ (by simp [oqGuardA]))
  have a1 : τ (.n (g + 1)) = τ (.n oqX) * τ (.n g) :=
    hA.atom (a := .mul _ _ _) (hsub _ (by simp [oqGuardA]))
  have a2 : τ (.n (g + 2)) = τ (.n (g + 1)) + τ (.n oqN) :=
    hA.atom (a := .add _ _ _) (hsub _ (by simp [oqGuardA]))
  have a3 : τ (.n (g + 3)) = word 2 0 := hA.atom (a := .const _ _) (hsub _ (by simp [oqGuardA]))
  have a4 : τ (.n (g + 4)) = τ (.n oqX) * τ (.n (g + 3)) :=
    hA.atom (a := .mul _ _ _) (hsub _ (by simp [oqGuardA]))
  refine ⟨by rw [a2, a1, a0, word_gen, h0, h1], ?_⟩
  simp only [oqNextArgs, List.range, List.range.loop, List.map_cons, List.map_nil]
  rw [a4, a3, word_gen, h0, h1]
  simpa using hr

/-! ## The opened positions -/

/-- Deeper, the opened positions are the iterations'. -/
theorem oqsOf_zero {s : Oq} (hb : s.base ≠ 1) (row rows : List FnId) (first loop : FnId) (N : ℕ)
    (rd : Reader) (σ : Val) (V : FrameMap) :
    oqsOf s 0 row rows first loop N rd σ V =
      (List.range N).map fun j ↦ oqQueryW s rd (V loop (gen ^ j :: oqLoopArgs s σ) []) := by
  unfold oqsOf oqIterOf
  simp only [hb, ↓reduceIte, zero_ne_one, List.nil_append]
  generalize List.range N = l
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

/-- A list of pairs by index: its length and its entries. -/
theorem pairs_getD {α : Type} [Inhabited α] (f g : ℕ → α) : ∀ N : ℕ,
    ((List.range N).flatMap fun j ↦ [f j, g j]).length = 2 * N ∧
    ∀ j < N, ((List.range N).flatMap fun j ↦ [f j, g j]).getD (2 * j) default = f j ∧
      ((List.range N).flatMap fun j ↦ [f j, g j]).getD (2 * j + 1) default = g j
  | 0 => by simp
  | N + 1 => by
    obtain ⟨hl, hg⟩ := pairs_getD f g N
    rw [List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine ⟨by rw [List.length_append, hl]; simp; omega, fun j hj ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
    · obtain ⟨h1, h2⟩ := hg j h
      simp only [List.getD_eq_getElem?_getD] at h1 h2 ⊢
      rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
      exact ⟨h1, h2⟩
    · simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hl]
      simp

/-- At level 0 an iteration's positions are its pair. -/
theorem oqIterOf_one {s : Oq} (hb : s.base = 1) (rows : List FnId) (rd : Reader) (V : FrameMap)
    (σ : Val) :
    oqIterOf s rows rd V σ =
      [oqQuery1W s rd (σ (.n 18)) (l0Row (gLog7 (σ (.n oqZeros))) l0B0 (oqRowsFrame rows V σ)) oqAa σ,
        oqQuery1W s rd (σ (.n 24))
          (l0Row (gLog7 (σ (.n oqZeros))) (l0B1 (gLog7 (σ (.n oqZeros)))) (oqRowsFrame rows V σ))
          (oqAb s) σ] := by
  unfold oqIterOf
  rw [ite_pos' hb]

end
end LeanVM.Guest.B1
