/-
  LeanVM.Guest.B1.KeccakGkr.LayerCBlock

  A block of atoms on an evaluated valuation holds: its `K` assertions on values known in `K` by
  their equations, the remaining atoms (`resid`) given.
-/

module

import LeanVM.Guest.B1.KeccakGkr.FsComplete
public import LeanVM.Guest.B1.Fwd.Canon
public import LeanVM.Guest.B1.KeccakGkr.Lib
import LeanVM.Guest.B1.Digest.PairComplete
import Mathlib.Data.List.GetD

/-!
# Blocks, completely

On a valuation satisfying every atom's equations (`Fwd.Good`), an atom holds by them alone unless
it needs a side condition (`needsSide`): a load, an assertion, a quotient. Of those, an
`assertInK` of two values known in `K` (`inKVals`: a hinted limb, a constant without `y` limbs)
holds by the equations too. `resid as`: the atoms left, which `block_holds` takes as given.

`side_loadVia`: a load that is not a store, through a pointer whose words the memory holds, has
its side condition.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Core.Value.Keccak (cellsOfState)
open LeanVM.Guest.B1.Fwd

@[expose] public section

variable {C : CallRel} {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val}

/-- The atoms of a list of statements. -/
def atomsL (B : List Stmt) : List Atom := B.filterMap fun s ↦ match s with
  | .atom a => some a
  | _ => none

theorem mem_atomsL {B : List Stmt} {a : Atom} : a ∈ atomsL B ↔ Stmt.atom a ∈ B := by
  simp only [atomsL, List.mem_filterMap]
  constructor
  · rintro ⟨s, hs, h⟩
    cases s <;> simp_all
  · intro h
    exact ⟨_, h, rfl⟩

/-- The values known in `K` by their equations: hinted limbs, constants in `K`. -/
def inKVals (as : List Atom) : List ℕ := as.flatMap fun a ↦ match a with
  | .hint (.limbs _ ds) => ds.map V.idx
  | .const d e => if IsInK e then [d.idx] else []
  | _ => []

/-- An `assertInK` of two values known in `K`. -/
def inkB (K : List ℕ) : Atom → Bool
  | .assertInK x y => K.contains x.idx && K.contains y.idx
  | _ => false

/-- The atoms whose relation the equations do not give. -/
def resid (as : List Atom) : List Atom :=
  as.filter fun a ↦ needsSide a && !inkB (inKVals as) a

theorem inK_of_inKVals (hσ : ∀ v, σ v = σ (.n v.idx)) {as : List Atom}
    (hg : ∀ a ∈ as, Good rd S w σ a) {i : ℕ} (hi : i ∈ inKVals as) : IsInK (σ (.n i)) := by
  simp only [inKVals, List.mem_flatMap] at hi
  obtain ⟨a, ha, hi⟩ := hi
  have hga := hg a ha
  cases a with
  | hint h =>
    cases h with
    | limbs v ds =>
      simp only [List.mem_map] at hi
      obtain ⟨u, hu, rfl⟩ := hi
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
      rw [← hσ, hga j hj, limbAt]
      split
      · exact (isInK_iff _).mpr ⟨_, rfl⟩
      · exact (isInK_iff _).mpr ⟨0, by rw [ofK_zero]⟩
    | _ => simp at hi
  | const d e =>
    simp only at hi
    split at hi
    · rename_i he
      simp only [List.mem_singleton] at hi
      subst hi
      rw [← hσ, hga]
      exact he
    · simp at hi
  | _ => simp at hi

/-- **A block of atoms on an evaluated valuation holds**, its residual atoms given. -/
theorem block_holds {B : List Stmt} (hall : B.all isAtom = true)
    (hσ : ∀ v, σ v = σ (.n v.idx)) (hg : ∀ s ∈ B, GoodS rd S w σ s)
    (hR : ∀ a ∈ resid (atomsL B), a.Holds rd σ ∨ Side rd S σ a) :
    ∀ {next : Prop} {kret : List E → Prop}, next → Stmt.HoldsList C rd σ B next kret := by
  intro next kret hn
  have hgB : ∀ a ∈ atomsL B, Good rd S w σ a := fun a ha ↦ hg _ (mem_atomsL.mp ha)
  have H : ∀ a ∈ atomsL B, a.Holds rd σ := by
    intro a ha
    cases hns : needsSide a
    · refine holds_of_good (hgB a ha) ?_
      cases a with
      | mul d x y =>
        simp only [needsSide, Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq] at hns
        simp only [Side]
        rw [ite_pos' hns]
        trivial
      | load | assertEq | assertInK | assertNe | rangeCheck | frameAddr | touch | keccak =>
        simp [needsSide] at hns
      | _ => trivial
    · cases hik : inkB (inKVals (atomsL B)) a
      · rcases hR a (List.mem_filter.mpr ⟨ha, by simp [hns, hik]⟩) with h | h
        · exact h
        · exact holds_of_good (hgB a ha) h
      · cases a with
        | assertInK x y =>
          simp only [inkB, Bool.and_eq_true, List.contains_iff_mem] at hik
          show IsInK (σ x) ∧ IsInK (σ y)
          rw [hσ x, hσ y]
          exact ⟨inK_of_inKVals hσ hgB hik.1, inK_of_inKVals hσ hgB hik.2⟩
        | _ => simp [inkB] at hik
  exact (holdsList_atoms (allAtoms_of_all hall) next kret).2
    ⟨fun a ha ↦ H a (mem_atomsL.mpr ha), hn⟩

/-- A load that is not a store, through a pointer whose word the memory holds: its side
condition. -/
theorem side_load {d p : V} {off : ℕ} (hS : Atom.load d p off ∉ S) {v : E}
    (h : LoadHolds rd (σ p) off v) : Side rd S σ (.load d p off) := by
  simp only [Side, hS, ↓reduceIte]
  exact ⟨h.1, by rw [h.2]; rfl⟩

/-- `side_load` through a pointer whose words `W` the memory holds. -/
theorem side_loadVia {d p : V} {off : ℕ} (hS : Atom.load d p off ∉ S) {W : List E}
    (hW : ReadsAt rd (σ p) W) (hoff : off < W.length) : Side rd S σ (.load d p off) :=
  side_load hS (hW off hoff)

/-- A load that is not a store reads the memory's word. -/
theorem load_val {d p : V} {off : ℕ} (hg : Good rd S w σ (.load d p off))
    (hS : Atom.load d p off ∉ S) {v : E} (h : LoadHolds rd (σ p) off v) : σ d = v := by
  rcases hg with h' | h'
  · exact absurd h' hS
  · rw [h', Digest.rdAt_of_load h]

/-! ## Small facts -/

/-- A product's equation, its factors' numbers below its own. Rewrite with it before a hypothesis is named: the
elaborator and the linters put a named one in weak head normal form, which decides the numbers' order in unary. -/
theorem goodS_mul_iff {d x y : ℕ} (h : x < d ∧ y < d) :
    GoodS rd S w σ (.atom (.mul (.n d) (.n x) (.n y))) ↔ σ (.n d) = σ (.n x) * σ (.n y) := by
  simp only [GoodS, Good]
  rw [ite_pos' h]

theorem holds_mul {d x y : V} (h : x.idx < d.idx ∧ y.idx < d.idx) (hg : Good rd S w σ (.mul d x y)) :
    (Atom.mul d x y).Holds rd σ :=
  holds_of_good hg (by simp only [Side, h.1, h.2, and_self, ↓reduceIte])

theorem holds_store {d p : V} {off : ℕ} (hS : Atom.load d p off ∈ S)
    (hg : Good rd S w σ (.load d p off)) (h : LoadHolds rd (σ p) off (σ d)) :
    (Atom.load d p off).Holds rd σ :=
  holds_of_good hg (by simp only [Side, hS, ↓reduceIte]; exact h)

theorem holds_read {d p : V} {off : ℕ} (hS : Atom.load d p off ∉ S)
    (hg : Good rd S w σ (.load d p off)) {v : E} (h : LoadHolds rd (σ p) off v) :
    (Atom.load d p off).Holds rd σ :=
  holds_of_good hg (side_load hS h)

theorem idx_lt {a b : ℕ} (h : a < b) : (V.n a).idx < (V.n b).idx := h

/-- An `fs_perm` `KECCAK` atom (`permA`): the flags `fsFlags`, twelve values read and twelve written. -/
def fsKecB : Atom → Bool
  | .keccak ins outs f => decide (f = fsFlags) && ins.length == 12 && outs.length == 12
  | _ => false

/-! ## Chains of permutations -/

/-- A state's words of at most sixteen bytes in layout `0`: all but words `9` and `10`. -/
def lowWords (vs : List V) : List V := vs.take 9 ++ vs.drop 11

theorem mem_lowWords {vs : List V} (hl : vs.length = 12) {v : V} :
    v ∈ lowWords vs ↔ ∃ c : Fin 12, c.val ≠ 9 ∧ c.val ≠ 10 ∧ vs[c.val]'(by omega) = v := by
  rw [lowWords, List.mem_append, List.mem_take_iff_getElem, List.mem_drop_iff_getElem]
  constructor
  · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact ⟨⟨j, by omega⟩, by simp; omega, by simp; omega, rfl⟩
    · exact ⟨⟨11 + j, by omega⟩, by simp; omega, by simp; omega, rfl⟩
  · rintro ⟨⟨c, hc⟩, h9, h10, rfl⟩
    simp only at h9 h10
    rcases Nat.lt_or_ge c 9 with h | h
    · exact Or.inl ⟨c, by omega, rfl⟩
    · obtain rfl : c = 11 := by omega
      exact Or.inr ⟨0, by omega, rfl⟩

/-- The values an atom adds to the known `KECCAK` cells `base`: a `KECCAK`'s outputs of at most sixteen bytes, a copy
or a sum of known cells, a constant with a zero top limb, the limbs a hint writes. -/
def chainAdd (base : List ℕ) : Atom → List ℕ
  | .keccak _ outs _ => (lowWords outs).map (·.idx)
  | .copy d s => if base.contains s.idx then [d.idx] else []
  | .add d x y => if base.contains x.idx && base.contains y.idx then [d.idx] else []
  | .const d e => if decide (e.limb 2 = 0) then [d.idx] else []
  | .hint (.limbs _ ds) => ds.map (·.idx)
  | _ => []

/-- The value an atom adds to the known cells of eight bytes, a state's lane `16`: a `KECCAK`'s ninth output. -/
def chainAdd8 : Atom → List ℕ
  | .keccak _ outs _ => [(outs.getD 8 default).idx]
  | _ => []

/-- Every `KECCAK` of `as` is an `fs_perm` reading its words of at most sixteen bytes from the known cells (`base`, then what
each earlier atom adds, `chainAdd`) and its ninth from the known cells of eight bytes (`base8`, `chainAdd8`). -/
def kecChainB : List ℕ → List ℕ → List Atom → Bool
  | _, _, [] => true
  | base, base8, a :: as => (match a with
      | .keccak ins _ _ => fsKecB a && ((lowWords ins).all fun v ↦ base.contains v.idx) &&
          base8.contains (ins.getD 8 default).idx
      | _ => true) && kecChainB (base ++ chainAdd base a) (base8 ++ chainAdd8 a) as

/-- **An `fs_perm` `KECCAK` that holds writes `KECCAK` cells** but for words `9` and `10`, the ninth word of eight bytes. -/
theorem fsKec_outs {ins outs : List V} (hi : ins.length = 12) (ho : outs.length = 12)
    (h : (Atom.keccak ins outs fsFlags).Holds rd σ) :
    (∀ v ∈ lowWords outs, (σ v).limb 2 = 0) ∧ (σ (outs.getD 8 default)).limb 1 = 0 := by
  have hc := ((holds_keccak_fs hi ho).mp h).2
  refine ⟨fun v hv ↦ ?_, ?_⟩
  · obtain ⟨c, h9, h10, rfl⟩ := (mem_lowWords ho).mp hv
    rw [hc c]
    rcases Nat.lt_or_ge c.val 9 with h | h
    · exact cellsOfState_limb2 _ _ h
    · obtain rfl : c = 11 := Fin.ext (by omega)
      rfl
  · rw [List.getD_eq_getElem _ _ (by omega)]
    exact congrArg (E.limb · 1) (hc ⟨8, by omega⟩)

/-- **A chain of permutations holds** on an evaluated valuation, once its `base` words are `KECCAK` cells and
its `base8` words hold eight bytes: each permutation reads cells, so the evaluator computes its outputs, which
are a state's cells in turn. -/
theorem kecChain_holds (hσ : ∀ v, σ v = σ (.n v.idx)) :
    ∀ (as : List Atom) (base base8 : List ℕ), kecChainB base base8 as = true →
      (∀ v ∈ base, (σ (.n v)).limb 2 = 0) → (∀ v ∈ base8, (σ (.n v)).limb 1 = 0) →
      (∀ a ∈ as, Good rd S w σ a) →
      ∀ ins outs f, Atom.keccak ins outs f ∈ as → (Atom.keccak ins outs f).Holds rd σ
  | [], _, _, _, _, _, _, _, _, _, h => absurd h (List.not_mem_nil)
  | a :: as, base, base8, hc, hb, hb8, hg, ins, outs, f, hm => by
    simp only [kecChainB, Bool.and_eq_true] at hc
    obtain ⟨ha, hc⟩ := hc
    have hgA := hg a List.mem_cons_self
    have hbv : ∀ v : V, v.idx ∈ base → (σ v).limb 2 = 0 := fun v hv ↦ by rw [hσ v]; exact hb _ hv
    have hKec : ∀ ins' outs' f', a = .keccak ins' outs' f' →
        f' = fsFlags ∧ ins'.length = 12 ∧ outs'.length = 12 ∧ (Atom.keccak ins' outs' fsFlags).Holds rd σ := by
      rintro ins' outs' f' rfl
      simp only [fsKecB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
        List.contains_iff_mem] at ha
      obtain ⟨⟨⟨⟨rfl, hi⟩, ho⟩, hin⟩, h8⟩ := ha
      refine ⟨rfl, hi, ho, keccakA_complete hi ho hgA ⟨fun c h9 h10 ↦ ?_, ?_⟩⟩
      · rw [cellsOf, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]
        exact hbv _ (hin _ ((mem_lowWords hi).mpr ⟨c, h9, h10, rfl⟩))
      · have := hb8 _ h8
        rw [← hσ, List.getD_eq_getElem _ _ (by omega)] at this
        rwa [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]
    have hb' : ∀ v ∈ base ++ chainAdd base a, (σ (.n v)).limb 2 = 0 := by
      intro v hv
      rcases List.mem_append.mp hv with hv | hv
      · exact hb v hv
      · cases a with
        | keccak ins' outs' f' =>
          obtain ⟨rfl, hi, ho, h⟩ := hKec _ _ _ rfl
          simp only [chainAdd, List.mem_map] at hv
          obtain ⟨o, ho', rfl⟩ := hv
          rw [← hσ o]
          exact (fsKec_outs hi ho h).1 o ho'
        | copy d s' =>
          simp only [chainAdd] at hv
          split at hv
          · rename_i hs
            simp only [List.mem_singleton] at hv
            subst hv
            rw [← hσ d, show σ d = σ s' from hgA]
            exact hbv s' (by simpa using hs)
          · simp at hv
        | add d x y =>
          simp only [chainAdd] at hv
          split at hv
          · rename_i hs
            simp only [Bool.and_eq_true, List.contains_iff_mem] at hs
            simp only [List.mem_singleton] at hv
            subst hv
            rw [← hσ d, show σ d = σ x + σ y from hgA, limb_add, hbv x hs.1, hbv y hs.2, add_zero]
          · simp at hv
        | const d e =>
          simp only [chainAdd] at hv
          split at hv
          · rename_i he
            simp only [List.mem_singleton] at hv
            subst hv
            rw [← hσ d, show σ d = e from hgA]
            simpa using he
          · simp at hv
        | hint h =>
          cases h with
          | limbs x ds =>
            simp only [chainAdd, List.mem_map] at hv
            obtain ⟨d, hd, rfl⟩ := hv
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
            rw [← hσ, show σ ds[j] = limbAt (σ x) j from hgA j hj]
            unfold limbAt
            split <;> rfl
          | _ => simp [chainAdd] at hv
        | _ => simp [chainAdd] at hv
    have hb8' : ∀ v ∈ base8 ++ chainAdd8 a, (σ (.n v)).limb 1 = 0 := by
      intro v hv
      rcases List.mem_append.mp hv with hv | hv
      · exact hb8 v hv
      · cases a with
        | keccak ins' outs' f' =>
          obtain ⟨rfl, hi, ho, h⟩ := hKec _ _ _ rfl
          rw [chainAdd8, List.mem_singleton] at hv
          rw [hv, ← hσ]
          exact (fsKec_outs hi ho h).2
        | _ => simp [chainAdd8] at hv
    rcases List.mem_cons.mp hm with he | hm
    · obtain ⟨rfl, -, -, h⟩ := hKec _ _ _ he.symm
      exact h
    · exact kecChain_holds hσ as _ _ hc hb' hb8' (fun a' h ↦ hg a' (List.mem_cons_of_mem _ h)) ins outs f hm

end
end LeanVM.Guest.B1.VerifySub
