/-
  LeanVM.Guest.B1.Da.LevelsComplete

  `da_levels`, completely: a tree's levels in memory give each specialization's relation, its
  returns the root's cells.
-/

module

import LeanVM.Guest.B1.Da.LevelsCChk0
import LeanVM.Guest.B1.Da.LevelsCChk1
import LeanVM.Guest.B1.Da.LevelsSound
public import LeanVM.Guest.B1.Digest.LoopComplete
import LeanVM.Guest.B1.Digest.PairComplete
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.da_levels__L
public import LeanVM.Guest.B1.Digest.Lists
public import LeanVM.Guest.B1.Digest.Steps
public import LeanVM.Guest.B1.Da.LevelsCDefs
public import LeanVM.Guest.Ref.Keccak
public import LeanVM.Guest.B1.Common.HashPair
import LeanVM.Guest.B1.Da.LevelsChk1
import LeanVM.Guest.B1.Da.LevelsChk0
import LeanVM.Guest.B1.Digest.Loops
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# `da_levels`, completely

* the tree: `treeLvl_succ`, `length_treeLvl`, `cellRoot_treeLvl` (the root is the last level's
  node);
* `chainIns_of`: a checked chain's block reads its words when its other atoms hold;
  `pair_holds`: a pair hash's `KECCAK` holds at `hash2Ins` of the pair and its digest;
  `pair_good`: an evaluated pair hash's `KECCAK` holds and writes the pair's digest;
* `lvl_block`: a level loop's block holds at every node of its level, on its evaluated valuation
  (`Fwd.ev`): its four loads read the level's cells, its pair hash's `KECCAK` writes the next
  level's node, and its two stores find that node in memory;
* `dl_complete`: a specialization holds, its guarded loops running to their ends
  (`guard_complete`), its returns the root's cells;
* `da_levels_complete : da_levels_complete_Spec`.
-/

/-!
# A list digest's loads

* `good_load_of_any`: a load among an evaluated block's atoms holds where the block's checks do.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Fwd

@[expose] public section

variable {rd : Reader}

theorem good_load_of_any {S : List Atom} {w : ℕ → E} {σ : Val} {atoms : List Atom} {x p : V}
    {o : ℕ} (hS : S = []) (hg : ∀ a ∈ atoms, Good rd S w σ a) (h : atoms.any (isLoadAt x p o) = true) :
    σ x = rdAt rd (σ p) o := by
  obtain ⟨a, ha, hp⟩ := List.any_eq_true.mp h
  cases a <;> simp only [isLoadAt, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hp
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hp
  rcases (hg _ ha : Good rd S w σ (.load _ _ _)) with h | h
  · rw [hS] at h; exact absurd h (by simp)
  · exact h

end
end LeanVM.Guest.B1.Digest

namespace LeanVM.Guest.B1.Da

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest LeanVM.Guest.B1.Main LeanVM.Guest.B1.Fwd

@[expose] public section

variable {rd : Reader}

/-- `da_levels`' meaning, for a tree whose levels are in memory, gives its core IR. -/
def da_levels_complete_Spec : Prop :=
  ∀ k, DlDepth k → ∀ (rd : Reader) (tree : E) (leaves : List (E × E)), leaves.length = 2 ^ k →
    (∀ c ∈ pairCells leaves, c.limb 2 = 0) → TreeMem rd tree k leaves →
      coreProgram.Rel rd (daLevelsName k) [tree] [(cellRoot k leaves).1, (cellRoot k leaves).2]

/-! ## The tree -/

theorem treeLvl_succ (leaves : List (E × E)) (l : ℕ) :
    treeLvl leaves (l + 1) = cellLevel (treeLvl leaves l) :=
  Function.iterate_succ_apply' _ _ _

theorem length_cellLevel (nodes : List (E × E)) : (cellLevel nodes).length = nodes.length / 2 := by
  simp [cellLevel]

theorem length_treeLvl {leaves : List (E × E)} {k : ℕ} (h : leaves.length = 2 ^ k) :
    ∀ l ≤ k, (treeLvl leaves l).length = 2 ^ (k - l)
  | 0, _ => by simp [treeLvl, h]
  | l + 1, hl => by
    rw [treeLvl_succ, length_cellLevel, length_treeLvl h l (by omega),
      show k - l = (k - (l + 1)) + 1 by omega, pow_succ, Nat.mul_div_cancel _ (by norm_num)]

theorem cellLevel_getD {nodes : List (E × E)} {p : ℕ} (hp : p < nodes.length / 2) :
    (cellLevel nodes).getD p 0 = nodeCells (nodes.getD (2 * p) 0) (nodes.getD (2 * p + 1) 0) := by
  simp [cellLevel, List.getD_eq_getElem?_getD, hp]

theorem cellRoot_treeLvl : ∀ (k : ℕ) (nodes : List (E × E)), cellRoot k nodes = (treeLvl nodes k).headD 0
  | 0, _ => rfl
  | k + 1, nodes => by
    rw [cellRoot, cellRoot_treeLvl k, treeLvl, treeLvl, Function.iterate_succ_apply]

theorem pairCells_getD' : ∀ (l : List (E × E)) (i : ℕ),
    (pairCells l).getD (2 * i) 0 = (l.getD i 0).1 ∧ (pairCells l).getD (2 * i + 1) 0 = (l.getD i 0).2
  | [], _ => by simp [pairCells]
  | p :: l, 0 => by simp [pairCells]
  | p :: l, i + 1 => by
    have ih := pairCells_getD' l i
    simp only [pairCells, List.flatMap_cons, List.cons_append, List.nil_append] at ih ⊢
    rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring, List.getD_cons_succ, List.getD_cons_succ,
      List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ]
    exact ih

theorem length_pairCells (l : List (E × E)) : (pairCells l).length = 2 * l.length := by
  simp [pairCells, List.length_flatMap, mul_comm]

/-- An entry of a list of cells with zero limbs `2`, the default included, has a zero limb `2`. -/
theorem getD_limb2 {l : List E} (h : ∀ c ∈ l, c.limb 2 = 0) (i : ℕ) : (l.getD i 0).limb 2 = 0 := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : l[i]? with
  | none => exact limb_zero 2
  | some c => exact h c (List.mem_of_getElem? hi)

/-- Digests' halves have zero limbs `2`. -/
theorem pairCells_digestHalves_limb2 (f : ℕ → Digest256) (n : ℕ) :
    ∀ c ∈ pairCells ((List.range n).map fun i ↦ digestHalves (f i)), c.limb 2 = 0 := by
  intro c hc
  simp only [pairCells, List.mem_flatMap, List.mem_map, List.mem_range] at hc
  obtain ⟨_, ⟨i, -, rfl⟩, hc⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> rfl

/-- **A level's cells have zero limbs `2`** where the leaves' do: an internal node is a digest's halves. -/
theorem pairCells_treeLvl_limb2 {leaves : List (E × E)} (h : ∀ c ∈ pairCells leaves, c.limb 2 = 0) :
    ∀ l, ∀ c ∈ pairCells (treeLvl leaves l), c.limb 2 = 0
  | 0 => h
  | l + 1 => by
    rw [treeLvl_succ]
    intro c hc
    simp only [pairCells, cellLevel, List.mem_flatMap, List.mem_map, List.mem_range] at hc
    obtain ⟨_, ⟨i, -, rfl⟩, hc⟩ := hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> rfl

/-- A cell of a level, read from memory. -/
theorem treeMem_load {tree : E} {k : ℕ} {leaves : List (E × E)} (hlen : leaves.length = 2 ^ k)
    (h : TreeMem rd tree k leaves) {l : ℕ} (hl : l ≤ k) {i : ℕ} (hi : i < 2 * 2 ^ (k - l)) :
    LoadHolds rd (tree * gen ^ off k l) i ((pairCells (treeLvl leaves l)).getD i 0) := by
  have hL : (pairCells (treeLvl leaves l)).length = 2 * 2 ^ (k - l) := by
    rw [length_pairCells, length_treeLvl hlen l hl]
  have := h l hl i (by omega)
  rwa [List.getD_eq_getElem _ _ (by omega)]

theorem shiftC {p v : E} {a c j i : ℕ} :
    LoadHolds rd (p * gen ^ a * (gen ^ j) ^ c) i v ↔ LoadHolds rd (p * gen ^ a) (c * j + i) v := by
  rw [← pow_mul, loadHolds_mul_gen_pow, mul_comm j c]

/-! ## A level loop -/

theorem loopPre_mem {fn : Fn} {s : Stmt} (h : s ∈ loopPre fn) : s ∈ fn.body := by
  unfold loopPre at h
  cases hs : splitLoopF fn.body with
  | none => simp [hs] at h
  | some q =>
    obtain ⟨pre, c, g, args⟩ := q
    rw [hs] at h
    rw [(splitLoopF_eq hs).1]
    exact List.mem_append_left _ (by simpa using h)

theorem atom_mem_of_atomsIn {ss : List Stmt} {a : Atom} (h : a ∈ atomsIn ss) : Stmt.atom a ∈ ss := by
  obtain ⟨s, hs, hsa⟩ := List.mem_filterMap.mp h
  cases s <;> simp only [reduceCtorEq, Option.some.injEq] at hsa
  subst hsa
  exact hs

theorem mem_atomsIn {ss : List Stmt} {a : Atom} (h : Stmt.atom a ∈ ss) : a ∈ atomsIn ss :=
  List.mem_filterMap.mpr ⟨_, h, rfl⟩

/-! ## A pair hash's `KECCAK`, at its honest words -/

/-- A `KECCAK` atom. -/
def isKeccakA : Atom → Bool
  | .keccak .. => true
  | _ => false

/-- Dropping the `KECCAK`s keeps what a matcher `p` of no `KECCAK` finds. -/
theorem any_dropK {atoms : List Atom} {p : Atom → Bool} (hp : ∀ a, p a = true → isKeccakA a = false) :
    (atoms.filter fun a => !isKeccakA a).any p = atoms.any p := by
  rw [List.any_filter]
  congr 1
  funext a
  cases h : p a
  · simp
  · simp [hp a h]

theorem const_dropK (atoms : List Atom) (x : V) (lo hi : ℕ) :
    (atoms.filter fun a => !isKeccakA a).any (isConstAt x lo hi) = atoms.any (isConstAt x lo hi) :=
  any_dropK fun a h => by cases a <;> first | rfl | simp [isConstAt] at h

theorem copy_dropK (atoms : List Atom) (x y : V) :
    (atoms.filter fun a => !isKeccakA a).any (isCopyAt x y) = atoms.any (isCopyAt x y) :=
  any_dropK fun a h => by cases a <;> first | rfl | simp [isCopyAt] at h

theorem addWith_dropK (atoms : List Atom) (x : V) (f : V → V → Bool) :
    addWith (atoms.filter fun a => !isKeccakA a) x f = addWith atoms x f := by
  unfold addWith
  exact any_dropK fun a h => by cases a <;> first | rfl | simp at h

theorem evalP_dropK (atoms : List Atom) (x : V) (src : Option V) (lo hi : ℕ) :
    evalP (atoms.filter fun a => !isKeccakA a) x src lo hi = evalP atoms x src lo hi := by
  cases src <;> simp only [evalP, const_dropK, addWith_dropK]

theorem rateOk_dropK (atoms : List Atom) (x : V) (y src : Option V) (lo hi : ℕ) :
    rateOk (atoms.filter fun a => !isKeccakA a) x y src lo hi = rateOk atoms x y src lo hi := by
  cases y <;> simp only [rateOk, evalP_dropK, copy_dropK, addWith_dropK]

/-- **A checked chain's block reads its words** when the atoms but the `KECCAK`s hold: the state it
continues plus the absorbed words. -/
theorem chainIns_of {s : ChainSpec} {atoms : List Atom} {σ : Val} (h : s.check atoms = true)
    (hN : ∀ a ∈ atoms, isKeccakA a = false → a.Holds rd σ) {k : ℕ} (hk : k < s.nb) :
    (s.blk k).1.map σ = blockIns (s.initVals σ) (s.words σ) (fun k => (s.outsV k).map σ) k := by
  have hat : ∀ a ∈ atoms.filter (fun a => !isKeccakA a), a.Holds rd σ := fun a ha => by
    obtain ⟨h1, h2⟩ := List.mem_filter.mp ha
    exact hN a h1 (by simpa using h2)
  obtain ⟨-, hb⟩ := ChainSpec.check_parts h
  obtain ⟨hbk, hr, hc, hsl⟩ := hb k hk
  simp only [ChainSpec.blockOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hbk
  refine List.ext_getElem (by simp [hbk.1.1, length_blockIns]) fun c h1 h2 => ?_
  have hc17 : c < 17 := by simpa [hbk.1.1] using h1
  rw [List.getElem_map, ← List.getD_eq_getElem _ 0 h2]
  by_cases hc13 : 13 ≤ c
  · have hz := hsl (c - 13) (by omega)
    rw [show 13 + (c - 13) = c by omega] at hz
    unfold ChainSpec.slotAt at hz
    rw [← const_dropK] at hz
    rw [getD_blockIns_slot _ _ _ _ hc13, ← List.getD_eq_getElem _ default]
    show σ (s.inV k c) = 0
    rw [const_sound hz hat, word_zero]
  rw [getD_blockIns _ _ _ _ (by omega), ← ChainSpec.prevV_val h hk (by omega), ← List.getD_eq_getElem _ default]
  show σ (s.inV k c) = _
  by_cases h9 : c < 9
  · have hr' := hr c h9
    unfold ChainSpec.rateAt at hr'
    rw [← rateOk_dropK] at hr'
    rw [ite_eq_left h9, rateOk_sound hr' hat, ChainSpec.msg_val h hk h9]
  · rw [ite_eq_right h9, add_zero]
    have hcap := hc (c - 9) (by omega)
    rw [show 9 + (c - 9) = c by omega] at hcap
    unfold ChainSpec.capAt at hcap
    split at hcap
    · rename_i hp
      rw [← const_dropK] at hcap
      rw [hp, srcVal, const_sound hcap hat, word_zero]
    · rename_i y hp
      rw [hp, srcVal, @of_decide_eq_true _ (VDec.vDecEq _ _) hcap]

/-- A fresh block over a pair's padded cells reads `hash2Ins`. -/
theorem blockIns_pair (ws : ℕ → List E) (l0 l1 r0 r1 : E) :
    blockIns [] (Ref.hash2Msgs l0 l1 r0 r1) ws 0 = Ref.hash2Ins l0 l1 r0 r1 := by
  unfold blockIns
  simp only [prevCell, ↓reduceIte, List.getD_nil, zero_add]
  rfl

/-- **A pair hash's `KECCAK` holds** where it reads `hash2Ins` of the pair and writes the digest's
two cells. -/
theorem pair_holds {σ : Val} {ins outs : List V} {fl : KeccakFlags} (hl : ins.length = 17)
    (hfl : fl = Ref.hash2Flags) {l0 l1 r0 r1 o0 o1 : E} (hins : ins.map σ = Ref.hash2Ins l0 l1 r0 r1)
    (hout : outs.map σ = [o0, o1]) (ht : l0.limb 2 = 0 ∧ l1.limb 2 = 0 ∧ r0.limb 2 = 0 ∧ r1.limb 2 = 0)
    (h : HashesPair l0 l1 r0 r1 o0 o1) :
    (Atom.keccak ins outs fl).Holds rd σ := by
  obtain ⟨-, h2, v, hK⟩ := (Ref.hash2_iff ht.1 ht.2.1 ht.2.2.1 ht.2.2.2).mpr h
  subst hfl
  show _ ∧ _ ∧ _
  refine ⟨hl, ?_, v, ?_⟩
  · have := congrArg List.length hout
    rw [List.length_map] at this
    rw [this]
    exact h2
  · rw [hins, hout]
    exact hK

/-- **An evaluated pair hash's `KECCAK` holds and writes the pair's digest** where it reads `hash2Ins` of
the pair. -/
theorem pair_good {S : List Atom} {w : ℕ → E} {σ : Val} {ins : List V} {x0 x1 : V} {fl : KeccakFlags}
    (hfl : fl = Ref.hash2Flags) {l0 l1 r0 r1 : E} (hins : ins.map σ = Ref.hash2Ins l0 l1 r0 r1)
    (hg : Good rd S w σ (.keccak ins [x0, x1] fl))
    (ht : l0.limb 2 = 0 ∧ l1.limb 2 = 0 ∧ r0.limb 2 = 0 ∧ r1.limb 2 = 0) :
    (Atom.keccak ins [x0, x1] fl).Holds rd σ ∧ HashesPair l0 l1 r0 r1 (σ x0) (σ x1) := by
  subst hfl
  have hd : HashesPair l0 l1 r0 r1 (digestHalves (keccak256 (cellsBytes [l0, l1, r0, r1]))).1
      (digestHalves (keccak256 (cellsBytes [l0, l1, r0, r1]))).2 := rfl
  obtain ⟨-, -, input, hk, -⟩ := (Ref.hash2_iff ht.1 ht.2.1 ht.2.2.1 ht.2.2.2).mpr hd
  have hh := holds_of_good hg (by rw [Side, KecSide, hins, hk, ite_eq_left ⟨rfl, rfl⟩]; rfl)
  refine ⟨hh, Ref.hash2_pair ⟨rfl, rfl, ?_⟩⟩
  obtain ⟨-, -, hK⟩ := hh
  rwa [hins] at hK

/-- **A level loop's block holds** at node `p` of its level. -/
theorem lvl_block {f : FnId} {fn : Fn}
    {k lvl : ℕ} (hl : lvl < k) (hk : k ≤ 10) {pa pb c0 : ℕ} (hpab : pa ≠ pb)
    (hshape : loopShapeF fn f = true) (hplen : fn.params.length = 3)
    (hld : ∀ i < 4, (atomsIn (loopPre fn)).any (isLoadAt (.n (c0 + i)) (.n pa) i) = true)
    (hatoms : (loopPre fn).all (fun s => match s with | .atom _ => true | _ => false) = true)
    {c' : ℕ} (hchk : chk 3 fn.body = some c')
    (hneeds : (atomsIn (loopPre fn)).all (fun a => !needsSide a || lvlK fn c0 a ||
      decide (a ∈ storesOf 3 fn.body) || isLoadVia (.n pa) c0 a) = true)
    (hlo : (lvlSp fn c0).lastOuts.length = 2)
    (hS : storesOf 3 fn.body = [.load ((lvlSp fn c0).lastOuts.getD 0 default) (.n pb) 0,
      .load ((lvlSp fn c0).lastOuts.getD 1 default) (.n pb) 1])
    (hpa : ptrOk ((atomsIn (loopPre fn)).filter pureB) (.n pa) (.n 2) (.n 0) (off k lvl) 4 = true)
    (hpb : ptrOk ((atomsIn (loopPre fn)).filter pureB) (.n pb) (.n 2) (.n 0) (off k (lvl + 1)) 2 =
      true)
    (hsp : (lvlSp fn c0).check (lvlA' fn) = true)
    {tree : E} {leaves : List (E × E)} (hlen : leaves.length = 2 ^ k)
    (htop : ∀ c ∈ pairCells leaves, c.limb 2 = 0)
    (hmem : TreeMem rd tree k leaves) {p : ℕ} (hp : p < 2 ^ (k - lvl - 1)) :
    LoopBlock rd fn (gen ^ p) (gen ^ 2 ^ (k - lvl - 1)) [tree] := by
  set A := atomsIn (loopPre fn) with hAdef
  set S := storesOf 3 fn.body
  let args : List E := [gen ^ p, gen ^ 2 ^ (k - lvl - 1), tree]
  let w : ℕ → E := fun _ => 0
  let σ : Val := B1.Val.ofArgs (ev rd w args fn.body)
  obtain ⟨-, -, hgs⟩ := ev_spec rd w fn.body args hchk
  have hg : ∀ a ∈ A, Good rd S w σ a := fun a ha =>
    hgs (.atom a) (loopPre_mem (atom_mem_of_atomsIn ha))
  have hpar : fn.params = [.n 0, .n 1, .n 2] := by
    have hs := hshape
    simp only [loopShapeF, Bool.and_eq_true, decide_eq_true_eq] at hs
    rw [hs.1.2, hplen]; rfl
  have e0 : σ (.n 0) = gen ^ p := ev_params rd _ (l := args) hchk (by simp [args])
  have e2 : σ (.n 2) = tree := ev_params rd _ (l := args) hchk (by simp [args])
  have hpure := pure_holds hg
  have hσa : σ (.n pa) = tree * gen ^ off k lvl * (gen ^ p) ^ 4 := by
    rw [ptr_sound hpa hpure (off_lt hk), e0, e2]
  have hσb : σ (.n pb) = tree * gen ^ off k (lvl + 1) * (gen ^ p) ^ 2 := by
    rw [ptr_sound hpb hpure (off_lt hk), e0, e2]
  -- the level's cells
  set L := treeLvl leaves lvl with hLdef
  have hLlen : L.length = 2 ^ (k - lvl) := length_treeLvl hlen lvl (by omega)
  have h2 : 2 ^ (k - lvl) = 2 * 2 ^ (k - lvl - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hcell : ∀ i < 4, LoadHolds rd (σ (.n pa)) i ((pairCells L).getD (4 * p + i) 0) := by
    intro i hi
    rw [hσa, shiftC]
    exact treeMem_load hlen hmem (by omega) (by omega)
  -- the loads' values
  have hv : ∀ i < 4, σ (.n (c0 + i)) = (pairCells L).getD (4 * p + i) 0 := by
    intro i hi
    obtain ⟨a, ha, hp'⟩ := List.any_eq_true.mp (hld i hi)
    cases a <;> simp only [isLoadAt, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at hp'
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hp'
    rcases (hg _ ha : Good rd S _ σ (.load _ _ _)) with h | h
    · rw [hS] at h
      simp only [List.mem_cons, Atom.load.injEq, List.not_mem_nil, or_false] at h
      exfalso
      rcases h with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> exact hpab (by simpa using h)
    · rw [h, rdAt_of_load (hcell _ hi)]
  -- the atoms but the pair hash's `KECCAK` and the stores
  have hside : ∀ a ∈ A, a ∉ S → needsSide a = true → lvlK fn c0 a = false →
      a.Holds rd σ ∨ Side rd S σ a := by
    intro a ha hnS hns hk
    have := List.all_eq_true.mp hneeds a ha
    simp only [hns, hk, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at this
    rcases this with h | h
    · exact absurd h hnS
    · refine Or.inl ?_
      cases a <;> simp only [isLoadVia, Bool.false_eq_true, Bool.and_eq_true,
        decide_eq_true_eq] at h
      obtain ⟨⟨rfl, rfl⟩, hi⟩ := h
      show LoadHolds rd (σ (.n pa)) _ (σ (.n (c0 + _)))
      rw [hv _ hi]
      exact hcell _ hi
  have hN : ∀ a ∈ lvlA' fn, isKeccakA a = false → a.Holds rd σ := by
    intro a ha hk
    obtain ⟨haA, hnS⟩ := List.mem_filter.mp ha
    have hnS' : a ∉ S := by simpa using hnS
    have hk' : lvlK fn c0 a = false := by cases a <;> first | rfl | simp [isKeccakA] at hk
    exact atoms_holds (atoms := [a]) (fun b hb => by rw [List.mem_singleton.mp hb]; exact hg a haA)
      (fun b hb hns => by
        rw [List.mem_singleton.mp hb] at hns ⊢
        exact hside a haA hnS' hns hk') a List.mem_cons_self
  -- the pair hash: one block, its `KECCAK` writing the next level's node
  obtain ⟨hs, hb⟩ := ChainSpec.check_parts hsp
  simp only [ChainSpec.shapeOk, lvlSp, pairSpec, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hs
  have hnb : (lvlSp fn c0).nb = 1 := by rw [show (lvlSp fn c0).nb = 64 / rate + 1 from hs.2.1.1.1]; rfl
  obtain ⟨hbk, -, -⟩ := hb 0 (by omega)
  simp only [ChainSpec.blockOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hbk
  have hlast : (lvlSp fn c0).lastOuts = (lvlSp fn c0).outsV 0 := by rw [ChainSpec.lastOuts, hnb]
  obtain ⟨o0, o1, ho⟩ : ∃ o0 o1, (lvlSp fn c0).outsV 0 = [o0, o1] := by
    rw [← hlast]
    match (lvlSp fn c0).lastOuts, hlo with
    | [o0, o1], _ => exact ⟨o0, o1, rfl⟩
  have hwords : (lvlSp fn c0).words σ =
      Ref.hash2Msgs (σ (.n c0)) (σ (.n (c0 + 1))) (σ (.n (c0 + 2))) (σ (.n (c0 + 3))) := by
    simp only [ChainSpec.words, ChainSpec.vals, lvlSp, pairSpec, ↓reduceIte, List.map_cons, List.map_nil,
      srcVal, Ref.padCells_pair]
  have hins := chainIns_of hsp hN (k := 0) (by omega)
  rw [hwords, show (lvlSp fn c0).initVals σ = [] from rfl, blockIns_pair] at hins
  -- the pair's cells hash to the next level's node
  have hv0 := hv 0 (by omega)
  simp only [Nat.add_zero] at hv0
  obtain ⟨q0, q1⟩ := pairCells_getD' L (2 * p)
  obtain ⟨q2, q3⟩ := pairCells_getD' L (2 * p + 1)
  have hnext : (treeLvl leaves (lvl + 1)).getD p 0 =
      nodeCells (L.getD (2 * p) 0) (L.getD (2 * p + 1) 0) := by
    rw [treeLvl_succ, cellLevel_getD (by rw [hLlen, h2]; omega)]
  have hdig : digestHalves (keccak256 (cellsBytes [σ (.n c0), σ (.n (c0 + 1)), σ (.n (c0 + 2)),
      σ (.n (c0 + 3))])) = (treeLvl leaves (lvl + 1)).getD p 0 := by
    rw [hv0, hv 1 (by omega), hv 2 (by omega), hv 3 (by omega),
      show 4 * p + 3 = 2 * (2 * p + 1) + 1 by ring, show 4 * p + 2 = 2 * (2 * p + 1) by ring,
      show 4 * p + 1 = 2 * (2 * p) + 1 by ring, show 4 * p = 2 * (2 * p) by ring,
      q0, q1, q2, q3, hnext]
    rfl
  -- its `KECCAK` writes that node
  obtain ⟨b, hbA, hkb⟩ := List.any_eq_true.mp hbk.2
  cases b <;> simp only [isKeccakAt, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hkb
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hkb
  have hkg := hg _ (List.mem_filter.mp hbA).1
  rw [ho] at hkg
  have hfl : chainFlags (lvlSp fn c0).final (lvlSp fn c0).lastOuts.length (lvlSp fn c0).nb 0 =
      Ref.hash2Flags := by
    rw [hlo, hnb, show (lvlSp fn c0).final = true from rfl]; decide
  have ht : ∀ i < 4, (σ (.n (c0 + i))).limb 2 = 0 := fun i hi ↦ by
    rw [hv i hi]; exact getD_limb2 (pairCells_treeLvl_limb2 htop lvl) _
  obtain ⟨hKh, hHP⟩ := pair_good hfl hins hkg
    ⟨ht 0 (by omega), ht 1 (by omega), ht 2 (by omega), ht 3 (by omega)⟩
  rw [HashesPair, hdig] at hHP
  have o0v : σ ((lvlSp fn c0).lastOuts.getD 0 default) = ((treeLvl leaves (lvl + 1)).getD p 0).1 := by
    rw [hlast, ho, ← hHP]; rfl
  have o1v : σ ((lvlSp fn c0).lastOuts.getD 1 default) = ((treeLvl leaves (lvl + 1)).getD p 0).2 := by
    rw [hlast, ho, ← hHP]; rfl
  have hK : ∀ a ∈ A, lvlK fn c0 a = true → a.Holds rd σ := by
    intro a _ hka
    cases a <;> simp only [lvlK, isKeccakAt, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hka
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hka
    rw [ho, show chainFlags true 2 1 0 = Ref.hash2Flags by decide, ← hfl]
    exact hKh
  -- the atoms but the stores, then the stores
  have hat : ∀ a ∈ A, a.Holds rd σ := by
    refine atoms_holds_stores (S := S) (w := w) hg ?_ ?_
    · intro a ha hnS hns
      cases hk : lvlK fn c0 a
      · exact hside a ha hnS hns hk
      · exact Or.inl (hK a ha hk)
    · intro _ a ha haS
      have hlen1 : 2 * p + 1 < 2 * 2 ^ (k - (lvl + 1)) := by
        rw [show k - (lvl + 1) = k - lvl - 1 by omega]; omega
      obtain ⟨r0, r1⟩ := pairCells_getD' (treeLvl leaves (lvl + 1)) p
      rw [hS] at haS
      simp only [List.mem_cons, List.not_mem_nil, or_false] at haS
      rcases haS with rfl | rfl
      · show LoadHolds rd (σ (.n pb)) 0 _
        rw [hσb, shiftC, Nat.add_zero, o0v, ← r0]
        exact treeMem_load hlen hmem (by omega) (by omega)
      · show LoadHolds rd (σ (.n pb)) 1 _
        rw [hσb, shiftC, o1v, ← r1]
        exact treeMem_load hlen hmem (by omega) hlen1
  refine ⟨σ, ?_, fun s hs => ?_⟩
  · rw [hpar]
    simp only [List.map_cons, List.map_nil]
    have e1 : σ (.n 1) = gen ^ 2 ^ (k - lvl - 1) := ev_params rd _ (l := args) hchk (by simp [args])
    rw [e0, e1, e2]
  · have := List.all_eq_true.mp hatoms s hs
    cases s <;> simp only [Bool.false_eq_true] at this
    rename_i a
    exact ⟨hat a (mem_atomsIn hs), trivial⟩

/-! ## A specialization -/

/-- **A checked specialization is complete.** -/
theorem dl_complete {k : ℕ} (hk : k ≤ 10) (hok : dlEntryOk k = true) (hcok : dlCEntryOk k = true)
    (rd : Reader) (tree : E) (leaves : List (E × E)) (hlen : leaves.length = 2 ^ k)
    (htop : ∀ c ∈ pairCells leaves, c.limb 2 = 0) (hmem : TreeMem rd tree k leaves) :
    coreProgram.Rel rd (daLevelsName k) [tree] [(cellRoot k leaves).1, (cellRoot k leaves).2] := by
  unfold dlEntryOk at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hok
  obtain ⟨⟨⟨⟨⟨-, hname⟩, hidx⟩, hlt⟩, hdl⟩, hloops⟩ := hok
  unfold dlCEntryOk at hcok
  simp only [Bool.and_eq_true, Option.isSome_iff_exists, List.isEmpty_iff, List.all_eq_true,
    List.mem_range] at hcok
  obtain ⟨⟨⟨⟨c', hchk⟩, hst⟩, hbody⟩, hcloops⟩ := hcok
  set e := dlEntry k
  set fn := coreProgram.getD e.2.2.1 default
  have hf := find_of_idx hlt
  rw [← hname, hidx]
  unfold dlOk at hdl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hdl
  obtain ⟨⟨hparams, -⟩, hdl⟩ := hdl
  split at hdl
  · rename_i P vs hsr
    rw [hsr] at hbody
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      Bool.or_eq_true] at hdl hbody
    obtain ⟨⟨⟨⟨rfl, -⟩, hguards⟩, hr0⟩, hr1⟩ := hdl
    obtain ⟨hneeds, hcalls⟩ := hbody
    have hb := splitRet_eq hsr
    let σ : Val := B1.Val.ofArgs (ev rd (fun _ => 0) [tree] fn.body)
    obtain ⟨-, -, hgs⟩ := ev_spec rd (fun _ => 0) fn.body [tree] hchk
    rw [show [tree].length = 1 from rfl, hst] at hgs
    have hg : ∀ a ∈ atomsIn P, Good rd [] (fun _ => 0) σ a := fun a ha =>
      hgs (.atom a) (by rw [hb]; exact List.mem_append_left _ (atom_mem_of_atomsIn ha))
    have e0 : σ (.n (valf% «da_levels» "tree")) = tree := ev_params rd _ (l := [tree]) hchk (by simp)
    have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    -- the root's cells
    have hroot : ∀ i < 2, LoadHolds rd tree (4 * 2 ^ k - 4 + i)
        ((pairCells (treeLvl leaves k)).getD i 0) := by
      intro i hi
      have := treeMem_load hlen hmem (l := k) le_rfl (i := i) (by simp; omega)
      rwa [off_self, loadHolds_mul_gen_pow] at this
    have hval : ∀ (x : V) (o i : ℕ), i < 2 → o = 4 * 2 ^ k - 4 + i →
        (atomsIn P).any (isLoadAt x (.n (valf% «da_levels» "tree")) o) = true → σ x = (pairCells (treeLvl leaves k)).getD i 0 := by
      intro x o i hi ho hx
      rw [good_load_of_any rfl hg hx, e0, ho, rdAt_of_load (hroot i hi)]
    have v0 := hval _ _ 0 (by omega) rfl hr0
    have v1 := hval _ _ 1 (by omega) (by omega) hr1
    have hat : ∀ a ∈ atomsIn P, a.Holds rd σ := by
      refine atoms_holds hg fun a ha hns => ?_
      refine Or.inl ?_
      rcases hneeds a ha with (h | h) | h
      · rw [hns] at h; exact absurd h (by simp)
      all_goals
        cases a <;> simp only [isLoadAt, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq,
          beq_iff_eq] at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      · show LoadHolds rd (σ (.n (valf% «da_levels» "tree"))) _ (σ (.n (5 * k + 1)))
        rw [v0, e0]; exact hroot 0 (by omega)
      · show LoadHolds rd (σ (.n (valf% «da_levels» "tree"))) _ (σ (.n (5 * k + 2)))
        rw [v1, e0, show 4 * 2 ^ k - 3 = 4 * 2 ^ k - 4 + 1 by omega]; exact hroot 1 (by omega)
    -- the guarded loops
    have hcall : ∀ lvl < k, SHolds (coreProgram.Rel rd) rd σ (lvlCall lvl (e.2.2.2.getD lvl 0)) := by
      intro lvl hl
      have hg' := hguards lvl hl
      have hlo := hloops lvl hl
      have hclo := hcloops lvl hl
      unfold loopOk at hlo
      unfold loopCOk at hclo
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hlo hclo
      obtain ⟨⟨hj, hjl⟩, hlok⟩ := hlo
      replace hclo := hclo.2
      have hfl : coreProgram.find? (e.2.2.2.getD lvl 0) = some (coreProgram.getD (dlLoopAt k lvl) default) := by
        rw [hj]; exact find_of_idx hjl
      simp only [guardPowOk, Bool.and_eq_true] at hg'
      obtain ⟨⟨⟨-, ha⟩, h1⟩, hN⟩ := hg'
      split at ha
      · rename_i pp qq hpq
        simp only [Bool.and_eq_true] at ha
        have hm : 2 ^ (k - lvl - 1) < 2 ^ 64 := by
          have : 2 ^ (k - lvl - 1) ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have hgc : σ (.n (5 * lvl + 3)) = 1 + gen ^ 2 ^ (k - lvl - 1) := by
          rw [addOf_sound hpq hat, const_sound ha.1 hat, word_one, constPow_sound ha.2 hat hm]
        have hone : σ (.n (5 * lvl + 4)) = 1 := by rw [const_sound h1 hat, word_one]
        have hNv : σ (.n (5 * lvl + 5)) = gen ^ 2 ^ (k - lvl - 1) := constPow_sound hN hat hm
        simp only [lvlOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
          List.mem_range] at hlok
        obtain ⟨⟨⟨⟨⟨hshape, hplen⟩, hld⟩, -⟩, -⟩, -⟩ := hlok
        simp only [lvlCOk, Bool.and_eq_true, Option.isSome_iff_exists, decide_eq_true_eq] at hclo
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨c2, hchk2⟩, hatoms⟩, hneeds2⟩, hlo2⟩, hS2⟩, hpa⟩, hpb⟩, hsp⟩ := hclo
        have hgd := guard_complete hfl hshape (rest := [tree]) (m := 2 ^ (k - lvl - 1))
          (fun p hp => lvl_block hl hk (by split <;> decide) hshape hplen hld hatoms hchk2
            hneeds2 hlo2 hS2 hpa hpb hsp hlen htop hmem hp)
        show IsInK (σ (.n (5 * lvl + 3))) ∧ (σ (.n (5 * lvl + 3)) ≠ 0 →
          coreProgram.Rel rd (e.2.2.2.getD lvl 0) [σ (.n (5 * lvl + 4)), σ (.n (5 * lvl + 5)),
            σ (.n (valf% «da_levels» "tree"))] [])
        rw [hgc, hone, hNv, e0]
        exact hgd
      · exact absurd ha (by simp)
    refine (rel_iff_sem hf _ _).mpr ⟨σ, by rw [hparams]; simp [e0], ?_⟩
    rw [hb]
    refine holdsList_straight P _ _ _ (fun s hs => ?_) ?_
    · have := hcalls s hs
      cases s <;> simp only [Bool.false_eq_true] at this
      · exact hat _ (mem_atomsIn hs)
      · rename_i c g args
        obtain ⟨lvl, hl, heq⟩ := List.any_eq_true.mp this
        rw [stmtEqb_sound heq]
        exact hcall lvl (List.mem_range.mp hl)
    · show [σ (.n (5 * k + 1)), σ (.n (5 * k + 2))] = _
      rw [v0, v1, cellRoot_treeLvl, List.headD_eq_getD]
      obtain ⟨q0, q1⟩ := pairCells_getD' (treeLvl leaves k) 0
      simp only [Nat.mul_zero, Nat.zero_add] at q0 q1
      rw [q0, q1]
  · exact absurd hdl (by simp)

/-- **`da_levels` is complete.** -/
theorem da_levels_complete : da_levels_complete_Spec := by
  intro k hk
  unfold DlDepth at hk
  rcases hk with rfl | rfl
  · exact dl_complete (by omega) dl_ok5 dlc_ok5
  · exact dl_complete (by omega) dl_ok7 dlc_ok7

end
end LeanVM.Guest.B1.Da
