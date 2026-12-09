/-
  LeanVM.Guest.B1.Da.LevelsKeccak

  `da_levels`' loops' `KECCAK`s exact on the honest memory of the tree.
-/

module

public import LeanVM.Guest.B1.Da.DaKeccak
public import LeanVM.Guest.B1.Da.LevelsComplete
import LeanVM.Guest.B1.Da.LevelsSound

/-!
# `da_levels`' loops on the tree's memory

`da_levels_loop_keccakExactM` is `da_levels_loop_keccakExact` with its hypothesis on the written cells replaced by one
on the memory: the tree's levels in memory (`TreeMem`, what `da_levels`' completeness is built on), the node's
argument `g^p` a node of its level. The loop's pointers are `tree·g^(off k lvl)·x^4` and `tree·g^(off k (lvl + 1))·x^2`
(`ptrOk`), so its four loaded cells are nodes `2p`, `2p + 1` of level `lvl` and its two stored cells node `p` of
level `lvl + 1`: their digest (`cellLevel_getD`), the pair hash's. The loops, their depths, levels and first message
values are `dlMem`, checked by the kernel (`dl_mem`).
-/

namespace LeanVM.Guest.B1.Da

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Guest.Value LeanVM.Guest.B1.Fwd LeanVM.Protocol.Verifier

@[expose] public section

/-- `da_levels`' loops: the depth `k`, the level `lvl`, the first message value `b` of the pair hash (the pointers
`b - 5` to the level's cells and `b - 1` to the next level's). -/
def dlMem : List (FnId × ℕ × ℕ × ℕ) :=
  [(fn_idx% «da_levels__L32_L5_loop0», 5, 0, 10), (fn_idx% «da_levels__L32_L5_loop1», 5, 1, 12),
    (fn_idx% «da_levels__L32_L5_loop2», 5, 2, 12), (fn_idx% «da_levels__L32_L5_loop3», 5, 3, 12),
    (fn_idx% «da_levels__L32_L5_loop4», 5, 4, 12), (fn_idx% «da_levels__L128_L7_loop0», 7, 0, 10),
    (fn_idx% «da_levels__L128_L7_loop1», 7, 1, 12), (fn_idx% «da_levels__L128_L7_loop2», 7, 2, 12),
    (fn_idx% «da_levels__L128_L7_loop3», 7, 3, 12), (fn_idx% «da_levels__L128_L7_loop4», 7, 4, 12),
    (fn_idx% «da_levels__L128_L7_loop5», 7, 5, 12), (fn_idx% «da_levels__L128_L7_loop6», 7, 6, 12)]

/-- A loop's loads: the four cells through `b - 5`, the two stored cells through `b - 1`. -/
def dlLoads (b : ℕ) : List Atom :=
  [.load (.n b) (.n (b - 5)) 0, .load (.n (b + 1)) (.n (b - 5)) 1, .load (.n (b + 2)) (.n (b - 5)) 2,
    .load (.n (b + 3)) (.n (b - 5)) 3, .load (.n (b + 8)) (.n (b - 1)) 0, .load (.n (b + 9)) (.n (b - 1)) 1]

/-- **A level loop, checked**: its pair hash, its parameters, its pointers and its loads in its leading run. -/
noncomputable def dlMemOk (fn : Fn) (k lvl b : ℕ) : Bool :=
  dlPairOk fn b && decide (fn.params = [.n 0, .n 1, .n 2]) && decide (lvl < k) && decide (k ≤ 10) &&
    ptrOk ((leadAtoms fn.body).filter pureB) (.n (b - 5)) (.n 2) (.n 0) (off k lvl) 4 &&
    ptrOk ((leadAtoms fn.body).filter pureB) (.n (b - 1)) (.n 2) (.n 0) (off k (lvl + 1)) 2 &&
    (dlLoads b).all fun a => (leadAtoms fn.body).any (atomEqb · a)

/-- **Each loop of `dlMem` is found and checked.** -/
theorem dl_mem : dlMem.all (fun e => (coreProgram.find? e.1).any (dlMemOk · e.2.1 e.2.2.1 e.2.2.2)) = true := by
  decide +kernel

/-- An atom of the leading run, on a path that returns, holds. -/
theorem lead_mem_holds {σ : Val} {ss : List Stmt} {es : List Memory.Ev} {vs : List V} {rd : Reader}
    (hw : walk σ ss = .ret es vs) (hes : ∀ e ∈ es, e.Holds rd σ) {a : Atom} (ha : a ∈ leadAtoms ss) :
    a.Holds rd σ := by
  have hm := leadAtoms_mem (σ := σ) (by rw [hw]; simp) a ha
  rw [hw] at hm
  exact hes _ hm

/-- **`da_levels`' loops write the pair hash's digest on the tree's memory**: on a node of a loop of `dlMem` whose
path holds on a reader `rdm` of a memory holding the levels of a tree over `2^k` leaves at its argument `tree`, its
first argument `g^p` a node of the level above, its four loaded cells and two stored cells are a pair and its
digest. -/
theorem da_levels_loop_pairM {f : FnId} {k lvl b : ℕ} (he : (f, k, lvl, b) ∈ dlMem) {fn : Fn}
    (hf : coreProgram.find? f = some fn) {rdm : Reader} {σ : Val} {es : List Memory.Ev} {vs : List V}
    (hw : walk σ fn.body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ) {leaves : List (E × E)}
    (hlen : leaves.length = 2 ^ k) (hmem : TreeMem rdm (σ (.n 2)) k leaves) {p : ℕ}
    (hp0 : σ (.n 0) = gen ^ p) (hp : p < 2 ^ (k - lvl - 1)) :
    HashesPair (σ (.n b)) (σ (.n (b + 1))) (σ (.n (b + 2))) (σ (.n (b + 3))) (σ (.n (b + 8)))
      (σ (.n (b + 9))) := by
  have h := List.all_eq_true.mp dl_mem _ he
  simp only [hf, Option.any_some] at h
  simp only [dlMemOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨-, -⟩, hl⟩, hk⟩, hpa⟩, hpb⟩, hld⟩ := h
  have hpure : ∀ a ∈ (leadAtoms fn.body).filter pureB, a.Holds rdm σ :=
    fun a ha => lead_mem_holds hw hes (List.mem_filter.mp ha).1
  have hσa := ptr_sound hpa hpure (off_lt hk)
  have hσb := ptr_sound hpb hpure (off_lt hk)
  rw [hp0] at hσa hσb
  have hload : ∀ a ∈ dlLoads b, a.Holds rdm σ := fun a ha => lead_holds hw hes (hld a ha)
  simp only [dlLoads, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hload
  obtain ⟨l0, l1, l2, l3, l8, l9⟩ := hload
  simp only [Atom.Holds] at l0 l1 l2 l3 l8 l9
  -- the level's cells and the next level's
  set L := treeLvl leaves lvl with hLdef
  have hLlen : L.length = 2 ^ (k - lvl) := length_treeLvl hlen lvl (by omega)
  have h2 : 2 ^ (k - lvl) = 2 * 2 ^ (k - lvl - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hcell : ∀ i < 4, LoadHolds rdm (σ (.n (b - 5))) i ((pairCells L).getD (4 * p + i) 0) := by
    intro i hi
    rw [hσa, shiftC]
    exact treeMem_load hlen hmem (by omega) (by omega)
  have v0 := loadHolds_unique l0 (hcell 0 (by norm_num))
  have v1 := loadHolds_unique l1 (hcell 1 (by norm_num))
  have v2 := loadHolds_unique l2 (hcell 2 (by norm_num))
  have v3 := loadHolds_unique l3 (hcell 3 (by norm_num))
  have hk1 : k - (lvl + 1) = k - lvl - 1 := by omega
  have hnext : ∀ i < 2, LoadHolds rdm (σ (.n (b - 1))) i
      ((pairCells (treeLvl leaves (lvl + 1))).getD (2 * p + i) 0) := by
    intro i hi
    rw [hσb, shiftC]
    exact treeMem_load hlen hmem (by omega) (by rw [hk1]; omega)
  have v8 := loadHolds_unique l8 (hnext 0 (by norm_num))
  have v9 := loadHolds_unique l9 (hnext 1 (by norm_num))
  -- node `p` of the next level is the digest of nodes `2p`, `2p + 1`
  obtain ⟨r0, r1⟩ := pairCells_getD' (treeLvl leaves (lvl + 1)) p
  rw [treeLvl_succ, cellLevel_getD (by rw [hLlen, h2]; omega)] at r0 r1
  obtain ⟨a0, a1⟩ := pairCells_getD' L (2 * p)
  obtain ⟨b0, b1⟩ := pairCells_getD' L (2 * p + 1)
  rw [treeLvl_succ] at v8 v9
  rw [Nat.add_zero] at v0 v8
  rw [show 2 * (2 * p) = 4 * p by ring] at a0
  rw [show 2 * (2 * p) + 1 = 4 * p + 1 by ring] at a1
  rw [show 2 * (2 * p + 1) = 4 * p + 2 by ring] at b0
  rw [show 2 * (2 * p + 1) + 1 = 4 * p + 3 by ring] at b1
  rw [HashesPair, v0, v1, v2, v3, v8, v9, Nat.add_zero, r0, r1, a0, a1, b0, b1]
  rfl

/-- **`da_levels`' loops' `KECCAK`s are exact on the tree's memory**: on a node of a loop of `dlMem` whose path
holds on a reader `rdm` of a memory holding the levels of a tree over `2^k` leaves at its argument `tree`, its first
argument `g^p` a node of the level above. -/
theorem da_levels_loop_keccakExactM {f : FnId} {k lvl b : ℕ} (he : (f, k, lvl, b) ∈ dlMem) {fn : Fn}
    (hf : coreProgram.find? f = some fn) {rdm rd : Reader} {σ : Val} {es : List Memory.Ev} {vs : List V}
    (hw : walk σ fn.body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ) {leaves : List (E × E)}
    (hlen : leaves.length = 2 ^ k) (hmem : TreeMem rdm (σ (.n 2)) k leaves) {p : ℕ}
    (hp0 : σ (.n 0) = gen ^ p) (hp : p < 2 ^ (k - lvl - 1)) :
    KeccakExactAt coreProgram rd f σ := by
  have h := List.all_eq_true.mp dl_mem _ he
  simp only [hf, Option.any_some, dlMemOk, Bool.and_eq_true] at h
  exact keccakExactAt_pair hf h.1.1.1.1.1.1 hw hes (da_levels_loop_pairM he hf hw hes hlen hmem hp0 hp)

end
end LeanVM.Guest.B1.Da
