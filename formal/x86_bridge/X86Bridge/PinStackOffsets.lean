module

public import X86Bridge.PinLayout
public import LeanVM.Protocol.EndToEnd.Front.LayoutStack
public import LeanVM.Protocol.EndToEnd.Complete.BusStack

/-!
# `stack_offsets`' offsets: the binary's levels against `formal/`'s sort

`Mso.stackOffsets s n` (the binary's `multilinear::stack_offsets`) visits the sizes level by level, the largest
first, each level's indices in order; `formal/`'s `stackOffsets` sorts the indices (`stackOrder`, larger first, ties
by index) and folds the same step along that order. The two orders are one list (`ordB_eq`, by `Perm.eq_of_pairwise`),
so with every size below `64` the binary's offset of `j` is `formal/`'s `blockOffset`, mod `2^64` (`msoOffs`,
`offsets_eq`), and exactly where the sizes' sum is below `2^64` (`offsets_toNat`). Along `stackOrder` the offsets
increase strictly (`blockOffset_strict`), so they are distinct.
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front (stackLe placeStep mergeSort_range_stackLe stackOffsets_eq)
open LeanVM.Protocol.EndToEnd.Complete (stackOrder blockOffset blockOffset_getElem perm_stackOrder nodup_stackOrder
  mem_stackOrder)
open X86.Pilot.Mso (OSt stepJ pass levels maxTo mxN pow2)

/-! ## The binary's passes as one fold -/

/-- The binary's step at index `j`: `offsets[j] = total`, `total += 1 << sizes[j]`. -/
def updB (s : Nat → BitVec 64) (a : OSt) (j : Nat) : OSt :=
  ⟨fun t => if t = j then a.tot else a.offs t, a.tot + pow2 (s j)⟩

theorem pass_foldl (s : Nat → BitVec 64) (lv : BitVec 64) (a : OSt) :
    ∀ m, pass s lv a m = ((List.range m).filter fun j => s j = lv).foldl (updB s) a
  | 0 => rfl
  | m + 1 => by
    show stepJ s lv (pass s lv a m) m = _
    rw [pass_foldl s lv a m, List.range_succ, List.filter_append, List.foldl_append]
    unfold stepJ
    by_cases h : s m = lv
    · simp [h, updB]
    · simp [h]

/-- The binary's order: levels `mx` down to `mx - kk + 1`, each level's indices below `n` in order. -/
def ordB (s : Nat → BitVec 64) (n mx kk : Nat) : List Nat :=
  (List.range kk).flatMap fun k => (List.range n).filter fun j => s j = BitVec.ofNat 64 (mx - k)

theorem levels_foldl (s : Nat → BitVec 64) (n mx : Nat) :
    ∀ kk, levels s n mx kk = (ordB s n mx kk).foldl (updB s) ⟨fun _ => 0, 0⟩
  | 0 => rfl
  | kk + 1 => by
    rw [levels, levels_foldl s n mx kk, pass_foldl, ordB, ordB, List.range_succ, List.flatMap_append,
      List.foldl_append, List.flatMap_singleton]

/-! ## The fold against `formal/`'s -/

theorem pow2_ofNat {v : BitVec 64} (h : v.toNat < 64) : pow2 v = BitVec.ofNat 64 (2 ^ v.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [pow2_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h,
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) h)]

/-- **The two folds agree** along any order of indices below `n`: the totals and the offsets below `n` mod `2^64`. -/
theorem foldl_sim (s : Nat → BitVec 64) (n : Nat) (h64 : ∀ j < n, (s j).toNat < 64) (w : Nat → Nat)
    (hw : ∀ j < n, w j = 2 ^ (s j).toNat) :
    ∀ (o : List Nat), (∀ j ∈ o, j < n) → ∀ (a : OSt) (acc : List Nat × Nat), acc.1.length = n →
      a.tot = BitVec.ofNat 64 acc.2 → (∀ j < n, a.offs j = BitVec.ofNat 64 (acc.1.getD j 0)) →
      (o.foldl (updB s) a).tot = BitVec.ofNat 64 (o.foldl (placeStep w) acc).2 ∧
      (o.foldl (placeStep w) acc).1.length = n ∧
      ∀ j < n, (o.foldl (updB s) a).offs j = BitVec.ofNat 64 ((o.foldl (placeStep w) acc).1.getD j 0)
  | [], _, a, acc, hl, ht, ho => ⟨ht, hl, ho⟩
  | x :: o, hx, a, acc, hl, ht, ho => by
    have hxn := hx x (by simp)
    refine foldl_sim s n h64 w hw o (fun j hj => hx j (by simp [hj])) _ _ ?_ ?_ ?_
    · simp [placeStep, hl]
    · simp only [updB, placeStep, ht, pow2_ofNat (h64 x hxn), hw x hxn, BitVec.ofNat_add]
    · intro j hj
      simp only [updB, placeStep]
      rw [List.getD_eq_getElem?_getD, List.getElem?_set]
      by_cases e : j = x
      · subst e
        simp [ht, hl, hj]
      · simp only [e, Ne.symm e, ite_false]
        rw [← List.getD_eq_getElem?_getD]
        exact ho j hj

/-! ## The two orders -/

/-- The strict order both orders follow: larger size first, ties by index. -/
def stackLt (sz : Nat → Nat) (i j : Nat) : Prop := sz j < sz i ∨ (sz i = sz j ∧ i < j)

theorem ordB_pairwise (s : Nat → BitVec 64) (n mx : Nat) (hmx : mx < 2 ^ 64) :
    (ordB s n mx (mx + 1)).Pairwise (stackLt fun j => (s j).toNat) := by
  have lv : ∀ {j k}, k ≤ mx → s j = BitVec.ofNat 64 (mx - k) → (s j).toNat = mx - k := by
    intro j k hk h
    rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold ordB
  rw [List.pairwise_flatMap]
  constructor
  · intro k hk
    rw [List.pairwise_filter]
    refine List.pairwise_lt_range.imp fun {x y} hxy px py => ?_
    have hk' := List.mem_range.mp hk
    simp only [decide_eq_true_eq] at px py
    exact .inr ⟨show (s x).toNat = (s y).toNat by rw [lv (by omega) px, lv (by omega) py], hxy⟩
  · refine List.pairwise_lt_range.imp_of_mem fun {k1 k2} h1 h2 hk x hx y hy => ?_
    have h1' := List.mem_range.mp h1
    have h2' := List.mem_range.mp h2
    simp only [List.mem_filter, decide_eq_true_eq] at hx hy
    have := lv (by omega) hx.2
    have := lv (by omega) hy.2
    exact .inl (show (s y).toNat < (s x).toNat by omega)

theorem mem_ordB (s : Nat → BitVec 64) (n : Nat) (j : Nat) :
    j ∈ ordB s n (mxN s n) (mxN s n + 1) ↔ j < n := by
  unfold ordB
  simp only [List.mem_flatMap, List.mem_range, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨_, _, h, _⟩
    exact h
  · intro hj
    have hle := maxTo_ge s n j hj
    have hlt := (maxTo s n).isLt
    refine ⟨mxN s n - (s j).toNat, by unfold mxN; omega, hj, ?_⟩
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    unfold mxN
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

theorem getD_map_range (f : Nat → Nat) {n j : Nat} (h : j < n) : ((List.range n).map f).getD j 0 = f j := by
  simp [List.getD_eq_getElem?_getD, h]

/-- **The binary's level order is `formal/`'s `stackOrder`.** -/
theorem ordB_eq (s : Nat → BitVec 64) (n : Nat) :
    ordB s n (mxN s n) (mxN s n + 1) = stackOrder ((List.range n).map fun j => (s j).toNat) := by
  have hmx : mxN s n < 2 ^ 64 := (maxTo s n).isLt
  have hp := ordB_pairwise s n (mxN s n) hmx
  have hnd : (ordB s n (mxN s n) (mxN s n + 1)).Nodup :=
    hp.imp fun {x y} h => by
      simp only [stackLt] at h
      rintro rfl
      omega
  have hperm : (ordB s n (mxN s n) (mxN s n + 1)).Perm (List.range n) :=
    (List.perm_ext_iff_of_nodup hnd List.nodup_range).mpr fun j => by rw [mem_ordB, List.mem_range]
  let sizes := (List.range n).map fun j => (s j).toNat
  have hsz : ∀ j < n, sizes.getD j 0 = (s j).toNat := fun j hj => getD_map_range _ hj
  have hlen : sizes.length = n := by simp [sizes]
  unfold stackOrder
  rw [← mergeSort_range_stackLe, hlen]
  have trans1 : ∀ a b c, stackLe (sizes.getD · 0) a b → stackLe (sizes.getD · 0) b c →
      stackLe (sizes.getD · 0) a c := by
    intro a b c; simp only [stackLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega
  have total1 : ∀ a b, stackLe (sizes.getD · 0) a b || stackLe (sizes.getD · 0) b a := by
    intro a b; simp only [stackLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega
  apply List.Perm.eq_of_pairwise (le := fun a b => stackLe (sizes.getD · 0) a b = true)
  · intro a b _ _ h1 h2
    simp only [stackLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
    omega
  · refine hp.imp_of_mem fun {a b} ha hb h => ?_
    rw [mem_ordB] at ha hb
    simp only [stackLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hsz a ha, hsz b hb]
    simp only [stackLt] at h
    omega
  · exact List.pairwise_mergeSort trans1 total1 _
  · exact hperm.trans (List.mergeSort_perm _ _).symm

/-! ## The offsets -/

/-- **The binary's `stack_offsets` offsets are `formal/`'s**, mod `2^64`, where every size is below `64`. -/
theorem msoOffs (s : Nat → BitVec 64) (n : Nat) (h64 : ∀ j < n, (s j).toNat < 64) :
    ∀ j < n, (X86.Pilot.Mso.stackOffsets s n).offs j =
      BitVec.ofNat 64 (blockOffset ((List.range n).map fun j => (s j).toNat) j) := by
  intro j hj
  have hlen : ((List.range n).map fun j => (s j).toNat).length = n := by simp
  unfold X86.Pilot.Mso.stackOffsets
  rw [levels_foldl, ordB_eq, blockOffset, stackOffsets_eq]
  simp only
  refine (foldl_sim s n h64 _ (fun j hj => by rw [getD_map_range _ hj]) _ (fun j hj => ?_) _ _ ?_ rfl
    (fun j hj => ?_)).2.2 j hj
  · have := mem_stackOrder.mp hj
    rwa [hlen] at this
  · simp [hlen]
  · simp [hlen, List.getD_eq_getElem?_getD, hj]

theorem map_ofNat_toNat (ns : List Nat) (h : ∀ x ∈ ns, x < 64) :
    (List.range ns.length).map (fun j => ((ns.map (BitVec.ofNat 64)).getD j 0).toNat) = ns := by
  apply List.ext_getElem
  · simp
  · intro i h1 _
    simp only [List.length_map, List.length_range] at h1
    have := h _ (List.getElem_mem h1)
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem h1, Option.map_some, Option.getD_some, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)

/-- **`LayoutOf.offsets` over sizes below `64`** is `formal/`'s `blockOffset`, mod `2^64`. -/
theorem offsets_eq (ns : List Nat) (h : ∀ x ∈ ns, x < 64) (j : Nat) (hj : j < ns.length) :
    (X86.Pilot.LayoutOf.offsets (ns.map (BitVec.ofNat 64))).offs j = BitVec.ofNat 64 (blockOffset ns j) := by
  unfold X86.Pilot.LayoutOf.offsets
  rw [List.length_map] at *
  rw [msoOffs _ _ (fun j hj => ?_) j hj, map_ofNat_toNat ns h]
  rw [← map_ofNat_toNat ns h] at h
  exact h _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)

/-! ## `formal/`'s offsets along the order -/

theorem sum_take_mono (L : List Nat) {i j : Nat} (h : i ≤ j) : (L.take i).sum ≤ (L.take j).sum := by
  rw [← List.take_append_drop i (L.take j), List.take_take, Nat.min_eq_left h, List.sum_append]
  omega

theorem sum_take_lt (L : List Nat) (hpos : ∀ x ∈ L, 0 < x) {i j : Nat} (hij : i < j) (hj : j ≤ L.length) :
    (L.take i).sum < (L.take j).sum := by
  have hi : i < L.length := by omega
  have h1 := sum_take_mono L (show i + 1 ≤ j by omega)
  rw [List.sum_take_succ _ _ hi] at h1
  have := hpos _ (List.getElem_mem hi)
  omega

/-- **Along `stackOrder` the offsets increase strictly.** -/
theorem blockOffset_strict (sizes : List Nat) :
    (stackOrder sizes).Pairwise fun i j => blockOffset sizes i < blockOffset sizes j := by
  rw [List.pairwise_iff_getElem]
  intro a b ha hb hab
  rw [blockOffset_getElem _ _ ha, blockOffset_getElem _ _ hb, List.map_take, List.map_take]
  exact sum_take_lt _ (fun x hx => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    exact Nat.two_pow_pos _) hab (by simp; omega)

/-- **An offset plus its block's size** is at most the sizes' sum. -/
theorem blockOffset_add_le (sizes : List Nat) {j : Nat} (hj : j < sizes.length) :
    blockOffset sizes j + 2 ^ sizes.getD j 0 ≤ (sizes.map (2 ^ ·)).sum := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (mem_stackOrder.mpr hj)
  rw [blockOffset_getElem _ _ hk, List.map_take]
  have hL : k + 1 ≤ ((stackOrder sizes).map fun i => 2 ^ sizes.getD i 0).length := by simpa using hk
  have h1 := sum_take_mono ((stackOrder sizes).map fun i => 2 ^ sizes.getD i 0) hL
  rw [List.sum_take_succ _ _ (by simpa using hk), List.take_length, ((perm_stackOrder sizes).map _).sum_eq,
    map_range_getD sizes (2 ^ ·)] at h1
  simpa using h1

/-- **`LayoutOf.offsets` as numbers**, where the sizes are below `64` and the sum of their blocks below `2^64`. -/
theorem offsets_toNat (ns : List Nat) (h : ∀ x ∈ ns, x < 64) (hs : (ns.map (2 ^ ·)).sum < 2 ^ 64) (j : Nat)
    (hj : j < ns.length) :
    ((X86.Pilot.LayoutOf.offsets (ns.map (BitVec.ofNat 64))).offs j).toNat = blockOffset ns j := by
  rw [offsets_eq ns h j hj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) (blockOffset_add_le ns hj)) hs

end X86Bridge.Pin

end
