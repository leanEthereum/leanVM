module

public import ProverAsm.Model.KeccakGkr.Clmul.Extend

/-!
# `run_group` as a sum of polynomials

A slot's sums `acc[slot][k]`, `k < 4`, are read as one polynomial, `accPoly`: the lanes' XOR of word
offset `k` at `x^(64 k)`. `runGroup_accPoly` says what one call of `SkipBlock::run_group` adds to
it: at the slot of each output `i` of the group, `contrib`, per slice

`w[4]·e[0]·e[1] + e[2]·(w[0]·e[1] + w[1]·e[3]) + e[4]·(w[2]·e[3] + w[3]·e[0])`,

`e[x]` the extension of position `x`'s packs at `i` and `w[x]` its weight as a polynomial (`Wp`),
the product `e[0]·e[1]` cut to a word as the Rust does. The cofactors' words are the cofactor as a
polynomial (`cofactor_poly`), and their extension is the cofactor of the extensions
(`cofactor_ext`).
-/

namespace ProverAsm.Model.KeccakGkr.Clmul

open Polynomial BinaryField ProverAsm.Field

@[expose] public section

/-! ## Folds as sums -/

/-- A fold over `List.range n` whose step adds `d i` to `F`, under an invariant. -/
theorem foldl_range_sum {σ M : Type} [AddCommMonoid M] (F : σ → M) (step : σ → ℕ → σ)
    (Inv : σ → Prop) (d : ℕ → M) (N : ℕ)
    (hstep : ∀ st, ∀ n < N, Inv st → Inv (step st n) ∧ F (step st n) = F st + d n) :
    ∀ n ≤ N, ∀ st, Inv st → Inv ((List.range n).foldl step st) ∧
      F ((List.range n).foldl step st) = F st + ∑ i ∈ Finset.range n, d i
  | 0, _, st, h => by simp [h]
  | n + 1, hn, st, h => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ]
    obtain ⟨h1, h2⟩ := foldl_range_sum F step Inv d N hstep n (by omega) st h
    obtain ⟨h3, h4⟩ := hstep _ n (by omega) h1
    exact ⟨h3, by rw [h4, h2, add_assoc]⟩

/-- A sum over `c·n` indices, by block of `c` and index in the block. -/
theorem sum_range_mul_split {M : Type} [AddCommMonoid M] (f : ℕ → M) (c n : ℕ) :
    ∑ z ∈ Finset.range (c * n), f z = ∑ zs ∈ Finset.range n, ∑ s ∈ Finset.range c, f (c * zs + s) := by
  induction n with
  | zero => simp
  | succ n ih => rw [show c * (n + 1) = c * n + c by ring, Finset.sum_range_add, ih,
      Finset.sum_range_succ (fun zs ↦ ∑ s ∈ Finset.range c, f (c * zs + s)) n]

/-- A fold of updates at keys, each adding `c o` to `F` at its key. -/
theorem foldl_update_sum {γ R M : Type} [AddCommMonoid M] (F : R → M) (key : γ → ℕ)
    (g : γ → R → R) (c : γ → M) (hg : ∀ o r, F (g o r) = F r + c o) :
    ∀ (l : List γ) (acc : ℕ → R) (p : ℕ),
      F ((l.foldl (fun acc o ↦ Function.update acc (key o) (g o (acc (key o)))) acc) p) =
        F (acc p) + (l.map fun o ↦ if key o = p then c o else 0).sum
  | [], acc, p => by simp
  | o :: l, acc, p => by
    rw [List.foldl_cons, foldl_update_sum F key g c hg l, List.map_cons, List.sum_cons]
    by_cases h : key o = p
    · subst h; simp [hg, add_assoc]
    · simp [Function.update_of_ne (Ne.symm h), h]

/-- A fold of updates leaves the keys it does not write. -/
theorem foldl_update_of_not_mem {γ β : Type} (key : γ → ℕ) (g : γ → β) :
    ∀ (l : List γ) (f : ℕ → β) (p : ℕ), p ∉ l.map key →
      (l.foldl (fun f o ↦ Function.update f (key o) (g o)) f) p = f p
  | [], _, _, _ => rfl
  | o :: l, f, p, hp => by
    simp only [List.map_cons, List.mem_cons, not_or] at hp
    rw [List.foldl_cons, foldl_update_of_not_mem key g l _ p hp.2, Function.update_of_ne hp.1]

/-- A fold of updates whose value is a function of the key writes that value at every key. -/
theorem foldl_update_det {γ β : Type} (key : γ → ℕ) (g : γ → β) (val : ℕ → β) :
    ∀ (l : List γ), (∀ o ∈ l, g o = val (key o)) → ∀ (f : ℕ → β) (p : ℕ), p ∈ l.map key →
      (l.foldl (fun f o ↦ Function.update f (key o) (g o)) f) p = val p
  | [], _, _, _, hp => by simp at hp
  | o :: l, hl, f, p, hp => by
    rw [List.foldl_cons]
    by_cases hm : p ∈ l.map key
    · exact foldl_update_det key g val l (fun o' ho' ↦ hl o' (List.mem_cons_of_mem _ ho')) _ p hm
    · have hk : key o = p := (by simpa [hm] using hp : p = key o).symm
      rw [foldl_update_of_not_mem key g l _ p hm, ← hk, Function.update_self,
        hl o List.mem_cons_self]

/-! ## A slot's polynomial -/

/-- A slot's sums as one polynomial: word offset `k`'s lanes added, at `x^(64 k)`. -/
noncomputable def accPoly (row : ℕ → Ymm) : (ZMod 2)[X] :=
  ∑ k ∈ Finset.range 4, X ^ (64 * k) * toPoly (Ymm.sum (row k))

/-- A weight of three words on slice `s`, as a polynomial. -/
noncomputable def Wp (wk : ℕ → Ymm) (s : Fin 4) : (ZMod 2)[X] :=
  ∑ k ∈ Finset.range 3, X ^ (64 * k) * toPoly (wk k s)

theorem accPoly_zero : accPoly (fun _ ↦ Ymm.zero) = 0 := by
  simp [accPoly, Ymm.sum_zero, toPoly_zero']

/-- The even and the odd products' lanes, added. -/
theorem toPoly_sum_pair (a b : Ymm) :
    toPoly (Ymm.sum (Ymm.clmul 0x00 a b)) + toPoly (Ymm.sum (Ymm.clmul 0x11 a b)) =
      ∑ s : Fin 4, toPoly (a s) * toPoly (b s) := by
  rw [← toPoly_xor', ← Ymm.sum_xor, Ymm.toPoly_sum_clmul_pair]

/-- The even and the odd products interleaved: each slice's product, its low word. -/
theorem unpacklo_clmul (a b : Ymm) (s : Fin 4) :
    Ymm.unpacklo (Ymm.clmul 0x00 a b) (Ymm.clmul 0x11 a b) s = lo (BitVec.clmul (a s) (b s)) := by
  fin_cases s <;> rfl

/-! ## The cofactors -/

/-- **A cofactor's four words are the cofactor as a polynomial**, on each slice. -/
theorem cofactor_poly (a : Ymm) (wa : ℕ → Ymm) (b : Ymm) (wb : ℕ → Ymm) (s : Fin 4) :
    ∑ n ∈ Finset.range 4, X ^ (64 * n) * toPoly (cofactor a wa b wb n s) =
      toPoly (a s) * Wp wa s + toPoly (b s) * Wp wb s := by
  let P := fun k ↦ BitVec.clmul (a s) (wa k s) ^^^ BitVec.clmul (b s) (wb k s)
  have hlow : ∀ k, Ymm.unpacklo ((Ymm.clmul 0x00 a (wa k)).xor (Ymm.clmul 0x00 b (wb k)))
      ((Ymm.clmul 0x11 a (wa k)).xor (Ymm.clmul 0x11 b (wb k))) s = lo (P k) := by
    intro k; fin_cases s <;> simp [P, Ymm.unpacklo, Ymm.clmul_00, Ymm.clmul_11, Ymm.ofLanes, lo_xor]
  have hhigh : ∀ k, Ymm.unpacklo (Ymm.high ((Ymm.clmul 0x00 a (wa k)).xor
      (Ymm.clmul 0x00 b (wb k)))) (Ymm.high ((Ymm.clmul 0x11 a (wa k)).xor
      (Ymm.clmul 0x11 b (wb k)))) s = hi (P k) := by
    intro k
    fin_cases s <;> simp [P, Ymm.unpacklo, Ymm.high, Ymm.clmul_00, Ymm.clmul_11, Ymm.ofLanes, hi_xor]
  have hP : ∀ k, toPoly (lo (P k)) + X ^ 64 * toPoly (hi (P k)) =
      toPoly (a s) * toPoly (wa k s) + toPoly (b s) * toPoly (wb k s) := by
    intro k; rw [← toPoly_lo_hi, toPoly_xor', toPoly_clmul, toPoly_clmul]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cofactor, Wp]
  simp only [show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 0 by omega,
    show (2 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, ite_true,
    ite_false, Ymm.xor_apply, hlow, hhigh, toPoly_xor']
  linear_combination hP 0 + X ^ 64 * hP 1 + X ^ 128 * hP 2

/-- **The extension of a cofactor is the cofactor of the extensions**: on slice `s` at output `i`,
as polynomials. -/
theorem cofactor_ext (a b : ℕ → Ymm) (wa wb : ℕ → Ymm) (i : ℕ) (s : Fin 4) :
    ∑ k ∈ Finset.range 4, X ^ (64 * k) *
        toPoly (extendAt (· ^^^ ·) (fun q ↦ cofactor (a q) wa (b q) wb k s) i) =
      toPoly (extendAt (· ^^^ ·) (fun q ↦ a q s) i) * Wp wa s +
        toPoly (extendAt (· ^^^ ·) (fun q ↦ b q s) i) * Wp wb s := by
  simp only [toPoly_extendAt, ← extendAt_mul_left]
  rw [← extendAt_sum]
  simp only [cofactor_poly]
  rw [extendAt_add, extendAt_mul, extendAt_mul]

/-- `extendAt` reads a group's first sixteen values only. -/
theorem extendAt_congr {α : Type} {op : α → α → α} {v v' : ℕ → α} (h : ∀ q < 16, v q = v' q)
    (i : ℕ) : extendAt op v i = extendAt op v' i := by
  have hwv : ∀ k l, l < 4 → wv op v k l = wv op v' k l := by
    intro k l hl
    unfold wv
    split_ifs with h1
    · exact h _ (by omega)
    all_goals simp only [h _ (show 4 * 0 + l < 16 by omega), h _ (show 4 * 1 + l < 16 by omega),
      h _ (show 4 * 2 + l < 16 by omega), h _ (show 4 * 3 + l < 16 by omega)]
  have hlow : ∀ k l, wlow op v k l = wlow op v' k l := by
    intro k l; unfold wlow; simp only [hwv k 0 (by omega), hwv k 1 (by omega), hwv k 2 (by omega),
      hwv k 3 (by omega)]
  unfold extendAt
  split_ifs
  · exact hwv _ _ (by omega)
  · exact hlow _ _
  · rw [hlow, hlow]

/-! ## `run_group` -/

/-- The first pass's update of a slot's row at output `o`. -/
def firstRow (w : ℕ → ℕ → Ymm) (o : ℕ × (ℕ → Ymm)) (row : ℕ → Ymm) : ℕ → Ymm :=
  let products := Ymm.unpacklo (Ymm.clmul 0x00 (o.2 0) (o.2 1)) (Ymm.clmul 0x11 (o.2 0) (o.2 1))
  fun k ↦ if k < 3 then ((row k).xor (Ymm.clmul 0x00 products (w 4 k))).xor
      (Ymm.clmul 0x11 products (w 4 k))
    else row k

/-- The second pass's update of a slot's row at word `k` and output `o`. -/
def secondRow (k : ℕ) (factors : ℕ → Ymm × Ymm) (o : ℕ × (ℕ → Ymm)) (row : ℕ → Ymm) :
    ℕ → Ymm :=
  Function.update row k <|
    ((row k).xor ((Ymm.clmul 0x00 (factors o.1).1 (o.2 0)).xor
      (Ymm.clmul 0x11 (factors o.1).1 (o.2 0)))).xor
      ((Ymm.clmul 0x00 (factors o.1).2 (o.2 1)).xor (Ymm.clmul 0x11 (factors o.1).2 (o.2 1)))

theorem foldl_firstOutput (half : ℕ) (w : ℕ → ℕ → Ymm) :
    ∀ (l : List (ℕ × (ℕ → Ymm))) (acc : ℕ → ℕ → Ymm) (factors : ℕ → Ymm × Ymm),
      l.foldl (SkipBlock.firstOutput half w) (acc, factors) =
        (l.foldl (fun acc o ↦ Function.update acc (slot half o.1)
            (firstRow w o (acc (slot half o.1)))) acc,
          l.foldl (fun (f : ℕ → Ymm × Ymm) o ↦ Function.update f o.1 (o.2 2, o.2 3)) factors)
  | [], _, _ => rfl
  | o :: l, acc, factors => by
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons]
    exact foldl_firstOutput half w l _ _

theorem secondOutput_eq (half k : ℕ) (factors : ℕ → Ymm × Ymm) :
    SkipBlock.secondOutput half k factors = fun acc o ↦
      Function.update acc (slot half o.1) (secondRow k factors o (acc (slot half o.1))) := rfl

theorem accPoly_firstRow (w : ℕ → ℕ → Ymm) (o : ℕ × (ℕ → Ymm)) (row : ℕ → Ymm) :
    accPoly (firstRow w o row) = accPoly row +
      ∑ s : Fin 4, toPoly (lo (BitVec.clmul (o.2 0 s) (o.2 1 s))) * Wp (w 4) s := by
  have hk : ∀ k, toPoly (Ymm.sum (((row k).xor (Ymm.clmul 0x00
      (Ymm.unpacklo (Ymm.clmul 0x00 (o.2 0) (o.2 1)) (Ymm.clmul 0x11 (o.2 0) (o.2 1))) (w 4 k))).xor
      (Ymm.clmul 0x11 (Ymm.unpacklo (Ymm.clmul 0x00 (o.2 0) (o.2 1))
        (Ymm.clmul 0x11 (o.2 0) (o.2 1))) (w 4 k)))) =
      toPoly (Ymm.sum (row k)) +
        ∑ s : Fin 4, toPoly (lo (BitVec.clmul (o.2 0 s) (o.2 1 s))) * toPoly (w 4 k s) := by
    intro k
    rw [Ymm.sum_xor, Ymm.sum_xor, toPoly_xor', toPoly_xor', add_assoc, toPoly_sum_pair]
    simp only [unpacklo_clmul]
  simp only [accPoly, firstRow, Wp, Finset.sum_range_succ, Finset.sum_range_zero,
    show (0 : ℕ) < 3 by omega, show (1 : ℕ) < 3 by omega, show (2 : ℕ) < 3 by omega,
    show ¬ (3 : ℕ) < 3 by omega, ite_true, ite_false, hk]
  simp only [Fin.sum_univ_four]
  ring

theorem accPoly_secondRow {k : ℕ} (hk : k < 4) (factors : ℕ → Ymm × Ymm) (o : ℕ × (ℕ → Ymm))
    (row : ℕ → Ymm) :
    accPoly (secondRow k factors o row) = accPoly row + X ^ (64 * k) *
      ∑ s : Fin 4, (toPoly ((factors o.1).1 s) * toPoly (o.2 0 s) +
        toPoly ((factors o.1).2 s) * toPoly (o.2 1 s)) := by
  have hrow : toPoly (Ymm.sum (((row k).xor ((Ymm.clmul 0x00 (factors o.1).1 (o.2 0)).xor
      (Ymm.clmul 0x11 (factors o.1).1 (o.2 0)))).xor
      ((Ymm.clmul 0x00 (factors o.1).2 (o.2 1)).xor (Ymm.clmul 0x11 (factors o.1).2 (o.2 1))))) =
      toPoly (Ymm.sum (row k)) + ∑ s : Fin 4, (toPoly ((factors o.1).1 s) * toPoly (o.2 0 s) +
        toPoly ((factors o.1).2 s) * toPoly (o.2 1 s)) := by
    rw [Ymm.sum_xor, Ymm.sum_xor, toPoly_xor', toPoly_xor', Ymm.toPoly_sum_clmul_pair,
      Ymm.toPoly_sum_clmul_pair, Finset.sum_add_distrib, add_assoc]
  have hsplit : ∀ f : ℕ → (ZMod 2)[X], ∑ k' ∈ Finset.range 4, f k' =
      f k + ∑ k' ∈ (Finset.range 4).erase k, f k' := fun f ↦
    (Finset.add_sum_erase _ _ (Finset.mem_range.2 hk)).symm
  rw [accPoly, accPoly, hsplit, hsplit (fun k' ↦ X ^ (64 * k') * toPoly (Ymm.sum (row k')))]
  rw [Finset.sum_congr rfl fun k' hk' ↦ by
    rw [secondRow, Function.update_of_ne (Finset.ne_of_mem_erase hk')]]
  rw [secondRow, Function.update_self, hrow]
  ring

/-- **What a group adds at output `i`**, per slice: `w[4]·e[0]·e[1]` (the product cut to a word)
`+ e[2]·(w[0]·e[1] + w[1]·e[3]) + e[4]·(w[2]·e[3] + w[3]·e[0])`, `e[x]` the extension of position
`x`'s packs `P x (16·half + q)` at `i`. -/
noncomputable def contrib (P : ℕ → ℕ → ℕ → BitVec 64) (half : ℕ) (w : ℕ → ℕ → Ymm) (i : ℕ) :
    (ZMod 2)[X] :=
  ∑ s : Fin 4,
    let E := fun x ↦ extendAt (· ^^^ ·) (fun q ↦ P x (16 * half + q) s) i
    toPoly (lo (BitVec.clmul (E 0) (E 1))) * Wp (w 4) s +
      toPoly (E 2) * (toPoly (E 1) * Wp (w 0) s + toPoly (E 3) * Wp (w 1) s) +
      toPoly (E 4) * (toPoly (E 3) * Wp (w 2) s + toPoly (E 0) * Wp (w 3) s)

/-- The cofactors after `run_group`'s first loop. -/
theorem foldl_cofactors {n : ℕ} (vals : ℕ → ℕ → ℕ → Ymm) (init : ℕ → ℕ → ℕ → Ymm) {c k q : ℕ}
    (hc : c < 2) (hk : k < 4) (hq : q < n) :
    ((List.range n).foldl (fun cof q ↦ fun c k q' ↦
      if c < 2 ∧ k < 4 ∧ q' = q then vals q c k else cof c k q') init) c k q = vals q c k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases h : q = n
    · simp [h, hc, hk]
    · simp only [h, and_false, ite_false]; exact ih (by omega)

/-- **`run_group` adds `contrib` at the slot of each output of the group.** -/
theorem runGroup_accPoly (sb : SkipBlock) (half : ℕ) (w : ℕ → ℕ → Ymm) (p : ℕ) :
    accPoly ((sb.runGroup half w).acc p) = accPoly (sb.acc p) +
      ∑ i ∈ Finset.range 65, if slot half i = p then contrib sb.packs half w i else 0 := by
  -- The group's registers and their extensions.
  set e : ℕ → ℕ → Ymm := fun x q s ↦ sb.packs x (16 * half + q) s with he
  set E : ℕ → ℕ → Ymm := fun x i s ↦ extendAt (· ^^^ ·) (fun q ↦ e x q s) i with hE
  set v1 : ℕ → ℕ → Ymm := fun f ↦ e ([0, 1, 2, 4].getD f 0) with hv1
  set L1 := extendGroup v1 with hL1
  -- The cofactors.
  set vals : ℕ → ℕ → ℕ → Ymm := fun q c ↦
    if c = 0 then cofactor (e 1 q) (w 0) (e 3 q) (w 1) else cofactor (e 3 q) (w 2) (e 0 q) (w 3)
    with hvals
  set cofs := (List.range 16).foldl (fun cof q ↦ fun c k q' ↦
      if c < 2 ∧ k < 4 ∧ q' = q then vals q c k else cof c k q') sb.cofactors with hcofs
  -- The first pass.
  set st := L1.foldl (SkipBlock.firstOutput half w) (sb.acc, sb.factors) with hst
  have hacc : (sb.runGroup half w).acc = (List.range 4).foldl (fun acc k ↦
      (extendGroup fun c ↦ cofs c k).foldl (SkipBlock.secondOutput half k st.2) acc) st.1 := rfl
  rw [foldl_firstOutput] at hst
  have hfac : ∀ i < 65, st.2 i = (E 2 i, E 4 i) := by
    intro i hi
    rw [hst]
    refine foldl_update_det Prod.fst (fun o : ℕ × (ℕ → Ymm) ↦ (o.2 2, o.2 3))
      (fun i ↦ (E 2 i, E 4 i)) L1
      (fun o ho ↦ ?_) _ i ?_
    · obtain ⟨_, hval⟩ := mem_extendGroup ho
      ext s <;> simp [hval, hE, hv1]
    · rw [hL1, extendGroup_fst, extendIndices_perm.mem_iff]; exact List.mem_range.2 hi
  -- The first pass's sum.
  have h1 : accPoly (st.1 p) = accPoly (sb.acc p) + ∑ i ∈ Finset.range 65,
      if slot half i = p then
        ∑ s : Fin 4, toPoly (lo (BitVec.clmul (E 0 i s) (E 1 i s))) * Wp (w 4) s
      else 0 := by
    rw [hst, foldl_update_sum accPoly (fun o ↦ slot half o.1) (firstRow w) _
      (accPoly_firstRow w)]
    refine congrArg (accPoly (sb.acc p) + ·) ?_
    refine sum_extendGroup v1 _ _ fun o ho ↦ ?_
    obtain ⟨_, hval⟩ := mem_extendGroup ho
    simp only [hval, hE, hv1]
    rfl
  -- The second pass's sums.
  have h2 : ∀ k < 4, ∀ acc : ℕ → ℕ → Ymm, accPoly
      (((extendGroup fun c ↦ cofs c k).foldl (SkipBlock.secondOutput half k st.2) acc) p) =
      accPoly (acc p) + ∑ i ∈ Finset.range 65, if slot half i = p then X ^ (64 * k) *
        ∑ s : Fin 4, (toPoly (E 2 i s) * toPoly (extendAt (· ^^^ ·)
            (fun q ↦ vals q 0 k s) i) +
          toPoly (E 4 i s) * toPoly (extendAt (· ^^^ ·) (fun q ↦ vals q 1 k s) i))
        else 0 := by
    intro k hk acc
    rw [secondOutput_eq, foldl_update_sum accPoly (fun o ↦ slot half o.1) (secondRow k st.2) _
      (accPoly_secondRow hk st.2)]
    refine congrArg (accPoly (acc p) + ·) ?_
    refine sum_extendGroup _ _ _ fun o ho ↦ ?_
    obtain ⟨hi, hval⟩ := mem_extendGroup ho
    have hc : ∀ c < 2, ∀ s : Fin 4, extendAt (· ^^^ ·) (fun q ↦ cofs c k q s) o.1 =
        extendAt (· ^^^ ·) (fun q ↦ vals q c k s) o.1 := fun c hc s ↦
      extendAt_congr (fun q hq ↦ by rw [hcofs, foldl_cofactors vals sb.cofactors hc hk hq]) o.1
    simp only [hval, hfac o.1 hi, hc 0 (by omega), hc 1 (by omega)]
  have h3 := (foldl_range_sum (fun acc : ℕ → ℕ → Ymm ↦ accPoly (acc p)) _ (fun _ ↦ True) _ 4
    (fun acc k hk _ ↦ ⟨trivial, h2 k hk acc⟩) 4 le_rfl st.1 trivial).2
  rw [hacc, h3, h1, add_assoc, Finset.sum_comm, ← Finset.sum_add_distrib]
  refine congrArg (accPoly (sb.acc p) + ·) ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hp
  swap
  · simp
  -- The cofactors' words, extended, are the cofactors of the extensions.
  have h0 : ∀ s : Fin 4, ∑ k ∈ Finset.range 4, X ^ (64 * k) *
      toPoly (extendAt (· ^^^ ·) (fun q ↦ vals q 0 k s) i) =
      toPoly (E 1 i s) * Wp (w 0) s + toPoly (E 3 i s) * Wp (w 1) s := fun s ↦ by
    simp only [hvals, ite_true]; exact cofactor_ext (e 1) (e 3) (w 0) (w 1) i s
  have h1' : ∀ s : Fin 4, ∑ k ∈ Finset.range 4, X ^ (64 * k) *
      toPoly (extendAt (· ^^^ ·) (fun q ↦ vals q 1 k s) i) =
      toPoly (E 3 i s) * Wp (w 2) s + toPoly (E 0 i s) * Wp (w 3) s := fun s ↦ by
    simp only [hvals, one_ne_zero, ite_false]; exact cofactor_ext (e 3) (e 0) (w 2) (w 3) i s
  have hswap : ∑ k ∈ Finset.range 4, X ^ (64 * k) * ∑ s : Fin 4,
      (toPoly (E 2 i s) * toPoly (extendAt (· ^^^ ·) (fun q ↦ vals q 0 k s) i) +
        toPoly (E 4 i s) * toPoly (extendAt (· ^^^ ·) (fun q ↦ vals q 1 k s) i)) =
      ∑ s : Fin 4, (toPoly (E 2 i s) *
          (toPoly (E 1 i s) * Wp (w 0) s + toPoly (E 3 i s) * Wp (w 1) s) +
        toPoly (E 4 i s) * (toPoly (E 3 i s) * Wp (w 2) s + toPoly (E 0 i s) * Wp (w 3) s)) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← h0 s, ← h1' s, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hswap, ← Finset.sum_add_distrib, contrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [hE, he]
  ring

end

end ProverAsm.Model.KeccakGkr.Clmul
