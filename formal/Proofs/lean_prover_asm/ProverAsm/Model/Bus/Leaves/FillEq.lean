module

public import ProverAsm.Model.Bus.Leaves.Terms

/-!
# What `fill` and the products write

Each buffer operation of the model, slot by slot, as a map over the slot's old content (so the
size is kept and a slot past the end stays absent): `fillOnes`, `writeAt`, the loops of `set!`
(`getElem?_foldl_set`), `fill_lanes` (`getElem?_fillLanes`) and `fill` (`getElem?_fill`): slot
`p` of a block's chunk from row `z0` is the block's leaf at row `z0 + p` (its formula at index
`g^(z0 + p)`, `LeafBlock.val`) on a real row, added onto the old content for an `onto` block, and
`1` on a padding row. `productsInto` and `paddedProducts` write the products of four.
-/

@[expose] public section

namespace ProverAsm.Model.Bus.Leaves

open LeanVM.Parameters

/-- A block's formula at row `z`, its index column `g^z`. -/
def LeafBlock.val (cols : Array (Array K)) (lb : LeafBlock) (z : Nat) : E := lb.leaf z cols (g ^ z)

theorem getElem!_eq_getD {α : Type} [Inhabited α] (a : Array α) (p : Nat) :
    a[p]! = a[p]?.getD default := by
  simp [getElem!_def]; split <;> simp_all

theorem getElem?_set! {α : Type} (a : Array α) (i p : Nat) (v : α) :
    (a.set! i v)[p]? = a[p]?.map fun x ↦ if i = p then v else x := by
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  by_cases h : i = p
  · subst h; by_cases hs : i < a.size <;> simp [hs]
  · simp [h]

theorem getElem?_fillOnes (a : Array (Option E)) (fr stop p : Nat) :
    (fillOnes a fr stop)[p]? = a[p]?.map fun x ↦ if fr ≤ p ∧ p < stop then some 1 else x := by
  unfold fillOnes
  rw [Array.getElem?_ofFn]
  by_cases hp : p < a.size <;> simp [hp]

theorem size_fillOnes (a : Array (Option E)) (fr stop : Nat) : (fillOnes a fr stop).size = a.size := by
  simp [fillOnes]

theorem getElem?_writeAt (d : Array (Option E)) (pos : Nat) (src : Array (Option E)) (p : Nat) :
    (writeAt d pos src)[p]? =
      d[p]?.map fun x ↦ if pos ≤ p ∧ p < pos + src.size then src[p - pos]! else x := by
  unfold writeAt
  rw [Array.getElem?_ofFn]
  by_cases hp : p < d.size <;> simp [hp]

theorem size_writeAt (d : Array (Option E)) (pos : Nat) (src : Array (Option E)) :
    (writeAt d pos src).size = d.size := by
  simp [writeAt]

/-- A loop whose step `j` rewrites the array and steps a state: the arrays' loop at the states
`next^[j] x0`. -/
theorem foldl_state {α σ : Type} (F : Nat → σ → α → α) (next : σ → σ)
    (f : α × σ → Nat → α × σ) (hf : ∀ st j, f st j = (F j st.2 st.1, next st.2)) :
    ∀ (n : Nat) (a : α) (x0 : σ), (List.range n).foldl f (a, x0) =
      ((List.range n).foldl (fun a j ↦ F j (next^[j] x0) a) a, next^[n] x0)
  | 0, _, _ => rfl
  | n + 1, a, x0 => by
    rw [List.range_succ, List.foldl_append, List.foldl_append, foldl_state F next f hf n a x0]
    simp only [List.foldl_cons, List.foldl_nil, hf, Function.iterate_succ_apply']

/-- **A loop of `set!`**: slot `b + j` set from its old content by `h j`. -/
theorem getElem?_foldl_set {α : Type} [Inhabited α] (b : Nat) (h : Nat → α → α) :
    ∀ (n : Nat) (a : Array α) (p : Nat),
      ((List.range n).foldl (fun a j ↦ a.set! (b + j) (h j a[b + j]!)) a)[p]? =
        a[p]?.map fun x ↦ if b ≤ p ∧ p < b + n then h (p - b) x else x
  | 0, a, p => by
    cases h' : a[p]? with
    | none => simp [h']
    | some x =>
      simp only [List.range_zero, List.foldl_nil, h', Option.map_some, Option.some.injEq]
      split <;> first | rfl | omega
  | n + 1, a, p => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, getElem?_set!,
      getElem?_foldl_set b h n a p]
    have hold : ((List.range n).foldl (fun a j ↦ a.set! (b + j) (h j a[b + j]!)) a)[b + n]! =
        a[b + n]! := by
      rw [getElem!_eq_getD, getElem!_eq_getD, getElem?_foldl_set b h n a]
      cases a[b + n]? <;> simp
    rw [hold]
    cases hp : a[p]? with
    | none => simp
    | some x =>
      simp only [Option.map_some]
      by_cases e : b + n = p
      · subst e
        rw [getElem!_eq_getD, hp]
        simp
      · simp only [e, ↓reduceIte, Option.some.injEq]
        by_cases hb : b ≤ p ∧ p < b + n
        · simp [hb, show b ≤ p ∧ p < b + (n + 1) by omega]
        · simp only [hb, ↓reduceIte, show ¬ (b ≤ p ∧ p < b + (n + 1)) by omega]

theorem iterate_mul_pow {M : Type} [Monoid M] (c : M) : ∀ (j : Nat) (x : M),
    (fun y ↦ y * c)^[j] x = x * c ^ j
  | 0, x => by simp
  | j + 1, x => by rw [Function.iterate_succ_apply', iterate_mul_pow c j x, pow_succ, mul_assoc]

theorem iterate_map_mul (c : K) : ∀ (j : Nat) (x : Array K),
    (fun y : Array K ↦ y.map (· * c))^[j] x = x.map (· * c ^ j)
  | 0, x => by simp
  | j + 1, x => by
    rw [Function.iterate_succ_apply', iterate_map_mul c j x, Array.map_map]
    exact congrArg (fun f ↦ Array.map f x)
      (funext fun y ↦ by simp only [Function.comp_apply, pow_succ, mul_assoc])

namespace LeafBlock

variable (cols : Array (Array K)) (lb : LeafBlock)

/-- The update `fill` makes to a real row's slot, holding `x`. -/
def upd (z : Nat) (x : Option E) : Option E :=
  if lb.onto then x.map (· + lb.val cols z) else some (lb.val cols z)

theorem laneSlot_eq (z : Nat) (x : Option E) : lb.laneSlot (lb.val cols z) x = lb.upd cols z x := by
  unfold laneSlot upd
  split
  · congr 1; funext y; exact add_comm _ _
  · rfl

theorem getElem?_laneStep (z0 k : Nat) (a : Array (Option E)) (idx : Array K) (p : Nat) :
    (lb.laneStep cols z0 (a, idx) k).1[p]? = a[p]?.map fun x ↦
      if lanesN * k ≤ p ∧ p < lanesN * k + lanesN then
        lb.laneSlot (lb.laneLeaves cols (z0 + lanesN * k) idx)[p - lanesN * k]! x
      else x :=
  getElem?_foldl_set (lanesN * k)
    (fun i x ↦ lb.laneSlot (lb.laneLeaves cols (z0 + lanesN * k) idx)[i]! x) lanesN a p

/-- Lane `i` of step `k`, at the index column the loop holds then, is row `z0 + 4k + i`'s leaf. -/
theorem laneLeaves_getElem (z0 k i : Nat) (hi : i < lanesN) :
    (lb.laneLeaves cols (z0 + lanesN * k)
      ((Array.ofFn (n := lanesN) fun i ↦ g ^ (z0 + i.1)).map (· * (g ^ lanesN) ^ k)))[i]! =
      lb.val cols (z0 + lanesN * k + i) := by
  rw [getElem!_pos _ _ (by simp [laneLeaves]; exact hi)]
  simp only [laneLeaves, Array.getElem_ofFn]
  rw [getElem!_pos _ _ (by simp; exact hi)]
  simp only [Array.getElem_map, Array.getElem_ofFn, LeafBlock.val, LeafBlock.leaf]
  rw [← pow_mul, ← pow_add, add_comm (termsSum _ _ _ _)]
  congr 3
  omega

/-- **`fill_lanes`** writes the leaves of the first `4 * (real / 4)` rows. -/
theorem getElem?_fillLanes (z0 : Nat) (out : Array (Option E)) (real p : Nat) :
    (lb.fillLanes z0 cols out real)[p]? =
      out[p]?.map fun x ↦ if p < lanesN * (real / lanesN) then lb.upd cols (z0 + p) x else x := by
  unfold fillLanes
  rw [foldl_state (fun k idx a ↦ (lb.laneStep cols z0 (a, idx) k).1)
    (fun y : Array K ↦ y.map (· * g ^ lanesN)) (lb.laneStep cols z0) (fun _ _ ↦ rfl)]
  simp only [iterate_map_mul]
  generalize real / lanesN = m
  induction m generalizing p with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, getElem?_laneStep, ih]
    cases out[p]? with
    | none => simp
    | some x =>
      simp only [Option.map_some, Option.some.injEq]
      simp only [lanesN]
      split_ifs <;> (try omega) <;> (try with_reducible rfl)
      rw [laneLeaves_getElem _ _ _ _ _ (by simp only [lanesN]; omega),
        show z0 + 4 * m + (p - 4 * m) = z0 + p by omega, laneSlot_eq]

theorem getElem?_rows (z0 done n : Nat) (x0 : K) (a : Array (Option E)) (p : Nat) :
    ((List.range n).foldl (fun a j ↦ (lb.rowStep cols z0 done (a, x0 * g ^ j) j).1) a)[p]? =
      a[p]?.map fun x ↦ if done ≤ p ∧ p < done + n then
        lb.rowSlot (lb.leaf (z0 + (done + (p - done))) cols (x0 * g ^ (p - done))) x else x := by
  unfold rowStep
  exact getElem?_foldl_set done (fun j x ↦ lb.rowSlot (lb.leaf (z0 + (done + j)) cols (x0 * g ^ j)) x)
    n a p

/-- **`fill`**: slot `p` the leaf of row `z0 + p` on a real row (onto the old content for an
`onto` block), `1` on a padding row. -/
theorem getElem?_fill (z0 : Nat) (out : Array (Option E)) (p : Nat) :
    (lb.fill z0 out cols)[p]? =
      out[p]?.map fun x ↦ if z0 + p < lb.rows then lb.upd cols (z0 + p) x else some 1 := by
  unfold fill
  dsimp only
  rw [foldl_state (fun j (idx : K) a ↦
      (lb.rowStep cols z0 (lanesN * (min (lb.rows - z0) out.size / lanesN)) (a, idx) j).1) (· * g)
    (lb.rowStep cols z0 (lanesN * (min (lb.rows - z0) out.size / lanesN))) (fun _ _ ↦ rfl)]
  simp only [iterate_mul_pow]
  rw [getElem?_rows, getElem?_fillLanes, getElem?_fillOnes]
  by_cases hp : p < out.size
  · rw [Array.getElem?_eq_getElem hp]
    simp only [Option.map_some, Option.some.injEq]
    generalize hr : min (lb.rows - z0) out.size = real
    have hd : lanesN * (real / lanesN) ≤ real := Nat.mul_div_le real lanesN
    split_ifs <;> (try omega) <;> (try with_reducible rfl)
    rw [← pow_add, show z0 + lanesN * (real / lanesN) + (p - lanesN * (real / lanesN)) = z0 + p by omega,
      show z0 + (lanesN * (real / lanesN) + (p - lanesN * (real / lanesN))) = z0 + p by omega]
    unfold rowSlot upd LeafBlock.val
    with_reducible rfl
  · rw [Array.getElem?_eq_none (by omega)]
    simp

end LeafBlock

theorem extract_getElem! {α : Type} [Inhabited α] (a : Array α) (start m i : Nat) (hi : start + i < m) :
    (a.extract start m)[i]! = a[start + i]! := by
  rw [getElem!_eq_getD, getElem!_eq_getD, Array.getElem?_extract]
  by_cases h : start + i < a.size
  · simp only [show i < min m a.size - start by omega, ↓reduceIte]
  · rw [Array.getElem?_eq_none (by omega)]; split <;> rfl

theorem getElem?_productsInto (cur out : Array (Option E)) (r : Nat) :
    (productsInto cur out)[r]? = out[r]?.map fun x ↦
      if r < cur.size / 4 then prod4 cur[4 * r]! cur[4 * r + 1]! cur[4 * r + 2]! cur[4 * r + 3]!
      else x := by
  have := getElem?_foldl_set 0
    (fun r (_ : Option E) ↦ prod4 cur[4 * r]! cur[4 * r + 1]! cur[4 * r + 2]! cur[4 * r + 3]!)
    (cur.size / 4) out r
  simp only [Nat.zero_add, Nat.zero_le, true_and, Nat.sub_zero] at this
  exact this

theorem size_productsInto (cur out : Array (Option E)) : (productsInto cur out).size = out.size := by
  unfold productsInto
  generalize cur.size / 4 = n
  induction n generalizing out with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Array.set!_eq_setIfInBounds,
      Array.size_setIfInBounds, ih]

/-- **`padded_products`**: the products of the whole four-tuples, then the incomplete one's. -/
theorem getElem?_paddedProducts (src dst : Array (Option E)) (r : Nat) :
    (paddedProducts src dst)[r]? = dst[r]?.map fun x ↦
      if r < src.size / 4 then prod4 src[4 * r]! src[4 * r + 1]! src[4 * r + 2]! src[4 * r + 3]!
      else if r = src.size / 4 then prodOpt (src.extract (4 * (src.size / 4)) src.size).toList
      else x := by
  unfold paddedProducts
  dsimp only
  have hsz : (src.extract 0 (4 * (src.size / 4))).size / 4 = src.size / 4 := by
    simp only [Array.size_extract]; omega
  have hget : ∀ j, j < 4 → r < src.size / 4 →
      (src.extract 0 (4 * (src.size / 4)))[4 * r + j]! = src[4 * r + j]! := fun j hj hr ↦ by
    rw [extract_getElem! _ _ _ _ (by omega), Nat.zero_add]
  split
  · rename_i hlt
    rw [getElem?_set!, getElem?_productsInto, hsz]
    cases dst[r]? with
    | none => simp
    | some x =>
      simp only [Option.map_some, Option.some.injEq]
      by_cases hr : r < src.size / 4
      · simp only [show ¬ src.size / 4 = r by omega, hr, ↓reduceIte]
        have h0 := hget 0 (by omega) hr
        simp only [Nat.add_zero] at h0
        rw [h0, hget 1 (by omega) hr, hget 2 (by omega) hr, hget 3 (by omega) hr]
      · simp only [hr, ↓reduceIte]
        by_cases he : src.size / 4 = r
        · simp [he]
        · simp [he, Ne.symm he]
  · rename_i hge
    rw [getElem?_productsInto, hsz]
    rw [size_productsInto] at hge
    cases h : dst[r]? with
    | none => simp
    | some x =>
      have : r < dst.size := by
        by_contra hc; rw [Array.getElem?_eq_none (by omega)] at h; exact absurd h (by simp)
      simp only [Option.map_some, Option.some.injEq]
      have hr : r < src.size / 4 := by omega
      simp only [hr, ↓reduceIte]
      have h0 := hget 0 (by omega) hr
      simp only [Nat.add_zero] at h0
      rw [h0, hget 1 (by omega) hr, hget 2 (by omega) hr, hget 3 (by omega) hr]

end ProverAsm.Model.Bus.Leaves

end
