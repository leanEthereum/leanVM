module

public import ProverAsm.Model.Merkle.Builder

/-!
# The nodes the builder's steps write

The facts about one step of `MerkleBuilder` that the completeness proof (`Complete.Stage`) builds
on: the steps change only the nodes and the units' counts (`climb_numLeaves` and the like), a climb
from written children writes every parent it computes and unwrites nothing (`climb_written`),
`hashLeaves` writes the block's leaves (`hashLeaves_written`), and `complete` counts only at the
levels it climbs to (`complete_units`). A climb node by node: `climbLevel_nodes` (each parent
`parentOf` its children) and `climb_succ` (a climb one level further).

`Written st j i`: node `i` of level `j` is written, the `MaybeUninit` the Rust may `assume_init`.
`Grows st st'`: `st'` keeps every node `st` wrote.
-/

@[expose] public section

namespace ProverAsm.Model.Merkle.Builder

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash

variable {π : KeccakState → KeccakState}

/-- Node `i` of level `j` is written. -/
def Written (st : Builder) (j i : Nat) : Prop := (st.nodes j i).isSome

/-- `st'` keeps every node `st` wrote. -/
def Grows (st st' : Builder) : Prop := ∀ j i, st.Written j i → st'.Written j i

theorem Grows.refl (st : Builder) : Grows st st := fun _ _ h ↦ h

theorem Grows.trans {a b c : Builder} (h1 : Grows a b) (h2 : Grows b c) : Grows a c :=
  fun j i h ↦ h2 j i (h1 j i h)

/-- A written node set keeps the store's written nodes and writes its own. -/
theorem setNode_written (st : Builder) (j q : Nat) (v : Digest256) :
    Grows st (st.setNode j q (some v)) ∧ (st.setNode j q (some v)).Written j q := by
  refine ⟨fun j' q' h ↦ ?_, by simp [Written, setNode]⟩
  simp only [Written, setNode] at h ⊢
  split <;> simp_all

/-! ## One level of a climb -/

variable (π) in
/-- One step of `climbLevel`'s loop: parent `first / 2 + t` of level `j + 1`. -/
def climbStep (j first : Nat) (st : Builder) (t : Nat) : Builder :=
  let q := first / 2 + t
  st.setNode (j + 1) q (do
    let l ← st.nodes j (2 * q)
    let r ← st.nodes j (2 * q + 1)
    pure (hashPair π l r))

theorem climbLevel_eq (st : Builder) (j first n : Nat) :
    st.climbLevel π j first n = (List.range (n / 2)).foldl (climbStep π j first) st := rfl

theorem climbLevel_with (st : Builder) (j first n : Nat) :
    st.climbLevel π j first n = { st with nodes := (st.climbLevel π j first n).nodes } := by
  rw [climbLevel_eq]
  generalize List.range (n / 2) = ts
  induction ts generalizing st with
  | nil => rfl
  | cons t ts ih => rw [List.foldl_cons, ih]; rfl

/-- A level climbed from written children: every parent written, nothing unwritten. -/
theorem climbLevel_written (st : Builder) (j first n : Nat)
    (hc : ∀ t < n / 2, st.Written j (2 * (first / 2 + t)) ∧ st.Written j (2 * (first / 2 + t) + 1)) :
    Grows st (st.climbLevel π j first n) ∧
      ∀ t < n / 2, (st.climbLevel π j first n).Written (j + 1) (first / 2 + t) := by
  rw [climbLevel_eq]
  -- The loop writes level `j + 1` only, so the children it reads stay the ones of `st`.
  have key : ∀ (ts : List Nat) (st' : Builder), (∀ t ∈ ts, t < n / 2) → st'.nodes j = st.nodes j →
      (ts.foldl (climbStep π j first) st').nodes j = st.nodes j ∧
        Grows st' (ts.foldl (climbStep π j first) st') ∧
        ∀ t ∈ ts, (ts.foldl (climbStep π j first) st').Written (j + 1) (first / 2 + t) := by
    intro ts
    induction ts with
    | nil => intro st' _ hj; exact ⟨hj, Grows.refl _, by simp⟩
    | cons t ts ih =>
      intro st' hts hj
      have ht := hc t (hts t (by simp))
      obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp ht.1
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp ht.2
      have hstep : climbStep π j first st' t = st'.setNode (j + 1) (first / 2 + t) (some (hashPair π l r)) := by
        simp only [climbStep, hj, hl, hr]; rfl
      have h1 := setNode_written st' (j + 1) (first / 2 + t) (hashPair π l r)
      have hj1 : (climbStep π j first st' t).nodes j = st.nodes j := by
        funext i; rw [hstep, ← hj]; simp [setNode]
      obtain ⟨hr1, hr2, hr3⟩ := ih _ (fun t' h' ↦ hts t' (by simp [h'])) hj1
      rw [List.foldl_cons]
      refine ⟨hr1, Grows.trans (hstep ▸ h1.1) hr2, ?_⟩
      intro t' ht'
      rcases List.mem_cons.mp ht' with rfl | ht'
      · exact hr2 _ _ (hstep ▸ h1.2)
      · exact hr3 t' ht'
  obtain ⟨-, h2, h3⟩ := key (List.range (n / 2)) st (by simp) rfl
  exact ⟨h2, fun t ht ↦ h3 t (by simpa using ht)⟩

/-! ## A climb -/

theorem climb_with : ∀ (st : Builder) (level first n height : Nat),
    st.climb π level first n height = { st with nodes := (st.climb π level first n height).nodes }
  | _, _, _, _, 0 => rfl
  | st, level, first, n, height + 1 => by
    have ih := climb_with (st.climbLevel π level first n) (level + 1) (first / 2) (n / 2) height
    have hl := climbLevel_with (π := π) st level first n
    show (st.climbLevel π level first n).climb π (level + 1) (first / 2) (n / 2) height =
      { st with nodes := ((st.climbLevel π level first n).climb π (level + 1) (first / 2) (n / 2) height).nodes }
    generalize (st.climbLevel π level first n).climb π (level + 1) (first / 2) (n / 2) height = r at ih ⊢
    calc r = { st.climbLevel π level first n with nodes := r.nodes } := ih
      _ = { st with nodes := r.nodes } := by rw [hl]

@[simp] theorem climb_numLeaves (st : Builder) (level first n height : Nat) :
    (st.climb π level first n height).numLeaves = st.numLeaves := by rw [climb_with]

@[simp] theorem climb_lanes (st : Builder) (level first n height : Nat) :
    (st.climb π level first n height).lanes = st.lanes := by rw [climb_with]

@[simp] theorem climb_cut (st : Builder) (level first n height : Nat) :
    (st.climb π level first n height).cut = st.cut := by rw [climb_with]

@[simp] theorem climb_leaves (st : Builder) (level first n height : Nat) :
    (st.climb π level first n height).leaves = st.leaves := by rw [climb_with]

@[simp] theorem climb_units (st : Builder) (level first n height : Nat) :
    (st.climb π level first n height).units = st.units := by rw [climb_with]

/-- **A climb from written nodes writes their subtree**: `n` written nodes of `level` from `first`,
both multiples of `2^height`, give written nodes `first / 2^d .. (first + n) / 2^d` of each level
`level + d` up to `height`, and nothing is unwritten. -/
theorem climb_written : ∀ (height level first n : Nat) (st : Builder),
    2 ^ height ∣ first → 2 ^ height ∣ n → (∀ i, first ≤ i → i < first + n → st.Written level i) →
    Grows st (st.climb π level first n height) ∧
      ∀ d ≤ height, ∀ i, first / 2 ^ d ≤ i → i < (first + n) / 2 ^ d →
        (st.climb π level first n height).Written (level + d) i
  | 0, level, first, n, st, _, _, hw => ⟨Grows.refl _, fun d hd i h1 h2 ↦ by
      obtain rfl : d = 0 := by omega
      simp only [Nat.pow_zero, Nat.div_one, Nat.add_zero] at h1 h2 ⊢
      exact hw i h1 h2⟩
  | height + 1, level, first, n, st, hf, hn, hw => by
    have h2 : 2 ∣ 2 ^ (height + 1) := ⟨2 ^ height, by rw [Nat.pow_succ, Nat.mul_comm]⟩
    obtain ⟨a, rfl⟩ : 2 ∣ first := Nat.dvd_trans h2 hf
    obtain ⟨b, rfl⟩ : 2 ∣ n := Nat.dvd_trans h2 hn
    have ha : 2 * a / 2 = a := by omega
    have hb : 2 * b / 2 = b := by omega
    have hl := climbLevel_written (π := π) st level (2 * a) (2 * b) (fun t ht ↦ by
      rw [ha]; rw [hb] at ht; exact ⟨hw _ (by omega) (by omega), hw _ (by omega) (by omega)⟩)
    rw [ha, hb] at hl
    have hf' : 2 ^ height ∣ a := by
      rw [Nat.pow_succ, Nat.mul_comm] at hf; exact Nat.dvd_of_mul_dvd_mul_left (by omega) hf
    have hn' : 2 ^ height ∣ b := by
      rw [Nat.pow_succ, Nat.mul_comm] at hn; exact Nat.dvd_of_mul_dvd_mul_left (by omega) hn
    have ih := climb_written height (level + 1) a b (st.climbLevel π level (2 * a) (2 * b)) hf' hn'
      (fun i h1 h2 ↦ by simpa [show a + (i - a) = i by omega] using hl.2 (i - a) (by omega))
    have hc : st.climb π level (2 * a) (2 * b) (height + 1) =
        (st.climbLevel π level (2 * a) (2 * b)).climb π (level + 1) a b height := by
      rw [climb, ha, hb]
    rw [hc]
    refine ⟨Grows.trans hl.1 ih.1, fun d hd i h1 h2 ↦ ?_⟩
    cases d with
    | zero =>
      simp only [Nat.pow_zero, Nat.div_one, Nat.add_zero] at h1 h2 ⊢
      exact ih.1 _ _ (hl.1 _ _ (hw i h1 h2))
    | succ d =>
      rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, ha] at h1
      rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.mul_add,
        show 2 * (a + b) / 2 = a + b by omega] at h2
      rw [show level + (d + 1) = level + 1 + d by omega]
      exact ih.2 d (by omega) i h1 h2

/-! ## The leaves -/

variable (π) in
/-- One step of `hashLeaves`' loop: leaf `first + i`. -/
def leafStep (first : Nat) (rows : List (List UInt8)) (st : Builder) (i : Nat) : Builder :=
  st.setNode 0 (first + i) (some (st.leaves.hash π (rows.getD i [])))

theorem hashLeaves_eq (st : Builder) (first : Nat) (rows : List (List UInt8)) :
    st.hashLeaves π first rows = (List.range rows.length).foldl (leafStep π first rows) st := rfl

theorem hashLeaves_with (st : Builder) (first : Nat) (rows : List (List UInt8)) :
    st.hashLeaves π first rows = { st with nodes := (st.hashLeaves π first rows).nodes } := by
  rw [hashLeaves_eq]
  generalize List.range rows.length = ts
  induction ts generalizing st with
  | nil => rfl
  | cons t ts ih => rw [List.foldl_cons, ih]; rfl

@[simp] theorem hashLeaves_numLeaves (st : Builder) (first : Nat) (rows : List (List UInt8)) :
    (st.hashLeaves π first rows).numLeaves = st.numLeaves := by rw [hashLeaves_with]

@[simp] theorem hashLeaves_lanes (st : Builder) (first : Nat) (rows : List (List UInt8)) :
    (st.hashLeaves π first rows).lanes = st.lanes := by rw [hashLeaves_with]

@[simp] theorem hashLeaves_cut (st : Builder) (first : Nat) (rows : List (List UInt8)) :
    (st.hashLeaves π first rows).cut = st.cut := by rw [hashLeaves_with]

@[simp] theorem hashLeaves_leaves (st : Builder) (first : Nat) (rows : List (List UInt8)) :
    (st.hashLeaves π first rows).leaves = st.leaves := by rw [hashLeaves_with]

@[simp] theorem hashLeaves_units (st : Builder) (first : Nat) (rows : List (List UInt8)) :
    (st.hashLeaves π first rows).units = st.units := by rw [hashLeaves_with]

/-- `hashLeaves` writes the block's leaves and unwrites nothing. -/
theorem hashLeaves_written (st : Builder) (first : Nat) (rows : List (List UInt8)) :
    Grows st (st.hashLeaves π first rows) ∧
      ∀ i, first ≤ i → i < first + rows.length → (st.hashLeaves π first rows).Written 0 i := by
  rw [hashLeaves_eq]
  have key : ∀ (ts : List Nat) (st' : Builder),
      Grows st' (ts.foldl (leafStep π first rows) st') ∧
        ∀ t ∈ ts, (ts.foldl (leafStep π first rows) st').Written 0 (first + t) := by
    intro ts
    induction ts with
    | nil => intro st'; exact ⟨Grows.refl _, by simp⟩
    | cons t ts ih =>
      intro st'
      have h1 := setNode_written st' 0 (first + t) (st'.leaves.hash π (rows.getD t []))
      obtain ⟨hr2, hr3⟩ := ih (leafStep π first rows st' t)
      rw [List.foldl_cons]
      refine ⟨Grows.trans h1.1 hr2, fun t' ht' ↦ ?_⟩
      rcases List.mem_cons.mp ht' with rfl | ht'
      · exact hr2 _ _ h1.2
      · exact hr3 t' ht'
  obtain ⟨h2, h3⟩ := key (List.range rows.length) st
  exact ⟨h2, fun i h1 hi ↦ by simpa [show first + (i - first) = i by omega] using h3 (i - first) (by simp; omega)⟩

/-! ## `complete` -/

/-- `log2 (max (n / lanes) 1)`: the levels `complete` climbs `n` nodes before they arrive at their
unit. -/
def climbHeight (lanes n : Nat) : Nat := Nat.log2 (max (n / lanes) 1)

theorem complete_with : ∀ (fuel : Nat) (st : Builder) (level first n : Nat),
    ∃ nodes units, complete π fuel st level first n = { st with nodes, units }
  | 0, st, _, _, _ => ⟨st.nodes, st.units, rfl⟩
  | fuel + 1, st, level, first, n => by
    unfold complete
    split
    · exact ⟨_, _, climb_with ..⟩
    · simp only
      split
      · obtain ⟨nd, us, h⟩ := complete_with fuel _ _ _ _
        rw [h, climb_with]
        exact ⟨nd, us, rfl⟩
      · rw [climb_with]
        exact ⟨_, _, rfl⟩

@[simp] theorem complete_numLeaves (fuel : Nat) (st : Builder) (level first n : Nat) :
    (complete π fuel st level first n).numLeaves = st.numLeaves := by
  obtain ⟨_, _, h⟩ := complete_with (π := π) fuel st level first n; rw [h]

@[simp] theorem complete_lanes (fuel : Nat) (st : Builder) (level first n : Nat) :
    (complete π fuel st level first n).lanes = st.lanes := by
  obtain ⟨_, _, h⟩ := complete_with (π := π) fuel st level first n; rw [h]

@[simp] theorem complete_cut (fuel : Nat) (st : Builder) (level first n : Nat) :
    (complete π fuel st level first n).cut = st.cut := by
  obtain ⟨_, _, h⟩ := complete_with (π := π) fuel st level first n; rw [h]

@[simp] theorem complete_leaves (fuel : Nat) (st : Builder) (level first n : Nat) :
    (complete π fuel st level first n).leaves = st.leaves := by
  obtain ⟨_, _, h⟩ := complete_with (π := π) fuel st level first n; rw [h]

/-- **`complete` counts only from the level its nodes arrive at**: no count of a level below
`level + climbHeight lanes n` changes, and none at all when `n` is the whole level. -/
theorem complete_units : ∀ (fuel : Nat) (st : Builder) (level first n j : Nat),
    (j < level + climbHeight st.lanes n ∨ n = st.width level) →
      (complete π fuel st level first n).units j = st.units j
  | 0, _, _, _, _, _, _ => rfl
  | fuel + 1, st, level, first, n, j, hj => by
    unfold complete
    split
    · simp
    · rename_i hw
      have hj' : j < level + climbHeight st.lanes n := hj.resolve_right hw
      have hne : ¬j = level + Nat.log2 (max (n / st.lanes) 1) := by
        simp only [climbHeight] at hj'; omega
      simp only
      split
      · rw [complete_units fuel _ _ _ _ j (Or.inl (by simp only [climbHeight] at hj' ⊢; omega))]
        funext u
        simp [hne]
      · funext u
        simp [hne]

/-! ## A climb, node by node -/

/-- A parent from its children: unwritten if either is. -/
def parentOf (π : KeccakState → KeccakState) (st : Builder) (j i : Nat) : Option Digest256 := do
  let l ← st.nodes j (2 * i)
  let r ← st.nodes j (2 * i + 1)
  pure (hashPair π l r)

/-- `climbLevel`'s loop writes level `j + 1` only. -/
theorem climbSteps_level (j first : Nat) :
    ∀ (ts : List Nat) (s : Builder), (ts.foldl (climbStep π j first) s).nodes j = s.nodes j
  | [], _ => rfl
  | t :: ts, s => by
    rw [List.foldl_cons, climbSteps_level j first ts]
    funext i
    simp only [climbStep, setNode]
    rw [ite_eq_right (by omega)]

/-- **One level of a climb, node by node**: the parents `first / 2 ..` of level `j + 1`, each the hash of
its children (unwritten if one is), every other node as it was. -/
theorem climbLevel_nodes (st : Builder) (j first n j' i : Nat) :
    (st.climbLevel π j first n).nodes j' i =
      if j' = j + 1 ∧ first / 2 ≤ i ∧ i < first / 2 + n / 2 then parentOf π st j i else st.nodes j' i := by
  rw [climbLevel_eq]
  suffices key : ∀ m, ((List.range m).foldl (climbStep π j first) st).nodes j' i =
      if j' = j + 1 ∧ first / 2 ≤ i ∧ i < first / 2 + m then parentOf π st j i else st.nodes j' i from key _
  intro m
  induction m with
  | zero => simp only [List.range_zero, List.foldl_nil]; split <;> first | rfl | omega
  | succ m ih =>
    have hj := climbSteps_level (π := π) j first (List.range m) st
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range m).foldl (climbStep π j first) st = s at ih hj
    simp only [climbStep, setNode]
    by_cases hq : j' = j + 1 ∧ i = first / 2 + m
    · obtain ⟨rfl, rfl⟩ := hq
      rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, by omega, by omega⟩]
      simp only [parentOf, hj]
    · rw [ite_eq_right hq, ih]
      split <;> split <;> first | rfl | omega

/-- **A climb one level further**: the level `level + t`'s nodes `first >>> t ..`, `n >>> t` of them. -/
theorem climb_succ : ∀ (t : Nat) (st : Builder) (level first n : Nat),
    st.climb π level first n (t + 1) =
      (st.climb π level first n t).climbLevel π (level + t) (first >>> t) (n >>> t)
  | 0, _, _, _, _ => rfl
  | t + 1, st, level, first, n => by
    show (st.climbLevel π level first n).climb π (level + 1) (first / 2) (n / 2) (t + 1) =
      ((st.climbLevel π level first n).climb π (level + 1) (first / 2) (n / 2) t).climbLevel π
        (level + (t + 1)) (first >>> (t + 1)) (n >>> (t + 1))
    rw [climb_succ t, show level + 1 + t = level + (t + 1) by omega, Nat.shiftRight_succ_inside,
      Nat.shiftRight_succ_inside, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]

end ProverAsm.Model.Merkle.Builder

end
