module

public import ProverAsm.Model.Ntt.Twiddles
public import ProverAsm.FieldE.F64
public import Bridge.ProverAsm.Statement.Commit.Layout

/-!
# What `standard(dim)` computes, as words

`AdditiveNttF64::standard(dim)` builds the table of `standard(dim)` (`NttAt`): the evaluations
`nttEvals dim` and the byte tables `nttTables dim`. The code computes them as 64-bit words:

- `basisW`: the basis, `1 << j` for `j < dim`;
- `rawW`: the rows of `generate_evals_from_subspace` before their scaling, row `i + 1` the
  products `v · (v + first)` (`mul64`) of row `i`'s entries past its first;
- `evW`: each row times its first entry's inverse (`inv64`);
- `spanW`, `tW`: per row, three tables of 256 subset sums (`xor`) of the row's entries past its first,
  eight at a time.

Through `kOf` these are the model's (`ProverAsm.Model.Ntt`: `rawRow`, `evalRows`) and the
specification's: `evW_eq` (`nttEvals`), `tW_eq` (`nttTable`).
-/

namespace ProverAsm.Commit.X64.Standard

open LeanVM.Parameters LeanVM.Prover ProverAsm.Model.Ntt ProverAsm.Statement.Commit ProverAsm.FieldE

@[expose] public section

/-! ## The code's words -/

/-- The basis, `1 << j` for `j < dim`. -/
def basisW (dim : Nat) : List (BitVec 64) := (List.range dim).map fun j ↦ 1#64 <<< j

/-- Row `i` before its scaling: row `0` the basis, row `i + 1` the products `v · (v + first)` of row
`i`'s entries `v` past its first `first`. -/
def rawW (dim : Nat) : Nat → List (BitVec 64)
  | 0 => basisW dim
  | i + 1 => (rawW dim i).tail.map fun v ↦ mul64 v (v ^^^ (rawW dim i).headD 0)

/-- Row `i`, each entry times its first entry's inverse. -/
def evW (dim i : Nat) : List (BitVec 64) := (rawW dim i).map fun v ↦ mul64 v (inv64 ((rawW dim i).headD 0))

/-- The evaluations, the rows end to end. -/
def evalsW (dim : Nat) : List (BitVec 64) := (List.range dim).flatMap (evW dim)

/-- `span_get`: the `xor` of the entries of `L` at the set bits of `x`, in order. -/
def spanW (L : List (BitVec 64)) (x : Nat) : BitVec 64 :=
  (List.range L.length).foldl (fun acc j ↦ if x.testBit j then acc ^^^ L.getD j 0 else acc) 0

/-- Part `t` of row `i`: its entries `1 + 8t ..`, at most eight. -/
def partW (dim i t : Nat) : List (BitVec 64) := (((evW dim i).drop 1).drop (8 * t)).take 8

/-- Row `i`'s three byte tables. -/
def tW (dim i : Nat) : List (BitVec 64) :=
  (List.range 3).flatMap fun t ↦ (List.range 256).map fun x ↦ spanW (partW dim i t) x

/-- The byte tables, row by row. -/
def tablesW (dim : Nat) : List (BitVec 64) := (List.range dim).flatMap (tW dim)

end

public section

/-! ## Lengths -/

theorem length_basisW (dim : Nat) : (basisW dim).length = dim := by simp [basisW]

theorem length_rawW (dim : Nat) : ∀ i, (rawW dim i).length = dim - i
  | 0 => by simp [rawW, length_basisW]
  | i + 1 => by simp [rawW, length_rawW dim i]; omega

theorem length_evW (dim i : Nat) : (evW dim i).length = dim - i := by simp [evW, length_rawW]

theorem length_tW (dim i : Nat) : (tW dim i).length = 768 := by simp [tW, List.length_flatMap]

/-! ## Through `kOf` -/

theorem kOf_mul64_comm (a b : BitVec 64) : mul64 a b = mul64 b a :=
  kOf_injective' (by rw [kOf_mul64, kOf_mul64, mul_comm])
where
  kOf_injective' {a b : BitVec 64} (h : kOf a = kOf b) : a = b := by
    have := congrArg (fun k : K ↦ k.lane.toBitVec) h
    simpa [kOf] using this

theorem kOf_shiftLeft_one (j : Nat) : kOf (1#64 <<< j) = K.ofBits (2 ^ j) := by
  show K.ofLane (UInt64.ofBitVec (1#64 <<< j)) = K.ofLane (UInt64.ofNat (2 ^ j))
  congr 1
  apply UInt64.toBitVec_inj.mp
  rw [UInt64.toBitVec_ofBitVec]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

theorem map_kOf_basisW (dim : Nat) : (basisW dim).map kOf = basisStd dim := by
  simp only [basisW, basisStd, List.map_map]
  exact List.map_congr_left fun j _ ↦ kOf_shiftLeft_one j

theorem headD_map {α β : Type} (f : α → β) (l : List α) (a : α) : (l.map f).headD (f a) = f (l.headD a) := by
  cases l <;> rfl

theorem map_kOf_rawW (dim : Nat) : ∀ i, (rawW dim i).map kOf = rawRow (basisStd dim) i
  | 0 => map_kOf_basisW dim
  | i + 1 => by
    rw [rawW, rawRow, ← map_kOf_rawW dim i, List.map_map, List.map_tail]
    simp only [← List.map_tail, List.map_map]
    apply List.map_congr_left
    intro v _
    simp only [Function.comp, kOf_mul64, kOf_xor]
    congr 2
    exact (headD_map kOf _ 0).symm

/-! ## The evaluations -/

/-- `hatAt` at a power of two is the row's entry. -/
theorem hatAt_two_pow (c m : Nat) (hc : c < 64) (hm : m < 64) : hatAt c (2 ^ m) = (hatRow c).getD m 0 := by
  rw [hatAt_eq c _ hc, spanSum_take_drop _ m, spanSum_zero_of _ _ (fun j hj ↦ by
    simp only [List.length_take, List.length_map, List.length_range] at hj
    rw [Nat.testBit_two_pow]; simp only [decide_eq_false_iff_not]; omega), zero_add]
  rw [show 2 ^ m >>> m = 1 by rw [Nat.shiftRight_eq_div_pow, Nat.div_self (Nat.two_pow_pos m)]]
  rw [List.drop_eq_getElem_cons (by simp; omega)]
  rw [spanSum, spanSum_zero_of _ _ (fun j _ ↦ by simp)]
  simp

/-- **Entry `k` of row `i`** of the scaled rows is `Ŵ_i(e_(i+k))`. -/
theorem evalRows_getD (dim : Nat) (hdim : dim ≤ 63) (i k : Nat) (hi : i < dim) (hk : k < dim - i) :
    ((evalRows (basisStd dim)).getD i []).getD k 0 = hatAt i (2 ^ (i + k)) := by
  have hlen : (basisStd dim).length = dim := by simp [basisStd]
  have hl := length_rawRow dim i
  have hk' : k < (rawRow (basisStd dim) i).length := by rw [hl]; omega
  have h0 : 0 < (rawRow (basisStd dim) i).length := by rw [hl]; omega
  have e1 := rawRow_getD dim (by omega) i k (by omega)
  have e0 := rawRow_getD dim (by omega) i 0 (by omega)
  rw [Nat.add_zero] at e0
  rw [hatAt_two_pow _ _ (by omega) (by omega), hatRow_getD _ _ (by omega), ← e1, ← e0]
  simp only [evalRows, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range, hlen, hi,
    Option.map_some, Option.getD_some, List.getElem?_eq_getElem hk', List.headD_eq_head?_getD,
    List.head?_eq_getElem?, List.getElem?_eq_getElem h0]

/-- Row `i` of the model's scaled rows is the code's, through `kOf`. -/
theorem evalRows_getD_eq (dim i : Nat) (hi : i < dim) :
    (evalRows (basisStd dim)).getD i [] = (evW dim i).map kOf := by
  have hlen : (basisStd dim).length = dim := by simp [basisStd]
  simp only [evalRows, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range, hlen, hi,
    Option.map_some, Option.getD_some]
  rw [← map_kOf_rawW dim i, evW, List.map_map, List.map_map]
  apply List.map_congr_left
  intro v _
  simp only [Function.comp, kOf_mul64, kOf_inv64]
  congr 2
  exact headD_map kOf _ 0

/-- **Row `i` of the code's evaluations** is row `i` of the specification's. -/
theorem map_kOf_evW (dim : Nat) (hdim : dim ≤ 63) (i : Nat) (hi : i < dim) :
    (evW dim i).map kOf = evalRow dim i := by
  rw [← evalRows_getD_eq dim i hi]
  apply List.ext_getElem
  · rw [length_evalRow dim i hi]; simp [evalRow]
  · intro k h1 h2
    simp only [evalRow, List.length_map, List.length_range] at h2
    have e := evalRows_getD dim hdim i k hi h2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at e
    rw [e]
    simp [evalRow]

/-- **The code's evaluations are `nttEvals dim`.** -/
theorem map_kOf_evalsW (dim : Nat) (hdim : dim ≤ 63) : (evalsW dim).map kOf = nttEvals dim := by
  rw [evalsW, nttEvals, List.map_flatMap]
  apply List.flatMap_congr
  intro i hi
  exact map_kOf_evW dim hdim i (List.mem_range.mp hi)

/-! ## The byte tables -/

theorem kOf_spanW (L : List (BitVec 64)) (x : Nat) : kOf (spanW L x) = spanSum (L.map kOf) x := by
  rw [spanW, ← spanGet_eq, spanGet, List.length_map]
  suffices h : ∀ (n : Nat) (acc : BitVec 64), kOf ((List.range n).foldl
      (fun acc j ↦ if x.testBit j then acc ^^^ L.getD j 0 else acc) acc) =
      (List.range n).foldl (fun acc j ↦ if x.testBit j then acc + (L.map kOf).getD j 0 else acc) (kOf acc) from
    h _ 0
  intro n
  induction n with
  | zero => intro acc; rfl
  | succ n ih =>
    intro acc
    rw [List.range_succ, List.foldl_append, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [← ih acc]
    split
    · rw [kOf_xor]
      congr 1
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases L[n]? <;> rfl
    · rfl

/-- `hatAt` at `x·2^s`, `x` of `len` bits, `s + len ≤ 64`: the subset sum of row `c`'s entries from
`s` over `x`'s bits. -/
theorem hatAt_shift (c s len x : Nat) (hc : c < 64) (hs : s + len ≤ 64) (hx : x < 2 ^ len) :
    hatAt c (x * 2 ^ s) = spanSum ((List.range len).map fun j ↦ (hatRow c).getD (s + j) 0) x := by
  rw [hatAt_eq c _ hc, spanSum_take_drop _ s]
  rw [spanSum_zero_of _ _ (fun j hj ↦ by
    simp only [List.length_take, List.length_map, List.length_range] at hj
    rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    left; omega), zero_add]
  have hs' : (x * 2 ^ s) >>> s = x := by rw [← Nat.shiftLeft_eq, Nat.shiftLeft_shiftRight]
  have hz : x >>> len = 0 := by rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hx]
  rw [hs', spanSum_take_drop _ len x, hz, spanSum_zero_of _ 0 (fun j _ ↦ Nat.zero_testBit j), add_zero]
  congr 1
  apply List.ext_getElem
  · simp; omega
  · intro j h1 h2
    simp [List.getElem_take, List.getElem_drop]

/-- Part `t` of row `i`, through `kOf`: the row's entries `Ŵ_i(e_(i+1+8t+j))`. -/
theorem map_kOf_partW (dim : Nat) (hdim : dim ≤ 63) (i t : Nat) (hi : i < dim) :
    (partW dim i t).map kOf =
      (List.range (min 8 (dim - i - 1 - 8 * t))).map fun j ↦ (hatRow i).getD (i + 1 + 8 * t + j) 0 := by
  rw [partW, List.map_take, List.map_drop, List.map_drop, map_kOf_evW dim hdim i hi]
  apply List.ext_getElem
  · simp [evalRow]; omega
  · intro j h1 h2
    simp only [List.length_map, List.length_range] at h2
    simp only [List.getElem_take, List.getElem_drop, evalRow, List.getElem_map, List.getElem_range]
    rw [hatAt_two_pow _ _ (by omega) (by omega)]
    congr 1
    omega

/-- **Row `i`'s byte tables** are the specification's. -/
theorem map_kOf_tW (dim : Nat) (hdim : dim ≤ 63) (i : Nat) (hi : i < dim) :
    (tW dim i).map kOf = nttTable dim i := by
  rw [tW, nttTable, List.map_flatMap]
  apply List.flatMap_congr
  intro t ht
  simp only [List.mem_range] at ht
  rw [List.map_map]
  apply List.map_congr_left
  intro x hx
  simp only [List.mem_range] at hx
  simp only [Function.comp, kOf_spanW, map_kOf_partW dim hdim i t hi]
  by_cases hz : dim - i - 1 ≤ 8 * t
  · rw [show min 8 (dim - i - 1 - 8 * t) = 0 by omega, Nat.pow_zero, Nat.mod_one, Nat.zero_mul,
      hatAt_eq i _ (by omega), spanSum_zero_of _ 0 (fun j _ ↦ Nat.zero_testBit j)]
    rfl
  rw [hatAt_shift _ _ (min 8 (dim - i - 1 - 8 * t)) _ (by omega) (by omega) (Nat.mod_lt _ (Nat.two_pow_pos _))]
  refine spanSum_congr _ _ _ fun j hj ↦ ?_
  simp only [List.length_map, List.length_range] at hj
  rw [Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and]

/-- **The code's byte tables are `nttTables dim`.** -/
theorem map_kOf_tablesW (dim : Nat) (hdim : dim ≤ 63) : (tablesW dim).map kOf = nttTables dim := by
  rw [tablesW, nttTables, List.map_flatMap]
  apply List.flatMap_congr
  intro i hi
  exact map_kOf_tW dim hdim i (List.mem_range.mp hi)

end

end ProverAsm.Commit.X64.Standard
