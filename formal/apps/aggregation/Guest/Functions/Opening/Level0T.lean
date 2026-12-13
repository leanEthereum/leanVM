/-
  Guest.Functions.Opening.Level0T

  The bodies of `level0_row` and `level0_rows` as templates over the count of zero lanes.
-/

module

public import Guest.Functions.Opening.QueriesT
public import Guest.QueryRecord
import Guest.StmtsAppend

/-!
# The templates of `level0_row` and `level0_rows`

`level0_row(coefs, query)` and `level0_rows(coefs, query0, query1)` (`guests/lean_ethereum.py`,
with `level0_leaf` and `level0_fold_round` inline) have a specialization per count `z < 32` of zero
lanes, at `folds = 6`: a row is `64` words of `K`, a leaf `32` cells. A row hinted from the value
`b`:

* the row (`l0PrepT`): the `64 - z` words after the zeros hinted at `b ..` (`l0W`), then the leaf's
  cells (`l0Pk`): a constant zero for a pair of zero words, `y·w` for the pair of a zero and a
  hinted word (odd `z`), `pack64x2` for a pair of hinted words, which proves every hinted word in
  `K`;
* the leaf hash (`oqLeafT` on those cells), the zero/padding run emitted by the function's first
  row;
* the row's point `x`, read at its query's cell `0`;
* the fold (`l0HalfT`): round `j` reads `α, β` at `coefs[2j ..]` once (`l0LoadsT`), and for each
  row `t = α + β·x`, then its `l0L z j` live lanes' pairs `(lo, hi)` folded to `hi + t·lo`, or to
  `t·lo` where `hi` is a zero lane; the lanes list the row from the top down, so the zero lanes
  are the last;
* the fold stored at its query's cell `qFold`: a load of that cell into the fold's value.

The functions return each row's leaf digest. `Functions/Opening/Level0Body*.lean` check the templates
against the data by kernel evaluation.
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open Common.Parameters

@[expose] public section

/-! ## The row and the leaf's cells -/

/-- The words a row hints: those after its `z` zeros. -/
def l0N (z : ℕ) : ℕ := 64 - z

/-- Word `j ≥ z` of the row hinted from `b`. -/
def l0W (z b j : ℕ) : ℕ := b + (j - z)

/-- The first value after the row's hinted words. -/
def l0P (z b : ℕ) : ℕ := b + l0N z

/-- The first value of the packs of two hinted words: after the zero cells and the half pack. -/
def l0Q (z b : ℕ) : ℕ := l0P z b + z / 2 + 2 * (z % 2)

/-- The leaf's cell `c`: a zero, the half pack, or a pack. -/
def l0Pk (z b c : ℕ) : ℕ :=
  if 2 * c + 2 ≤ z then l0P z b + c
  else if 2 * c + 1 ≤ z then l0P z b + z / 2 + 1
  else l0Q z b + 3 * (c - (z + 1) / 2) + 2

/-- The first value after the row and its cells. -/
def l0K1 (z b : ℕ) : ℕ := l0Q z b + 3 * (32 - (z + 1) / 2)

/-- A pack from `q` (`pack64x2(w0, w1)`): both words in `K`, the cell `w0 + y·w1` at `q + 2`. -/
def l0PackT (w0 w1 q : ℕ) : List Stmt :=
  [.atom (.assertInK (.n w0) (.n w1)), .atom (.const (.n q) (word 0 1)),
    .atom (.mul (.n (q + 1)) (.n q) (.n w1)), .atom (.add (.n (q + 2)) (.n w0) (.n (q + 1)))]

/-- The half pack of an odd `z`: the first hinted word `w` in `K`, the cell `y·w`. -/
def l0HalfPackT (z b : ℕ) : List Stmt :=
  [.atom (.assertInK (.n (l0W z b z)) (.n (l0W z b z))),
    .atom (.const (.n (l0P z b + z / 2)) (word 0 1)),
    .atom (.mul (.n (l0P z b + z / 2 + 1)) (.n (l0P z b + z / 2)) (.n (l0W z b z)))]

/-- The row hinted from `b` and its leaf's cells. -/
def l0PrepT (z b : ℕ) : List Stmt :=
  oqRowT b (l0N z) ⧺
    ((List.range (z / 2)).map fun c ↦ Stmt.atom (.const (.n (l0P z b + c)) (word 0 0))) ⧺
    (if z % 2 = 1 then l0HalfPackT z b else []) ⧺
    ((List.range (32 - (z + 1) / 2)).map fun i ↦
      l0PackT (l0W z b (2 * ((z + 1) / 2 + i))) (l0W z b (2 * ((z + 1) / 2 + i) + 1))
        (l0Q z b + 3 * i)).flatten

/-- The leaf's shape: `32` cells in four blocks. -/
def l0Oq : Oq := ⟨1, 6, 0⟩

/-- The leaf digest's first value, the leaf hash from `kL`. -/
def l0Dig (kL : ℕ) : ℕ := oqOut l0Oq kL 3 0

/-! ## The fold -/

/-- The live lanes entering round `j`: `⌈(64 - z) / 2^j⌉`. -/
def l0L (z j : ℕ) : ℕ := (l0N z + 2 ^ j - 1) / 2 ^ j

/-- The first value of round `j`, the fold of `R` rows from `F`: the round's two challenges, then
for each row its `t` (two values) and a value a live lane. -/
def l0RK (z R F : ℕ) : ℕ → ℕ
  | 0 => F
  | j + 1 => l0RK z R F j + 2 + R * (2 + l0L z j)

/-- The first value of row `r` in round `j`. -/
def l0HK (z R F j r : ℕ) : ℕ := l0RK z R F j + 2 + r * (2 + l0L z j)

/-- Lane `m` of row `r` after round `j`: a sum after its product, or the product where the pair's
second lane is zero. -/
def l0Acc (z R F j r m : ℕ) : ℕ :=
  l0HK z R F j r + 2 + 2 * m + (if 2 * m + 2 ≤ l0L z j then 1 else 0)

/-- The lanes `(lo, hi)` round `j` folds into lane `m` of row `r`, hinted from `b`: the row's from
the top down, then the previous round's. -/
def l0LoHi (z R F b j r m : ℕ) : ℕ × ℕ :=
  if j = 0 then (l0W z b (63 - 2 * m), l0W z b (62 - 2 * m))
  else (l0Acc z R F (j - 1) r (2 * m), l0Acc z R F (j - 1) r (2 * m + 1))

/-- Round `j`'s challenges read at `coefs`. -/
def l0LoadsT (z R F : ℕ) (coefs : V) (j : ℕ) : List Stmt :=
  [.atom (.load (.n (l0RK z R F j)) coefs (2 * j)),
    .atom (.load (.n (l0RK z R F j + 1)) coefs (2 * j + 1))]

/-- Row `r`'s part of round `j` at the point `x`: `t = α + β·x`, the pairs of live lanes folded to
`hi + t·lo`, an odd last live lane to `t·lo`. -/
def l0HalfT (z R F : ℕ) (x : V) (b j r : ℕ) : List Stmt :=
  let K := l0RK z R F j
  let H := l0HK z R F j r
  [.atom (.mul (.n H) (.n (K + 1)) x), .atom (.add (.n (H + 1)) (.n K) (.n H))] ⧺
    ((List.range (l0L z j / 2)).map fun m ↦
      [.atom (.mul (.n (H + 2 + 2 * m)) (.n (H + 1)) (.n (l0LoHi z R F b j r m).1)),
        .atom (.add (.n (H + 2 + 2 * m + 1)) (.n (l0LoHi z R F b j r m).2)
          (.n (H + 2 + 2 * m)))]).flatten ⧺
    (if l0L z j % 2 = 1 then
      [.atom (.mul (.n (H + 2 + 2 * (l0L z j / 2))) (.n (H + 1))
        (.n (l0LoHi z R F b j r (l0L z j / 2)).1))]
    else [])

/-- Row `r`'s fold: its last lane. -/
def l0Val (z R F r : ℕ) : ℕ := l0Acc z R F 5 r 0

/-! ## The functions -/

/-- `level0_row`'s parameters: `coefs, query`. -/
def l0RowParams : List V := [.n 0, .n 1]

/-- `level0_rows`' parameters: `coefs, query0, query1`. -/
def l0RowsParams : List V := [.n 0, .n 1, .n 2]

/-- What `level0_row` loads (`LeafRun.lean`'s `spec`): twelve words through `coefs`, the point
through its query. -/
def l0RowSpec : List (ℕ × ℕ × ℕ) := [(0, 0, 12), (1, 0, 1)]

/-- Where `level0_row` stores: its query's cell `qFold`. -/
def l0RowSts : List (ℕ × ℕ) := [(1, qFold)]

/-- What `level0_rows` loads: twelve words through `coefs`, a point through each query. -/
def l0RowsSpec : List (ℕ × ℕ × ℕ) := [(0, 0, 12), (1, 0, 1), (2, 0, 1)]

/-- Where `level0_rows` stores: each query's cell `qFold`. -/
def l0RowsSts : List (ℕ × ℕ) := [(1, qFold), (2, qFold)]

/-- The point's value in `level0_row`: after the row from `2`, the padding run and the leaf
hash. -/
def l0X1 (z : ℕ) : ℕ := l0K1 z 2 + 5 + l0Oq.chainLen

/-- The first value of `level0_row`'s fold: after the point. -/
def l0F1 (z : ℕ) : ℕ := l0X1 z + 1

/-- `level0_row`'s atoms on `coefs, query`, before its store: the row from `2`, the padding run,
the leaf hash, the point, the fold. -/
def l0RowA (z : ℕ) : List Stmt :=
  let k := l0K1 z 2
  let F := l0F1 z
  l0PrepT z 2 ⧺ oqPadT k ⧺ oqLeafT l0Oq (l0Pk z 2) k (k + 5) ⧺
    [.atom (.load (.n (l0X1 z)) (.n 1) 0)] ⧺
    ((List.range 6).map fun j ↦
      l0LoadsT z 1 F (.n 0) j ⧺ l0HalfT z 1 F (.n (l0X1 z)) 2 j 0).flatten

/-- `level0_row`'s end: the fold stored at the query's cell `qFold`, the leaf digest returned. -/
def l0RowE (z : ℕ) : List Stmt :=
  let k := l0K1 z 2
  let F := l0F1 z
  let e := l0RK z 1 F 6
  [.atom (.load (.n (l0Val z 1 F 0)) (.n 1) qFold),
    .atom (.copy (.n e) (.n (l0Dig (k + 5)))), .atom (.copy (.n (e + 1)) (.n (l0Dig (k + 5) + 1))),
    .ret [.n e, .n (e + 1)]]

/-- **`level0_row`'s body**: its atoms, then its end. -/
def l0RowT (z : ℕ) : List Stmt := l0RowA z ⧺ l0RowE z

/-- The second row's first value in `level0_rows`: after the first row from `3`, the padding run
and its leaf hash. -/
def l0B1 (z : ℕ) : ℕ := l0K1 z 3 + 5 + l0Oq.chainLen

/-- The first point's value in `level0_rows`, the second's the next: after the second row and its
leaf hash. -/
def l0X2 (z : ℕ) : ℕ := l0K1 z (l0B1 z) + l0Oq.chainLen

/-- The first value of `level0_rows`' fold: after the two points. -/
def l0F2 (z : ℕ) : ℕ := l0X2 z + 2

/-- `level0_rows`' atoms on `coefs, query0, query1`, before its stores: the first row from `3`,
the padding run, its leaf hash, the second row and its leaf hash, the two points, the two folds
round by round. -/
def l0RowsA (z : ℕ) : List Stmt :=
  let k := l0K1 z 3
  let b1 := l0B1 z
  let F := l0F2 z
  l0PrepT z 3 ⧺ oqPadT k ⧺ oqLeafT l0Oq (l0Pk z 3) k (k + 5) ⧺
    l0PrepT z b1 ⧺ oqLeafT l0Oq (l0Pk z b1) k (l0K1 z b1) ⧺
    [.atom (.load (.n (l0X2 z)) (.n 1) 0), .atom (.load (.n (l0X2 z + 1)) (.n 2) 0)] ⧺
    ((List.range 6).map fun j ↦
      l0LoadsT z 2 F (.n 0) j ⧺ l0HalfT z 2 F (.n (l0X2 z)) 3 j 0 ⧺
        l0HalfT z 2 F (.n (l0X2 z + 1)) b1 j 1).flatten

/-- `level0_rows`' end: each fold stored at its query's cell `qFold`, the leaf digests
returned. -/
def l0RowsE (z : ℕ) : List Stmt :=
  let k := l0K1 z 3
  let k1 := l0K1 z (l0B1 z)
  let F := l0F2 z
  let e := l0RK z 2 F 6
  [.atom (.load (.n (l0Val z 2 F 0)) (.n 1) qFold),
    .atom (.load (.n (l0Val z 2 F 1)) (.n 2) qFold),
    .atom (.copy (.n e) (.n (l0Dig (k + 5)))), .atom (.copy (.n (e + 1)) (.n (l0Dig (k + 5) + 1))),
    .atom (.copy (.n (e + 2)) (.n (l0Dig k1))), .atom (.copy (.n (e + 3)) (.n (l0Dig k1 + 1))),
    .ret [.n e, .n (e + 1), .n (e + 2), .n (e + 3)]]

/-- **`level0_rows`' body**: its atoms, then its end. -/
def l0RowsT (z : ℕ) : List Stmt := l0RowsA z ⧺ l0RowsE z

end
end LeanVM.Guest.Functions
