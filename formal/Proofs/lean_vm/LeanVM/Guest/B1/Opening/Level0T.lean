/-
  LeanVM.Guest.B1.Opening.Level0T

  The bodies of `level0_row` and `level0_rows` as templates over the count of zero lanes.
-/

module

public import LeanVM.Guest.B1.Opening.QueriesT
public import LeanVM.Guest.QueryRecord
import LeanVM.Guest.StmtsAppend

/-!
# The templates of `level0_row` and `level0_rows`

`level0_row(eqw, query)` and `level0_rows(eqw, query0, query1)` (`guests/lean_ethereum.py`,
with `level0_leaf` and `level0_fold` inline) have a specialization per count `z < 32` of zero
lanes, at `folds = 6`: a row is `64` words of `K`, a leaf `32` cells. A row hinted from the value
`b`:

* the row (`l0PrepT`): the `64 - z` words after the zeros hinted at `b ..` (`l0W`), then the leaf's
  cells (`l0Pk`): a constant zero for a pair of zero words, `y·w` for the pair of a zero and a
  hinted word (odd `z`), `pack64x2` for a pair of hinted words, which proves every hinted word in
  `K`;
* the leaf hash (`oqLeafT` on those cells), the zero/padding run emitted by the function's first
  row;
* the fold (`l0DotT`): the dot product of the `64 - z` committed lanes with the eq table at
  `eqw`, lane `l` the row's word `63 - l` (the lanes list the row from the top down, so the zero
  lanes are the last, and left out);
* the fold stored at its query's cell `qFold`: a load of that cell into the fold's value; a
  row's fold and store come before the next row's.

The functions return each row's leaf digest. `B1/Opening/Level0Body*.lean` check the templates
against the data by kernel evaluation.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value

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

/-- The fold of the row hinted from `b` from `D`: its committed lanes' dot product with the eq
table at `eqw`. -/
def l0DotT (z D : ℕ) (eqw : V) (b : ℕ) : List Stmt := dotT eqw D (fun l ↦ l0W z b (63 - l)) (l0N z)

/-- The fold's value, the dot product from `D`. -/
def l0Val (z D : ℕ) : ℕ := dotAcc D (l0N z - 1)

/-- The first value after the fold from `D`. -/
def l0DEnd (z D : ℕ) : ℕ := D + 3 * l0N z - 1

/-! ## The functions -/

/-- `level0_row`'s parameters: `eqw, query`. -/
def l0RowParams : List V := [.n 0, .n 1]

/-- `level0_rows`' parameters: `eqw, query0, query1`. -/
def l0RowsParams : List V := [.n 0, .n 1, .n 2]

/-- What `level0_row` loads (`LeafRun.lean`'s `spec`): the eq table's `64` words through
`eqw`. -/
def l0RowSpec : List (ℕ × ℕ × ℕ) := [(0, 0, 64)]

/-- Where `level0_row` stores: its query's cell `qFold`. -/
def l0RowSts : List (ℕ × ℕ) := [(1, qFold)]

/-- What `level0_rows` loads: the eq table's `64` words through `eqw`. -/
def l0RowsSpec : List (ℕ × ℕ × ℕ) := [(0, 0, 64)]

/-- Where `level0_rows` stores: each query's cell `qFold`. -/
def l0RowsSts : List (ℕ × ℕ) := [(1, qFold), (2, qFold)]

/-- The first value of `level0_row`'s fold: after the row from `2`, the padding run and the
leaf hash. -/
def l0F1 (z : ℕ) : ℕ := l0K1 z 2 + 5 + l0Oq.chainLen

/-- `level0_row`'s atoms on `eqw, query`: the row from `2`, the padding run, the leaf hash, the
fold, stored at the query's cell `qFold`. -/
def l0RowA (z : ℕ) : List Stmt :=
  let k := l0K1 z 2
  l0PrepT z 2 ⧺ oqPadT k ⧺ oqLeafT l0Oq (l0Pk z 2) k (k + 5) ⧺ l0DotT z (l0F1 z) (.n 0) 2 ⧺
    [.atom (.load (.n (l0Val z (l0F1 z))) (.n 1) qFold)]

/-- `level0_row`'s end: the leaf digest returned. -/
def l0RowE (z : ℕ) : List Stmt :=
  let k := l0K1 z 2
  let e := l0DEnd z (l0F1 z)
  [.atom (.copy (.n e) (.n (l0Dig (k + 5)))), .atom (.copy (.n (e + 1)) (.n (l0Dig (k + 5) + 1))),
    .ret [.n e, .n (e + 1)]]

/-- **`level0_row`'s body**: its atoms, then its end. -/
def l0RowT (z : ℕ) : List Stmt := l0RowA z ⧺ l0RowE z

/-- The second row's first value in `level0_rows`: after the first row from `3`, the padding run
and its leaf hash. -/
def l0B1 (z : ℕ) : ℕ := l0K1 z 3 + 5 + l0Oq.chainLen

/-- The first row's fold's first value in `level0_rows`: after the second row and its leaf
hash. -/
def l0F2 (z : ℕ) : ℕ := l0K1 z (l0B1 z) + l0Oq.chainLen

/-- The second row's fold's first value: after the first's. -/
def l0F3 (z : ℕ) : ℕ := l0DEnd z (l0F2 z)

/-- `level0_rows`' atoms on `eqw, query0, query1`: the first row from `3`, the padding run, its
leaf hash, the second row and its leaf hash, then each row's fold, stored at its query's cell
`qFold`. -/
def l0RowsA (z : ℕ) : List Stmt :=
  let k := l0K1 z 3
  let b1 := l0B1 z
  l0PrepT z 3 ⧺ oqPadT k ⧺ oqLeafT l0Oq (l0Pk z 3) k (k + 5) ⧺
    l0PrepT z b1 ⧺ oqLeafT l0Oq (l0Pk z b1) k (l0K1 z b1) ⧺
    l0DotT z (l0F2 z) (.n 0) 3 ⧺ [.atom (.load (.n (l0Val z (l0F2 z))) (.n 1) qFold)] ⧺
    l0DotT z (l0F3 z) (.n 0) b1 ⧺ [.atom (.load (.n (l0Val z (l0F3 z))) (.n 2) qFold)]

/-- `level0_rows`' end: the leaf digests returned. -/
def l0RowsE (z : ℕ) : List Stmt :=
  let k := l0K1 z 3
  let k1 := l0K1 z (l0B1 z)
  let e := l0DEnd z (l0F3 z)
  [.atom (.copy (.n e) (.n (l0Dig (k + 5)))), .atom (.copy (.n (e + 1)) (.n (l0Dig (k + 5) + 1))),
    .atom (.copy (.n (e + 2)) (.n (l0Dig k1))), .atom (.copy (.n (e + 3)) (.n (l0Dig k1 + 1))),
    .ret [.n e, .n (e + 1), .n (e + 2), .n (e + 3)]]

/-- **`level0_rows`' body**: its atoms, then its end. -/
def l0RowsT (z : ℕ) : List Stmt := l0RowsA z ⧺ l0RowsE z

end
end LeanVM.Guest.B1
