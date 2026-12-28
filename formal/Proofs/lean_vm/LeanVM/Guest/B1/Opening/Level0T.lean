/-
  LeanVM.Guest.B1.Opening.Level0T

  The bodies of `level0_row` and `level0_rows` as templates over the count of zero lanes.
-/

module

public import LeanVM.Guest.B1.Opening.QueriesT
public import LeanVM.Guest.QueryRecord
public import LeanVM.Guest.GuestConst
import LeanVM.Guest.Data.Consts
import LeanVM.Core.StmtsAppend

/-!
# The templates of `level0_row` and `level0_rows`

`level0_row(eqw, query)` and `level0_rows(eqw, query0, query1)` (`LeanVM/Guest/Program/`,
with `level0_leaf` and `level0_fold` inline) have a specialization per count `z < 32` of zero
lanes, at `folds = 6`: a row is `64` words of `K`, a leaf `32` cells. The function loads the level's
`eqw0` weights through `eqw` (`l0LoadT`), then for a row hinted from the value `b`:

* the row (`l0PrepT`): the cells after those of zeros alone hinted at `b ..`, the others set to zero
  (`l0Cell`), and for an odd `z` the cell of one zero proved `y` times a word of `K`;
* the leaf hash (`oqLeafT` on those cells), the zero/padding run emitted by the function's first
  row: it reads each hinted cell, so the cell's top limb is zero;
* the fold (`l0FoldT`): two dot products of the cells with the weights (`l0DotT`), cell `31 - n` of
  the first `32 - z / 2` with weight `n % 8` of a half's first eight times weight `n / 8` of its last
  four, the second's value conjugated (`conjT`), and their sum;
* the fold stored at its query's cell `qFold`: a load of that cell into the fold's value; a
  row's fold and store come before the next row's.

The functions return each row's leaf digest. `B1/Opening/Level0Body*.lean` check the templates
against the data by kernel evaluation.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value

@[expose] public section

/-! ## The weights and a conjugate -/

/-- `EQW_0`: the weights a level-0 row folds by (`l0Weights`). -/
abbrev eqw0 : ℕ := guest_const% EQW_0

/-- The `n` words at the pointer `p` loaded into the values from `k`. -/
def l0LoadT (p : V) (k n : ℕ) : List Stmt := (List.range n).map fun c ↦ .atom (.load (.n (k + c)) p c)

/-- `conjugate(v, r)` from `k`, `r` the constant `c`: `v`'s two low limbs hinted, the top one derived, all
three in `K`, then `x₀ + r·(x₁ + r·x₂)`, the value `k + 13`. -/
def conjT (v k : ℕ) (c : E) : List Stmt :=
  [.atom (.hint (.limbs (.n v) [.n k, .n (k + 1)])), .atom (.add (.n (k + 2)) (.n v) (.n k)),
    .atom (.const (.n (k + 3)) (word 1 0 1)), .atom (.mul (.n (k + 4)) (.n (k + 2)) (.n (k + 3))),
    .atom (.add (.n (k + 5)) (.n (k + 4)) (.n (k + 1))), .atom (.const (.n (k + 6)) (word 1 0 1)),
    .atom (.mul (.n (k + 7)) (.n (k + 5)) (.n (k + 6))), .atom (.assertInK (.n k) (.n (k + 1))),
    .atom (.assertInK (.n (k + 7)) (.n (k + 7))), .atom (.const (.n (k + 8)) c), .atom (.const (.n (k + 9)) c),
    .atom (.mul (.n (k + 10)) (.n (k + 9)) (.n (k + 7))), .atom (.add (.n (k + 11)) (.n (k + 1)) (.n (k + 10))),
    .atom (.mul (.n (k + 12)) (.n (k + 8)) (.n (k + 11))), .atom (.add (.n (k + 13)) (.n k) (.n (k + 12)))]

/-! ## The row and the leaf's cells -/

/-- The cells a row hints: those after its cells of zeros alone. -/
def l0N (z : ℕ) : ℕ := 32 - z / 2

/-- The leaf's cell `c` of the row hinted from `b`: a zero, or a hinted cell. -/
def l0Cell (z b c : ℕ) : ℕ := if c < z / 2 then b + l0N z + c else b + (c - z / 2)

/-- The first value after the row. -/
def l0K1 (z b : ℕ) : ℕ := b + 32 + 2 * (z % 2)

/-- An odd `z`'s first hinted cell, of a zero and a word: its product by `y⁻¹` is in `K`. -/
def l0HalfT (b : ℕ) : List Stmt :=
  [.atom (.const (.n (b + 32)) (word 1 0 1)), .atom (.mul (.n (b + 33)) (.n b) (.n (b + 32))),
    .atom (.assertInK (.n (b + 33)) (.n (b + 33)))]

/-- The row hinted from `b` and its leaf's zero cells. -/
def l0PrepT (z b : ℕ) : List Stmt :=
  oqRowT b (l0N z) ⧺
    ((List.range (z / 2)).map fun c ↦ Stmt.atom (.const (.n (b + l0N z + c)) (word 0 0))) ⧺
    (if z % 2 = 1 then l0HalfT b else [])

/-- The leaf's shape: `32` cells in four blocks. -/
def l0Oq : Oq := ⟨1, 6, 0⟩

/-- The leaf digest's first value, the leaf hash from `kL`. -/
def l0Dig (kL : ℕ) : ℕ := oqOut l0Oq kL 3 0

/-! ## The fold -/

/-- The dot product from `k` of the `m` weights from `w` with the cells `v`: `k + 2i` holds the first `i + 1`
products' sum. -/
def l0SumT (w : ℕ) (v : ℕ → ℕ) (m k : ℕ) : List Stmt :=
  ((List.range m).map fun i ↦
    if i = 0 then [Stmt.atom (.mul (.n k) (.n w) (.n (v 0)))]
    else [.atom (.mul (.n (k + 2 * i - 1)) (.n (w + i)) (.n (v i))),
      .atom (.add (.n (k + 2 * i)) (.n (k + 2 * i - 2)) (.n (k + 2 * i - 1)))]).flatten

/-- The cells of group `g`, of `8` but the last. -/
def l0M (z g : ℕ) : ℕ := min 8 (l0N z - 8 * g)

/-- The first value of group `g` of a dot product from `D`. -/
def l0G (D g : ℕ) : ℕ := D + (17 * g - 1)

/-- The sum of a dot product's groups up to `g`. -/
def l0Tot (z D g : ℕ) : ℕ := l0G D g + 2 * l0M z g - 1 + min g 1

/-- Group `g` of the dot product from `D`: its cells' dot product with the eight weights from `w`, times weight
`w + 8 + g`, added to the groups before. -/
def l0GroupT (z w b D g : ℕ) : List Stmt :=
  let k := l0G D g
  let e := k + 2 * l0M z g - 1
  l0SumT w (fun i ↦ l0Cell z b (31 - (8 * g + i))) (l0M z g) k ⧺
    .atom (.mul (.n e) (.n (w + 8 + g)) (.n (e - 1))) ::
      (if g = 0 then [] else [.atom (.add (.n (e + 1)) (.n (l0Tot z D (g - 1))) (.n e))])

/-- The groups of a dot product. -/
def l0Gs (z : ℕ) : ℕ := (l0N z + 7) / 8

/-- `level0_dot` from `D`: the cells of the row hinted from `b` with the twelve weights from `w`. -/
def l0DotT (z w b D : ℕ) : List Stmt := ((List.range (l0Gs z)).map (l0GroupT z w b D)).flatten

/-- The dot product from `D`. -/
def l0DotV (z D : ℕ) : ℕ := l0Tot z D (l0Gs z - 1)

/-- The second dot product's first value, of a fold from `D`. -/
def l0D2 (z D : ℕ) : ℕ := l0DotV z D + 1

/-- The conjugate's first value. -/
def l0Cj (z D : ℕ) : ℕ := l0DotV z (l0D2 z D) + 1

/-- The fold's value, of a fold from `D`. -/
def l0Val (z D : ℕ) : ℕ := l0Cj z D + 14

/-- The fold of the row hinted from `b` from `D`, the weights at the values from `w`. -/
def l0FoldT (z w b D : ℕ) : List Stmt :=
  l0DotT z w b D ⧺ l0DotT z (w + 12) b (l0D2 z D) ⧺ conjT (l0DotV z (l0D2 z D)) (l0Cj z D) (word 0 0 1) ⧺
    [.atom (.add (.n (l0Val z D)) (.n (l0DotV z D)) (.n (l0Cj z D + 13)))]

/-- The first value after the fold from `D`. -/
def l0DEnd (z D : ℕ) : ℕ := l0Val z D + 1

/-! ## The functions -/

/-- `level0_row`'s parameters: `eqw, query`. -/
def l0RowParams : List V := [.n 0, .n 1]

/-- `level0_rows`' parameters: `eqw, query0, query1`. -/
def l0RowsParams : List V := [.n 0, .n 1, .n 2]

/-- What `level0_row` loads (`LeafRun.lean`'s `spec`): the level's weights through `eqw`. -/
def l0RowSpec : List (ℕ × ℕ × ℕ) := [(0, 0, eqw0)]

/-- Where `level0_row` stores: its query's cell `qFold`. -/
def l0RowSts : List (ℕ × ℕ) := [(1, qFold)]

/-- What `level0_rows` loads: the level's weights through `eqw`. -/
def l0RowsSpec : List (ℕ × ℕ × ℕ) := [(0, 0, eqw0)]

/-- Where `level0_rows` stores: each query's cell `qFold`. -/
def l0RowsSts : List (ℕ × ℕ) := [(1, qFold), (2, qFold)]

/-- The first value of `level0_row`'s row: after its parameters and the weights. -/
def l0B : ℕ := 2 + eqw0

/-- The first value of `level0_row`'s fold: after the row, the padding run and the leaf hash. -/
def l0F1 (z : ℕ) : ℕ := l0K1 z l0B + 5 + l0Oq.chainLen

/-- `level0_row`'s atoms on `eqw, query`: the weights loaded, the row from `l0B`, the padding run, the leaf
hash, the fold, stored at the query's cell `qFold`. -/
def l0RowA (z : ℕ) : List Stmt :=
  let k := l0K1 z l0B
  l0LoadT (.n 0) 2 eqw0 ⧺ l0PrepT z l0B ⧺ oqPadT k ⧺ oqLeafT l0Oq (l0Cell z l0B) k (k + 5) ⧺
    l0FoldT z 2 l0B (l0F1 z) ⧺ [.atom (.load (.n (l0Val z (l0F1 z))) (.n 1) qFold)]

/-- `level0_row`'s end: the leaf digest returned. -/
def l0RowE (z : ℕ) : List Stmt :=
  let k := l0K1 z l0B
  let e := l0DEnd z (l0F1 z)
  [.atom (.copy (.n e) (.n (l0Dig (k + 5)))), .atom (.copy (.n (e + 1)) (.n (l0Dig (k + 5) + 1))),
    .ret [.n e, .n (e + 1)]]

/-- **`level0_row`'s body**: its atoms, then its end. -/
def l0RowT (z : ℕ) : List Stmt := l0RowA z ⧺ l0RowE z

/-- The first row's first value in `level0_rows`: after its parameters and the weights. -/
def l0B0 : ℕ := 3 + eqw0

/-- The second row's first value in `level0_rows`: after the first row, the padding run and its leaf
hash. -/
def l0B1 (z : ℕ) : ℕ := l0K1 z l0B0 + 5 + l0Oq.chainLen

/-- The first row's fold's first value in `level0_rows`: after the second row and its leaf
hash. -/
def l0F2 (z : ℕ) : ℕ := l0K1 z (l0B1 z) + l0Oq.chainLen

/-- The second row's fold's first value: after the first's. -/
def l0F3 (z : ℕ) : ℕ := l0DEnd z (l0F2 z)

/-- `level0_rows`' atoms on `eqw, query0, query1`: the weights loaded, the first row from `l0B0`, the padding
run, its leaf hash, the second row and its leaf hash, then each row's fold, stored at its query's cell
`qFold`. -/
def l0RowsA (z : ℕ) : List Stmt :=
  let k := l0K1 z l0B0
  let b1 := l0B1 z
  l0LoadT (.n 0) 3 eqw0 ⧺ l0PrepT z l0B0 ⧺ oqPadT k ⧺ oqLeafT l0Oq (l0Cell z l0B0) k (k + 5) ⧺
    l0PrepT z b1 ⧺ oqLeafT l0Oq (l0Cell z b1) k (l0K1 z b1) ⧺
    l0FoldT z 3 l0B0 (l0F2 z) ⧺ [.atom (.load (.n (l0Val z (l0F2 z))) (.n 1) qFold)] ⧺
    l0FoldT z 3 b1 (l0F3 z) ⧺ [.atom (.load (.n (l0Val z (l0F3 z))) (.n 2) qFold)]

/-- `level0_rows`' end: the leaf digests returned. -/
def l0RowsE (z : ℕ) : List Stmt :=
  let k := l0K1 z l0B0
  let k1 := l0K1 z (l0B1 z)
  let e := l0DEnd z (l0F3 z)
  [.atom (.copy (.n e) (.n (l0Dig (k + 5)))), .atom (.copy (.n (e + 1)) (.n (l0Dig (k + 5) + 1))),
    .atom (.copy (.n (e + 2)) (.n (l0Dig k1))), .atom (.copy (.n (e + 3)) (.n (l0Dig k1 + 1))),
    .ret [.n e, .n (e + 1), .n (e + 2), .n (e + 3)]]

/-- **`level0_rows`' body**: its atoms, then its end. -/
def l0RowsT (z : ℕ) : List Stmt := l0RowsA z ⧺ l0RowsE z

end
end LeanVM.Guest.B1
