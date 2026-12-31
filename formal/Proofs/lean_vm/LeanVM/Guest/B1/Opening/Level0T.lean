/-
  LeanVM.Guest.B1.Opening.Level0T

  The bodies of `level0_row` and `level0_rows` as templates over the count of lanes a leaf leaves out.
-/

module

public import LeanVM.Guest.B1.Opening.QueriesT
public import LeanVM.Guest.QueryRecord
public import LeanVM.Guest.GuestConst
import LeanVM.Guest.Data.Consts
import LeanVM.Core.StmtsAppend

/-!
# The templates of `level0_row` and `level0_rows`

`level0_row(eqw, query)` and `level0_rows(eqw, query0, query1)` (`LeanVM/Guest/Program/`, with
`level0_leaf`, `level0_dot` and `level0_fold` inline) have a specialization `__L{n}` per count
`n = lanes0 - z` of lanes a leaf holds, `z < zeroLanesCap` the lanes left out (`l0Lanes`). The templates
are indexed by `z`. The function loads the level's `eqw0` weights through `eqw` (`l0LoadT`), then for a
row hinted from the value `b`:

* the leaf (`l0PrepT`): its `(n + 1) / 2` cells `w_2j + y·w_(2j+1)` hinted at `b ..` (`l0N`), and for an
  odd `n` the last cell, one word, proved in `K`; the halves of the cells two blocks share (`halvesT`, `l0Hs`);
  and the padding byte `0x01` added to an odd `n`'s last cell (with the `0x80` too when the cell is the last block's
  last, `l0Q`), unless that cell is a block's last word alone (`l0Low`): the byte is then the next block's first word;
* the leaf hash (`l0LeafT`), the Keccak-256 of the leaf's `8n` bytes in `l0Bk` blocks, the zero/padding
  run emitted by the function's first row: a block after the first adds the message cells to the state
  before it, the last one the nonzero cells it reads (`l0E`, `l0Has`, `l0V`) and the `0x80` constant
  (`l0W`);
* the fold (`l0FoldT`): two dot products of the cells with the weights (`l0DotT`), cell `8g + i` with
  weight `i` of a half's first eight times weight `g` of its last four, the second's value conjugated
  (`conjT`), and their sum;
* the fold stored at its query's cell `qFold`: a load of that cell into the fold's value; a
  row's fold and store come before the next row's.

The functions return each row's leaf digest. `B1/Opening/Level0Body*.lean` check the templates
against the data by kernel evaluation.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash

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

/-! ## The leaf's shape -/

/-- The lanes a leaf holds, `z` left out: `n = lanes0 - z`. -/
def l0Lanes (z : ℕ) : ℕ := lanes0 - z

/-- The leaf's cells, two lanes each, an odd count's last one lane: `(n + 1) / 2`. -/
def l0N (z : ℕ) : ℕ := (l0Lanes z + 1) / 2

/-- A leaf holds at most `64` lanes. -/
theorem l0Lanes_le (z : ℕ) : l0Lanes z ≤ 64 := Nat.sub_le _ _

/-- A leaf holds more than half the lanes. -/
theorem lt_l0Lanes {z : ℕ} (hz : z < zeroLanesCap) : 32 < l0Lanes z := by
  unfold l0Lanes; simp only [lanes0, zeroLanesCap] at hz ⊢; omega

/-- A leaf has at most `32` cells. -/
theorem l0N_le (z : ℕ) : l0N z ≤ 32 := by
  have := l0Lanes_le z; unfold l0N; omega

/-- A leaf's cells cover its lanes. -/
theorem l0Lanes_le_two_mul_l0N (z : ℕ) : l0Lanes z ≤ 2 * l0N z := by
  unfold l0N; omega

/-- A leaf with `lanes0 - n` lanes left out holds `n`. -/
theorem l0Lanes_sub {n : ℕ} (h : n ≤ lanes0) : l0Lanes (lanes0 - n) = n := Nat.sub_sub_self h

/-- A row of `2^folds` lanes at six folds, `z` left out, holds `l0Lanes z`. -/
theorem two_pow_sub_eq_l0Lanes {folds : ℕ} (h : folds = 6) (z : ℕ) : 2 ^ folds - z = l0Lanes z := by
  subst h; rfl

/-- The leaf hash's blocks: `8n / 136 + 1`. -/
def l0Bk (z : ℕ) : ℕ := 8 * l0Lanes z / rate + 1

/-- The `0x80` cell: cell `8` of the last block. -/
def l0Lc (z : ℕ) : ℕ := 17 * (l0Bk z - 1) / 2 + 8

/-- The constant `0x80` at the last block's last byte (`byteCell (136B - 1) 0x80`). -/
def l0W80 (z : ℕ) : E := if (rate * l0Bk z - 1) % 16 < 8 then word (2 ^ 63) 0 else word 0 (2 ^ 63)

/-- The `0x80` cell's constant when no block adds a value to it: `0x80`, with an even count's padding
`0x01` when it is the cell after the hinted ones. -/
def l0W (z : ℕ) : E :=
  if l0Lanes z % 2 = 0 ∧ l0N z = l0Lc z then
    (if (rate * l0Bk z - 1) % 16 < 8 then word (2 ^ 63 + 1) 0 else word 1 (2 ^ 63))
  else l0W80 z

/-! ## The leaf's cells -/

/-- Whether an odd count's last cell, one lane, is an even block's word `8`: the padding `0x01` is then the next
block's word `0`. -/
def l0Low (z : ℕ) : Bool := decide (l0Lanes z % 34 = 17)

/-- The cells of two lanes that an even block shares with the odd one after it: the `j` with `34j + 17 < n`. -/
def l0Hs (z : ℕ) : ℕ := (l0Lanes z + 16) / 34

/-- The first value after the halves of the shared cells, which follow the leaf's cells. -/
def l0P (z b : ℕ) : ℕ := b + l0N z + 4 * l0Hs z

/-- An odd count's last cell with its padding: after the halves, the constant `0x01` and their sum,
and when the cell is the `0x80` cell the constant `0x80` and its sum. -/
def l0Q (z b : ℕ) : ℕ := l0P z b + (if l0N z = l0Lc z + 1 then 3 else 1)

/-- The first value after the leaf's statements. -/
def l0K1 (z b : ℕ) : ℕ := if l0Lanes z % 2 = 1 ∧ ¬ l0Low z then l0Q z b + 1 else l0P z b

/-- The padding added to an odd count's last cell, unless the cell is a block's last word alone. -/
def l0PadT (z b : ℕ) : List Stmt :=
  if l0Lanes z % 2 = 1 ∧ ¬ l0Low z then
    [.atom (.const (.n (l0P z b)) (word 0 1)),
      .atom (.add (.n (l0P z b + 1)) (.n (b + l0N z - 1)) (.n (l0P z b)))] ⧺
    (if l0N z = l0Lc z + 1 then
      [.atom (.const (.n (l0P z b + 2)) (l0W80 z)),
        .atom (.add (.n (l0P z b + 3)) (.n (l0P z b + 1)) (.n (l0P z b + 2)))]
    else [])
  else []

/-- The leaf hinted from `b`: its cells, for an odd count the last one proved in `K`, the halves of the shared ones, and
the last one padded. -/
def l0PrepT (z b : ℕ) : List Stmt :=
  oqRowT b (l0N z) ⧺
    (if l0Lanes z % 2 = 1 then [.atom (.assertInK (.n (b + l0N z - 1)) (.n (b + l0N z - 1)))] else []) ⧺
    halvesT (l0Hs z) (b + ·) (b + l0N z) ⧺ l0PadT z b

/-! ## The leaf hash -/

/-- Whether a block adds a value for message cell `m`, or for the half of it that it reads: a hinted cell, or an even
count's padding `0x01` alone in the cell after them, except at the `0x80` cell. -/
def l0Has (z m : ℕ) : Bool :=
  decide (m < l0N z) || (decide (m = l0N z) && decide (l0Lanes z % 2 = 0) && decide (m ≠ l0Lc z))

/-- The value block `k` adds for its word `c < 9`, of message cell `17k/2 + c` (`l0Has`): the half of a shared cell, an
odd count's last cell padded, a hinted cell, or the padding alone, the zero/padding run's first value `pr`. -/
def l0V (z b pr k c : ℕ) : ℕ :=
  if k % 2 = 1 ∧ c = 0 then (if k / 2 < l0Hs z then b + l0N z + 4 * (k / 2) + 1 else pr)
  else if k % 2 = 0 ∧ c = 8 ∧ k / 2 < l0Hs z then b + l0N z + 4 * (k / 2)
  else if 17 * k / 2 + c + 1 = l0N z ∧ l0Lanes z % 2 = 1 ∧ ¬ l0Low z then l0Q z b
  else if 17 * k / 2 + c < l0N z then b + (17 * k / 2 + c) else pr

/-- The cells block `k` adds a value to among its first eight, a prefix: all eight except in the last block. -/
def l0E (z k : ℕ) : ℕ :=
  if k + 1 < l0Bk z then 8 else min 8 (l0N z + (if l0Lanes z % 2 = 0 then 1 else 0) - 17 * k / 2)

/-- Cell `c` of the state block `k` writes: block `0`'s from `kL`, a later one's after its sums. -/
def l0Out (z kL k c : ℕ) : ℕ :=
  if k = 0 then kL + c else oqBs kL k + l0E z k + (if l0Has z (17 * k / 2 + 8) then 1 else 2) + c

/-- The cells block `k` writes: the state's thirteen, the last block the digest's two. -/
def l0OutN (z k : ℕ) : ℕ := if k + 1 = l0Bk z then 2 else 13

/-- Block `k ≥ 1`'s input cell `c < 9`: a sum, the state cell itself, or cell `8`'s sum. -/
def l0In (z kL k c : ℕ) : ℕ :=
  if c < 8 then
    (if c < l0E z k then oqBs kL k + c else l0Out z kL (k - 1) c)
  else oqBs kL k + l0E z k + (if l0Has z (17 * k / 2 + 8) then 0 else 1)

/-- Block `k`'s flags in the leaf hash: read in its layout; the state's thirteen cells written in
the next block's layout, the last block the digest's two cells. -/
def l0Flags (z k : ℕ) : KeccakFlags :=
  ⟨Keccak.cellLayout (Keccak.inLayout k),
    if k + 1 = l0Bk z then .two else .state (Keccak.cellOutLayout (Keccak.inLayout (k + 1)))⟩

/-- Block `k ≥ 1`'s sums: the state's cell plus the value of each of the first eight cells it adds to, and cell `8`'s,
the `0x80` constant set when no value holds it. -/
def l0XorT (z b pr kL k : ℕ) : List Stmt :=
  ((List.range (l0E z k)).map fun c ↦ Stmt.atom (.add (.n (oqBs kL k + c))
      (.n (l0Out z kL (k - 1) c)) (.n (l0V z b pr k c)))) ⧺
    (if l0Has z (17 * k / 2 + 8) then
      [.atom (.add (.n (oqBs kL k + l0E z k)) (.n (l0Out z kL (k - 1) 8)) (.n (l0V z b pr k 8)))]
    else
      [.atom (.const (.n (oqBs kL k + l0E z k)) (l0W z)),
        .atom (.add (.n (oqBs kL k + l0E z k + 1)) (.n (l0Out z kL (k - 1) 8)) (.n (oqBs kL k + l0E z k)))])

/-- Block `k` of the leaf hash: block `0` reads the leaf's first nine words over the zero capacity
(the run's cells `1` to `4`), a later block its sums over the previous output's capacity. -/
def l0BlockT (z b pr kL k : ℕ) : List Stmt :=
  if k = 0 then
    [.atom (.keccak (((List.range 9).map fun c ↦ V.n (l0V z b pr 0 c)) ++
        [.n (pr + 1), .n (pr + 2), .n (pr + 3), .n (pr + 4)])
      ((List.range (l0OutN z 0)).map fun c ↦ .n (l0Out z kL 0 c)) (l0Flags z 0))]
  else
    l0XorT z b pr kL k ⧺
      [.atom (.keccak (((List.range 9).map fun c ↦ V.n (l0In z kL k c)) ++
          ((List.range 4).map fun c ↦ V.n (l0Out z kL (k - 1) (9 + c))))
        ((List.range (l0OutN z k)).map fun c ↦ .n (l0Out z kL k c)) (l0Flags z k))]

/-- The leaf hash of the leaf hinted from `b`, the zero/padding run at `pr`, from `kL`. -/
def l0LeafT (z b pr kL : ℕ) : List Stmt := ((List.range (l0Bk z)).map (l0BlockT z b pr kL)).flatten

/-- The leaf digest's first value, of the leaf hash from `kL`. -/
def l0Dig (z kL : ℕ) : ℕ := l0Out z kL (l0Bk z - 1) 0

/-- The values of the leaf hash. -/
def l0ChainLen (z : ℕ) : ℕ := l0Dig z 0 + 2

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
  l0SumT w (fun i ↦ b + (8 * g + i)) (l0M z g) k ⧺
    .atom (.mul (.n e) (.n (w + 8 + g)) (.n (e - 1))) ::
      (if g = 0 then [] else [.atom (.add (.n (e + 1)) (.n (l0Tot z D (g - 1))) (.n e))])

/-- The groups of a dot product. -/
def l0Gs (z : ℕ) : ℕ := (l0N z + 7) / 8

/-- `level0_dot` from `D`: the cells of the leaf hinted from `b` with the twelve weights from `w`. -/
def l0DotT (z w b D : ℕ) : List Stmt := ((List.range (l0Gs z)).map (l0GroupT z w b D)).flatten

/-- The dot product from `D`. -/
def l0DotV (z D : ℕ) : ℕ := l0Tot z D (l0Gs z - 1)

/-- The second dot product's first value, of a fold from `D`. -/
def l0D2 (z D : ℕ) : ℕ := l0DotV z D + 1

/-- The conjugate's first value. -/
def l0Cj (z D : ℕ) : ℕ := l0DotV z (l0D2 z D) + 1

/-- The fold's value, of a fold from `D`. -/
def l0Val (z D : ℕ) : ℕ := l0Cj z D + 14

/-- The fold of the leaf hinted from `b` from `D`, the weights at the values from `w`. -/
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

/-- The first value of `level0_row`'s leaf: after its parameters and the weights. -/
def l0B : ℕ := 2 + eqw0

/-- The first value of `level0_row`'s fold: after the leaf, the padding run and the leaf hash. -/
def l0F1 (z : ℕ) : ℕ := l0K1 z l0B + 5 + l0ChainLen z

/-- `level0_row`'s atoms on `eqw, query`: the weights loaded, the leaf from `l0B`, the padding run, the leaf
hash, the fold, stored at the query's cell `qFold`. -/
def l0RowA (z : ℕ) : List Stmt :=
  let k := l0K1 z l0B
  l0LoadT (.n 0) 2 eqw0 ⧺ l0PrepT z l0B ⧺ oqPadT k ⧺ l0LeafT z l0B k (k + 5) ⧺
    l0FoldT z 2 l0B (l0F1 z) ⧺ [.atom (.load (.n (l0Val z (l0F1 z))) (.n 1) qFold)]

/-- `level0_row`'s end: the leaf digest returned. -/
def l0RowE (z : ℕ) : List Stmt :=
  let d := l0Dig z (l0K1 z l0B + 5)
  let e := l0DEnd z (l0F1 z)
  [.atom (.copy (.n e) (.n d)), .atom (.copy (.n (e + 1)) (.n (d + 1))), .ret [.n e, .n (e + 1)]]

/-- **`level0_row`'s body**: its atoms, then its end. -/
def l0RowT (z : ℕ) : List Stmt := l0RowA z ⧺ l0RowE z

/-- The first leaf's first value in `level0_rows`: after its parameters and the weights. -/
def l0B0 : ℕ := 3 + eqw0

/-- The second leaf's first value in `level0_rows`: after the first leaf, the padding run and its leaf
hash. -/
def l0B1 (z : ℕ) : ℕ := l0K1 z l0B0 + 5 + l0ChainLen z

/-- The first row's fold's first value in `level0_rows`: after the second leaf and its leaf
hash. -/
def l0F2 (z : ℕ) : ℕ := l0K1 z (l0B1 z) + l0ChainLen z

/-- The second row's fold's first value: after the first's. -/
def l0F3 (z : ℕ) : ℕ := l0DEnd z (l0F2 z)

/-- `level0_rows`' atoms on `eqw, query0, query1`: the weights loaded, the first leaf from `l0B0`, the padding
run, its leaf hash, the second leaf and its leaf hash, then each row's fold, stored at its query's cell
`qFold`. -/
def l0RowsA (z : ℕ) : List Stmt :=
  let k := l0K1 z l0B0
  let b1 := l0B1 z
  l0LoadT (.n 0) 3 eqw0 ⧺ l0PrepT z l0B0 ⧺ oqPadT k ⧺ l0LeafT z l0B0 k (k + 5) ⧺
    l0PrepT z b1 ⧺ l0LeafT z b1 k (l0K1 z b1) ⧺
    l0FoldT z 3 l0B0 (l0F2 z) ⧺ [.atom (.load (.n (l0Val z (l0F2 z))) (.n 1) qFold)] ⧺
    l0FoldT z 3 b1 (l0F3 z) ⧺ [.atom (.load (.n (l0Val z (l0F3 z))) (.n 2) qFold)]

/-- `level0_rows`' end: the leaf digests returned. -/
def l0RowsE (z : ℕ) : List Stmt :=
  let d0 := l0Dig z (l0K1 z l0B0 + 5)
  let d1 := l0Dig z (l0K1 z (l0B1 z))
  let e := l0DEnd z (l0F3 z)
  [.atom (.copy (.n e) (.n d0)), .atom (.copy (.n (e + 1)) (.n (d0 + 1))),
    .atom (.copy (.n (e + 2)) (.n d1)), .atom (.copy (.n (e + 3)) (.n (d1 + 1))),
    .ret [.n e, .n (e + 1), .n (e + 2), .n (e + 3)]]

/-- **`level0_rows`' body**: its atoms, then its end. -/
def l0RowsT (z : ℕ) : List Stmt := l0RowsA z ⧺ l0RowsE z

end
end LeanVM.Guest.B1
