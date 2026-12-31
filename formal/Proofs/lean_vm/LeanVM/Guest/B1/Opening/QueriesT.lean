/-
  LeanVM.Guest.B1.Opening.QueriesT

  The expansion of `opening_queries`, of its loop helper and of `opening_first` as templates over
  the shape of a level: an opened position's slot, its row, its leaf hash, its fold, and its Merkle
  path below the cap tied to the path before it.
-/

module

public import LeanVM.Core.Value.KeccakSponge
public import LeanVM.Guest.QueryRecord
public import LeanVM.Guest.Level0Lanes
public import LeanVM.Guest.ExpTables
public import LeanVM.Core.StmtsAppend
public import LeanVM.Core.Renumber

/-!
# The templates of `opening_queries`

`opening_queries(cap, flags, eqw, queries, tabs, n_iters_g, odd_g, n_last, zeros)`
(`LeanVM/Guest/Program/`) has a specialization per level shape (`Oq`), the cap and flags offset
by the caller to the cap's leaves. It allocates `links`, the paths' runs in position order after
`0`, and loops over the queries, each opened; at level 0 (`base = 1`) an odd count's first query is
`opening_first`'s, a function of its own.

An opened query (`open_query`, `opening_query`, `walk_path`, `walk_link`, all inline):

* the slot (`oqSlotT`, `oqSlotGT`, `oqSlotZT`): `g^slot` and `g^tie` hinted, the slot range checked
  below `n_last·g`, the query's record `queries·g^slot`, its mark set to a value no other opening
  of the level writes (`x` deeper; `x²` and `x²·g` at level 0, `0` for the odd first query);
* at level 0 the row's leaf digest from a dispatch on `zeros` to `level0_row` (`level0_rows` for
  an iteration's pair), which leaves the fold in the record; deeper (`oqRowT`, `oqPadT`,
  `oqLeafT`, `oqSplitT`, `dotT`): the leaf's `ncells = 3·I/2` hinted cells (`I = 2^folds` lanes,
  two `K` words a cell), the halves of each cell two blocks share (`halvesT`), the zero/padding run, the leaf hash in
  `B = 16·ncells/136 + 1` blocks, the
  lanes rebuilt three cells for every two (the middle cell split, `split_limbs`), the fold as the
  lanes' dot product with the eq table at `eqw`, stored in the record's fold cell;
* the walk (`oqWalkT`), the run's address at `A`, its cells after it: the address, stored in
  `links` for the next path; the windows read through the record's pointer and the record's fold
  copied into the run, the `2·pd` siblings hinted, the tie range checked below `pd + 3`, the
  padding run where the walk emits it, a dispatch per window (`oqArmT`: its six levels hash the
  node with the sibling on the side the arm's bit names, into the run's cells), and the dispatch
  on the tie (`oqTieT`): the first path (`prev = 0`) and a path at a larger cap leaf flag the leaf
  and land on its cells; a path parting at level `t` reads the windows above, the split tables at
  bit `t` and the siblings from `t` up through the previous run; a path at the previous one's
  position reads its windows, its fold, its leaf digest and its siblings through the previous run.
  Every arm ends reading the cap leaf's index window through the run's own address, which is so a
  readable address.

The templates mirror the compiler's expansion exactly; `B1/Opening/QueriesBody*.lean` check them
against the data by kernel evaluation.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-! ## Shapes -/

/-- A level's shape, a specialization's compile-time parameters: `base` (`1` at level 0), the fold
rounds `folds`, the path depth below the cap `pd = depth - cd`. -/
structure Oq where
  base : ℕ
  folds : ℕ
  pd : ℕ

namespace Oq

/-- The row's lanes: `2^folds`. -/
def I (s : Oq) : ℕ := 2 ^ s.folds

/-- The leaf's cells: the packed pairs of words of `K` at level 0, three for every two lanes
deeper. -/
def ncells (s : Oq) : ℕ := if s.base = 1 then s.I / 2 else 3 * s.I / 2

/-- The leaf hash's blocks. -/
def B (s : Oq) : ℕ := 16 * s.ncells / rate + 1

/-- The values of the leaf hash (`B ≥ 2`): block `0` writes 13, a middle block XORs 9 and writes 13,
the last XORs 9 with one padding constant and writes the digest's 2 (`out_cells` two). -/
def chainLen (s : Oq) : ℕ := 13 + (s.B - 2) * 22 + 12

end Oq

/-! ## The row -/

/-- The row's hint: `I` cells from `b`. -/
def oqRowT (b I : ℕ) : List Stmt :=
  [.atom (.hint (.witness "merkle_leaf_rows" (.stack ((List.range I).map fun j ↦ .n (b + j)))))]

/-- The first value after a deeper row's cells. -/
def oqK1 (s : Oq) (b : ℕ) : ℕ := b + s.ncells

/-- `Y⁻¹ = y² + 1`, by which `split_limbs` divides. -/
def yInvW : E := word 1 0 1

/-- The halves of the cell at `v` that an even block shares with the odd one after it, from `t`: its limbs hinted at `t`
and `t + 1`, and the cell checked to be `lo + Y·hi`. -/
def halfT (v t : ℕ) : List Stmt :=
  [.atom (.hint (.limbs (.n v) [.n t, .n (t + 1)])), .atom (.const (.n (t + 2)) (word 0 1)),
    .atom (.mul (.n (t + 3)) (.n (t + 2)) (.n (t + 1))), .atom (.add (.n v) (.n t) (.n (t + 3)))]

/-- The halves, from `h`, of the first `n` cells a leaf hash's blocks share, the leaf's cell `m` at `pk m`. -/
def halvesT (n : ℕ) (pk : ℕ → ℕ) (h : ℕ) : List Stmt :=
  ((List.range n).map fun j ↦ halfT (pk (17 * j + 8)) (h + 4 * j)).flatten

/-- The value of word `c < 9` of block `k` among `B` of a leaf hash, its cell `m` at `pk m` (`chainWord`): the cell, or
the half of a shared one, from `h`. -/
def halfWord (B : ℕ) (pk : ℕ → ℕ) (h k c : ℕ) : ℕ :=
  if k % 2 = 1 ∧ c = 0 then h + 4 * (k / 2) + 1
  else if k % 2 = 0 ∧ c = 8 ∧ k + 1 < B then h + 4 * (k / 2)
  else pk (17 * k / 2 + c)

/-! ## The padding run and the leaf hash -/

/-- The zero/padding run: `0x01`, then four zeros. -/
def oqPadT (pr : ℕ) : List Stmt :=
  [.atom (.const (.n pr) (word 1 0)), .atom (.const (.n (pr + 1)) (word 0 0)),
    .atom (.const (.n (pr + 2)) (word 0 0)), .atom (.const (.n (pr + 3)) (word 0 0)),
    .atom (.const (.n (pr + 4)) (word 0 0))]

/-- The first value of block `k` of the leaf hash. -/
def oqBs (kL k : ℕ) : ℕ := if k = 0 then kL else kL + 13 + (k - 1) * 22

/-- Cell `c` of the state after block `k` (`k < B`): block `k`'s outputs. -/
def oqOut (s : Oq) (kL k c : ℕ) : ℕ :=
  if k = 0 then kL + c else if k + 1 = s.B then oqBs kL k + 10 + c else oqBs kL k + 9 + c

/-- The cells block `k` writes: the state's thirteen, the last block the digest's two. -/
def oqOutN (s : Oq) (k : ℕ) : ℕ := if k + 1 = s.B then 2 else 13

/-- The `0x80` padding constant of the last block's cell `8` (`byteCell (136B - 1) 0x80`). -/
def oqW80 (s : Oq) : E :=
  if (rate * s.B - 1) % 16 < 8 then word (2 ^ 63) 0 else word 0 (2 ^ 63)

/-- The last block's cell `8` when it holds both paddings, `0x01` at its first byte. -/
def oqW81 (s : Oq) : E :=
  if (rate * s.B - 1) % 16 < 8 then word (2 ^ 63 + 1) 0 else word 1 (2 ^ 63)

/-- Whether block `k`'s input cell `c` is a constant XORed in (two values): the `0x80` cell. -/
def oqTwo (s : Oq) (k c : ℕ) : Bool := s.ncells < 17 * k / 2 + c || (17 * k / 2 + c = s.ncells && c = 8)

/-- Block `k ≥ 1`'s input cell `c < 9`, the leaf's cell `m` at `pk m`, the shared ones' halves from `h`: the previous
output plus the leaf's word (`halfWord`), the padding `0x01` (the run's first cell), or a constant (`0x80`, or both
paddings). -/
def oqXorT (s : Oq) (pk : ℕ → ℕ) (h pr kL k c : ℕ) : List Stmt :=
  let m := 17 * k / 2 + c
  let t := oqBs kL k + c
  if m < s.ncells then [.atom (.add (.n t) (.n (oqOut s kL (k - 1) c)) (.n (halfWord s.B pk h k c)))]
  else if oqTwo s k c then
    [.atom (.const (.n t) (if m = s.ncells then oqW81 s else oqW80 s)),
      .atom (.add (.n (t + 1)) (.n (oqOut s kL (k - 1) c)) (.n t))]
  else [.atom (.add (.n t) (.n (oqOut s kL (k - 1) c)) (.n pr))]

/-- Block `k ≥ 1`'s input cell `c < 9`'s value. -/
def oqIn (s : Oq) (kL k c : ℕ) : ℕ :=
  if oqTwo s k c then oqBs kL k + c + 1 else oqBs kL k + c

/-- Block `k`'s flags in the leaf hash: read in its layout; the state's thirteen cells written in
the next block's layout, the last block the digest's two cells. -/
def oqBlockFlags (s : Oq) (k : ℕ) : KeccakFlags :=
  ⟨Keccak.cellLayout (Keccak.inLayout k),
    if k + 1 = s.B then .two else .state (Keccak.cellOutLayout (Keccak.inLayout (k + 1)))⟩

/-- Block `k` of the leaf hash: block `0` reads the leaf's first nine words over the zero capacity
(the run's cells `1` to `4`), a later block the previous output's cells plus its own. -/
def oqBlockT (s : Oq) (pk : ℕ → ℕ) (h pr kL k : ℕ) : List Stmt :=
  if k = 0 then
    [.atom (.keccak (((List.range 9).map fun c ↦ V.n (halfWord s.B pk h 0 c)) ++
        [.n (pr + 1), .n (pr + 2), .n (pr + 3), .n (pr + 4)])
      ((List.range (oqOutN s 0)).map fun c ↦ .n (oqOut s kL 0 c)) (oqBlockFlags s 0))]
  else
    ((List.range 9).map (oqXorT s pk h pr kL k)).flatten ⧺
      [.atom (.keccak (((List.range 9).map fun c ↦ V.n (oqIn s kL k c)) ++
          ((List.range 4).map fun c ↦ V.n (oqOut s kL (k - 1) (9 + c))))
        ((List.range (oqOutN s k)).map fun c ↦ .n (oqOut s kL k c)) (oqBlockFlags s k))]

/-- The leaf hash of the cells at `pk`, the shared ones' halves from `h`. -/
def oqLeafT (s : Oq) (pk : ℕ → ℕ) (h pr kL : ℕ) : List Stmt :=
  ((List.range s.B).map (oqBlockT s pk h pr kL)).flatten

/-! ## The slot (`open_query`) -/

/-- An opened query's slot from `k` but its mark: `g^slot` at `k` and `g^tie` at `k + 1` hinted,
the slot range checked against `n_last`, the record `queries·g^slot` at `k + 5`. -/
def oqSlotA (queries nLast : V) (k : ℕ) : List Stmt :=
  [.atom (.hint (.witness "merkle_slots" (.stack [.n k, .n (k + 1)]))),
    .atom (.rangeCheck (.n k) (.n (k + 2)) (.n (k + 3)) (.n (k + 4)) nLast),
    .atom (.mul (.n (k + 5)) queries (.n k))]

/-- An opened query's slot from `k`, its mark `mark`. -/
def oqSlotT (queries nLast mark : V) (k : ℕ) : List Stmt :=
  oqSlotA queries nLast k ⧺ [.atom (.load mark (.n (k + 5)) qMark)]

/-- An opened query's slot from `k`, its mark `mark·g`, computed at `k + 6`, `k + 7`. -/
def oqSlotGT (queries nLast mark : V) (k : ℕ) : List Stmt :=
  oqSlotA queries nLast k ⧺ [.atom (.const (.n (k + 6)) (word 2 0)),
    .atom (.mul (.n (k + 7)) mark (.n (k + 6))), .atom (.load (.n (k + 7)) (.n (k + 5)) qMark)]

/-- An opened query's slot from `k`, its mark `0`, at `k + 6`. -/
def oqSlotZT (queries nLast : V) (k : ℕ) : List Stmt :=
  oqSlotA queries nLast k ⧺ [.atom (.const (.n (k + 6)) (word 0 0)),
    .atom (.load (.n (k + 6)) (.n (k + 5)) qMark)]

/-! ## The walk (`walk_path`, `walk_window`, `walk_link`, inline) -/

/-- The path's windows: six levels each (`QW`). -/
def oqNpw (s : Oq) : ℕ := s.pd / 6

/-- The values a window's dispatch takes: arm `0`'s six constants, the result, and six constants
for each other arm. -/
def oqWinLen : ℕ := 385

/-- The first cell of the hinted sibling at level `l`, the run's address at `A`: the run's cells
follow its address, a level's sibling and the node above it four cells a level. -/
def oqSib (A l : ℕ) : ℕ := A + 1 + 4 * l

/-- The first cell of the path's node at level `l`: the leaf digest at `d0`, then the run's
cells. -/
def oqNode (A d0 l : ℕ) : ℕ := if l = 0 then d0 else A + 4 * l - 1

/-- The first window's cell: after the levels' cells. -/
def oqW (s : Oq) (A : ℕ) : ℕ := A + 1 + 4 * s.pd

/-- The cap leaf's index window's cell. -/
def oqIdx (s : Oq) (A : ℕ) : ℕ := oqW s A + oqNpw s

/-- The run's cell holding the query's fold, after the cap leaf's index window. -/
def oqFc (s : Oq) (A : ℕ) : ℕ := oqIdx s A + 1

/-- The record's windows' pointer, after the run's cells; the record's fold and the previous run's
pointer follow it. -/
def oqWp (s : Oq) (A : ℕ) : ℕ := oqIdx s A + 2

/-- The tie's bound. -/
def oqBd (s : Oq) (A : ℕ) : ℕ := oqWp s A + 3

/-- The hoisted `0x80` constant before the windows' dispatches, after the padding run where the
walk emits it (`pad`). -/
def oqHo (s : Oq) (A : ℕ) (pad : Bool) : ℕ := oqBd s A + 4 + (if pad then 5 else 0)

/-- Window `i`'s first value. -/
def oqWk (s : Oq) (A : ℕ) (pad : Bool) (i : ℕ) : ℕ := oqHo s A pad + 1 + oqWinLen * i

/-- The `0x80` constant of level `r` of arm `a` of window `i`. -/
def oqArmC (s : Oq) (A : ℕ) (pad : Bool) (i a r : ℕ) : ℕ :=
  if a = 0 then oqWk s A pad i + r else oqWk s A pad i + 7 + 6 * (a - 1) + r

/-- One level `l` of an arm: the node hashed with its sibling on the side the bit names
(`keccak(node, sib)` at bit `0`, `keccak(sib, node)` at `1`) into the node above, one block in the
even layout writing the digest's two cells: the zero/padding run at `pr` gives the padding `0x01` (its cell `0`), the
zeros after it (its cell `1`) and the zero capacity (its cells `1` to `4`), the `0x80` constant at `c` cell `8`. -/
def oqStepT (A d0 pr l c : ℕ) (bit : Bool) : List Stmt :=
  let n := oqNode A d0 l
  let sb := oqSib A l
  [.atom (.const (.n c) (word (2 ^ 63) 0)),
    .atom (.keccak ((if bit then [V.n sb, .n (sb + 1), .n n, .n (n + 1)]
        else [V.n n, .n (n + 1), .n sb, .n (sb + 1)]) ++
      [V.n pr, .n (pr + 1), .n (pr + 1), .n (pr + 1), .n c, .n (pr + 1), .n (pr + 2), .n (pr + 3), .n (pr + 4)])
      [.n (oqNode A d0 (l + 1)), .n (oqNode A d0 (l + 1) + 1)] (.mk .even .two))]

/-- Arm `a` of window `i` (`walk_window`): its six levels, the order bits `a`'s, then the node
reached copied into the dispatch's result. The run's cells are numbered from `A`, the values after
the walk's pointers from `At` (`oqAt`). -/
def oqArmT (s : Oq) (A At : ℕ) (pad : Bool) (d0 pr i a : ℕ) : List Stmt :=
  ((List.range 6).map fun r ↦
      oqStepT A d0 pr (6 * i + r) (oqArmC s At pad i a r) (a.testBit r)).flatten ⧺
    [.atom (.copy (.n (oqWk s At pad i + 6)) (.n (oqNode A d0 (6 * (i + 1)))))]

/-- The tie dispatch's `0x80` constant, the value before the dispatch's first: after the windows'
dispatches. -/
def oqTi (s : Oq) (A : ℕ) (pad : Bool) : ℕ := oqHo s A pad + oqWinLen * oqNpw s + 1

/-- The cell of a run holding the path's window `j` (`walk_run`: the levels' nodes and siblings,
the cap leaf's node, then the windows), and at `j = npw + 1` the query's fold. -/
def oqRunWin (s : Oq) (j : ℕ) : ℕ := 4 * s.pd + 2 + j

/-- `g⁻¹`, by which `walk_link` shifts the bound of its cap leaves' comparison. -/
def oqGInv : E := word 9223372036854775821 0

/-- A cap leaf's tie from `k`, four values: the leaf's flag `flags·idx` set to `1`, and the path's
top node landing on the leaf's cells at `cap·idx²`. -/
def oqCapT (s : Oq) (A : ℕ) (cap flags : V) (d0 k : ℕ) : List Stmt :=
  [.atom (.mul (.n k) flags (.n (oqIdx s A))), .atom (.const (.n (k + 1)) (word 1 0)),
    .atom (.load (.n (k + 1)) (.n k) 0), .atom (.mul (.n (k + 2)) cap (.n (oqIdx s A))),
    .atom (.mul (.n (k + 3)) (.n (k + 2)) (.n (oqIdx s A))),
    .atom (.load (.n (oqNode A d0 s.pd)) (.n (k + 3)) 0),
    .atom (.load (.n (oqNode A d0 s.pd + 1)) (.n (k + 3)) 1)]

/-- The loads of a tie at level `t` for one half of the digests: this path's sibling at `t` is
the previous node, its node the previous sibling, and its siblings above the previous ones. -/
def oqTieHalfT (s : Oq) (A : ℕ) (prev : V) (d0 t half : ℕ) : List Stmt :=
  [.atom (.load (.n (oqSib A t + half)) prev (4 * t + half)),
    .atom (.load (.n (oqNode A d0 t + half)) prev (4 * t + 2 + half))] ⧺
    (List.range (s.pd - (t + 1))).map fun d ↦
      .atom (.load (.n (oqSib A (t + 1 + d) + half)) prev (4 * (t + 1 + d) + 2 + half))

/-- The loads of a tie at the previous path's position for one half of the digests: this path's
leaf digest and its siblings are the previous ones. -/
def oqSameHalfT (s : Oq) (A : ℕ) (prev : V) (d0 half : ℕ) : List Stmt :=
  .atom (.load (.n (oqNode A d0 0 + half)) prev half) ::
    (List.range s.pd).map fun l ↦ .atom (.load (.n (oqSib A l + half)) prev (4 * l + 2 + half))

/-- Arm `c` of the tie's dispatch (`walk_link`), the dispatch from `T`, the previous run's pointer
`prev`: `0` the first path, whose `prev` is `0`; `1` a larger cap leaf than the previous path's;
`2 + t` the parting level `t < pd`: the windows above its window equal, the split tables' check of
its window at its bit, the digests' loads; `pd + 2` the previous path's position: the windows and
the fold equal, the leaf digest's and the siblings' loads. Each returns the cap leaf's index
window, read through the run's own address. -/
def oqTieT (s : Oq) (A At : ℕ) (pad : Bool) (prev tabs cap flags : V) (d0 c : ℕ) : List Stmt :=
  let T := oqTi s At pad
  let ret : Stmt := .atom (.load (.n (T + 6)) (.n A) (oqRunWin s (oqNpw s)))
  if c = 0 then
    [.atom (.const (.n (T + 1)) (word 0 0)), .atom (.assertEq prev (.n (T + 1)))] ⧺
      oqCapT s A cap flags d0 (T + 2) ⧺ [ret]
  else if c = 1 then
    [.atom (.const (.n (T + 7)) oqGInv), .atom (.mul (.n (T + 8)) (.n (oqIdx s A)) (.n (T + 7))),
      .atom (.load (.n (T + 9)) prev (oqRunWin s (oqNpw s))),
      .atom (.rangeCheck (.n (T + 9)) (.n (T + 10)) (.n (T + 11)) (.n (T + 12)) (.n (T + 8)))] ⧺
      oqCapT s A cap flags d0 (T + 13) ⧺ [ret]
  else if c = s.pd + 2 then
    ((List.range (oqNpw s + 2)).map fun j ↦
        Stmt.atom (.load (.n (oqW s A + j)) prev (oqRunWin s j))) ⧺
      oqSameHalfT s A prev d0 0 ⧺ oqSameHalfT s A prev d0 1 ⧺ [ret]
  else
    let t := c - 2
    let k := T + 17 + 4 * t
    ((List.range (oqNpw s - t / 6)).map fun d ↦
        .atom (.load (.n (oqW s A + (t / 6 + 1 + d))) prev (oqRunWin s (t / 6 + 1 + d)))) ⧺
      [.atom (.load (.n k) prev (oqRunWin s (t / 6))), .atom (.mul (.n (k + 1)) tabs (.n k)),
        .atom (.mul (.n (k + 2)) tabs (.n (oqW s A + t / 6))),
        .atom (.load (.n (k + 3)) (.n (k + 1)) (splitTab + 64 * (t % 6))),
        .atom (.load (.n (k + 3)) (.n (k + 2)) (splitTab + splitTabLen + 64 * (t % 6)))] ⧺
      oqTieHalfT s A prev d0 t 0 ⧺ oqTieHalfT s A prev d0 t 1 ⧺ [ret]

/-- The cells of a path's run (`walk_run`): level `l`'s node and sibling, two cells each, the cap
leaf's node, the windows, the query's fold: the leaf digest's two cells, then the cells after the
run's address. -/
def oqRun (s : Oq) (A d0 : ℕ) : List V :=
  [.n d0, .n (d0 + 1)] ++ (List.range (4 * s.pd + oqNpw s + 2)).map fun k ↦ V.n (A + 1 + k)

/-- The cell the values after a walk's pointers are numbered from: the run's address `A` when the
previous run's pointer is loaded from the links (`ld`), one lower when the walk takes it as a
value. -/
def oqAt (A : ℕ) (ld : Bool) : ℕ := if ld then A else A - 1

/-- **A walk** whose run's address is at `A`, the leaf digest at `d0`, `d0 + 1`: the run's
address, stored at `link[lo + 1]` for the next path; the record's windows' pointer and fold; the
previous run's pointer `prev`, loaded from `link[lo]` (`ld`, then `prev` is its cell
`oqWp s A + 2`) or a value of the frame (the run before it in a level-0 iteration); the windows,
the fold copied into the run, the siblings hinted,
the tie range checked, the padding run emitted (`pad`, then `pr` is its first cell) or reused at
`pr`, the windows' dispatches and the tie's, each run of dispatches after a `0x80` constant. -/
def oqWalkT (s : Oq) (query link prev tie tabs cap flags : V) (ld : Bool) (lo d0 pr A : ℕ)
    (pad : Bool) : List Stmt :=
  [.atom (.frameAddr (.n A) (oqRun s A d0)), .atom (.load (.n A) link (lo + 1)),
    .atom (.load (.n (oqWp s A)) query qWins), .atom (.load (.n (oqWp s A + 1)) query qFold)] ⧺
    (if ld then [.atom (.load prev link lo)] else []) ⧺
    ((List.range (oqNpw s + 1)).map fun i ↦ Stmt.atom (.load (.n (oqW s A + i)) (.n (oqWp s A)) i)) ⧺
    [.atom (.copy (.n (oqFc s A)) (.n (oqWp s A + 1)))] ⧺
    ((List.range s.pd).map fun l ↦ Stmt.atom (.hint (.witness "merkle_children"
      (.stack [.n (oqSib A l), .n (oqSib A l + 1)])))) ⧺
    [.atom (.const (.n (oqBd s (oqAt A ld))) (word (2 ^ (s.pd + 2)) 0)),
      .atom (.rangeCheck tie (.n (oqBd s (oqAt A ld) + 1)) (.n (oqBd s (oqAt A ld) + 2))
        (.n (oqBd s (oqAt A ld) + 3)) (.n (oqBd s (oqAt A ld))))] ⧺
    (if pad then oqPadT (oqBd s (oqAt A ld) + 4) else []) ⧺
    [.atom (.const (.n (oqHo s (oqAt A ld) pad)) (word (2 ^ 63) 0))] ⧺
    ((List.range (oqNpw s)).map fun i ↦
      Stmt.match_ (.n (oqW s A + i)) ((List.range 64).map (oqArmT s A (oqAt A ld) pad d0 pr i))) ⧺
    [.atom (.const (.n (oqTi s (oqAt A ld) pad)) (word (2 ^ 63) 0)), .match_ tie ((List.range (s.pd + 3)).map (oqTieT s A (oqAt A ld) pad prev tabs cap flags d0))]

/-- The cell a walk loads the previous run's pointer into. -/
def oqPv (s : Oq) (A : ℕ) : V := .n (oqWp s A + 2)

/-- The first value after a walk. -/
def oqEnd (s : Oq) (A : ℕ) (pad : Bool) : ℕ := oqTi s A pad + 17 + 4 * s.pd

/-! ## The dot product with the eq table and the deeper row's lanes -/

/-- Step `l` of a dot product with the eq table at `eqw` from `D`, lane `l` at `v l`: entry `l`
loaded and multiplied by the lane, then added to the sum so far, which step `0` starts. -/
def dotStepT (eqw : V) (D : ℕ) (v : ℕ → ℕ) (l : ℕ) : List Stmt :=
  if l = 0 then [.atom (.load (.n D) eqw 0), .atom (.mul (.n (D + 1)) (.n D) (.n (v 0)))]
  else
    [.atom (.load (.n (D + 3 * l - 1)) eqw l),
      .atom (.mul (.n (D + 3 * l)) (.n (D + 3 * l - 1)) (.n (v l))),
      .atom (.add (.n (D + 3 * l + 1)) (.n (D + 3 * l - 2)) (.n (D + 3 * l)))]

/-- The dot product of the `n` lanes at `v` with the eq table at `eqw`, from `D`. -/
def dotT (eqw : V) (D : ℕ) (v : ℕ → ℕ) (n : ℕ) : List Stmt :=
  ((List.range n).map (dotStepT eqw D v)).flatten

/-- The sum after step `l` of a dot product from `D`. -/
def dotAcc (D l : ℕ) : ℕ := D + 3 * l + 1

/-- Pair `p`'s lanes from `k`, its cells from `b + 3p` (`split_limbs` of the middle one): the
middle cell's low limb hinted at `k`, its high limb `(c + lo)·Y⁻¹` at `k + 3`, both in `K`;
lane `2p`, `c₀ + y²·lo`, at `k + 6`; lane `2p + 1`, `hi + y·c₂`, at `k + 9`. -/
def oqSplitT (b p k : ℕ) : List Stmt :=
  let c := b + 3 * p
  [.atom (.hint (.limbs (.n (c + 1)) [.n k])), .atom (.add (.n (k + 1)) (.n (c + 1)) (.n k)),
    .atom (.const (.n (k + 2)) yInvW), .atom (.mul (.n (k + 3)) (.n (k + 1)) (.n (k + 2))),
    .atom (.assertInK (.n k) (.n (k + 3))), .atom (.const (.n (k + 4)) (word 0 0 1)),
    .atom (.mul (.n (k + 5)) (.n (k + 4)) (.n k)), .atom (.add (.n (k + 6)) (.n c) (.n (k + 5))),
    .atom (.const (.n (k + 7)) (word 0 1)), .atom (.mul (.n (k + 8)) (.n (k + 7)) (.n (c + 2))),
    .atom (.add (.n (k + 9)) (.n (k + 3)) (.n (k + 8)))]

/-- A deeper row's lanes from `S`, its cells from `b`. -/
def oqSplitsT (s : Oq) (b S : ℕ) : List Stmt :=
  ((List.range (s.I / 2)).map fun p ↦ oqSplitT b p (S + 10 * p)).flatten

/-- Lane `l`'s value, the lanes from `S`. -/
def oqLane (S l : ℕ) : ℕ := S + 10 * (l / 2) + (if l % 2 = 0 then 6 else 9)

/-! ## A deeper position (`opening_query`) -/

/-- The first value after the halves of the cells the leaf hash's blocks share, which follow the row. -/
def oqK2 (s : Oq) (b : ℕ) : ℕ := oqK1 s b + 4 * (s.B / 2)

/-- The first value of the leaf hash: after the halves, and the padding run if emitted. -/
def oqKL (s : Oq) (b : ℕ) (emit : Bool) : ℕ := oqK2 s b + (if emit then 5 else 0)

/-- The padding run's first value. -/
def oqPr (s : Oq) (b : ℕ) (emit : Bool) (pr : ℕ) : ℕ := if emit then oqK2 s b else pr

/-- The first value after the leaf hash. -/
def oqCh (s : Oq) (b : ℕ) (emit : Bool) : ℕ := oqKL s b emit + s.chainLen

/-- The leaf digest's first value. -/
def oqDig (s : Oq) (b : ℕ) (emit : Bool) : ℕ := oqOut s (oqKL s b emit) (s.B - 1) 0

/-- A deeper iteration's row, hinted from `17`. -/
abbrev oqB0 : ℕ := 17

/-- A deeper iteration's lanes' first value: after the leaf hash. -/
def oqS0 (s : Oq) : ℕ := oqCh s oqB0 true

/-- A deeper iteration's dot product's first value: after the lanes. -/
def oqD0 (s : Oq) : ℕ := oqS0 s + 10 * (s.I / 2)

/-- A deeper iteration's fold value: the dot product's last sum. -/
def oqV0 (s : Oq) : ℕ := dotAcc (oqD0 s) (s.I - 1)

/-- A deeper iteration's run's address: after the fold's value. -/
def oqA0 (s : Oq) : ℕ := oqV0 s + 1

/-! ## The loops, the first position and the function -/

/-- The loop helper's parameters: `x, N, links, queries, n_last, zeros, eqw, tabs, cap,
flags`. -/
abbrev oqX : ℕ := 0
abbrev oqN : ℕ := 1
abbrev oqLinks : ℕ := 2
abbrev oqQueries : ℕ := 3
abbrev oqNLast : ℕ := 4
abbrev oqZeros : ℕ := 5
abbrev oqEqw : ℕ := 6
abbrev oqTabs : ℕ := 7
abbrev oqCap : ℕ := 8
abbrev oqFlags : ℕ := 9

/-- The loop's guard `x·g + N` and next counter `x·g` from `g`, on its parameters `x, N, …`. -/
def oqGuardA (g : ℕ) : List Stmt :=
  [.atom (.const (.n g) (word 2 0)), .atom (.mul (.n (g + 1)) (.n oqX) (.n g)),
    .atom (.add (.n (g + 2)) (.n (g + 1)) (.n oqN)), .atom (.const (.n (g + 3)) (word 2 0)),
    .atom (.mul (.n (g + 4)) (.n oqX) (.n (g + 3)))]

/-- The loop's next call from the guard at `g`, on its ten parameters. -/
def oqNextT (g : ℕ) (name : FnId) : List Stmt :=
  [.callIf (.n (g + 2)) name ((g + 4) :: (List.range 9).map (· + 1) |>.map V.n), .ret []]

/-- **The loop helper's body deeper** but its next call (`base = 0`, one query an iteration): its
link `links·x`; the slot, marked `x`; the row's cells, the shared ones' halves, the padding run, the leaf hash; the
lanes and their dot product with the eq table, stored in the record's fold cell; the walk, its run stored at `link[1]`,
from the previous run `link[0]`; the guard. -/
def oqLoop0A (s : Oq) : List Stmt :=
  [.atom (.mul (.n 10) (.n oqLinks) (.n oqX))] ⧺
    oqSlotT (.n oqQueries) (.n oqNLast) (.n oqX) 11 ⧺
    oqRowT oqB0 s.ncells ⧺ halvesT (s.B / 2) (oqB0 + ·) (oqK1 s oqB0) ⧺ oqPadT (oqK2 s oqB0) ⧺
    oqLeafT s (oqB0 + ·) (oqK1 s oqB0) (oqK2 s oqB0) (oqKL s oqB0 true) ⧺
    oqSplitsT s oqB0 (oqS0 s) ⧺ dotT (.n oqEqw) (oqD0 s) (oqLane (oqS0 s)) s.I ⧺
    [.atom (.load (.n (oqV0 s)) (.n 16) qFold)] ⧺
    oqWalkT s (.n 16) (.n 10) (oqPv s (oqA0 s)) (.n 12) (.n oqTabs) (.n oqCap) (.n oqFlags) true 0
      (oqDig s oqB0 true) (oqK2 s oqB0) (oqA0 s) false ⧺
    oqGuardA (oqEnd s (oqA0 s) false)

/-- The loop helper's body deeper. -/
def oqLoop0T (s : Oq) (name : FnId) : List Stmt :=
  oqLoop0A s ⧺ oqNextT (oqEnd s (oqA0 s) false) name

/-- A level-0 iteration's first run's address. -/
abbrev oqAa : ℕ := 31

/-- A level-0 iteration's second run's address: after the first walk. -/
def oqAb (s : Oq) : ℕ := oqEnd s oqAa true

/-- The cell a level-0 iteration's second walk numbers the values after its pointers from: it
takes the first run's address as the previous run's pointer. -/
def oqAbt (s : Oq) : ℕ := oqAt (oqAb s) false

/-- **The loop helper's body at level 0** but its next call (`base = 1`, two queries an iteration):
its link `links·x²`; the two slots, marked `x²` and `x²·g`; the pair's leaf digests from the dispatch on
`zeros` to `rows` (`level0_rows`), which leaves each fold in its record; the first walk, its run
stored at `link[1]`, from `link[0]`; the second, stored at `link[2]`, from the first run's
address; the guard. -/
def oqLoop1A (s : Oq) (rows : List FnId) : List Stmt :=
  [.atom (.mul (.n 10) (.n oqLinks) (.n oqX)), .atom (.mul (.n 11) (.n 10) (.n oqX)),
      .atom (.mul (.n 12) (.n oqX) (.n oqX))] ⧺
    oqSlotT (.n oqQueries) (.n oqNLast) (.n 12) 13 ⧺ oqSlotGT (.n oqQueries) (.n oqNLast) (.n 12) 19 ⧺
    [.dispatch (.n oqZeros) rows [.n oqEqw, .n 18, .n 24] [.n 27, .n 28, .n 29, .n 30]] ⧺
    oqWalkT s (.n 18) (.n 11) (oqPv s oqAa) (.n 14) (.n oqTabs) (.n oqCap) (.n oqFlags) true 0 27
      (oqBd s oqAa + 4) oqAa true ⧺
    oqWalkT s (.n 24) (.n 11) (.n oqAa) (.n 20) (.n oqTabs) (.n oqCap) (.n oqFlags) false 1 29
      (oqBd s oqAa + 4) (oqAb s) false ⧺
    oqGuardA (oqEnd s (oqAbt s) false)

/-- The loop helper's body at level 0. -/
def oqLoop1T (s : Oq) (rows : List FnId) (name : FnId) : List Stmt :=
  oqLoop1A s rows ⧺ oqNextT (oqEnd s (oqAbt s) false) name

/-- `opening_first`'s parameters: `cap, flags, eqw, queries, links, tabs, n_last, zeros`. -/
abbrev oqFCap : ℕ := 0
abbrev oqFFlags : ℕ := 1
abbrev oqFEqw : ℕ := 2
abbrev oqFQueries : ℕ := 3
abbrev oqFLinks : ℕ := 4
abbrev oqFTabs : ℕ := 5
abbrev oqFNLast : ℕ := 6
abbrev oqFZeros : ℕ := 7

/-- `opening_first`'s run's address. -/
abbrev oqAf : ℕ := 17

/-- **`opening_first`'s body** (level 0, an odd count's first query): the slot, marked `0`; the
row's leaf digest from the dispatch on `zeros` to `row` (`level0_row`); the walk, its run stored at
`links[1]`, from `links[0]`. -/
def oqFirstT (s : Oq) (row : List FnId) : List Stmt :=
  oqSlotZT (.n oqFQueries) (.n oqFNLast) 8 ⧺
    [.dispatch (.n oqFZeros) row [.n oqFEqw, .n 13] [.n 15, .n 16]] ⧺
    oqWalkT s (.n 13) (.n oqFLinks) (oqPv s oqAf) (.n 9) (.n oqFTabs) (.n oqFCap) (.n oqFFlags)
      true 0 15 (oqBd s oqAf + 4) oqAf true ⧺ [.ret []]

/-- The function's parameters: `cap, flags, eqw, queries, tabs, N, odd_g, n_last, zeros`. -/
abbrev oqMCap : ℕ := 0
abbrev oqMFlags : ℕ := 1
abbrev oqMEqw : ℕ := 2
abbrev oqMQueries : ℕ := 3
abbrev oqMTabs : ℕ := 4
abbrev oqMN : ℕ := 5
abbrev oqMOdd : ℕ := 6
abbrev oqMNLast : ℕ := 7
abbrev oqMZeros : ℕ := 8

/-- The links the loop starts from: at level 0 past the odd first position, `links·odd_g`. -/
def oqMLoopLinks (s : Oq) : ℕ := if s.base = 1 then 19 else 11

/-- The loop's call on the counter at `k`. -/
def oqMCallArgs (s : Oq) (k : ℕ) : List V :=
  [.n k, .n oqMN, .n (oqMLoopLinks s), .n oqMQueries, .n oqMNLast, .n oqMZeros, .n oqMEqw,
    .n oqMTabs, .n oqMCap, .n oqMFlags]

/-- **The function's start**: `links` allocated, its first cell `0`; at level 0 the odd first
position (`first`, `opening_first`) when `odd_g ≠ 1`, which must be `g`, and the loop's links;
the loop's guard `1 + N` and start `1`. -/
def oqMainA (s : Oq) (first : FnId) : List Stmt :=
  if s.base = 1 then
    [.atom (.mul (.n 9) (.n oqMN) (.n oqMN)), .atom (.const (.n 10) (word 2 0)),
      .atom (.mul (.n 11) (.n 9) (.n 10)), .atom (.const (.n 12) (word 2 0)),
      .atom (.mul (.n 13) (.n 11) (.n 12)), .atom (.hint (.allocDyn (.n 14) (.n 13))),
      .atom (.const (.n 15) (word 0 0)), .atom (.load (.n 15) (.n 14) 0),
      .atom (.const (.n 16) (word 1 0)), .atom (.add (.n 17) (.n oqMOdd) (.n 16)),
      .ite (.n 17) []
        [.atom (.const (.n 18) (word 2 0)), .atom (.assertEq (.n oqMOdd) (.n 18)),
          .call first [.n oqMCap, .n oqMFlags, .n oqMEqw, .n oqMQueries, .n 14, .n oqMTabs,
            .n oqMNLast, .n oqMZeros] []],
      .atom (.mul (.n 19) (.n 14) (.n oqMOdd)), .atom (.const (.n 20) (word 1 0)),
      .atom (.add (.n 21) (.n 20) (.n oqMN)), .atom (.const (.n 22) (word 1 0))]
  else
    [.atom (.const (.n 9) (word 4 0)), .atom (.mul (.n 10) (.n oqMN) (.n 9)),
      .atom (.hint (.allocDyn (.n 11) (.n 10))), .atom (.const (.n 12) (word 0 0)),
      .atom (.load (.n 12) (.n 11) 0), .atom (.const (.n 13) (word 1 0)),
      .atom (.add (.n 14) (.n 13) (.n oqMN)), .atom (.const (.n 15) (word 1 0))]

/-- The loop's counter's start in the function. -/
def oqMK (s : Oq) : ℕ := if s.base = 1 then 22 else 15

/-- **The function's body**: the start, the loop. -/
def oqMainT (s : Oq) (first loop : FnId) : List Stmt :=
  oqMainA s first ⧺ [.callIf (.n (oqMK s - 1)) loop (oqMCallArgs s (oqMK s)), .ret []]

/-- The function's parameters. -/
def oqMainParams : List V := (List.range 9).map V.n

/-- The loop helper's parameters. -/
def oqLoopParams : List V := (List.range 10).map V.n

/-- `opening_first`'s parameters. -/
def oqFirstParams : List V := (List.range 8).map V.n

end
end LeanVM.Guest.B1
