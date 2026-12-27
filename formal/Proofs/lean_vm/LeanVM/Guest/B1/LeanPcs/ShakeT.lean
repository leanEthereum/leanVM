/-
  LeanVM.Guest.B1.LeanPcs.ShakeT

  The bodies of `shake_window` and `shake_part` as one template over a window's order bits and its
  count of levels.
-/

module

public import LeanVM.Guest.B1.LeanPcs.Records
public import LeanVM.Guest.B1.Opening.QueriesT
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Core.StmtsAppend

/-!
# The templates of `shake_window` and `shake_part`

`shake_window(node, k)` and `shake_part(node, a)` (`LeanVM/Guest/Program/`, with `shake_levels`
inline) are the first `levels` levels of a window whose order bits are `k`'s: six for a window, and
for a part `partLevels a` levels of bits `partBits a`. `shakeLevelsT k levels` is their body:

* the node's three cells loaded through the parameter, the values `1` to `3`;
* a level `r` (`shLevelT`), from the value `shC k r`: its sibling's three cells hinted, the middle
  one asserted in `K`; at bit `0` the padding beside the sibling's last lane and the node as it
  lies, at bit `1` the node's last cell copied after the sibling's and its first lane beside the
  sibling's last; level `0` then emits the zero/padding run (`oqPadT`), whose zeros are every
  level's capacity and value slots; the `KECCAK` writes the thirteen cells of its state in the odd
  layout from `shO k r`, the node above in the first three;
* the run's address (`shRun`: a block of `LEAN_PCS_BLK` cells a level, the cells no statement writes
  numbered after the address), copied and returned.

`shakeWindowNames`, `shakePartNames` list the specializations by their constant.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1

@[expose] public section

/-! ## The specializations -/

/-- `shake_window__L{k}`, `k < 64`, at place `k`. -/
def shakeWindowNames : List FnId :=
  [fn_idx% «shake_window__L0», fn_idx% «shake_window__L1», fn_idx% «shake_window__L2»,
    fn_idx% «shake_window__L3», fn_idx% «shake_window__L4», fn_idx% «shake_window__L5»,
    fn_idx% «shake_window__L6», fn_idx% «shake_window__L7», fn_idx% «shake_window__L8»,
    fn_idx% «shake_window__L9», fn_idx% «shake_window__L10», fn_idx% «shake_window__L11»,
    fn_idx% «shake_window__L12», fn_idx% «shake_window__L13», fn_idx% «shake_window__L14»,
    fn_idx% «shake_window__L15», fn_idx% «shake_window__L16», fn_idx% «shake_window__L17»,
    fn_idx% «shake_window__L18», fn_idx% «shake_window__L19», fn_idx% «shake_window__L20»,
    fn_idx% «shake_window__L21», fn_idx% «shake_window__L22», fn_idx% «shake_window__L23»,
    fn_idx% «shake_window__L24», fn_idx% «shake_window__L25», fn_idx% «shake_window__L26»,
    fn_idx% «shake_window__L27», fn_idx% «shake_window__L28», fn_idx% «shake_window__L29»,
    fn_idx% «shake_window__L30», fn_idx% «shake_window__L31», fn_idx% «shake_window__L32»,
    fn_idx% «shake_window__L33», fn_idx% «shake_window__L34», fn_idx% «shake_window__L35»,
    fn_idx% «shake_window__L36», fn_idx% «shake_window__L37», fn_idx% «shake_window__L38»,
    fn_idx% «shake_window__L39», fn_idx% «shake_window__L40», fn_idx% «shake_window__L41»,
    fn_idx% «shake_window__L42», fn_idx% «shake_window__L43», fn_idx% «shake_window__L44»,
    fn_idx% «shake_window__L45», fn_idx% «shake_window__L46», fn_idx% «shake_window__L47»,
    fn_idx% «shake_window__L48», fn_idx% «shake_window__L49», fn_idx% «shake_window__L50»,
    fn_idx% «shake_window__L51», fn_idx% «shake_window__L52», fn_idx% «shake_window__L53»,
    fn_idx% «shake_window__L54», fn_idx% «shake_window__L55», fn_idx% «shake_window__L56»,
    fn_idx% «shake_window__L57», fn_idx% «shake_window__L58», fn_idx% «shake_window__L59»,
    fn_idx% «shake_window__L60», fn_idx% «shake_window__L61», fn_idx% «shake_window__L62»,
    fn_idx% «shake_window__L63»]

/-- `shake_part__L{a}`, `a < 62`, at place `a`. -/
def shakePartNames : List FnId :=
  [fn_idx% «shake_part__L0», fn_idx% «shake_part__L1», fn_idx% «shake_part__L2»,
    fn_idx% «shake_part__L3», fn_idx% «shake_part__L4», fn_idx% «shake_part__L5»,
    fn_idx% «shake_part__L6», fn_idx% «shake_part__L7», fn_idx% «shake_part__L8»,
    fn_idx% «shake_part__L9», fn_idx% «shake_part__L10», fn_idx% «shake_part__L11»,
    fn_idx% «shake_part__L12», fn_idx% «shake_part__L13», fn_idx% «shake_part__L14»,
    fn_idx% «shake_part__L15», fn_idx% «shake_part__L16», fn_idx% «shake_part__L17»,
    fn_idx% «shake_part__L18», fn_idx% «shake_part__L19», fn_idx% «shake_part__L20»,
    fn_idx% «shake_part__L21», fn_idx% «shake_part__L22», fn_idx% «shake_part__L23»,
    fn_idx% «shake_part__L24», fn_idx% «shake_part__L25», fn_idx% «shake_part__L26»,
    fn_idx% «shake_part__L27», fn_idx% «shake_part__L28», fn_idx% «shake_part__L29»,
    fn_idx% «shake_part__L30», fn_idx% «shake_part__L31», fn_idx% «shake_part__L32»,
    fn_idx% «shake_part__L33», fn_idx% «shake_part__L34», fn_idx% «shake_part__L35»,
    fn_idx% «shake_part__L36», fn_idx% «shake_part__L37», fn_idx% «shake_part__L38»,
    fn_idx% «shake_part__L39», fn_idx% «shake_part__L40», fn_idx% «shake_part__L41»,
    fn_idx% «shake_part__L42», fn_idx% «shake_part__L43», fn_idx% «shake_part__L44»,
    fn_idx% «shake_part__L45», fn_idx% «shake_part__L46», fn_idx% «shake_part__L47»,
    fn_idx% «shake_part__L48», fn_idx% «shake_part__L49», fn_idx% «shake_part__L50»,
    fn_idx% «shake_part__L51», fn_idx% «shake_part__L52», fn_idx% «shake_part__L53»,
    fn_idx% «shake_part__L54», fn_idx% «shake_part__L55», fn_idx% «shake_part__L56»,
    fn_idx% «shake_part__L57», fn_idx% «shake_part__L58», fn_idx% «shake_part__L59»,
    fn_idx% «shake_part__L60», fn_idx% «shake_part__L61»]

/-- The levels of the part `a = 2^L - 2 + bits`: `L`. -/
def partLevels (a : ℕ) : ℕ :=
  if 30 ≤ a then 5 else if 14 ≤ a then 4 else if 6 ≤ a then 3 else if 2 ≤ a then 2 else 1

theorem partLevels_le (a : ℕ) : partLevels a ≤ 6 := by
  unfold partLevels
  split_ifs <;> omega

/-- The order bits of the part `a`. -/
def partBits (a : ℕ) : ℕ := a - (2 ^ partLevels a - 2)

/-! ## A level -/

/-- The first value of level `r`, its sibling's first cell: after the node's loads and the levels
before, a level `21` values and one more at bit `1`, level `0` five more for the padding run. -/
def shC : ℕ → ℕ → ℕ
  | _, 0 => 4
  | k, r + 1 => shC k r + 21 + k / 2 ^ r % 2 + (if r = 0 then 5 else 0)

/-- The first of the thirteen cells level `r`'s `KECCAK` writes. -/
def shO (k r : ℕ) : ℕ := shC k (r + 1) - 13

/-- Cell `j` of the node entering level `r`: the loaded cells, or the state the level before
wrote. -/
def shNode (k r j : ℕ) : ℕ := if r = 0 then 1 + j else shO k (r - 1) + j

/-- The padding run's first value, after level `0`'s own. -/
def shPr (k : ℕ) : ℕ := 12 + k % 2

/-- The levels before `r` at bit `0`. -/
def shZ : ℕ → ℕ → ℕ
  | _, 0 => 0
  | k, r + 1 => shZ k r + (1 - k / 2 ^ r % 2)

/-- A node's `KECCAK` with the node on the left: read and written in the odd layout. -/
def shFlagsL : KeccakFlags := { odd := true, outOdd := true, state := true }

/-- A node's `KECCAK` with the node on the right: read in the even layout, written in the odd
one. -/
def shFlagsR : KeccakFlags := { outOdd := true, state := true }

/-- The cells level `r`'s `KECCAK` reads: the block's nine, the zero capacity and value slots. -/
def shIns (k r : ℕ) : List V :=
  let c := shC k r
  (if k / 2 ^ r % 2 = 0 then
      [V.n (shNode k r 0), .n (shNode k r 1), .n (shNode k r 2), .n c, .n (c + 2), .n (c + 4),
        .n (c + 5), .n (c + 6), .n (c + 7)]
    else
      [V.n c, .n (c + 2), .n (c + 7), .n (shNode k r 1), .n (c + 3), .n (c + 4), .n (c + 5),
        .n (c + 6), .n (c + 8)]) ++
    [.n (shPr k + 1), .n (shPr k + 2), .n (shPr k + 3), .n (shPr k + 4)] ++ oqZeroSlots (shPr k)

/-- The cells level `r`'s `KECCAK` writes. -/
def shOuts (k r : ℕ) : List V := (List.range 13).map fun j ↦ V.n (shO k r + j)

/-- Level `r`'s statements before its `KECCAK`: the sibling hinted, its middle cell in `K`, and
the cells the block reads beside the node's and the sibling's. -/
def shPrepT (k r : ℕ) : List Stmt :=
  let c := shC k r
  [.atom (.hint (.witness "lean_pcs_siblings" (.stack [.n c, .n (c + 1), .n (c + 2)]))),
    .atom (.assertInK (.n (c + 1)) (.n (c + 1)))] ⧺
  (if k / 2 ^ r % 2 = 0 then
    [.atom (.const (.n (c + 3)) (word 0 31)), .atom (.add (.n (c + 4)) (.n (c + 1)) (.n (c + 3))),
      .atom (.const (.n (c + 5)) (word 0 0)), .atom (.const (.n (c + 6)) (word 0 0)),
      .atom (.const (.n (c + 7)) (word 0 (2 ^ 63)))]
  else
    [.atom (.copy (.n (c + 3)) (.n (shNode k r 2))), .atom (.const (.n (c + 4)) (word 31 0)),
      .atom (.const (.n (c + 5)) (word 0 0)), .atom (.const (.n (c + 6)) (word 0 0)),
      .atom (.add (.n (c + 7)) (.n (c + 1)) (.n (shNode k r 0))),
      .atom (.const (.n (c + 8)) (word (2 ^ 63) 0))])

/-- Level `r`'s `KECCAK`. -/
def shKeccak (k r : ℕ) : Atom :=
  .keccak (shIns k r) (shOuts k r) (if k / 2 ^ r % 2 = 0 then shFlagsL else shFlagsR)

/-- **Level `r` of a window of order bits `k`.** -/
def shLevelT (k r : ℕ) : List Stmt :=
  shPrepT k r ⧺ (if r = 0 then oqPadT (shPr k) else []) ⧺ [.atom (shKeccak k r)]

/-! ## The run and the body -/

/-- The run's address's value: after the levels. -/
def shA (k levels : ℕ) : ℕ := shC k levels

/-- Cell `i` of the run: block `r = i / LEAN_PCS_BLK` holds the node entering level `r`, the rest of
the state it lies in, the level's sibling and the four cells after it; the block after the last
level's the state above. A cell no statement writes is a value numbered after the address. -/
def shRunCell (k levels i : ℕ) : V :=
  let A := shA k levels
  let r := i / 20
  let j := i % 20
  if r < levels then
    if j < 3 then .n (shNode k r j)
    else if j < 13 then (if r = 0 then .n (A + j - 2) else .n (shNode k r j))
    else if j < 16 ∨ k / 2 ^ r % 2 = 1 then .n (shC k r + (j - 13))
    else if j = 19 then .n (A + 11 + shZ k r)
    else .n (shC k r + (j - 12))
  else if i < 20 * levels + 13 then .n (shNode k levels (i - 20 * levels))
  else .n (A + 11 + shZ k levels + (i - (20 * levels + 13)))

/-- The run's cells, `LEAN_PCS_RUN` of them. -/
def shRun (k levels : ℕ) : List V := (List.range 133).map (shRunCell k levels)

/-- The returned value: after the address and the run's unwritten cells. -/
def shRet (k levels : ℕ) : ℕ := shA k levels + 11 + shZ k levels + (120 - 20 * levels)

/-- The body's atoms: the node's loads, the levels, the run's address and its copy. -/
def shakeLevelsA (k levels : ℕ) : List Stmt :=
  [.atom (.load (.n 1) (.n 0) 0), .atom (.load (.n 2) (.n 0) 1), .atom (.load (.n 3) (.n 0) 2)] ⧺
    ((List.range levels).map (shLevelT k)).flatten ⧺
    [.atom (.frameAddr (.n (shA k levels)) (shRun k levels)),
      .atom (.copy (.n (shRet k levels)) (.n (shA k levels)))]

/-- **The body of `shake_window` and `shake_part`**: `levels` levels of order bits `k`. -/
def shakeLevelsT (k levels : ℕ) : List Stmt :=
  shakeLevelsA k levels ⧺ [.ret [.n (shRet k levels)]]

/-- The functions' parameter: `node`. -/
def shakeParams : List V := [.n 0]

end
end LeanVM.Guest.B1.LeanPcs
