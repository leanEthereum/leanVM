/-
  LeanVM.Guest.B1.Sig.SphincsRef

  `verify_lean_sphincs`'s reference commands, read from the guest's source.
-/

module

public import LeanVM.Guest.B1.Sig.SpLayerRef
public import LeanVM.Guest.B1.Sig.SpValues
public import LeanVM.Guest.B1.Sig.SphincsSig
public import LeanVM.Guest.Ref.Keccak
public import LeanVM.Guest.CoreRef
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts
public import LeanVM.Guest.Data.NameStrings

/-!
# `verify_lean_sphincs`, from its source

`sphincsRef` is `verify_lean_sphincs(signer, tabs)` of `guests/lean_ethereum.py`, inline in
its loop, with its `@inline` helpers expanded, each a definition here (`spThNode` for `th_node`,
`spMdBits` for `sp_md_bits`, `spForsLow`, `spForsHigh`, `spForsTree`, `spLowPath`, `spTopWindow`),
as commands on named words (`LeanVM.Guest.Ref.Lang`).

* `canonical_claim` (`spCanon`): rows V1 and Q1 write the same state from `P` as a value slot and
  from the claim's cells `2` to `5` in the odd layout, `c[4]` is rebuilt from its pieces; the check
  row A range checks the pieces of `c[7]`, which is rebuilt from them. The claim's cells, `c[2]` plus
  `c[15]` third (`spC2`), hash to the two words at `signer` (`keccak_cells`, `sponge`).
* `H_msg` is one even row over `R ‖ claim ‖ frame` (`R`'s last two bytes, range checked and read in
  the window table, added to `D1`), writing `d` (`out_two`).
* FORS tree `ch` (`spForsTree`): its leaf index's two halves dispatched in turn. The low arm hashes
  the leaf over the hinted secret and nodes `1` to `5`, their address words the arm's constant plus
  the hinted `fq[z]`; the high arm pins `fq`, hashes nodes `6` to `10` and writes the root into the
  FORS key's grid. Each arm folds its bits into a digest cell's accumulator (`spMdBits`).
* The FORS key's three blocks over the grid `roots` (`spForsKey`) write the bottom layer's signed
  slot.
* The hypertree: per layer the call of `sp_layer` (`spLayerArgs`), then its path: a lower layer's
  one window of five nodes (`spLowPath`), the top layer's three windows (`spTopWindow`), their
  address words the arms' constants plus, in the top layer, the hinted `qt` cells the higher
  windows pin; each window's arm returns its index piece, written where the hinted one is, and its
  bits in digest cell `1`. The top node writes the root into the claim's cells `c[3]`, `c[4]` at byte
  `4`.
* The digest's cells are the accumulators, its last lane hinted in `K`.

A hint is a name; constants and the words computed from names (the T cells, the key cells, the
grid's edge cells, the tail run `NT`, `pa`) are terms; each `match` arm assigns the words every arm
writes (an accumulator, an index piece) by `Cmd.eq`, as does a store into a cell already written
(`fq`, `g`, `qt`, `d`). What the compiler folds is folded here: `0 + c` and `0 * g^n + c` (`c`),
`x + 0` (`x`).

A digest cell's accumulator is named by the step that writes it (`spAccLast`): step `2 ch + w` for
the half `w` of FORS tree `ch` (`0` the low one), `32 + l` for the lower layer `l`'s path, `34 + w`
for the top layer's window `w`.

The commands are not trusted: the link (`B1/Sig/SphincsLinks*.lean`) ties the loop's statements to
them.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

@[expose] public section

/-! ## Constants -/

/-- `g^31` and `g^7`, the bounds of range checks below `32` and `8`. -/
def bound32W : E := word (2 ^ 31) 0
def bound8W : E := word (2 ^ 7) 0

/-- `HI32_X16`, a value read's cell `4` to its piece; `canonical_claim`'s frame bytes in `c[4]`
(`SP_D3_FRAME`); `c[7]`'s constant bytes (`SP_PAD7`). -/
def hi32x16W : E := wordN (guest_const% HI32_X16)
def spD3Frame : E := wordN (guest_const% SP_D3_FRAME)
def spPad7 : E := wordN (guest_const% SP_PAD7)

/-- `H_msg`'s frame cells (`SP_FRAME_0`, `SP_FRAME_1`). -/
def spFrame0 : E := wordN (guest_const% SP_FRAME_0)
def spFrame1 : E := wordN (guest_const% SP_FRAME_1)

/-- The address types (`SP_TREE_TYPE`, `SP_FORS_TYPE`, `SP_ROOTS_TYPE`). -/
abbrev spTreeType : ℕ := guest_const% SP_TREE_TYPE
abbrev spForsType : ℕ := guest_const% SP_FORS_TYPE
abbrev spRootsType : ℕ := guest_const% SP_ROOTS_TYPE

/-- FORS's trees, their height, a half's bits and arms. -/
abbrev spTrees : ℕ := guest_const% SP_FORS_TREES
abbrev spHeight : ℕ := guest_const% SP_FORS_HEIGHT
abbrev spHalf : ℕ := guest_const% SP_FORS_HALF
abbrev spArms : ℕ := guest_const% SP_FORS_ARMS

/-- The FORS key's grid cells (`SP_ROOTS`). -/
abbrev spRootCells : ℕ := guest_const% SP_ROOTS

/-- A node's tail run `NT`: byte `76`'s padding (`PAD_NODE`, `2^96`, the word `(0, 2^32)`), zeros. -/
def spNT : List (Tm SphName) := [.const (word 0 (2 ^ 32)), kn 0, kn 0, kn 0]

/-- `c + t`, the compiler's sum of a constant and a word: `t` alone at `c = 0`. -/
def addK (c : ℕ) (t : Tm SphName) : Tm SphName := if c = 0 then t else .add (kn c) t

/-! ## Nodes -/

/-- **`th_node`**: node `z` over the slot `cur[2 z - 2..2 z]` and its sibling `sib[2 z - 2..2 z]`,
the left one by `bit`, T cell `t`, address word `a`, the tail run `NT`; it writes the fresh slot
`cur[2 z..2 z + 2]` (`place_0`), or the cells `out` at byte `2 c`. -/
def spThNode (t a : Tm SphName) (cur sib : ℕ → Tm SphName) (z bit : ℕ)
    (out : Option (List (Tm SphName) × Fin 8)) : Cmd SphName :=
  let x : List (Tm SphName) := [cur (2 * z - 2), cur (2 * z - 1)]
  let s : List (Tm SphName) := [sib (2 * z - 2), sib (2 * z - 1)]
  let ins := if bit = 0 then thIns (sv (.c 0)) t a spNT x s else thIns (sv (.c 0)) t a spNT s x
  match out with
  | some (o, c) => .keccak ins o (thFlags c)
  | none => .keccak ins [cur (2 * z), cur (2 * z + 1)] (thFlags 0)

/-! ## The digest's bits -/

/-- **`sp_md_bits`'s constant**: what digest cell `q` holds of FORS leaf `ch`'s half `w` at the
value `k`. The leaf's bits run most significant first from digest bit `10 ch`, so the half's lowest
is digest bit `p`, the others below it: in `p`'s byte from bit `7 - p mod 8` up, then in the byte
before from bit `0` up. -/
def spMdBits (ch w k q : ℕ) : ℕ :=
  let p := spHeight * ch + spHeight - 1 - spHalf * w
  let n := p % 8 + 1
  if n / spHalf ≠ 0 then
    if p / 128 = q then k * 2 ^ (8 * (p / 8 % 16) + 7 - p % 8) else 0
  else
    (if p / 128 = q then k % 2 ^ n * 2 ^ (8 * (p / 8 % 16) + 7 - p % 8) else 0) +
      (if (p / 8 - 1) / 16 = q then k / 2 ^ n * 2 ^ (8 * ((p / 8 - 1) % 16)) else 0)

/-- The step that last wrote digest cell `q`'s accumulator before step `s`, if any: cell `0` the
FORS trees' `0` to `12` (steps `0` to `25`), cell `1` tree `12`'s low half (step `24`), then trees
`13` to `15` and the paths (steps `26` on). -/
def spAccLast (q s : ℕ) : Option ℕ :=
  if q = 0 then (if s = 0 then none else some (s - 1))
  else if s ≤ 24 then none else if s ≤ 26 then some 24 else some (s - 1)

/-- Digest cell `q`'s accumulator before step `s`, plus the constant `v`. -/
def spAccTerm (q s v : ℕ) : Tm SphName :=
  match spAccLast q s with
  | none => .const (wordN v)
  | some s' => if v = 0 then sv (.acc q s') else .add (sv (.acc q s')) (.const (wordN v))

/-- Step `s` writes cell `q`'s accumulator. -/
def spAccEq (q s v : ℕ) : Cmd SphName := .eq (sv (.acc q s)) (spAccTerm q s v)

/-! ## FORS -/

/-- `tf`, `tr`: `c[1] + y (key0 + t)`. -/
def spT0 (t : ℕ) : Tm SphName := .add (sv (.c 1)) (.mul (.const yW) (.add (spKeyTm 0) (kn t)))

/-- Grid cell `k` of the FORS key: `y·re[0]` at `0`, `re[1] + y` at the last, else hinted. -/
def spRoot (k : ℕ) : Tm SphName :=
  if k = 0 then .mul (.const yW) (sv (.re 0))
  else if k = spRootCells - 1 then .add (sv (.re 1)) (.const yW)
  else sv (.roots k)

/-- Tree `ch`'s node `z`'s constant: `z x^24`, `BE32` of the index bits `own` and of the tree. -/
def spForsK (ch own z : ℕ) : ℕ := z * 2 ^ 24 + own + beWordN ch spHeight z

/-- **`sp_fors_low`**: tree `ch`'s leaf over its hinted secret and its nodes `1` to `5`, ordered by
the bits of `b`, the leaf index's low half; node `z`'s address word the arm's constant plus `fq[z]`. -/
def spForsLow (ch b : ℕ) : List (Cmd SphName) :=
  unroll 0 (spHalf + 1) fun z =>
    let a := addK (spForsK ch (beWordN b 0 z) z) (sv (.fq ch z))
    if z = 0 then
      [.keccak (thIns (sv (.c 0)) (spT0 spForsType) a zeroRun [sv (.fsec ch 0), sv (.fsec ch 1)] pad1)
        [sv (.fcur ch 0), sv (.fcur ch 1)] (thFlags 0)]
    else [spThNode (spT0 spForsType) a (fun k => sv (.fcur ch k)) (fun k => sv (.fsib ch k)) z
      (b / 2 ^ (z - 1) % 2) none]

/-- **`sp_fors_high`**: the pins `fq[z] = be_word(h, 5, z)`, then nodes `6` to `10` ordered by the
bits of `h`, the leaf index's high half, their address words the arm's constants; the top node
writes the root into the FORS key's grid at byte `40 + 18 ch` of its input. -/
def spForsHigh (ch h : ℕ) : List (Cmd SphName) :=
  unroll 0 (spHalf + 1) (fun z => [.eq (sv (.fq ch z)) (kn (beWordN h spHalf z))]) ++
  unroll (spHalf + 1) (spHeight + 1) fun z =>
    let a := kn (spForsK ch (beWordN h spHalf z) z)
    let m := (8 + 18 * ch) / 16
    [spThNode (spT0 spForsType) a (fun k => sv (.fcur ch k)) (fun k => sv (.fsib ch k)) z
      (h / 2 ^ (z - 1 - spHalf) % 2)
      (if z = spHeight then some ([spRoot m, spRoot (m + 1)], ⟨(4 + ch) % 8, Nat.mod_lt _ (by decide)⟩)
       else none)]

/-- The digest cell tree `ch`'s leaf starts in. -/
def spCellOf (ch : ℕ) : ℕ := spHeight * ch / 128

/-- Whether tree `ch`'s leaf's low half reaches into the next digest cell (`sp_fors_low2`). -/
def spCrosses (ch : ℕ) : Bool := (spHeight * ch + spHeight - 1) / 128 != spHeight * ch / 128

/-- Arm `b` of tree `ch`'s low window (`sp_fors_low`, `sp_fors_low2`): its rows, then its
accumulators. -/
def spForsLowArm (ch b : ℕ) : List (Cmd SphName) :=
  let q := spCellOf ch
  spForsLow ch b ++ [spAccEq q (2 * ch) (spMdBits ch 0 b q)] ++
    (if spCrosses ch then [spAccEq (q + 1) (2 * ch) (spMdBits ch 0 b (q + 1))] else [])

/-- Arm `h` of tree `ch`'s high window: its rows, then its accumulator. -/
def spForsHighArm (ch h : ℕ) : List (Cmd SphName) :=
  spForsHigh ch h ++ [spAccEq (spCellOf ch) (2 * ch + 1) (spMdBits ch 1 h (spCellOf ch))]

/-- **`sp_fors_tree`**: tree `ch`'s low half's dispatch, then its high half's. -/
def spForsTree (ch : ℕ) : List (Cmd SphName) :=
  [.match_ (sv (.fw (2 * ch))) ((List.range spArms).map (spForsLowArm ch)),
    .match_ (sv (.fw (2 * ch + 1))) ((List.range spArms).map (spForsHighArm ch))]

/-- State cell `j` of the FORS key. -/
abbrev spFk (j : ℕ) : Tm SphName := sv (.fk j)

/-- The FORS key's last block's reads: the grid's last four cells and `CLOSE` over the state the
block before wrote. -/
def spForsKeyLastIns : List (Tm SphName) :=
  (List.range 4).map (fun j => .add (spRoot (15 + j)) (spFk (13 + j))) ++
    (List.range 4).map (fun j => spFk (17 + j)) ++ [.add (spFk 21) kClose] ++
    (List.range 4).map (fun j => spFk (22 + j)) ++ zeroRun

/-- The FORS key's last block, into the bottom layer's signed slot (`place_0`). -/
def spForsKeyLast : Cmd SphName :=
  .keccak spForsKeyLastIns [sv (.signed 0 0), sv (.signed 0 1)] (.ofBits { outTwo := true, place := some 0 })

/-- **The FORS key's three blocks**: the even row over `EP0`, `tr` and the grid's first seven cells;
the next nine XORed into the state, odd; the last four, the state's next cells and `CLOSE`, into
`signed0` (`place_0`). -/
def spForsKey : List (Cmd SphName) :=
  [.keccak ([sv (.c 0), spT0 spRootsType] ++ (List.range 7).map spRoot ++ zeroRun ++ zeroRun)
      ((List.range 13).map spFk) (.ofBits { outAll := true, outOdd := true }),
    .keccak ((List.range 9).map (fun j => .add (spRoot (6 + j)) (spFk j)) ++
        (List.range 4).map (fun j => spFk (9 + j)) ++ zeroRun)
      ((List.range 13).map fun j => spFk (13 + j)) (.ofBits { odd := true, outAll := true }),
    spForsKeyLast]

/-! ## The hypertree -/

/-- Layer `l`'s call. -/
def spLayerCall (l : ℕ) : Cmd SphName :=
  .call fn_idx% «sp_layer» spLayerR (spLayerArgs l) ((spLayerRetNames l).map .v)

/-- Layer `l`'s path slot `k`: the call's leaf at `0`, `1` (a copy), else its fresh slot. -/
def spCur (l k : ℕ) : Tm SphName := if k < 2 then sv (.leaf l k) else sv (.cur l k)

/-- Layer `l`'s T cell `ep_l + y (tree + SP_TREE_TYPE)`: tree `tree0`, `top`; the top layer's
`ep_2 + y SP_TREE_TYPE`, a folded constant. -/
def spTl (l : ℕ) : Tm SphName :=
  if l = 2 then .add (spEpTm 2) (.const (wordN (guest_const% Y_TOWER * spTreeType)))
  else .add (spEpTm l) (.mul (.const yW) (.add (if l = 0 then spTree0 else spTop) (kn spTreeType)))

/-- **`sp_low_path`**: lower layer `l`'s five nodes at the arm `b`, node `z`'s children ordered by
bit `z - 1` of `b`, its address word the arm's constant; the root writes the next layer's signed
slot. -/
def spLowPath (l b : ℕ) : List (Cmd SphName) :=
  unroll 1 6 fun z =>
    [spThNode (spTl l) (kn (z * 2 ^ 24 + beWordN (b % 32) 0 z)) (spCur l) (fun k => sv (.sib l k)) z
      (b / 2 ^ (z - 1) % 2)
      (if z = 5 then some ([sv (.signed (l + 1) 0), sv (.signed (l + 1) 1)], 0) else none)]

/-- Arm `b` of lower layer `l`'s window: its path, its leaf `b mod 32` into `hx[l]`, and `b` at digest
byte `7 - l` of cell `1`. -/
def spLowArm (l b : ℕ) : List (Cmd SphName) :=
  spLowPath l b ++ [.eq (sv (.hx l)) (kn (b % 32)), spAccEq 1 (32 + l) (b * 2 ^ (8 * (7 - l)))]

/-- The top layer's windows: their low level, their levels, their bits' place in digest cell `1`,
their arms. -/
def spTopLo (w : ℕ) : ℕ := if w = 0 then 0 else if w = 1 then 3 else 11
def spTopN (w : ℕ) : ℕ := if w = 0 then 3 else if w = 1 then 8 else 7
def spTopAt (w : ℕ) : ℕ := if w = 0 then 53 else if w = 1 then 40 else 32
def spTopArms (w : ℕ) : ℕ := if w = 0 then 8 else 256

/-- `pa[z]`, window `0`'s part of node `z + 1`'s address word: `qt[z] + qt[z + 3]`. -/
def spPa (z : ℕ) : Tm SphName := .add (sv (.qt z)) (sv (.qt (z + 3)))

/-- The index piece window `w`'s arm `b` returns: `h g^n + (b mod 2^n)`, `h` the piece above it
(`hx[H3]`, `hx[H11]`, none). -/
def spTopIdx (w b : ℕ) : Tm SphName :=
  let v := b % 2 ^ spTopN w
  if w = 2 then kn v
  else
    let hi : Tm SphName := .mul (sv (.hx (w + 3))) (gk (spTopN w))
    if v = 0 then hi else .add hi (kn v)

/-- **`sp_top_window`**: window `w`'s nodes at the arm `b`, node `z = lo + r + 1` ordered by bit `r`
of `b`, its address word the arm's constant plus, below the top window, `pa` or `qt`; the top node
writes the root into `c[3]`, `c[4]` at byte `4`. Then the pins: `g[w]`, and the `qt` cells of the
windows below. -/
def spTopWindow (w b : ℕ) : List (Cmd SphName) :=
  let n := spTopN w
  let lo := spTopLo w
  unroll 0 n (fun r =>
    let z := lo + r + 1
    let k := z * 2 ^ 24 + beWordN (b % 2 ^ n) lo z
    let a : Tm SphName := if w = 0 then .add (kn k) (spPa (z - 1)) else if w = 1 then .add (kn k) (sv (.qt (z + 2)))
      else kn k
    [spThNode (spTl 2) a (spCur 2) (fun k => sv (.sib 2 k)) z (b / 2 ^ r % 2)
      (if w = 2 ∧ r + 1 = n then some ([sv (.c 3), sv (.c 4)], 2) else none)]) ++
  [.eq (sv (.g w)) (kn (be24N (b % 2 ^ n) lo))] ++
  (if w = 1 then unroll 1 4 fun z => [.eq (sv (.qt (z - 1))) (kn (beWordN b 3 z))]
   else if w = 2 then unroll 1 12 fun z => [.eq (sv (.qt (z + 2))) (kn (beWordN (b % 128) 11 z))]
   else [])

/-- Arm `b` of the top layer's window `w`: its rows and pins, its index piece, its bits in digest
cell `1`. -/
def spTopArm (w b : ℕ) : List (Cmd SphName) :=
  spTopWindow w b ++ [.eq (sv (.hx (w + 2))) (spTopIdx w b), spAccEq 1 (34 + w) (b * 2 ^ spTopAt w)]

/-- **The hypertree**: per layer its call and its path's dispatches. -/
def spLayers : List (Cmd SphName) :=
  [spLayerCall 0, .match_ (sv (.win 0)) ((List.range 256).map (spLowArm 0)),
    spLayerCall 1, .match_ (sv (.win 1)) ((List.range 32).map (spLowArm 1)),
    spLayerCall 2] ++
  unroll 0 3 fun w => [.match_ (sv (.win (w + 2))) ((List.range (spTopArms w)).map (spTopArm w))]

/-! ## The prologue and the digest -/

/-- `canonical_claim`'s state cell `j`, and the check row A's output cell (`spare`). -/
abbrev spSt (j : ℕ) : Tm SphName := sv (.tmp j)
abbrev spSpare : Tm SphName := sv (.tmp 13)

/-- The claim's cell `2`, `c[2] + c[15]`, which `canonical_claim` returns. -/
def spC2 : Tm SphName := .add (sv (.c 2)) (sv (.c 15))

/-- The hashed cells: the hinted cells `0` to `7`, the third `spC2`. -/
def spCellTms : List (Tm SphName) := (List.range 8).map fun i => if i = 2 then spC2 else sv (.c i)

/-- Four zero cells, then the cells `a`, `b`, `c`, `d`, then a zero cell: a check row's message. -/
def spMsg4 (a b c d : ℕ) : List (Tm SphName) :=
  [kn 0, kn 0, kn 0, kn 0, sv (.c a), sv (.c b), sv (.c c), sv (.c d), kn 0]

/-- **`canonical_claim(c, SP_D3_FRAME)`, then the check row A and `c[7]`'s rebuild**: V1, even and
`val`, over `c[8..12]`, the slots `x0 = c[14..16]` and `x1 = c[0..2]` (`P`), and Q1, odd, over
`c[2..6]`, both writing the state's thirteen cells; `c[4] = c[15] + c[12] HI32_X16 + SP_D3_FRAME`;
A, `val`, over `c[12..16]`, the slots `c[15..17]` and `c[16..18]`, into `spare`;
`c[7] = c[16] + c[17] g^16 + SP_PAD7`. -/
def spCanon : List (Cmd SphName) :=
  [.keccak (spMsg4 8 9 10 11 ++ zeroRun ++ [sv (.c 14), sv (.c 15), sv (.c 0), sv (.c 1)])
      ((List.range 13).map spSt) (.ofBits { val := true, outAll := true }),
    .keccak (spMsg4 2 3 4 5 ++ zeroRun ++ zeroRun) ((List.range 13).map spSt)
      (.ofBits { odd := true, outAll := true }),
    .eq (sv (.c 4)) (.add (.add (sv (.c 15)) (.mul (sv (.c 12)) (.const hi32x16W))) (.const spD3Frame)),
    .keccak (spMsg4 12 13 14 15 ++ zeroRun ++ [sv (.c 15), sv (.c 16), sv (.c 16), sv (.c 17)]) [spSpare]
      (.ofBits { val := true }),
    .eq (sv (.c 7)) (.add (.add (sv (.c 16)) (.mul (sv (.c 17)) (gk 16))) (.const spPad7))]

/-- A byte hinted in the exponent (`byte_value`): its range check below `256`, then the byte
table's word. -/
def spByte (j : ℕ) : List (Cmd SphName) :=
  [.range (sv (.rand (1 + j))) (sv (.rcr j 0)) (sv (.rcr j 1)) (sv (.rcr j 2)) (.const bound256W),
    .load (sv (.rbyte j)) (.mul (sv .bb) (sv (.rand (1 + j)))) 0]

/-- `d1 = c2 + R[16] + R[17] g^8`. -/
def spD1 : Tm SphName := .add (.add spC2 (sv (.rbyte 0))) (.mul (sv (.rbyte 1)) (gk 8))

/-- `H_msg`'s row: the even layout over `R[0..16]`, `D1`, the claim's cells `3`, `4`, the frame's two
cells, the claim's cells `5` to `7`; its two output cells. -/
def spDigCmd : Cmd SphName :=
  .keccak ([sv (.rand 0), spD1, sv (.c 3), sv (.c 4), .const spFrame0, .const spFrame1, sv (.c 5),
      sv (.c 6), sv (.c 7)] ++ zeroRun ++ zeroRun) [sv (.d 0), sv (.d 1)] (.ofBits { outTwo := true })

/-- The index windows' range checks' bounds: a byte, `32`, `8`, then bytes. -/
def spWinBound (j : ℕ) : E := if j = 1 then bound32W else if j = 2 then bound8W else bound256W

/-- The prologue: the claim's cells pinned (`spCanon`), its words read and its cells hashed, the
index windows' range checks, `R`'s bytes, `H_msg`, the FORS windows' range checks, the FORS grid's
edges in `K`. -/
def spPrologue : List (Cmd SphName) :=
  spCanon ++ [.load (sv (.sk 0)) (sv .signer) 0, .load (sv (.sk 1)) (sv .signer) 1] ++
  sponge (fun _ => kn 0) spCellTms 8 [sv (.sk 0), sv (.sk 1)] ++
  unroll 0 5 (fun j =>
    [.range (sv (.win j)) (sv (.rcw j 0)) (sv (.rcw j 1)) (sv (.rcw j 2)) (.const (spWinBound j))]) ++
  unroll 0 2 spByte ++ [spDigCmd] ++
  unroll 0 (2 * spTrees) (fun i =>
    [.range (sv (.fw i)) (sv (.rcf i 0)) (sv (.rcf i 1)) (sv (.rcf i 2)) (.const bound32W)]) ++
  [.inK (sv (.re 0)) (sv (.re 1))]

/-- **The digest's cells**: the accumulators, the last lane hinted in `K`. -/
def spDigest : List (Cmd SphName) :=
  [.inK (sv .junk) (sv .junk), .eq (sv (.d 0)) (sv (.acc 0 25)),
    .eq (sv (.d 1)) (.add (sv (.acc 1 36)) (.mul (sv .junk) (.const yW)))]

/-- **`verify_lean_sphincs(signer, tabs)`'s commands.** -/
def sphincsRef : List (Cmd SphName) :=
  spPrologue ++ unroll 0 spTrees spForsTree ++ spForsKey ++ spLayers ++ spDigest

end
end LeanVM.Guest.B1.Sig
