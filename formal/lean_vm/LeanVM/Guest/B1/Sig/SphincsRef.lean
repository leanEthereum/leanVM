/-
  LeanVM.Guest.B1.Sig.SphincsRef

  `verify_lean_sphincs`'s reference commands, read from the guest's source.
-/

module

public import LeanVM.Guest.B1.Sig.SpLayerRef
public import LeanVM.Guest.B1.Sig.SpDigestBits
public import LeanVM.Guest.Ref.Keccak
public import LeanVM.Guest.Data.NameStrings
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts

/-!
# `verify_lean_sphincs`, from its source

`sphincsRef` is `verify_lean_sphincs(signer, tabs)` of `guests/lean_ethereum.py`, inline in its
loop, with its `@inline` helpers expanded (`th_value`, `th_node`, `stream_hash`, `claim_cells`,
`range_row`, `sp_md_bits`, `sp_fors_low`, `sp_fors_high`, `sp_low_path`, `sp_top_window`), as
commands on named words (`LeanVM.Guest.Ref.Lang`).

* The claim's hint `h` is in `K` (`assert_in_k`); four `range_row`s bound its 32-bit words and the
  digest's last four bytes; the digest's bits no window reads are range checked (`spJunkRanges`).
* `claim_cells` builds the claim's five cells, stored at `signer`, and the digest input's cells
  from `h` and `rnd[1]`; `H_msg` is one `two` row over `R ‖ claim ‖ frame` (`spDigCmd`).
* The index's parts `hx` and windows `wins` are hinted; the key cells `t0 t1 t2`, `kp0 kp1 kp2`
  are sums of them (`spTc`, `spKp`). Each arm of a window's dispatch pins its parts.
* FORS tree `ch` (`spForsTree`): its leaf index's two halves dispatched in turn. The low arm hashes
  the leaf over the hinted secret and nodes `1` to `5`, their address cells the arm's constant plus
  `kp0` and the hinted `fq[z]`; the high arm pins `fq`, hashes nodes `6` to `10` and writes the root
  where the FORS key's stream holds it. Each arm folds its bits into a digest cell's accumulator.
* The FORS key's three blocks (`spForsKey`, `stream_hash`) write the bottom layer's signed slot.
* The hypertree: per layer the call of `sp_layer` (`spLayerArgs`), then its path: a lower layer's
  one window of five nodes (`spLowArm`), the top layer's three windows (`spTopArm`), the top node
  writing the root into the digest input's cells `2`, `3`.
* The digest's cells: the accumulators, and the hinted bits `tabs[junk[j]]`.

A hint is a name; constants and the words computed from names are terms. The commands are not
trusted: the link (`B1/Sig/SphincsLinks*.lean`) ties the loop's statements to them.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

@[expose] public section

/-! ## Constants -/

/-- A name of `verify_lean_sphincs`. -/
abbrev sv (x : SphName) : Tm SphName := .v x

/-- `g^31`, `g^63`, `g^127` and `g^7`, the bounds of range checks below `32`, `64`, `128` and `8`. -/
def bound32W : E := word (2 ^ 31) 0
def bound64W : E := word (2 ^ 63) 0
def bound128W : E := word 9223372036854775983 0
def bound8W : E := word (2 ^ 7) 0

/-- The address types and the frame (`SP_TREE_TYPE`, `SP_FORS_TYPE`, `SP_ROOTS_TYPE`, `SP_FRAME0`,
`SP_FRAME`). -/
abbrev spTreeType : ℕ := guest_const% SP_TREE_TYPE
abbrev spForsType : ℕ := guest_const% SP_FORS_TYPE
abbrev spRootsType : ℕ := guest_const% SP_ROOTS_TYPE
abbrev spFrame0 : ℕ := guest_const% SP_FRAME0
abbrev spFrame : ℕ := guest_const% SP_FRAME

/-- FORS's trees (`SP_FORS_TREES`), their height, a half's bits and arms, the stream's last cell. -/
abbrev spTrees : ℕ := guest_const% SP_FORS_TREES
abbrev spHeight : ℕ := guest_const% SP_FORS_HEIGHT
abbrev spHalf : ℕ := guest_const% SP_FORS_HALF
abbrev spArms : ℕ := guest_const% SP_FORS_ARMS
abbrev spRootsLast : ℕ := guest_const% SP_ROOTS_LAST

/-- `y`, as a term. -/
abbrev yTm {X : Type} : Tm X := .const yW

/-- `BE32(v)` where an address's `w3` sits (`be_word`): its first two bytes at cell `2`'s bits `48`
to `64`, its last two at `64` to `80`. -/
def spBeWord (v : ℕ) : ℕ :=
  v / 2 ^ 24 % 256 * 2 ^ 48 + v / 2 ^ 16 % 256 * 2 ^ 56 + v / 2 ^ 8 % 256 * 2 ^ 64 + v % 256 * 2 ^ 72

/-- `BE32(v)` where cell `1`'s high limb holds a tree's last four bytes (`be_tree`). -/
def spBeTree (v : ℕ) : ℕ :=
  v / 2 ^ 24 % 256 * 2 ^ 8 + v / 2 ^ 16 % 256 * 2 ^ 16 + v / 2 ^ 8 % 256 * 2 ^ 24 + v % 256 * 2 ^ 32

/-! ## The claim -/

/-- The hint's cell `k`, `rnd`'s `j`. -/
abbrev spH (k : ℕ) : Tm SphName := sv (.h k)

/-- `q = h[3] + x^32 h[4]`. -/
def spQ : Tm SphName := .add (spH 3) (.mul (gk 32) (spH 4))

/-- The digest input's cells `1`, `2`, `3`, `5`, `6`, `7` (`claim_cells`, `r = rnd[1]`, `tail = 1`). -/
def spDg1 : Tm SphName :=
  .add (.add (sv (.rnd 1)) (.mul (gk 32) (spH 0))) (.mul yTm (.add (spH 1) (.mul (gk 32) (spH 2))))
def spDg2 : Tm SphName := .add spQ (.mul yTm (spH 6))
def spDg3 : Tm SphName := .add (spH 7) (.mul yTm (.add (spH 5) (.const (wordN spFrame0))))
def spDg5 : Tm SphName := .add (spH 8) (.mul yTm (spH 9))
def spDg6 : Tm SphName := .add (spH 10) (.mul yTm (spH 11))
def spDg7 : Tm SphName := .add (spH 12) yTm

/-- The hashes' first cell `P[0..16]` (`claim_cells`' return). -/
def spC0 : Tm SphName :=
  .add (.add (spH 0) (.mul (gk 32) (spH 1))) (.mul yTm (.add (spH 2) (.mul (gk 32) (spH 3))))

/-- The claim's five cells (`claim_cells`, stored at `signer`). -/
def spRawTms : List (Tm SphName) :=
  [.add (spH 6) (.mul yTm (spH 7)), .add (.add spDg1 (sv (.rnd 1))) (spH 5), .add spQ (.mul yTm (spH 8)),
    .add (spH 9) (.mul yTm (spH 10)), .add (spH 11) (.mul yTm (spH 12))]

/-- `range_row(u32a, u32b, u16, u48)`: its reads bound four values in `K`, its output unused. -/
def spRangeRow (r : ℕ) (u32a u32b u16 u48 : Tm SphName) : Cmd SphName :=
  .keccak ([kn 0, kn 0, u16, kn 0, kn 0, u48, kn 0, kn 0, kn 0] ++ zeroRun ++ [kn 0, u32a, kn 0, u32b])
    [sv (.spare r 0), sv (.spare r 1)] (thFlags 0)

/-- The four `range_row`s, over the hint's pairs `h[0..2]`, `h[2..4]`, `h[4..6]` and `rnd[1]`,
`junk[0]`. -/
def spRangeRows : List (Cmd SphName) :=
  [spRangeRow 0 (spH 0) (spH 1) (.mul yTm (sv (.edge 3))) (.mul (sv (.edge 1)) (gk 16)),
    spRangeRow 1 (spH 2) (spH 3) (.mul yTm (sv (.edge 5))) (kn 0),
    spRangeRow 2 (spH 4) (spH 5) (.mul yTm (sv (.edge 7))) (kn 0),
    spRangeRow 3 (sv (.rnd 1)) (sv (.junk 0)) (kn 0) (kn 0)]

/-- The assertions on the hinted words: all in `K`. -/
def spInK : List (Cmd SphName) :=
  unroll 0 6 (fun k => [.inK (spH (2 * k)) (spH (2 * k + 1))]) ++
  [.inK (spH 12) (sv (.rnd 1)), .inK (sv (.junk 0)) (sv (.edge 0))] ++
  unroll 0 3 (fun k => [.inK (sv (.edge (2 * k + 1))) (sv (.edge (2 * k + 2)))]) ++
  [.inK (sv (.edge 7)) (sv (.edge 7))]

/-- The range checks of `junk[1..4]`: below `256`, `64`, `128`, `8`. -/
def spJunkRanges : List (Cmd SphName) :=
  [.range (sv (.junk 1)) (sv (.rcj 0 0)) (sv (.rcj 0 1)) (sv (.rcj 0 2)) (.const bound256W),
    .range (sv (.junk 2)) (sv (.rcj 1 0)) (sv (.rcj 1 1)) (sv (.rcj 1 2)) (.const bound64W),
    .range (sv (.junk 3)) (sv (.rcj 2 0)) (sv (.rcj 2 1)) (sv (.rcj 2 2)) (.const bound128W),
    .range (sv (.junk 4)) (sv (.rcj 3 0)) (sv (.rcj 3 1)) (sv (.rcj 3 2)) (.const bound8W)]

/-- The claim's five cells stored at `signer`. -/
def spStores : List (Cmd SphName) :=
  unroll 0 5 (fun k => [.load (spRawTms.getD k (kn 0)) (sv .signer) k])

/-- **`H_msg`'s row**: the even layout over `R[0..16]`, the digest input's cells, the frame's
cells and `CLOSE`; its two output cells. -/
def spDigCmd : Cmd SphName :=
  .keccak ([sv (.rnd 0), spDg1, spDg2, spDg3, cn spFrame, spDg5, spDg6, spDg7, kClose] ++ zeroRun ++
      [kn 0, kn 0, kn 0, kn 0]) [sv (.d 0), sv (.d 1)] (.mk { two := true } rfl)

/-! ## The index's windows -/

/-- The index windows' range checks' bounds: `32`, `32`, `128`, `128`, `64`. -/
def spWinBound (j : ℕ) : E := if j < 2 then bound32W else if j < 4 then bound128W else bound64W

/-- The windows' range checks. -/
def spWinRanges : List (Cmd SphName) :=
  unroll 0 5 fun j =>
    [.range (sv (.win j)) (sv (.rcw j 0)) (sv (.rcw j 1)) (sv (.rcw j 2)) (.const (spWinBound j))]

/-- The hashes' cell `1` and the key pair's cell, per layer: `t_l` is `h[4]` plus the layer's bits
and `y` times the tree's bytes, `kp_l` the key pair's. -/
def spTc (l : ℕ) : Tm SphName :=
  if l = 0 then
    .add (spH 4) (.mul yTm (.add (.add (.add (sv (.hx 2)) (sv (.hx 6))) (sv (.hx 10))) (.mul (gk 32) (sv (.hx 1)))))
  else
    .add (.add (spH 4) (kn (2 ^ (31 + l)))) (.mul yTm (.add (.add (sv (.hx (l + 2))) (sv (.hx (l + 6)))) (sv (.hx (l + 10)))))

def spKp (l : ℕ) : Tm SphName :=
  if l = 0 then .mul (gk 8) (sv (.hx 0)) else if l = 1 then .mul (gk 8) (sv (.hx 1))
  else .add (.add (sv (.hx 5)) (sv (.hx 9))) (sv (.hx 13))

/-! ## FORS -/

/-- `tf = t0 + SP_FORS_TYPE`, and the roots' `t0 + SP_ROOTS_TYPE`. -/
def spTf : Tm SphName := .add (spTc 0) (cn spForsType)
def spTr : Tm SphName := .add (spTc 0) (cn spRootsType)

/-- A node's address cell's constant part `z x^40 + BE32(v)`: two constants the compiler leaves
apart, one at `z = 0`. -/
def spInner (z v : ℕ) : Tm SphName :=
  if z = 0 then cn (spBeWord v) else .add (cn (z * 2 ^ 40)) (cn (spBeWord v))

/-- **`sp_fors_low`**: tree `ch`'s leaf over its hinted secret and its nodes `1` to `5`, ordered by
the bits of `b`, the leaf index's low half; node `z`'s address cell the arm's constant plus `fq[z]`. -/
def spForsLow (ch b : ℕ) : List (Cmd SphName) :=
  unroll 0 (spHalf + 1) fun z =>
    let a : Tm SphName := .add (.add (spKp 0) (sv (.fq ch z))) (spInner z (ch * 2 ^ (spHeight - z) + b / 2 ^ z))
    if z = 0 then
      [thValue spC0 spTf a [sv (.fsec ch 0), sv (.fsec ch 1)] [sv (.fcur ch 0), sv (.fcur ch 1)] 0]
    else
      let x : List (Tm SphName) := [sv (.fcur ch (2 * z - 2)), sv (.fcur ch (2 * z - 1))]
      let s : List (Tm SphName) := [sv (.fsib ch (2 * z - 2)), sv (.fsib ch (2 * z - 1))]
      let o : List (Tm SphName) := [sv (.fcur ch (2 * z)), sv (.fcur ch (2 * z + 1))]
      [if b / 2 ^ (z - 1) % 2 = 0 then thNode spC0 spTf a x s o 0 else thNode spC0 spTf a s x o 0]

/-- Where a node of tree `ch` at the top writes its root: the first two roots' slot `rv`, the others
the stream's cells (`rgrid`) at their place. -/
def spRgTm (k : ℕ) : Tm SphName :=
  if k = spRootsLast - gridStart then
    .add (sv (.edge 0)) (.mul yTm (.add (sv (.edge 1)) (gk 48)))
  else sv (.rg k)

/-- **`sp_fors_high`**: the pins `fq[z] = be_word(hb 2^(5 - z))`, then nodes `6` to `10` ordered by
the bits of `hb`, the leaf index's high half; the top node writes the root. -/
def spForsHigh (ch hb : ℕ) : List (Cmd SphName) :=
  unroll 0 (spHalf + 1) (fun z => [.eq (sv (.fq ch z)) (cn (spBeWord (hb * 2 ^ (spHalf - z))))]) ++
  unroll (spHalf + 1) (spHeight + 1) fun z =>
    let a : Tm SphName := .add (spKp 0) (spInner z (ch * 2 ^ (spHeight - z) + hb / 2 ^ (z - spHalf)))
    let x : List (Tm SphName) := [sv (.fcur ch (2 * z - 2)), sv (.fcur ch (2 * z - 1))]
    let s : List (Tm SphName) := [sv (.fsib ch (2 * z - 2)), sv (.fsib ch (2 * z - 1))]
    let o : List (Tm SphName) :=
      if z = spHeight then chainEndCells (fun k => sv (.rv k)) spRgTm ch
      else [sv (.fcur ch (2 * z)), sv (.fcur ch (2 * z + 1))]
    let p : ℕ := if z = spHeight then chainEndAt ch else 0
    [if hb / 2 ^ (z - 1 - spHalf) % 2 = 0 then thNode spC0 spTf a x s o p else thNode spC0 spTf a s x o p]

/-- The digest cell tree `ch`'s leaf starts in. -/
def spCellOf (ch : ℕ) : ℕ := spHeight * ch / 128

/-- Whether tree `ch`'s leaf's low half reaches into the next digest cell (`sp_fors_low2`). -/
def spCrosses (ch : ℕ) : Bool := (spHeight * ch + spHeight - 1) / 128 != spHeight * ch / 128

/-- The step that last wrote digest cell `q`'s accumulator before step `s`, if any: cell `0` the
FORS trees' `0` to `12` (steps `0` to `25`), cell `1` tree `12`'s low half (step `24`), then trees
`13` to `16` and the paths (steps `26` on). -/
def spAccLast (q s : ℕ) : Option ℕ :=
  if q = 0 then (if s = 0 then none else some (s - 1))
  else if s ≤ 24 then none else if s ≤ 26 then some 24 else some (s - 1)

/-- Digest cell `q`'s accumulator before step `s`, plus the constant `v`. -/
def spAccTerm (q s v : ℕ) : Tm SphName :=
  match spAccLast q s with
  | none => cn v
  | some s' => if v = 0 then sv (.acc q s') else .add (sv (.acc q s')) (cn v)

/-- Step `s` writes cell `q`'s accumulator. -/
def spAccEq (q s v : ℕ) : Cmd SphName := .eq (sv (.acc q s)) (spAccTerm q s v)

/-- Arm `b` of tree `ch`'s low window (`sp_fors_low`, `sp_fors_low2`): its rows, then its
accumulators. -/
def spForsLowArm (ch b : ℕ) : List (Cmd SphName) :=
  let q := spCellOf ch
  spForsLow ch b ++ [spAccEq q (2 * ch) (spMdBits ch 0 b q)] ++
    (if spCrosses ch then [spAccEq (q + 1) (2 * ch) (spMdBits ch 0 b (q + 1))] else [])

/-- Arm `hb` of tree `ch`'s high window: its pins and rows, then its accumulator. -/
def spForsHighArm (ch hb : ℕ) : List (Cmd SphName) :=
  spForsHigh ch hb ++ [spAccEq (spCellOf ch) (2 * ch + 1) (spMdBits ch 1 hb (spCellOf ch))]

/-- **`sp_fors_tree`**: tree `ch`'s low half's dispatch, then its high half's. -/
def spForsTree (ch : ℕ) : List (Cmd SphName) :=
  [.match_ (sv (.fw (2 * ch))) ((List.range spArms).map (spForsLowArm ch)),
    .match_ (sv (.fw (2 * ch + 1))) ((List.range spArms).map (spForsHighArm ch))]

/-- State cell `j` of the FORS key. -/
abbrev spRst (j : ℕ) : Tm SphName := sv (.rst j)

/-- Block `b ≥ 1` of the FORS key's stream hash (`stream_hash`): the stream's cell `17 b / 2 + j`
XORed into the state before, a state cell alone past the stream's last, the last block's cell `8`
plus `CLOSE`. -/
def spRx (b j : ℕ) : Tm SphName :=
  let a0 := 13 * (b - 1)
  if 17 * b / 2 + j ≤ spRootsLast then .add (spRgTm (17 * b / 2 + j - gridStart)) (spRst (a0 + j))
  else if j = 8 ∧ b + 1 = 3 then .add (spRst (a0 + j)) kClose
  else spRst (a0 + j)

/-- **The FORS key's three blocks** (`stream_hash`): the even block over the first two values `rv`
and the stream's first four cells, the odd one over the state before, the last into `signed0`. -/
def spForsKey : List (Cmd SphName) :=
  .keccak ([spC0, spTr, spKp 0, kn 0, kn 0] ++ (List.range 4).map spRgTm ++ zeroRun ++
      [sv (.rv 0), sv (.rv 1), sv (.rv 2), sv (.rv 3)]) ((List.range 13).map spRst)
    (.mk { val := true, state := true, outOdd := true } rfl) ::
  (List.range' 1 2).map (fun b =>
    let a0 := 13 * (b - 1)
    let ins := (List.range 9).map (spRx b) ++ (List.range 4).map (fun j => spRst (a0 + 9 + j)) ++ zeroRun
    if b + 1 = 3 then .keccak ins [sv (.signed 0 0), sv (.signed 0 1)] (.mk { odd := b % 2 == 1, place := some 0 } rfl)
    else .keccak ins ((List.range 13).map fun j => spRst (a0 + 13 + j))
      (.mk { odd := b % 2 == 1, state := true, outOdd := (b + 1) % 2 == 1 } (by simp [KeccakFlagBits.valid])))

/-! ## The hypertree -/

/-- Layer `l`'s call's arguments `sp_layer(c0, t_l, kp_l, signed_l[0], signed_l[1], tabs, edges[2l + 2],
edges[2l + 3])`. -/
def spLayerArgs (l : ℕ) : List (Tm SphName) :=
  [spC0, spTc l, spKp l, sv (.signed l 0), sv (.signed l 1), sv .bb, sv (.edge (2 * l + 2)), sv (.edge (2 * l + 3))]

/-- Layer `l`'s call's return names, its key's slot `leaf l`. -/
def spLayerRetNames (l : ℕ) : List SphName := [.leaf l 0, .leaf l 1]

/-- Layer `l`'s call, its returns the slot `leaf l`. -/
def spLayerCall (l : ℕ) : Cmd SphName :=
  .call fn_idx% «sp_layer» spLayerR (spLayerArgs l) ((spLayerRetNames l).map .v)

/-- Layer `l`'s path slot `k`: the call's leaf at `0`, `1`, else its fresh slot. -/
def spCur (l k : ℕ) : Tm SphName := if k < 2 then sv (.leaf l k) else sv (.cur l k)

/-- A path's hashes' cell `1`: `t_l + SP_TREE_TYPE`. -/
def spTl (l : ℕ) : Tm SphName :=
  if l = 2 then .add (.add (spH 4) (kn (2 ^ 33))) (cn spTreeType) else .add (spTc l) (cn spTreeType)

/-- **`sp_low_path`**: lower layer `l`'s five nodes at the arm `b`, node `z`'s children ordered by
bit `z - 1` of `b`, its address cell the arm's constant; the root writes the next layer's signed
slot. -/
def spLowPath (l b : ℕ) : List (Cmd SphName) :=
  unroll 1 6 fun z =>
    let a : Tm SphName := spInner z (b / 2 ^ z)
    let x : List (Tm SphName) := [spCur l (2 * z - 2), spCur l (2 * z - 1)]
    let s : List (Tm SphName) := [sv (.sib l (2 * z - 2)), sv (.sib l (2 * z - 1))]
    let o : List (Tm SphName) :=
      if z = 5 then [sv (.signed (l + 1) 0), sv (.signed (l + 1) 1)] else [spCur l (2 * z), spCur l (2 * z + 1)]
    [if b / 2 ^ (z - 1) % 2 = 0 then thNode spC0 (spTl l) a x s o 0 else thNode spC0 (spTl l) a s x o 0]

/-- Arm `b` of lower layer `l`'s window: its path, its leaf `b` into `hx[l]`, and `b` at digest
byte `26 - l` of cell `1`. -/
def spLowArm (l b : ℕ) : List (Cmd SphName) :=
  spLowPath l b ++ [.eq (sv (.hx l)) (kn b), spAccEq 1 (34 + l) (b * 2 ^ (80 - 8 * l))]

/-- The top layer's window `w`: its low level, its levels, its arms. -/
def spTopLo (w : ℕ) : ℕ := 7 * w
def spTopN (w : ℕ) : ℕ := 7 - w / 2
def spTopArms (w : ℕ) : ℕ := if w = 2 then 64 else 128

/-- The top layer's window `w`, arm `b`: node `z = lo + r + 1`, ordered by bit `r` of `b`, its
address cell the arm's constant plus the `q` cells of the windows above; the top node writes the
root into the digest input's cells `2` and `3` at byte `8`. -/
def spTopWindow (w b : ℕ) : List (Cmd SphName) :=
  let n := spTopN w
  let lo := spTopLo w
  unroll 0 n (fun r =>
    let z := lo + r + 1
    let a : Tm SphName := (List.range' (w + 1) (2 - w)).foldl
      (fun acc u => .add acc (sv (.q ((u - 1) * 7 + z - 1)))) (spInner z (b / 2 ^ (r + 1)))
    let x : List (Tm SphName) := [spCur 2 (2 * z - 2), spCur 2 (2 * z - 1)]
    let s : List (Tm SphName) := [sv (.sib 2 (2 * z - 2)), sv (.sib 2 (2 * z - 1))]
    let o : List (Tm SphName) := if z = 20 then [spDg2, spDg3] else [spCur 2 (2 * z), spCur 2 (2 * z + 1)]
    let p : ℕ := if z = 20 then 8 else 0
    [if b / 2 ^ r % 2 = 0 then thNode spC0 (spTl 2) a x s o p else thNode spC0 (spTl 2) a s x o p]) ++
  [.eq (sv (.hx (2 + 4 * w))) (kn (spBeTree (b * 2 ^ (lo + 5)))),
    .eq (sv (.hx (3 + 4 * w))) (kn (spBeTree (b * 2 ^ lo))),
    .eq (sv (.hx (4 + 4 * w))) (kn (b * 2 ^ lo / 2 ^ 16 % 256 * 2 ^ 56)),
    .eq (sv (.hx (5 + 4 * w))) (kn (b * 2 ^ lo / 2 ^ 8 % 256 + b * 2 ^ lo % 256 * 2 ^ 8))] ++
  (if w = 0 then [] else
    unroll 1 (lo + 1) fun z => [.eq (sv (.q ((w - 1) * 7 + z - 1))) (cn (spBeWord (b * 2 ^ (lo - z))))])

/-- Arm `b` of the top layer's window `w`: its rows and pins, its bits in digest cell `1`. -/
def spTopArm (w b : ℕ) : List (Cmd SphName) :=
  spTopWindow w b ++
    [.eq (sv (.acc 1 (36 + w))) (.add (sv (.acc 1 (35 + w))) (cn (spTopFold b (spTopLo w) (spTopN w))))]

/-- **The hypertree**: per layer its call and its path's dispatches. -/
def spLayers : List (Cmd SphName) :=
  [spLayerCall 0, .match_ (sv (.win 0)) ((List.range 32).map (spLowArm 0)),
    spLayerCall 1, .match_ (sv (.win 1)) ((List.range 32).map (spLowArm 1)),
    spLayerCall 2] ++
  unroll 0 3 fun w => [.match_ (sv (.win (w + 2))) ((List.range (spTopArms w)).map (spTopArm w))]

/-! ## The digest -/

/-- The window table's word at the digest's hinted byte `junk[j]` (`byte_value`). -/
def spJunkByte (j : ℕ) : Cmd SphName := .load (sv (.tmp j)) (.mul (sv .bb) (sv (.junk j))) 0

/-- **The prologue**: the hinted words in `K` and range checked, the claim stored, `H_msg`, the
windows' range checks. -/
def spPrologue : List (Cmd SphName) :=
  spInK ++ spRangeRows ++ spJunkRanges ++ spStores ++ [spDigCmd] ++ spWinRanges ++
    unroll 0 (2 * spTrees) (fun i =>
      [.range (sv (.fw i)) (sv (.rcf i 0)) (sv (.rcf i 1)) (sv (.rcf i 2)) (.const bound32W)])

/-- **The digest's cells**: the accumulators, and the bits no window reads, hinted. -/
def spDigest : List (Cmd SphName) :=
  [.eq (sv (.d 0)) (sv (.acc 0 25)),
    spJunkByte 2, spJunkByte 3, spJunkByte 4, spJunkByte 1,
    .eq (sv (.d 1))
      (.add (.add (.add (sv (.acc 1 38)) (.mul (sv (.tmp 2)) (kn (2 ^ 40)))) (.mul (sv (.tmp 3)) (kn (2 ^ 49))))
        (.mul yTm (.add (.add (.mul (sv (.tmp 4)) (kn (2 ^ 21))) (.mul (sv (.junk 0)) (kn (2 ^ 24))))
          (.mul (sv (.tmp 1)) (kn (2 ^ 56))))))]

/-- **`verify_lean_sphincs(signer, tabs)`'s commands.** -/
def sphincsRef : List (Cmd SphName) :=
  spPrologue ++ unroll 0 spTrees spForsTree ++ spForsKey ++ spLayers ++ spDigest

end
end LeanVM.Guest.B1.Sig
