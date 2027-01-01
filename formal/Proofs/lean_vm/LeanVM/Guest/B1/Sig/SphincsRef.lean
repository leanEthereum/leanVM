/-
  LeanVM.Guest.B1.Sig.SphincsRef

  `verify_lean_sphincs`'s reference commands, read from the guest's source.
-/

module

public import LeanVM.Guest.B1.Sig.SpLayerRef
public import LeanVM.Guest.B1.Sig.SpDigestBits
public import LeanVM.Guest.Data.NameStrings
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts
import Mathlib.Tactic.SplitIfs

/-!
# `verify_lean_sphincs`, from its source

`sphincsRef` is `verify_lean_sphincs(signer, tabs)` of `LeanVM/Guest/Program/`, inline in its
loop, with its `inline_fn` helpers expanded (`th_value`, `th_node`, `stream_hash`, `claim_cells`,
`range_row`, `sp_md_bits`, `sp_fors_low`, `sp_fors_high`, `sp_low_path`, `sp_top_window`), as
commands on named words (`LeanVM.Guest.Ref.Lang`).

* The claim's hint `h`, `R`'s last bytes, the digest's bytes 27 to 30 and the counters are in `K`
  (`assert_in_k`); two `range_row`s bound the 32-bit ones; the digest's other bits no window reads are
  range checked (`spJunkRanges`).
* `claim_cells` builds the claim's five cells, stored at `signer`, the digest input's cells and the
  root's word (`spRoot`) from `h` and `rnd[1]`; `H_msg` is one row over `R ‖ claim ‖ frame`
  (`spDigCmd`).
* The index's parts `hx` and windows `wins` are hinted; a layer's hashes' word 1 (`spTc`) and its key
  pair's (`spTk`) are sums of them. Each arm of a window's dispatch pins its parts.
* FORS tree `ch` (`spForsTree`): its leaf index's two halves dispatched in turn. The low arm hashes
  the leaf over the hinted secret and nodes `1` to `5`, their address words the hinted `fq[z]` plus
  the arm's constant; the high arm pins `fq`, hashes nodes `6` to `10` and writes the root into the
  FORS key's stream. Each arm folds its bits into a digest cell's accumulator.
* The FORS key's three blocks (`spForsKey`, `stream_hash`) write the word the bottom layer signs.
* The hypertree: per layer the call of `sp_layer` (`spLayerArgs`), then its path: a lower layer's
  one window of five nodes (`spLowArm`), the top layer's three windows (`spTopArm`), the top node
  writing the root.
* The digest's cells: the accumulators, and the hinted bits `tabs[junk[j]]`.

A hint is a name; constants and the words computed from names are terms. The commands are not
trusted: the link (`B1/Sig/SphincsLinks*.lean`) ties the loop's statements to them.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref

@[expose] public section

/-! ## Constants -/

/-- A name of `verify_lean_sphincs`. -/
abbrev sv (x : SphName) : Tm SphName := .v x

/-- The address types and the frame (`SP_TREE_TYPE`, `SP_FORS_TYPE`, `SP_ROOTS_TYPE`, `SP_FRAME0`,
`SP_FRAME`). -/
abbrev spTreeType : ℕ := guest_const% SP_TREE_TYPE
abbrev spForsType : ℕ := guest_const% SP_FORS_TYPE
abbrev spRootsType : ℕ := guest_const% SP_ROOTS_TYPE
abbrev spFrame0 : ℕ := guest_const% SP_FRAME0
abbrev spFrame : ℕ := guest_const% SP_FRAME

/-- FORS's trees (`SP_FORS_TREES`), their height, a half's bits and arms. -/
abbrev spTrees : ℕ := guest_const% SP_FORS_TREES
abbrev spHeight : ℕ := guest_const% SP_FORS_HEIGHT
abbrev spHalf : ℕ := guest_const% SP_FORS_HALF
abbrev spArms : ℕ := guest_const% SP_FORS_ARMS

/-- `BE32(v)` where word `1`'s middle limb holds a tree's last four bytes (`be_tree`). -/
def spBeTree (v : ℕ) : ℕ :=
  v / 2 ^ 24 % 256 * 2 ^ 8 + v / 2 ^ 16 % 256 * 2 ^ 16 + v / 2 ^ 8 % 256 * 2 ^ 24 + v % 256 * 2 ^ 32

/-! ## The claim -/

/-- The hint's cell `k`, `rnd`'s `j`. -/
abbrev spH (k : ℕ) : Tm SphName := sv (.h k)

/-- `q = h[3] + x^32 h[4]`. -/
def spQ : Tm SphName := .add (spH 3) (.mul (gk 32) (spH 4))

/-- The digest input's cells `1`, `2`, `3`, `5`, `6`, `7` (`claim_cells`, `r = rnd[1]`, `tail = 1`). -/
def spDg1 : Tm SphName :=
  .add (.add (sv (.rnd 1)) (.mul (gk 32) (spH 0))) (.mul yT (.add (spH 1) (.mul (gk 32) (spH 2))))
def spDg2 : Tm SphName := .add spQ (.mul yT (spH 6))
def spDg3 : Tm SphName := .add (spH 7) (.mul yT (.add (spH 5) (.const (wordN spFrame0))))
def spDg5 : Tm SphName := .add (spH 8) (.mul yT (spH 9))
def spDg6 : Tm SphName := .add (spH 10) (.mul yT (spH 11))
def spDg7 : Tm SphName := .add (spH 12) yT

/-- The hashes' first cell `P[0..16]` (`claim_cells`' return). -/
def spC0 : Tm SphName :=
  .add (.add (spH 0) (.mul (gk 32) (spH 1))) (.mul yT (.add (spH 2) (.mul (gk 32) (spH 3))))

/-- The key's root, one word (`claim_cells`' `root[0]`). -/
def spRoot : Tm SphName := .add (.add (spH 6) (.mul yT (spH 7))) (.mul y2T (spH 5))

/-- The claim's five cells (`claim_cells`, stored at `signer`). -/
def spRawTms : List (Tm SphName) :=
  [.add (spH 6) (.mul yT (spH 7)), .add (.add spDg1 (sv (.rnd 1))) (spH 5), .add spQ (.mul yT (spH 8)),
    .add (spH 9) (.mul yT (spH 10)), .add (spH 11) (.mul yT (spH 12))]

/-- The two `range_row`s: `P`'s 32-bit words `h[0..5]` and `R`'s last bytes; the digest's bytes 27 to 30 and
the counters. -/
def spRangeRows : List (Cmd SphName) :=
  [rangeRow [spH 0, spH 1, spH 2, spH 3, spH 4, sv (.rnd 1)] (sv (.spare 0)),
    rangeRow [sv (.junk 0), sv (.ctr 0), sv (.ctr 1), sv (.ctr 2)] (sv (.spare 1))]

/-- The assertions on the hinted words: the claim's hint, `R`'s last bytes, the digest's bytes 27 to 30 and
the counters in `K`. -/
def spInK : List (Cmd SphName) :=
  unroll 0 6 (fun k => [.inK (spH (2 * k)) (spH (2 * k + 1))]) ++
  [.inK (spH 12) (sv (.rnd 1)), .inK (sv (.junk 0)) (sv (.ctr 0)), .inK (sv (.ctr 1)) (sv (.ctr 2))]

/-- The values of `junk[1..4]`, the digest's bits no window reads: below `256`, `64`, `128` and `8`. -/
def spJunkArms (i : ℕ) : ℕ := [256, 64, 128, 8].getD i 0

/-- The range checks of `junk[1..4]`. -/
def spJunkRanges : List (Cmd SphName) :=
  unroll 0 4 fun i =>
    [.range (sv (.junk (i + 1))) (sv (.rcj i 0)) (sv (.rcj i 1)) (sv (.rcj i 2)) (.const (rangeBound (spJunkArms i)))]

/-- The claim's five cells stored at `signer`. -/
def spStores : List (Cmd SphName) :=
  unroll 0 5 (fun k => [.load (spRawTms.getD k (kn 0)) (sv .signer) k])

/-- **`H_msg`'s row**: layout `0` over `R[0..16]`, the digest input's cells, the frame's
cells and `CLOSE`; its two output cells. -/
def spDigCmd : Cmd SphName :=
  .keccak ([sv (.rnd 0), spDg1, spDg2, spDg3, cn spFrame, spDg5, spDg6, spDg7, kClose] ++ zeroRun)
    [sv (.d 0), sv (.d 1)] ⟨0, 7⟩

/-! ## The index's windows -/

/-- The index windows' arms: the bottom and middle leaves', then the top leaf's three windows'. -/
def spWinArms (j : ℕ) : ℕ := if j < 2 then 32 else if j < 4 then 128 else 64

theorem spWinArms_le (j : ℕ) : spWinArms j ≤ 256 := by
  unfold spWinArms
  split_ifs <;> omega

/-- The windows' range checks. -/
def spWinRanges : List (Cmd SphName) :=
  unroll 0 5 fun j =>
    [.range (sv (.win j)) (sv (.rcw j 0)) (sv (.rcw j 1)) (sv (.rcw j 2)) (.const (rangeBound (spWinArms j)))]

/-- Layer `l`'s hashes' word `1` at key pair `0` (`t0`, `t1`, `t2`): `h[4]`, `P`'s last bytes, plus the
layer's bits and `y` times the tree's bytes. -/
def spTc (l : ℕ) : Tm SphName :=
  if l = 0 then
    .add (spH 4) (.mul yT (.add (.add (.add (sv (.hx 2)) (sv (.hx 6))) (sv (.hx 10))) (.mul (gk 32) (sv (.hx 1)))))
  else
    .add (.add (spH 4) (kn (2 ^ (31 + l))))
      (.mul yT (.add (.add (sv (.hx (l + 2))) (sv (.hx (l + 6)))) (sv (.hx (l + 10)))))

/-- Layer `l`'s hashes' word `1` with its key pair (`tk0`, `tk1`, `tk2`), whose last two bytes are the top
limb. -/
def spTk (l : ℕ) : Tm SphName :=
  if l < 2 then .add (spTc l) (.mul (cn (2 ^ 136)) (sv (.hx l)))
  else .add (spTc 2) (.mul y2T (.add (.add (sv (.hx 5)) (sv (.hx 9))) (sv (.hx 13))))

/-! ## FORS -/

/-- `tf = tk0 + SP_FORS_TYPE`, and the roots' `tk0 + SP_ROOTS_TYPE`. -/
def spTf : Tm SphName := .add (spTk 0) (cn spForsType)
def spTr : Tm SphName := .add (spTk 0) (cn spRootsType)

/-- Node `z` over the node below it `x` and its sibling `s`, the left one by `bit`, under the address
words `t` and `a` (`th_node`'s order). -/
def spNode (t a : Tm SphName) (bit : ℕ) (x s : Tm SphName) (outs : List (Tm SphName)) (cut : ℕ) : Cmd SphName :=
  if bit = 0 then thNode spC0 t a x s outs cut else thNode spC0 t a s x outs cut

/-- **The high half's part** of the address words of node `z` of tree `ch`, at its value `hb`: all but the low half's
bits (`sp_fors_part`). -/
def spForsPart (ch hb z : ℕ) : ℕ := adrsW z ((ch * 2 ^ spHeight + hb * 2 ^ spHalf) / 2 ^ z)

/-- Node `z`'s address words in the low arm `b`: `fq[z]` plus the arm's constant, `b`'s bits, which adds nothing at
zero. -/
def spForsAddr (ch b z : ℕ) : Tm SphName :=
  if adrsW 0 (b / 2 ^ z) = 0 then sv (.fq ch z) else .add (sv (.fq ch z)) (cn (adrsW 0 (b / 2 ^ z)))

/-- **`sp_fors_low`**: tree `ch`'s leaf over its hinted secret and its nodes `1` to `5`, ordered by
the bits of `b`, the leaf index's low half. -/
def spForsLow (ch b : ℕ) : List (Cmd SphName) :=
  unroll 0 (spHalf + 1) fun z =>
    if z = 0 then [thValue spC0 spTf (spForsAddr ch b z) (sv (.fsec ch)) [sv (.fcur ch 0)] 0]
    else [spNode spTf (spForsAddr ch b z) (b / 2 ^ (z - 1) % 2) (sv (.fcur ch (z - 1))) (sv (.fsib ch (z - 1)))
      [sv (.fcur ch z)] 0]

/-- **`sp_fors_high`**: the pins `fq[z] = sp_fors_part(ch, hb, z)`, then nodes `6` to `10`
ordered by the bits of `hb`, the leaf index's high half; the top node writes the root, value `ch` of
the FORS key's stream. -/
def spForsHigh (ch hb : ℕ) : List (Cmd SphName) :=
  unroll 0 (spHalf + 1) (fun z => [.eq (sv (.fq ch z)) (cn (spForsPart ch hb z))]) ++
  unroll (spHalf + 1) (spHeight + 1) fun z =>
    [spNode spTf (cn (spForsPart ch hb z)) (hb / 2 ^ (z - 1 - spHalf) % 2)
      (sv (.fcur ch (z - 1))) (sv (.fsib ch (z - 1)))
      (if z = spHeight then streamCells (fun k => sv (.roots k)) ch else [sv (.fcur ch z)])
      (if z = spHeight then streamCut ch else 0)]

/-- The digest cell tree `ch`'s leaf starts in. -/
def spCellOf (ch : ℕ) : ℕ := spHeight * ch / 128

/-- Whether tree `ch`'s leaf's low half reaches into the next digest cell. -/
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

/-- Arm `b` of tree `ch`'s low window (`sp_fors_low`): its rows, then its accumulators. -/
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

/-- **The FORS key's three blocks** (`stream_hash`): the stream of the trees' roots into the word the
bottom layer signs. -/
def spForsKey : List (Cmd SphName) :=
  streamHash spC0 spTr (fun k => sv (.roots k)) (fun j => sv (.rst j)) (sv (.signed 0)) spTrees

/-! ## The hypertree -/

/-- Layer `l`'s call's arguments `sp_layer(c0, tk_l, signed_l, ctrs[l])`. -/
def spLayerArgs (l : ℕ) : List (Tm SphName) := [spC0, spTk l, sv (.signed l), sv (.ctr l)]

/-- Layer `l`'s call's return name, its key's leaf. -/
def spLayerRetNames (l : ℕ) : List SphName := [.leaf l]

/-- Layer `l`'s call, its return the leaf. -/
def spLayerCall (l : ℕ) : Cmd SphName :=
  .call fn_idx% «sp_layer» spLayerR (spLayerArgs l) ((spLayerRetNames l).map .v)

/-- Layer `l`'s path's node `z`: the call's leaf at `0`, else `cur[z]`. -/
def spCur (l z : ℕ) : Tm SphName := if z = 0 then sv (.leaf l) else sv (.cur l z)

/-- A path's hashes' word `1`: `t_l + SP_TREE_TYPE`; the top tree is `0`. -/
def spTl (l : ℕ) : Tm SphName :=
  if l = 2 then .add (.add (spH 4) (kn (2 ^ 33))) (cn spTreeType) else .add (spTc l) (cn spTreeType)

/-- **`sp_low_path`**: lower layer `l`'s five nodes at the arm `b`, node `z`'s children ordered by
bit `z - 1` of `b`, its address words the arm's constant; the root is the word the next layer signs. -/
def spLowPath (l b : ℕ) : List (Cmd SphName) :=
  unroll 1 6 fun z =>
    [spNode (spTl l) (cn (adrsW z (b / 2 ^ z))) (b / 2 ^ (z - 1) % 2) (spCur l (z - 1)) (sv (.sib l (z - 1)))
      [if z = 5 then sv (.signed (l + 1)) else spCur l z] 0]

/-- Arm `b` of lower layer `l`'s window: its path, its leaf `b` into `hx[l]`, and `b` at digest
byte `26 - l` of cell `1`. -/
def spLowArm (l b : ℕ) : List (Cmd SphName) :=
  spLowPath l b ++ [.eq (sv (.hx l)) (kn b), spAccEq 1 (34 + l) (b * 2 ^ (80 - 8 * l))]

/-- The top layer's window `w`: its low level, its levels. -/
def spTopLo (w : ℕ) : ℕ := 7 * w
def spTopN (w : ℕ) : ℕ := 7 - w / 2

/-- Window `w`'s part of node `z`'s address words at its value `b` (`sp_top_part`). -/
abbrev spTopPart (w b z : ℕ) : ℕ := windowPart 3 7 w b z

/-- Node `z`'s address words in arm `b` of window `w`: the arm's constant, window `w`'s part, plus the `q` cells of the
windows above. -/
def spTopAddr (w b z : ℕ) : Tm SphName :=
  constPlus (spTopPart w b z) ((List.range' (w + 1) (2 - w)).map fun u => sv (.q ((u - 1) * 7 + z - 1)))

/-- The top layer's window `w`, arm `b`: node `z = lo + r + 1`, ordered by bit `r` of `b`, its
address words `spTopAddr`; the top node writes the
key's root. -/
def spTopWindow (w b : ℕ) : List (Cmd SphName) :=
  let n := spTopN w
  let lo := spTopLo w
  unroll 0 n (fun r =>
    let z := lo + r + 1
    [spNode (spTl 2) (spTopAddr w b z) (b / 2 ^ r % 2) (spCur 2 (z - 1)) (sv (.sib 2 (z - 1)))
      [if z = 20 then spRoot else spCur 2 z] 0]) ++
  [.eq (sv (.hx (2 + 4 * w))) (kn (spBeTree (b * 2 ^ (lo + 5)))),
    .eq (sv (.hx (3 + 4 * w))) (kn (spBeTree (b * 2 ^ lo))),
    .eq (sv (.hx (4 + 4 * w))) (kn (b * 2 ^ lo / 2 ^ 16 % 256 * 2 ^ 56)),
    .eq (sv (.hx (5 + 4 * w))) (kn (b * 2 ^ lo / 2 ^ 8 % 256 + b * 2 ^ lo % 256 * 2 ^ 8))] ++
  (if w = 0 then [] else
    unroll 1 (lo + 1) fun z => [.eq (sv (.q ((w - 1) * 7 + z - 1))) (cn (spTopPart w b z))])

/-- Arm `b` of the top layer's window `w`: its rows and pins, its bits in digest cell `1`. -/
def spTopArm (w b : ℕ) : List (Cmd SphName) :=
  spTopWindow w b ++
    [.eq (sv (.acc 1 (36 + w))) (.add (sv (.acc 1 (35 + w))) (cn (spTopFold b (spTopLo w) (spTopN w))))]

/-- **The hypertree**: per layer its call and its path's dispatches. -/
def spLayers : List (Cmd SphName) :=
  [spLayerCall 0, .match_ (sv (.win 0)) ((List.range 32).map (spLowArm 0)),
    spLayerCall 1, .match_ (sv (.win 1)) ((List.range 32).map (spLowArm 1)),
    spLayerCall 2] ++
  unroll 0 3 fun w => [.match_ (sv (.win (w + 2))) ((List.range (spWinArms (w + 2))).map (spTopArm w))]

/-! ## The digest -/

/-- The window table's word at the digest's hinted byte `junk[j]` (`byte_value`). -/
def spJunkByte (j : ℕ) : Cmd SphName := .load (sv (.tmp j)) (.mul (sv .bb) (sv (.junk j))) 0

/-- **The prologue**: the hinted words in `K` and range checked, the claim stored, `H_msg`, the
windows' range checks. -/
def spPrologue : List (Cmd SphName) :=
  spInK ++ spRangeRows ++ spJunkRanges ++ spStores ++ [spDigCmd] ++ spWinRanges ++
    unroll 0 (2 * spTrees) (fun i =>
      [.range (sv (.fw i)) (sv (.rcf i 0)) (sv (.rcf i 1)) (sv (.rcf i 2)) (.const (rangeBound spArms))])

/-- **The digest's cells**: the accumulators, and the bits no window reads, hinted. -/
def spDigest : List (Cmd SphName) :=
  [.eq (sv (.d 0)) (sv (.acc 0 25)),
    spJunkByte 2, spJunkByte 3, spJunkByte 4, spJunkByte 1,
    .eq (sv (.d 1))
      (.add (.add (.add (sv (.acc 1 38)) (.mul (sv (.tmp 2)) (kn (2 ^ 40)))) (.mul (sv (.tmp 3)) (kn (2 ^ 49))))
        (.mul yT (.add (.add (.mul (sv (.tmp 4)) (kn (2 ^ 21))) (.mul (sv (.junk 0)) (kn (2 ^ 24))))
          (.mul (sv (.tmp 1)) (kn (2 ^ 56))))))]

/-- **`verify_lean_sphincs(signer, tabs)`'s commands.** -/
def sphincsRef : List (Cmd SphName) :=
  spPrologue ++ unroll 0 spTrees spForsTree ++ spForsKey ++ spLayers ++ spDigest

end
end LeanVM.Guest.B1.Sig
