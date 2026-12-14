/-
  LeanVM.Guest.B1.Sig.XmssRef

  `verify_lean_xmss`'s reference commands, read from the guest's source.
-/

module

public import LeanVM.Guest.B1.Sig.Names
public import LeanVM.Guest.B1.Sig.WotsRef
public import LeanVM.Guest.B1.Sig.KeyStream
public import LeanVM.Guest.Ref.Link
public import LeanVM.Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts

/-!
# `verify_lean_xmss`, from its source

`xmssRef` is `verify_lean_xmss(signer, tabs)` of `guests/lean_ethereum.py`, inline in
`main_loop2`, with its `@inline` helpers (`claim_cells`, `range_row`, `lx_group`, `wots_chain`,
`stream_hash`, `lx_window`, `lx_top_window`, `lx_levels`, `th_node`) expanded, as commands on named
words (`LeanVM.Guest.Ref.Lang`). A hint is a name. A word the guest computes into a fresh cell (the
index's bytes, the T cells, the key pair's cell, `dg[1]`, `dg[2]`, `dg[3]`, `dg[5]` to `dg[7]`, a
key block's XORed cells, a node's address cell) is a term, as the compiler's definitions are
invisible to the link; a store into a cell already written (the digest's cells, a pinned `q`,
`his[w]` in its window's arm, a group's product and encoding in every arm) is a `Cmd.eq`, a store
into memory (the claim's cells at `signer`) a `Cmd.load`. Each `keccak_row` is one `Cmd.keccak`;
the root's placed write goes into the digest input's cells `dg[2]`, `dg[3]`, which are terms.
Terms follow the compiled operand order.

The commands are not trusted: the link (`B1/Sig/XmssLinks*.lean`) ties `main_loop2`'s statements
to them.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

@[expose] public section

/-! ## Constants -/

/-- `GEN ** s`, `s < 64`, as a word: `x^s`. -/
abbrev xPow (s : ℕ) : Tm XName := kn (2 ^ s)

/-- `g^160` (`GEN ** LX_TARGET_SUM`), the codeword's digit sum in the exponent. -/
def xTargetW : E := ofK (addressOfIndex (guest_const% LX_TARGET_SUM))

/-- The range checks' bound `g^255`, as a word. -/
def xBound : E := ofK (addressOfIndex 255)

/-- `be_word(v)`: `BE32(v)` at bits `48` to `80`. -/
def beW3 (v : ℕ) : ℕ :=
  v / 2 ^ 24 % 256 * 2 ^ 48 + v / 2 ^ 16 % 256 * 2 ^ 56 + v / 2 ^ 8 % 256 * 2 ^ 64 + v % 256 * 2 ^ 72

/-! ## The terms -/

/-- `h[i]`, `rnd[j]`, `edge[j]`, `his[w]`. -/
abbrev xh (i : ℕ) : Tm XName := .v (.h i)
abbrev xRnd (j : ℕ) : Tm XName := .v (.rnd j)
abbrev xEdge (j : ℕ) : Tm XName := .v (.edge j)
abbrev xHis (w : ℕ) : Tm XName := .v (.his w)

/-- The index's byte `b_k = his[k] + x^8 his[k + 1]`, `b_3 = his[3]`. -/
def xB (k : ℕ) : Tm XName :=
  if k = 3 then xHis 3 else .add (xHis k) (.mul (xPow 8) (xHis (k + 1)))

/-- `kp = b1 + GEN ** 8 * b0`: the key pair's last two bytes, the compiler's `b0 * x^8` (a
variable's product with a constant puts the variable first, but for the constants the index's bytes
are written with). -/
def xKp : Tm XName := .add (xB 1) (.mul (xB 0) (xPow 8))

/-- The digest input's last cell's high limb: the index's bytes and the padding's first byte. The
compiler writes `GEN ** 24 * b0` as `(b0 * x^8) * x^16`, the `b0 * x^8` of `kp`. -/
def xTail : Tm XName :=
  .add (.add (.add (.add (xB 3) (.mul (xB 2) (xPow 8))) (.mul (xB 1) (xPow 16)))
    (.mul (.mul (xB 0) (xPow 8)) (xPow 16))) (xPow 32)

/-- The chain steps' T cell `tc`: `GEN ** 56 * b2` is `(b2 * x^8) * x^48`, the `b2 * x^8` of `tail`. -/
def xTc : Tm XName :=
  .add (xh 4) (.mul yT (.add (.mul (xB 3) (xPow 48)) (.mul (.mul (xB 2) (xPow 8)) (xPow 48))))

/-- The one-time key's T cell `tpk`: type `WOTS_PK`. -/
def xTpk : Tm XName := .add xTc (cn (guest_const% LX_LEAF_TYPE))

/-- The nodes' T cell `tt`: type `TREE`, key pair `0`. -/
def xTt : Tm XName := .add (xh 4) (cn (guest_const% LX_NODE_TYPE))

/-- `claim_cells`'s return: the hashes' first cell, `P[0..16]`. -/
def xC0 : Tm XName :=
  .add (.add (xh 0) (.mul (xPow 32) (xh 1))) (.mul yT (.add (xh 2) (.mul (xPow 32) (xh 3))))

/-- `q`, `P[12..20]`. -/
def xQ : Tm XName := .add (xh 3) (.mul (xPow 32) (xh 4))

/-- The digest input's cells written by `claim_cells`. -/
def xDg1 : Tm XName :=
  .add (.add (xRnd 1) (.mul (xPow 32) (xh 0))) (.mul yT (.add (xh 1) (.mul (xPow 32) (xh 2))))
def xDg2 : Tm XName := .add xQ (.mul yT (xh 6))
def xDg3 : Tm XName := .add (xh 7) (.mul yT (.add (xh 5) (cn (guest_const% LX_FRAME0))))
def xDg5 : Tm XName := .add (xh 8) (.mul yT (xh 9))
def xDg6 : Tm XName := .add (xh 10) (.mul yT (xh 11))
def xDg7 : Tm XName := .add (xh 12) (.mul yT xTail)

/-- The grid's cell `k`: hinted but the last, `edge[0] + y (edge[1] + x^16)`. -/
def xGrid (k : ℕ) : Tm XName :=
  if k = guest_const% LX_LAST - gridStart then
    .add (xEdge 0) (.mul yT (.add (xEdge 1) (xPow 16)))
  else .v (.st k)

/-- The key's first two values' slots. -/
abbrev xVals (k : ℕ) : Tm XName := .v (.vals k)

/-! ## The prologue -/

/-- The hinted words in `K`. -/
def xInK : List (Cmd XName) :=
  unroll 0 6 (fun k => [.inK (xh (2 * k)) (xh (2 * k + 1))]) ++
    [.inK (xh 12) (xRnd 1), .inK (xEdge 0) (xEdge 1)]

/-- `range_row(u32a, u32b, u16, 0)`: the cell the compiler folds a zero argument's product into is
a constant `0` (`rangeRow` multiplies, and a product of constants is not the folded constant). -/
def xRangeRow (ua ub : Tm XName) (u16 : Option (Tm XName)) (outs : List (Tm XName)) : Cmd XName :=
  .keccak ([kn 0, kn 0, (u16.map (.mul yT)).getD (kn 0), kn 0, kn 0, kn 0, kn 0, kn 0, kn 0] ++ zeroRun ++
    [kn 0, ua, kn 0, ub]) outs (thFlags 0)

/-- The four `range_row`s. -/
def xRanges : List (Cmd XName) :=
  [xRangeRow (xh 0) (xh 1) (some (xEdge 1)) [.v (.spare 0), .v (.spare 1)],
    xRangeRow (xh 2) (xh 3) none [.v (.spare 2), .v (.spare 3)],
    xRangeRow (xh 4) (xh 5) none [.v (.spare 4), .v (.spare 5)],
    xRangeRow (xRnd 1) (kn 0) none [.v (.spare 6), .v (.spare 7)]]

/-- The claim's five cells written at `signer` (`claim_cells`). -/
def xClaim : List (Cmd XName) :=
  [.load (.add (xh 6) (.mul yT (xh 7))) (.v .signer) 0,
    .load (.add (.add xDg1 (xRnd 1)) (xh 5)) (.v .signer) 1,
    .load (.add xQ (.mul yT (xh 8))) (.v .signer) 2,
    .load (.add (xh 9) (.mul yT (xh 10))) (.v .signer) 3,
    .load (.add (xh 11) (.mul yT (xh 12))) (.v .signer) 4]

/-- The digest's row: `R[0..16]`, `dg[1..8]`, a fresh row, `place_0` into `digest`. -/
def xDigCmd : Cmd XName :=
  .keccak ([xRnd 0, xDg1, xDg2, xDg3, cn (guest_const% LX_FRAME), xDg5, xDg6, xDg7, kClose] ++
      zeroRun ++ zeroRun) [.v (.dig 0), .v (.dig 1)] ⟨{ place := some 0 }, by decide⟩

/-- `assert log groups[g] < 256`. -/
def xGroupRange (g : ℕ) : Cmd XName :=
  .range (.v (.grp g)) (.v (.rc g 0)) (.v (.rc g 1)) (.v (.rc g 2)) (.const xBound)

/-! ## The codeword -/

/-- Chain `i`'s slot cell `u` in arm `v`: its start `starts[2 i + u]` at `u = 0, 1`, then each
step's fresh slot. -/
def xSlot (i v u : ℕ) : Tm XName := if u < 2 then .v (.start (2 * i + u)) else .v (.cv i v u)

/-- Chain `i` in arm `v` of its group, from its digit `d` (`wots_chain`, three steps). -/
def xChain (i v d : ℕ) : List (Cmd XName) :=
  wotsChain xC0 xTc xKp (xSlot i v) xVals xGrid i d 3

/-- The digit sum of a byte's four base-4 digits (`DIGIT_SUMS`). -/
def digSum (v : ℕ) : ℕ := v % 4 + v / 4 % 4 + v / 16 % 4 + v / 64 % 4

/-- The encoding's constant for byte `v` of group `g`: `v` at byte `g mod 16` of its cell. -/
def encConst (g v : ℕ) : ℕ := v * 2 ^ (8 * (g % 16))

/-- The encoding after group `g` at the byte `v`: a cell's first group starts from `0`. -/
def encTerm (g v : ℕ) : Tm XName :=
  if g = 0 ∨ g = 16 then cn (encConst g v)
  else if v = 0 then .v (.encd (g - 1))
  else .add (.v (.encd (g - 1))) (cn (encConst g v))

/-- The product after group `g` at the byte `v`: the first group's is `powers[s]` alone. -/
def prodTerm (g v : ℕ) : Tm XName :=
  if g = 0 then xPow (digSum v) else .mul (.v (.prod (g - 1))) (xPow (digSum v))

/-- Arm `v` of group `g` (`lx_group`): the four chains of byte `v`'s digits, most significant
first, then the product and the encoding. -/
def lxGroup (g v : ℕ) : List (Cmd XName) :=
  unroll 0 4 (fun j => xChain (4 * g + j) v (v / 4 ^ (3 - j) % 4)) ++
    [.eq (.v (.prod g)) (prodTerm g v), .eq (.v (.encd g)) (encTerm g v)]

/-- The groups' dispatches, then the digest's cells and the digit sum pinned. -/
def xGroups : List (Cmd XName) :=
  unroll 0 20 (fun g => [.match_ (.v (.grp g)) ((List.range 256).map (lxGroup g))]) ++
  [.eq (.v (.dig 0)) (.v (.encd 15)), .eq (.v (.dig 1)) (.v (.encd 19)),
    .eq (.v (.prod 19)) (.const xTargetW)]

/-! ## The one-time key -/

/-- **The one-time key's thirteen blocks** (`stream_hash`): the leaf into `cur[0..2]`. -/
def xKey : List (Cmd XName) :=
  streamHash xC0 xTpk xKp xVals xGrid (fun j => .v (.state j)) [.v (.cur 0), .v (.cur 1)]
    (guest_const% LX_LAST) (guest_const% WOTS_BLOCKS)

/-! ## The path -/

/-- Node `z = 8 w + s`'s address cell in arm `b` of window `w`: the arm's constants (`z` and `b`'s
bits from `s`, two, as the compiler does not add them), plus the `q` cells of the windows above. -/
def xNodeAddr (w b s : ℕ) : Tm XName :=
  (List.range' (w + 1) (4 - (w + 1))).foldl
    (fun a u => .add a (.v (.q (4 * u * (u - 1) + (8 * w + s) - 1))))
    (.add (cn ((8 * w + s) * 2 ^ 40)) (cn (beW3 (b / 2 ^ s))))

/-- `th_node`: node `z = 8 w + s` over `cur[2 z - 2..2 z]` and its sibling, the left by bit `s - 1`
of `b`; `place_0` into `cur[2 z..2 z + 2]`, the root (`z = 32`) `place_8` into the digest input's
cells `dg[2]`, `dg[3]`. -/
def xNodeCmd (w b s : ℕ) : Cmd XName :=
  let z := 8 * w + s
  let cur : List (Tm XName) := [.v (.cur (2 * z - 2)), .v (.cur (2 * z - 1))]
  let sib : List (Tm XName) := [.v (.sib (2 * z - 2)), .v (.sib (2 * z - 1))]
  let l := if b / 2 ^ (s - 1) % 2 = 0 then cur else sib
  let r := if b / 2 ^ (s - 1) % 2 = 0 then sib else cur
  if z = 32 then thNode xC0 xTt (xNodeAddr w b s) l r [xDg2, xDg3] 8
  else thNode xC0 xTt (xNodeAddr w b s) l r [.v (.cur (2 * z)), .v (.cur (2 * z + 1))] 0

/-- `lx_levels`: window `w`'s eight nodes in arm `b`, then, but for window `0`, the pins of the `q`
cells of window `w`, its part of the address cells of the nodes below it. -/
def lxLevels (w b : ℕ) : List (Cmd XName) :=
  unroll 1 9 (fun s => [xNodeCmd w b s]) ++
    (if w = 0 then [] else
      unroll 1 (8 * w + 1) fun z =>
        [.eq (.v (.q (4 * w * (w - 1) + z - 1))) (cn (beW3 (b * 2 ^ (8 * w - z))))])

/-- `his[w]` as arm `b` writes it: `his[w + 1] x^8 + b`, the top window's `b`. -/
def hisTerm (w b : ℕ) : Tm XName :=
  if w = 3 then kn b
  else if b = 0 then .mul (xHis (w + 1)) (xPow 8)
  else .add (.mul (xHis (w + 1)) (xPow 8)) (kn b)

/-- Arm `b` of window `w` (`lx_window`, `lx_top_window`). -/
def xWindowArm (w b : ℕ) : List (Cmd XName) := lxLevels w b ++ [.eq (xHis w) (hisTerm w b)]

/-- Window `w`: its range check and its dispatch. -/
def xWindow (w : ℕ) : List (Cmd XName) :=
  [.range (.v (.win w)) (.v (.rcw w 0)) (.v (.rcw w 1)) (.v (.rcw w 2)) (.const xBound),
    .match_ (.v (.win w)) ((List.range 256).map (xWindowArm w))]

/-! ## The function -/

/-- The names the commands start from: the claim's pointer, and the hints a definition reads before
any command names them (the index's `his`, the windows' `q`, the hint's 48 cells). -/
def xPreNames : List XName :=
  [.signer] ++ (List.range 4).map .his ++ (List.range 48).map .q

/-- **`verify_lean_xmss(signer, tabs)`'s commands.** -/
def xmssRef : List (Cmd XName) :=
  xInK ++ xRanges ++ xClaim ++ [xDigCmd] ++ unroll 0 20 (fun g => [xGroupRange g]) ++ xGroups ++
    xKey ++ unroll 0 4 xWindow

end
end LeanVM.Guest.B1.Sig
