/-
  LeanVM.Guest.B1.Sig.XmssRef

  `verify_lean_xmss`'s reference commands, read from the guest's source.
-/

module

public import LeanVM.Guest.B1.Sig.Names
public import LeanVM.Guest.B1.Sig.XmssVerify
public import LeanVM.Guest.B1.Sig.KeyGrid
public import LeanVM.Guest.B1.Sig.SpValues
public import LeanVM.Guest.Ref.Keccak
public import LeanVM.Guest.Ref.Link
public import LeanVM.Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts

/-!
# `verify_lean_xmss`, from its source

`xmssRef` is `verify_lean_xmss(signer, tabs)` of `guests/lean_ethereum.py`, inline in
`main_loop2`, with its `@inline` helpers (`byte_value`, `lx_group`, `wots_chain`, `lx_window`,
`lx_top_window`, `lx_levels`, `th_node`) expanded, as commands on named words
(`LeanVM.Guest.Ref.Lang`). A hint is a name. A word the guest computes into a fresh cell (the index
bytes, the T cells, the grid's edges, `d1`, the digest's cell `7`, a key block's XORed cells, the
sums `p`, a node's address word) is a term, as the compiler's definitions are invisible to the
link; a store into a cell already written (the digest's cells, a pinned `q`, `his[w]` in its
window's arm, a group's product and encoding in every arm) is a `Cmd.eq`, a store into memory (the
claim's cells at `signer`) a `Cmd.load`. Each `keccak_row` is one `Cmd.keccak`. Terms follow the
compiled operand order.

The commands are not trusted: the link (`B1/Sig/XmssLinks*.lean`) ties `main_loop2`'s statements
to them.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

@[expose] public section

/-- Numbers for the link's bit sets, ascending in the order the names first occur. A chain's start
is `start (2 i)`, `start (2 i + 1)`: the numbers of `cv i v 0` and `cv i v 1` are unused. -/
instance : Coded XName where
  code
    | .signer => 0
    | .bb => 1
    | .c i => 2 + i
    | .cst j => 23 + j
    | .spare j => 36 + j
    | .his w => 38 + w
    | .win w => 42 + w
    | .edge j => 46 + j
    | .rand j => 48 + j
    | .rcr j k => 51 + 3 * j + k
    | .rbyte j => 57 + j
    | .dig j => 59 + j
    | .grp g => 61 + g
    | .start k => 79 + k
    | .rc g j => 223 + 3 * g + j
    | .st k => 277 + k
    | .prod g => 360 + g
    | .encd g => 378 + g
    | .cv i v u => 396 + 6 * (4 * (256 * (i / 4) + v) + i % 4) + u
    | .state j => 110988 + j
    | .cur k => 111105 + k
    | .sib k => 111169 + k
    | .q k => 111233 + k
    | .rcw w j => 111257 + 3 * w + j
    | .kn j => 111269 + j
    | .b k => 111273 + k
    | .keypair => 111277
    | .tc => 111278
    | .tpk => 111279
    | .tt => 111280
    | .d1 => 111281
    | .leafBytes => 111282
    | .c7 => 111283
    | .xs j => 111284 + j
    | .p k => 111365 + k
    | .pow s => 111389 + s
    | .tmp k => 111402 + k

/-! ## Constants -/

/-- `GEN ** s`, `s < 64`, as a word: `x^s`. -/
abbrev xPow (s : ℕ) : Tm XName := kn (2 ^ s)

/-- `g^147` (`GEN ** LX_TARGET_SUM`), the codeword's digit sum in the exponent. -/
def xTargetW : E := word 170393600 0

/-- The range checks' bound `g^255`, as a word. -/
def xBound : E := word 9223372036854810629 0

/-- `y`, the tower's generator (`Y_TOWER`). -/
abbrev xY : Tm XName := .const (wordN (guest_const% Y_TOWER))

/-- The digest input's lanes `8` and `9` (`LX_FRAME`). -/
def xFrame : E := wordN (guest_const% LX_FRAME)

/-! ## The index's words and the T cells -/

/-- `his[w]`. -/
abbrev xHis (w : ℕ) : Tm XName := .v (.his w)

/-- The index's byte `b_k = his[k] + x^8 his[k + 1]`, `b_3 = his[3]`. -/
def xB (k : ℕ) : Tm XName :=
  if k = 3 then xHis 3 else .add (xHis k) (.mul (xPow 8) (xHis (k + 1)))

/-- `keypair`: `BE32(leaf)` at lane bits `32` to `64`. -/
def xKeypair : Tm XName :=
  .mul (xPow 32) (.add (xHis 3) (.mul (xPow 8) (.add (xB 2) (.mul (xPow 8)
    (.add (xB 1) (.mul (xB 0) (xPow 8)))))))

/-- The chain steps' T cell `tc`: type `CHAIN`, the keypair. -/
def xTc : Tm XName := .add (.v (.c 1)) (.mul xY xKeypair)

/-- The one-time key's T cell `tpk`: type `WOTS_PK`, the keypair. -/
def xTpk : Tm XName := .add (.v (.c 1)) (.mul xY (.add xKeypair (kn (guest_const% LX_LEAF_TYPE))))

/-- The nodes' T cell `tt`: type `TREE`, keypair `0`. -/
def xTt : Tm XName := .add (.v (.c 1)) (.const (word 0 (guest_const% LX_NODE_TYPE)))

/-! ## The grid -/

/-- `stream[k]`, the one-time key's grid: the hinted cells `1` to `80`, cell `0` the address word's
edge `y·edges[0]`, cell `81` `edges[1] + y`, cell `82` the closing byte `CLOSE_HI`. -/
def xGrid (k : ℕ) : Tm XName :=
  if k = 0 then .mul xY (.v (.edge 0))
  else if k = 81 then .add (.v (.edge 1)) xY
  else if k = 82 then .const (wordN (guest_const% CLOSE_HI))
  else .v (.st k)

/-! ## The prologue -/

/-- `c[i]`. -/
abbrev xC (i : ℕ) : Tm XName := .v (.c i)

/-- `canonical_claim`'s output cell `state[j]`. -/
abbrev xCst (j : ℕ) : Tm XName := .v (.cst j)

/-- The claim's cell `c[2]`: the hinted cell less `c[15]` (`canonical_claim`'s return). -/
def xC2 : Tm XName := .add (xC 2) (xC 15)

/-- The claim's eight cells the check hashes. -/
def xClaimCells : List (Tm XName) := [xC 0, xC 1, xC2, xC 3, xC 4, xC 5, xC 6, xC 7]

/-- `canonical_claim(c, LX_D3_FRAME)`: row `V1` (even, `val`, its cells `4` to `7` `c[8..12]`, the
slots `c[14..16]` and `c[0..2]`) and row `Q1` (odd, its cells `4` to `7` `c[2..6]`) both writing
`state`, then `c[4]` rebuilt from `c[15]`, `c[12]`'s piece and FRAME. -/
def xCanon : List (Cmd XName) :=
  [.keccak ([kn 0, kn 0, kn 0, kn 0, xC 8, xC 9, xC 10, xC 11, kn 0] ++ zeroRun ++ [xC 14, xC 15, xC 0, xC 1])
      ((List.range 13).map xCst) (.mk { val := true, outAll := true }),
    .keccak ([kn 0, kn 0, kn 0, kn 0, xC 2, xC 3, xC 4, xC 5, kn 0] ++ zeroRun ++ zeroRun)
      ((List.range 13).map xCst) (.mk { odd := true, outAll := true }),
    .eq (xC 4) (.add (.add (xC 15) (.mul (xC 12) (.const (wordN (guest_const% HI32_X16)))))
      (.const (wordN (guest_const% LX_D3_FRAME))))]

/-- The two value reads `A` and `B`, into `spare`, then `c[5]` and `c[7]` rebuilt from their
pieces. -/
def xPieces : List (Cmd XName) :=
  [.keccak ([kn 0, kn 0, xC 20, kn 0, xC 12, xC 13, xC 14, xC 15, kn 0] ++ zeroRun ++ [xC 15, xC 16, xC 16, xC 17])
      [.v (.spare 0)] (.mk { val := true }),
    .keccak ([kn 0, kn 0, kn 0, kn 0, xC 13, xC 14, xC 15, xC 16, kn 0] ++ zeroRun ++ [xC 17, xC 18, xC 18, xC 19])
      [.v (.spare 1)] (.mk { val := true }),
    .eq (xC 5) (.add (.add (.add (.const (wordN (guest_const% LX_M0_FRAME))) (.mul (xC 16) (xPow 16)))
      (.mul (xC 13) (.const (wordN (guest_const% Y_INV))))) (.mul (xC 20) xY)),
    .eq (xC 7) (.add (.add (.add (xC 17) (.mul (xC 18) (xPow 16))) (.mul (xC 19) (xPow 32)))
      (.const (wordN (guest_const% LX_PAD7))))]

/-- The claim's five cells written at `signer` (`lean_xmss_raw_cells`, `lxWrite`): `c[2]`, `c[3]`,
`c[5]` with FRAME's bytes plus `c[17]`, `c[6]`, then `c[18] + c[19] g^16 + c[12] Y_INV`. -/
def xClaim : List (Cmd XName) :=
  [.load (xC 2) (.v .signer) 0, .load (xC 3) (.v .signer) 1,
    .load (.add (.add (xC 5) (.const (wordN (guest_const% LX_M0_FRAME)))) (xC 17)) (.v .signer) 2,
    .load (xC 6) (.v .signer) 3,
    .load (.add (.add (xC 18) (.mul (xC 19) (xPow 16))) (.mul (xC 12) (.const (wordN (guest_const% Y_INV)))))
      (.v .signer) 4]

/-- `byte_value(tabs, rand[1 + j])`: the range check, then the window table's word. -/
def xRandByte (j : ℕ) : List (Cmd XName) :=
  [.range (.v (.rand (1 + j))) (.v (.rcr j 0)) (.v (.rcr j 1)) (.v (.rcr j 2)) (.const xBound),
    .load (.v (.rbyte j)) (.mul (.v .bb) (.v (.rand (1 + j)))) 0]

/-- `d1`: the claim's cell `D1` plus `R`'s last two bytes. -/
def xD1 : Tm XName := .add (.add xC2 (.v (.rbyte 0))) (.mul (.v (.rbyte 1)) (xPow 8))

/-- `leaf_bytes`: the leaf index's bytes, most significant first, at the input's bytes `118` to
`121` (lane `14`'s top two, lane `15`'s bottom two through `y`). -/
def xLeafBytes : Tm XName :=
  .add (.add (.mul (xHis 3) (xPow 48)) (.mul (xB 2) (xPow 56)))
    (.mul xY (.add (xB 1) (.mul (xB 0) (xPow 8))))

/-- The digest's row: `R[0..16]`, `d1`, the claim's cells, `LX_FRAME`, cell `7` with the index's
bytes, `CLOSE`; `place_0` into `digest`. -/
def xDigCmd : Cmd XName :=
  .keccak ([.v (.rand 0), xD1, .v (.c 3), .v (.c 4), .const xFrame, .v (.c 5), .v (.c 6),
      .add (.v (.c 7)) xLeafBytes, kClose] ++ zeroRun ++ zeroRun)
    [.v (.dig 0), .v (.dig 1)] (.mk { outTwo := true, place := some 0 })

/-- `assert log groups[g] < 256`. -/
def xGroupRange (g : ℕ) : Cmd XName :=
  .range (.v (.grp g)) (.v (.rc g 0)) (.v (.rc g 1)) (.v (.rc g 2)) (.const xBound)

/-- The prologue: the claim's cells pinned, the claim, the grid's edges in `K`, `R`'s bytes, the
digest's row, the groups' range checks. -/
def xPrologue : List (Cmd XName) :=
  xCanon ++ xPieces ++ xClaim ++ [.inK (.v (.edge 0)) (.v (.edge 1))] ++ xRandByte 0 ++ xRandByte 1 ++ [xDigCmd] ++
    unroll 0 18 fun g => [xGroupRange g]

/-! ## The codeword -/

/-- Chain `i`'s slot cell `u` in arm `v`: its start `starts[2 i + u]` at `u = 0, 1`, then each
step's fresh slot. -/
def xSlot (i v u : ℕ) : Tm XName := if u < 2 then .v (.start (2 * i + u)) else .v (.cv i v u)

/-- Chain `i` in arm `v` of its group, from its digit `d` (`wots_chain`, three steps): its start,
its slots `cv i v`, its end into the grid. -/
def xChain (i v d : ℕ) : List (Cmd XName) :=
  wotsChain (.v (.c 0)) xTc (xSlot i v) xGrid i d 3

/-- The encoding's constant for byte `v` of group `g`: `v` at byte `g mod 16` of its cell. -/
def encConst (g v : ℕ) : E :=
  if g % 16 < 8 then word (v * 2 ^ (8 * (g % 16))) 0 else word 0 (v * 2 ^ (8 * (g % 16 - 8)))

/-- The encoding after group `g` at the byte `v`: a cell's first group starts from `0`. -/
def encTerm (g v : ℕ) : Tm XName :=
  if g = 0 ∨ g = 16 then .const (encConst g v)
  else if v = 0 then .v (.encd (g - 1))
  else .add (.v (.encd (g - 1))) (.const (encConst g v))

/-- The product after group `g` at the byte `v`: the first group's is `powers[s]` alone. -/
def prodTerm (g v : ℕ) : Tm XName :=
  if g = 0 then xPow (digitSum4 v) else .mul (.v (.prod (g - 1))) (xPow (digitSum4 v))

/-- Arm `v` of group `g` (`lx_group`): the four chains of byte `v`'s digits, then the product and
the encoding. -/
def lxGroup (g v : ℕ) : List (Cmd XName) :=
  unroll 0 4 (fun j => xChain (4 * g + j) v (byteDigit v j)) ++
    [.eq (.v (.prod g)) (prodTerm g v), .eq (.v (.encd g)) (encTerm g v)]

/-- The groups' dispatches, then the digest's cells and the digit sum pinned. -/
def xGroups : List (Cmd XName) :=
  unroll 0 18 (fun g => [.match_ (.v (.grp g)) ((List.range 256).map (lxGroup g))]) ++
  [.eq (.v (.dig 0)) (.v (.encd 15)), .eq (.v (.dig 1)) (.v (.encd 17)),
    .eq (.v (.prod 17)) (.const xTargetW)]

/-! ## The one-time key -/

/-- State cell `j`. -/
abbrev xS (j : ℕ) : Tm XName := .v (.state j)

/-- **The one-time key's ten blocks** over the grid (`key_blocks`, then the last): the first over
`EP0`, `tpk` and the grid's first seven cells in the even layout; block `b` over its nine grid
cells XORed into the state before, in the layout of `b`'s parity, a block but the last writing its
state in the next block's layout, the last `place_0` into the leaf's slot `cur[0..2]`. -/
def xKey : List (Cmd XName) :=
  keyBlocks (.v (.c 0)) xTpk xGrid xS 9 ++
    [.keccak (keyBlockIns (.v (.c 0)) xTpk xGrid xS 9) [.v (.cur 0), .v (.cur 1)]
      (.mk { odd := true, outTwo := true, place := some 0 })]

/-! ## The path -/

/-- `q[16 + s] + q[8 + s]`, the windows above window `0`'s part at `s`. -/
def xAbove (s : ℕ) : Tm XName := .add (.v (.q (16 + s))) (.v (.q (8 + s)))

/-- `p[8 w + s]`: `x^(8 w)` times the `q` cells of the windows above `w`, at `s`. -/
def xP (k : ℕ) : Tm XName :=
  if k < 8 then .add (.v (.q k)) (xAbove k)
  else if k < 16 then .mul (xPow 8) (xAbove (k - 8))
  else .mul (xPow 16) (.v (.q k))

/-- Node `z = 8 w + s`'s address word in arm `b` of window `w`: the arm's constant (`z` and `b`'s
bits from `s`), plus `p`'s below the top window. -/
def xNodeAddr (w b s : ℕ) : Tm XName :=
  let k : Tm XName := kn ((8 * w + s) * 2 ^ 24 + beWordN b 0 s)
  if w = 3 then k else .add k (xP (8 * w + s - 1))

/-- `th_node`: node `z = 8 w + s` over `cur[2 z - 2..2 z]` and its sibling, the left by bit `s - 1`
of `b`; `place_0` into `cur[2 z..2 z + 2]`, the root (`z = 32`) `place_4` into the claim's cells
`c[3]`, `c[4]`. -/
def xNode (w b s : ℕ) : Cmd XName :=
  let z := 8 * w + s
  let cur : List (Tm XName) := [.v (.cur (2 * z - 2)), .v (.cur (2 * z - 1))]
  let sib : List (Tm XName) := [.v (.sib (2 * z - 2)), .v (.sib (2 * z - 1))]
  let ins := if b / 2 ^ (s - 1) % 2 = 0 then thIns (.v (.c 0)) xTt (xNodeAddr w b s) ntTail cur sib
    else thIns (.v (.c 0)) xTt (xNodeAddr w b s) ntTail sib cur
  if z = 32 then .keccak ins [.v (.c 3), .v (.c 4)] (thFlags 2)
  else .keccak ins [.v (.cur (2 * z)), .v (.cur (2 * z + 1))] (thFlags 0)

/-- `lx_levels`: window `w`'s eight nodes in arm `b`, each but window `0`'s followed by the pin of
its `q` cell, window `w`'s part of the address word of node `s` of the window below. -/
def lxLevels (w b : ℕ) : List (Cmd XName) :=
  unroll 1 9 fun s =>
    xNode w b s :: if w = 0 then [] else
      [.eq (.v (.q (8 * (w - 1) + s - 1))) (kn (beWordN b (8 * w) s))]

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

/-- The names the commands start from: the pointers, and the hints a definition reads before any
command names them (the index's `his`, the windows' `q`, `c[12]` in `c[4]`'s rebuild). -/
def xPreNames : List XName :=
  [.signer, .bb] ++ (List.range 4).map .his ++ (List.range 24).map .q ++ [.c 12]

/-- **`verify_lean_xmss(signer, tabs)`'s commands.** -/
def xmssRef : List (Cmd XName) :=
  xPrologue ++ xGroups ++ xKey ++ unroll 0 4 xWindow

end
end LeanVM.Guest.B1.Sig
