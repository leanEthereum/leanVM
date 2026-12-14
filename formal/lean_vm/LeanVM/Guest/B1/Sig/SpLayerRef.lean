/-
  LeanVM.Guest.B1.Sig.SpLayerRef

  `sp_layer`'s reference function, read from the guest's source.
-/

module

public import LeanVM.Guest.B1.Sig.WotsRef
public import LeanVM.Guest.B1.Sig.SphNames
public import LeanVM.Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts

/-!
# `sp_layer`, from its source

`spLayerRef` is `sp_layer(c0, t, kp, signed0, signed1, tabs, last_lo, last_w)` of
`guests/lean_ethereum.py`, a function the leanSPHINCS check calls once a layer, with its `@inline`
helpers (`byte_value`, `sp_digit`, `wots_chain`, `stream_hash`) expanded, as commands on named words
(`LeanVM.Guest.Ref.Lang`): one WOTS+C key on the slot `(signed0, signed1)` the hash below wrote.

* The T cell `t` is the layer's hashes' cell 1, `kp` the key pair's address cell.
* The counter's four bytes are hinted in the exponent, each range checked and read in the byte
  table (`byte_value`); the counter slot is `[counter + 2^32, 0]`, the padding byte at slot byte 4.
* The encoding's row hashes the signed slot and the counter slot into `enc` (`place_0`).
* The key's stream `grid` is hinted but its last cell, `last_lo + y (last_w + x^16)`.
* The 40 digits are hinted in the exponent, then every chain's start (`starts`), the digits range
  checked below `16` and dispatched one at a time (`sp_digit`): chain `i` from its digit to its end
  (`wotsChain`) from its start `starts[2 i..2 i + 2]`, the digit folded into the product in the
  exponent and into the encoding's nibble. The encoding's two cells are the nibbles, the product the
  target sum.
* The key's blocks (`stream_hash`, `slKey`): block `0` over the first two values `vals` and the
  grid's first four cells; block `b` the grid's nine cells from `17 b / 2 - 5` XORed into the
  previous state's rate, in the layout of `b`'s parity; the last, even, the closing byte over the
  previous state, writing the leaf into the slot `leaf` (`place_0`).

A hint is a name; constants and the words computed from names are terms; each `match` arm assigns
the words every arm writes (the product, the encoding's cell) by `Cmd.eq`, as does a store into a
cell already written. What the compiler folds is folded here.

The commands are not trusted: the link (`B1/Sig/SpLayerLinks*.lean`) ties `sp_layer`'s statements
to them.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

@[expose] public section

/-! ## Constants -/

/-- `y`, the tower's generator (`Y_TOWER`). -/
def yW : E := wordN (guest_const% Y_TOWER)

/-- `g^k` for `k < 64`, the word of `x^k`. -/
abbrev gk {X : Type} (k : ℕ) : Tm X := kn (2 ^ k)

/-- `g^255` in `K`, the bound of a range check below `256` (`byte_value`). -/
def bound256W : E := word 9223372036854810629 0

/-- `g^15`, the bound of a range check below `16`. -/
def bound16W : E := word (2 ^ 15) 0

/-- `g^375`, leanSPHINCS's target sum in the exponent (`SP_TARGET_SUM`). -/
def spTargetW : E := word 15384296327097657512 0

/-- The address types of the encoding and the key (`SP_ENC_TYPE`, `SP_PK_TYPE`). -/
abbrev spEncType : ℕ := guest_const% SP_ENC_TYPE
abbrev spPkType : ℕ := guest_const% SP_PK_TYPE

/-- The digits (`SP_V`), a chain's steps (`SP_CHAIN_STEPS`), the stream's last cell
(`SP_LAST`) and the key's blocks (`SP_WOTS_BLOCKS`). -/
abbrev spV : ℕ := guest_const% SP_V
abbrev spSteps : ℕ := guest_const% SP_CHAIN_STEPS
abbrev spLast : ℕ := guest_const% SP_LAST
abbrev spBlocks : ℕ := guest_const% SP_WOTS_BLOCKS

/-- The digits of the encoding's low cell. -/
def spLoDigits : ℕ := 32

/-! ## The commands -/

/-- A name of `sp_layer`. -/
abbrev lv (x : LName) : Tm LName := .v x

/-- `t + ty`, the T cell of an address type (`ty = 0`: `t` itself, the chains'). -/
def slT (ty : ℕ) : Tm LName := if ty = 0 then lv .t else .add (lv .t) (cn ty)

/-- `byte_value(tabs, ctr[j])`: the range check below `256`, then the window table's word. -/
def slByte (j : ℕ) : List (Cmd LName) :=
  [.range (lv (.ctr j)) (lv (.rcc j 0)) (lv (.rcc j 1)) (lv (.rcc j 2)) (.const bound256W),
    .load (lv (.cbyte j)) (.mul (lv .bb) (lv (.ctr j))) 0]

/-- The counter, its bytes' word: `b0 + b1 g^8`, then `+ b2 g^16 + b3 g^24`. -/
def slCounter : Tm LName :=
  .add (.add (.add (lv (.cbyte 0)) (.mul (lv (.cbyte 1)) (gk 8))) (.mul (lv (.cbyte 2)) (gk 16)))
    (.mul (lv (.cbyte 3)) (gk 24))

/-- The encoding's row: `EP0`, `t + SP_ENC_TYPE`, `kp`, zeros, `CLOSE`; the signed slot and the
counter slot `[counter + 2^32, 0]`; `place_0` into `enc`. -/
def slEncCmd : Cmd LName :=
  .keccak (thIns (lv .c0) (slT spEncType) (lv .kp) zeroRun [lv (.m 0), lv (.m 1)]
      [.add slCounter (kn (2 ^ 32)), kn 0])
    [lv (.enc 0), lv (.enc 1)] (thFlags 0)

/-- Grid cell `k`: the hinted cell, but the last: `last_lo + y (last_w + x^16)`. -/
def slSt (k : ℕ) : Tm LName :=
  if k + 1 = spLast + 1 - gridStart then
    .add (lv .lo) (.mul (cn (guest_const% Y_TOWER)) (.add (lv .lw) (gk 16)))
  else lv (.st k)

/-- The digits' range checks below `16`. -/
def slRanges : List (Cmd LName) :=
  unroll 0 spV fun i => [.range (lv (.dig i)) (lv (.rc i 0)) (lv (.rc i 1)) (lv (.rc i 2)) (.const bound16W)]

/-- The encoding's constant of digit `i` at `v`: the nibble of byte `i / 2 mod 16`, the high one at
an even `i`. -/
def slEncConst (i v : ℕ) : ℕ := v * 2 ^ (8 * (i / 2 % 16) + 4 * (1 - i % 2))

/-- Whether digit `i` starts an encoding cell's sum. -/
def slEncFirst (i : ℕ) : Bool := i == 0 || i == spLoDigits

/-- The encoding's cell after digit `i` at `v`. -/
def slEncTerm (i v : ℕ) : Tm LName :=
  if slEncFirst i then cn (slEncConst i v)
  else if v = 0 then lv (.encd (i - 1))
  else .add (lv (.encd (i - 1))) (cn (slEncConst i v))

/-- The product after digit `i` at `v`: `g^v` first. -/
def slProdTerm (i v : ℕ) : Tm LName :=
  if i = 0 then gk v
  else if v = 0 then lv (.prod (i - 1))
  else .mul (lv (.prod (i - 1))) (gk v)

/-- Chain `i`'s slot cell `u` in arm `v`: its start `starts[2 i + u]` at `u = 0, 1`, then each
step's fresh slot. -/
def slSlot (i v u : ℕ) : Tm LName := if u < 2 then lv (.start (2 * i + u)) else lv (.cv i v u)

/-- A chain step's address cell `kp + chainAddr i j`, `kp` itself at `0` (the compiler folds the sum
with a zero constant). -/
def slAddr (i j : ℕ) : Tm LName := if chainAddr i j = 0 then lv .kp else .add (lv .kp) (cn (chainAddr i j))

/-- **Chain `i` from digit `d` to its end** (`wotsChain` with the address cell folded). -/
def slChain (i d steps : ℕ) : List (Cmd LName) :=
  if d = steps then
    (if i / 2 = 0 then [.eq (lv (.vals (2 * i))) (slSlot i d 0), .eq (lv (.vals (2 * i + 1))) (slSlot i d 1)]
     else [])
  else
    (List.range' d (steps - d)).map fun j =>
      let u := 2 * (j - d)
      if j + 1 = steps then
        thValue (lv .c0) (slT 0) (slAddr i j) [slSlot i d u, slSlot i d (u + 1)]
          (chainEndCells (fun k => lv (.vals k)) slSt i) (chainEndAt i)
      else thValue (lv .c0) (slT 0) (slAddr i j) [slSlot i d u, slSlot i d (u + 1)]
        [slSlot i d (u + 2), slSlot i d (u + 3)] 0

/-- **Arm `v` of digit `i`** (`sp_digit`): chain `i` from `v`, then the encoding and the product. -/
def slDigit (i v : ℕ) : List (Cmd LName) :=
  slChain i v spSteps ++
    [.eq (lv (.encd i)) (slEncTerm i v), .eq (lv (.prod i)) (slProdTerm i v)]

/-- The digits' dispatches, then the encoding's cells and the target sum. -/
def slDigits : List (Cmd LName) :=
  unroll 0 spV (fun i => [.match_ (lv (.dig i)) ((List.range 16).map (slDigit i))]) ++
  [.eq (lv (.enc 0)) (lv (.encd (spLoDigits - 1))), .eq (lv (.enc 1)) (lv (.encd (spV - 1))),
    .eq (lv (.prod (spV - 1))) (.const spTargetW)]

/-- State cell `j`. -/
abbrev slS (j : ℕ) : Tm LName := lv (.state j)

/-- A block's `13` state cells from `a`. -/
def slStates (a : ℕ) : List (Tm LName) := (List.range 13).map fun j => slS (a + j)

/-- Block `b ≥ 1`'s read cell `j < 9`: the grid's cell `17 b / 2 + j` (stream cell, from
`GRID0`) XORed into the state cell the block before wrote, a state cell alone past the grid's
last cell, the last block's cell `8` plus `CLOSE`. -/
def slX (b j : ℕ) : Tm LName :=
  let a0 := 13 * (b - 1)
  if 17 * b / 2 + j ≤ spLast then .add (slSt (17 * b / 2 + j - gridStart)) (slS (a0 + j))
  else if j = 8 ∧ b + 1 = spBlocks then .add (slS (a0 + j)) kClose
  else slS (a0 + j)

/-- **The key's blocks** (`stream_hash`): block `0` over `vals` and the grid's first four cells,
`b` over the state before, the last into the leaf (`place_0`). -/
def slKey : List (Cmd LName) :=
  .keccak ([lv .c0, slT spPkType, lv .kp, kn 0, kn 0] ++ (List.range 4).map slSt ++ zeroRun ++
      [lv (.vals 0), lv (.vals 1), lv (.vals 2), lv (.vals 3)]) (slStates 0)
    (.mk { val := true, state := true, outOdd := true } rfl) ::
  (List.range' 1 (spBlocks - 1)).map (fun b =>
    let a0 := 13 * (b - 1)
    let ins := (List.range 9).map (slX b) ++ (List.range 4).map (fun j => slS (a0 + 9 + j)) ++ zeroRun
    if b + 1 = spBlocks then
      .keccak ins [lv (.leaf 0), lv (.leaf 1)] (.mk { odd := b % 2 == 1, place := some 0 } rfl)
    else
      .keccak ins (slStates (a0 + 13)) (.mk { odd := b % 2 == 1, state := true, outOdd := (b + 1) % 2 == 1 } (by simp [KeccakFlagBits.valid])))

/-- The names the function's parameters are. -/
def spLayerParams : List LName := [.c0, .t, .kp, .m 0, .m 1, .bb, .lo, .lw]

/-- **`sp_layer(c0, t, kp, signed0, signed1, tabs, last_lo, last_w)`'s reference function**: the
counter, the encoding, the digits' range checks and dispatches, the key's blocks; it returns the
leaf's slot. -/
def spLayerRef : Func LName where
  params := spLayerParams
  body := (unroll 0 4 slByte ++ [slEncCmd]) ++ slRanges ++ slDigits ++ slKey
  rets := [lv (.leaf 0), lv (.leaf 1)]

/-- `sp_layer`'s relation, for the call command. -/
def spLayerR (rd : Reader) (args rets : List E) : Prop := Func.Sem rd spLayerRef args rets

end
end LeanVM.Guest.B1.Sig
