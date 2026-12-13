/-
  LeanVM.Guest.B1.Sig.SpLayerRef

  `sp_layer`'s reference function, read from the guest's source, and the terms of its three calls'
  arguments in `verify_lean_sphincs`.
-/

module

public import LeanVM.Guest.B1.Sig.WotsRef
public import LeanVM.Guest.B1.Sig.Names
public import LeanVM.Guest.B1.Sig.ByteValue
public import LeanVM.Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts

/-!
# `sp_layer`, from its source

`spLayerRef` is `sp_layer(c0, ep1, key, m0, m1, tabs)` of `guests/lean_ethereum.py`, a
function the leanSPHINCS check calls once a layer, with its `@inline` helpers (`byte_value`,
`sp_digit`, `wots_chain`) expanded, as commands on named words (`LeanVM.Guest.Ref.Lang`): one WOTS+C
key on the slot `(m0, m1)` the hash below wrote.

* The T cells `tenc`, `tc`, `tpk` are `ep1` plus `y` times `key` and a type: terms.
* The counter's four bytes are hinted in the exponent, each range checked and read in the byte
  table (`byte_value`); the counter slot is `[counter + 2^32, 0]`, the padding byte at slot byte 4.
* The encoding's row hashes the signed slot and the counter slot into `enc` (`place_0`).
* The key's grid `stream` is hinted but its first cell, `y·lane` with `lane` in `K`.
* The 36 digits are hinted in the exponent, then every chain's start (`starts`), the digits range
  checked below `16` and dispatched one at a time (`sp_digit`): chain `i` from its digit to its end
  (`wotsChain`) from its start `starts[2 i..2 i + 2]`, the digit folded into the product in the
  exponent and into the encoding's nibble. The encoding's two cells are the nibbles, the
  product the target sum.
* The key's blocks (`spKey`): block `0` the even row over `EP0`, `tpk` and the grid's first seven
  cells; block `b` the grid's nine cells from `17 b / 2 - 2` XORed into the previous state's rate,
  in the layout of `b`'s parity; the last the grid's last cell, the padding's `0x01`, zeros and the
  closing bit `CLOSE_HI` over the previous state, writing the leaf into a fresh slot (`place_0`).

A hint is a name; constants and the words computed from names are terms; each `match` arm assigns
the words every arm writes (the product, the encoding's cell) by `Cmd.eq`, as does a store into a
cell already written. What the compiler folds is folded here: `1 * g^v` (a constant), `x * g^0`
and `x + const(0)` (`x`), `0 + const(c)` (`c`).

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

/-- `g^15`, the bound of a range check below `16`. -/
def bound16W : E := word (2 ^ 15) 0

/-- `g^340`, leanSPHINCS's target sum in the exponent (`SP_TARGET_SUM`). -/
def spTargetW : E := word 1834398777344 0

/-- The address types of the encoding and the key (`SP_ENC_TYPE`, `SP_PK_TYPE`). -/
abbrev spEncType : ℕ := guest_const% SP_ENC_TYPE
abbrev spPkType : ℕ := guest_const% SP_PK_TYPE

/-- The digits (`SP_V`), a chain's steps (`SP_CHAIN_STEPS`), the digits of the encoding's low cell
(`2 SP_CELL_GROUPS`). -/
abbrev spV : ℕ := guest_const% SP_V
abbrev spSteps : ℕ := guest_const% SP_CHAIN_STEPS
abbrev spLoDigits : ℕ := 2 * guest_const% SP_CELL_GROUPS

/-- The grid's cells (`SP_WOTS_STREAM`) and the key's blocks (`SP_WOTS_BLOCKS`). -/
abbrev spStreamCells : ℕ := guest_const% SP_WOTS_STREAM
abbrev spBlocks : ℕ := guest_const% SP_WOTS_BLOCKS

/-- Lane `16`'s closing bit in an odd block's cell `8` (`CLOSE_HI`). -/
def closeHiW : E := wordN (guest_const% CLOSE_HI)

/-! ## The commands -/

/-- A name of `sp_layer`. -/
abbrev lv (x : LName) : Tm LName := .v x

/-- The T cell `ep1 + y (key + t)` of an address type `t` (`0` for the chains' `tc`). -/
def slT (t : ℕ) : Tm LName :=
  .add (lv .ep1) (.mul (.const yW) (if t = 0 then lv .key else .add (lv .key) (kn t)))

/-- `byte_value(tabs, ctr[j])`: the range check below `256`, then the window table's word. -/
def slByte (j : ℕ) : List (Cmd LName) :=
  [.range (lv (.ctr j)) (lv (.rcc j 0)) (lv (.rcc j 1)) (lv (.rcc j 2)) (.const bound256W),
    .load (lv (.cbyte j)) (.mul (lv .bb) (lv (.ctr j))) 0]

/-- The counter, its bytes' word: `b0 + b1 g^8`, then `+ b2 g^16 + b3 g^24`. -/
def slCounter : Tm LName :=
  .add (.add (.add (lv (.cbyte 0)) (.mul (lv (.cbyte 1)) (gk 8))) (.mul (lv (.cbyte 2)) (gk 16)))
    (.mul (lv (.cbyte 3)) (gk 24))

/-- The encoding's row: `EP0`, `tenc`, zeros, `CLOSE`; the signed slot and the counter slot
`[counter + 2^32, 0]`; `place_0` into `enc`. -/
def slEncCmd : Cmd LName :=
  .keccak (thIns (lv .c0) (slT spEncType) (kn 0) zeroRun [lv (.m 0), lv (.m 1)]
      [.add slCounter (kn (2 ^ 32)), kn 0])
    [lv (.enc 0), lv (.enc 1)] (thFlags 0)

/-- Grid cell `k`: `y·lane` at `0`, else the hinted cell. -/
def slSt (k : ℕ) : Tm LName := if k = 0 then .mul (.const yW) (lv .lane) else lv (.st k)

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
  if slEncFirst i then .const (wordN (slEncConst i v))
  else if v = 0 then lv (.encd (i - 1))
  else .add (lv (.encd (i - 1))) (.const (wordN (slEncConst i v)))

/-- The product after digit `i` at `v`: `g^v` first. -/
def slProdTerm (i v : ℕ) : Tm LName :=
  if i = 0 then gk v
  else if v = 0 then lv (.prod (i - 1))
  else .mul (lv (.prod (i - 1))) (gk v)

/-- Chain `i`'s slot cell `u` in arm `v`: its start `starts[2 i + u]` at `u = 0, 1`, then each
step's fresh slot. -/
def slSlot (i v u : ℕ) : Tm LName := if u < 2 then lv (.start (2 * i + u)) else lv (.cv i v u)

/-- **Arm `v` of digit `i`** (`sp_digit`): chain `i` from `v`, then the encoding and the product. -/
def slDigit (i v : ℕ) : List (Cmd LName) :=
  wotsChain (lv .c0) (slT 0) (slSlot i v) slSt i v spSteps ++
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

/-- The key's last block's reads: the grid's last cell, the padding's `0x01`, zeros and the closing
bit over the state the block before wrote. -/
def slKeyLastIns : List (Tm LName) :=
  let a0 := 13 * (spBlocks - 2)
  [.add (slSt (spStreamCells - 1)) (slS a0), .add (slS (a0 + 1)) (kn 1)] ++
    (List.range 6).map (fun j => slS (a0 + 2 + j)) ++ [.add (slS (a0 + 8)) (.const closeHiW)] ++
    (List.range 4).map (fun j => slS (a0 + 9 + j)) ++ zeroRun

/-- The key's last block, into the leaf's fresh slot (`place_0`). -/
def slKeyLast : Cmd LName :=
  .keccak slKeyLastIns [lv (.leaf 0), lv (.leaf 1)] (.mk { odd := true, outTwo := true, place := some 0 })

/-- **The key's blocks** (`key_blocks`, then the last). -/
def slKey : List (Cmd LName) :=
  .keccak ([lv .c0, slT spPkType] ++ (List.range 7).map slSt ++ zeroRun ++ zeroRun) (slStates 0)
      (.mk { outAll := true, outOdd := true }) ::
  (List.range' 1 (spBlocks - 2)).map (fun b =>
    let m := 17 * b / 2 - 2
    let a0 := 13 * (b - 1)
    .keccak ((List.range 9).map (fun j => .add (slSt (m + j)) (slS (a0 + j))) ++
        (List.range 4).map (fun j => slS (a0 + 9 + j)) ++ zeroRun)
      (slStates (a0 + 13)) (.mk { odd := b % 2 == 1, outAll := true, outOdd := (b + 1) % 2 == 1 } rfl)) ++
  [slKeyLast]

/-- The names the function's parameters are. -/
def spLayerParams : List LName := [.c0, .ep1, .key, .m 0, .m 1, .bb]

/-- **`sp_layer(c0, ep1, key, m0, m1, tabs)`'s reference function**: the counter, the encoding,
the grid's lane in `K`, the digits' range checks and dispatches, the key's blocks; it returns the
leaf's slot. -/
def spLayerRef : Func LName where
  params := spLayerParams
  body := (unroll 0 4 slByte ++ [slEncCmd, .inK (lv .lane) (lv .lane)]) ++ slRanges ++ slDigits ++ slKey
  rets := [lv (.leaf 0), lv (.leaf 1)]

/-- `sp_layer`'s relation, for the call command. -/
def spLayerR (rd : Reader) (args rets : List E) : Prop := Func.Sem rd spLayerRef args rets

/-! ## The calls' arguments in `verify_lean_sphincs` -/

/-- A name of `verify_lean_sphincs`. -/
abbrev sv (x : SphName) : Tm SphName := .v x

/-- `tree0`: digest bytes `20` to `22`, big endian, from the index's pieces:
`H11 + g^8 (H3 + g^8 H11) + g^16 (L1 + g^5 (L2 + g^3 H3))`. -/
def spTree0 : Tm SphName :=
  .add (.add (sv (.hx 4)) (.mul (gk 8) (.add (sv (.hx 3)) (.mul (gk 8) (sv (.hx 4))))))
    (.mul (gk 16) (.add (sv (.hx 1)) (.mul (gk 5) (.add (sv (.hx 2)) (.mul (gk 3) (sv (.hx 3)))))))

/-- `top`: `BE24` of the top leaf, the top windows' parts `g[0] + g[1] + g[2]`. -/
def spTop : Tm SphName := .add (.add (sv (.g 0)) (sv (.g 1))) (sv (.g 2))

/-- Layer `l`'s key cell: `tree0 + g^56 L0`, `top + g^56 L1`, `top g^40`. -/
def spKeyTm (l : ℕ) : Tm SphName :=
  if l = 0 then .add spTree0 (.mul (gk 56) (sv (.hx 0)))
  else if l = 1 then .add spTop (.mul (gk 56) (sv (.hx 1)))
  else .mul spTop (gk 40)

/-- Layer `l`'s `ep`: `c[1]`, then `c[1] + l·2^16`. -/
def spEpTm (l : ℕ) : Tm SphName := if l = 0 then sv (.c 1) else .add (sv (.c 1)) (kn (l * 2 ^ 16))

/-- **Layer `l`'s call's arguments** `sp_layer(c[0], ep_l, key_l, signed_l[0], signed_l[1],
tabs)`. -/
def spLayerArgs (l : ℕ) : List (Tm SphName) :=
  [sv (.c 0), spEpTm l, spKeyTm l, sv (.signed l 0), sv (.signed l 1), sv .bb]

end
end LeanVM.Guest.B1.Sig
