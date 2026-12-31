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

`spLayerRef` is `sp_layer(c0, t, signed, ctr)` of `LeanVM/Guest/Program/`, a function the
leanSPHINCS check calls once a layer, with its `inline_fn` helpers (`sp_digit`, `wots_chain`,
`stream_hash`) expanded, as commands on named words (`LeanVM.Guest.Ref.Lang`): one WOTS+C key on the
word `signed` the hash below wrote.

* `t` is the layer's hashes' word 1, the key pair's.
* The encoding's row hashes the signed value and the counter's four bytes `ctr`, the padding's first
  byte after them (`slEncCmd`).
* The key's stream `stream` is hinted, then the 40 digits in the exponent, then every chain's start;
  the digits are range checked below `16`, their product the target sum in the exponent, and
  dispatched one at a time (`sp_digit`): chain `i` from its digit to its end (`wotsChain`), the digit
  folded into the encoding's nibble. The encoding's word is the nibbles.
* The key's blocks (`stream_hash`, `slKey`) hash the stream into the leaf.

A hint is a name; constants and the words computed from names are terms; each `match` arm assigns
the word every arm writes (the encoding's) by `Cmd.eq`, as does a store into a cell already written.
What the compiler folds is folded here.

The commands are not trusted: the link (`B1/Sig/SpLayerLinks*.lean`) ties `sp_layer`'s statements
to them.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref

@[expose] public section

/-- `g^255`, the bound of a range check below `256`. -/
def bound256W : E := word 9223372036854810629 0

/-! ## Constants -/

/-- `g^k` for `k < 64`, the word of `x^k`. -/
abbrev gk {X : Type} (k : ℕ) : Tm X := kn (2 ^ k)

/-- `g^15`, the bound of a range check below `16`. -/
def bound16W : E := word (2 ^ 15) 0

/-- `g^375`, leanSPHINCS's target sum in the exponent (`SP_TARGET_SUM`). -/
def spTargetW : E := word 15384296327097657512 0

/-- The address types of the encoding and the key (`SP_ENC_TYPE`, `SP_PK_TYPE`). -/
abbrev spEncType : ℕ := guest_const% SP_ENC_TYPE
abbrev spPkType : ℕ := guest_const% SP_PK_TYPE

/-- The digits (`SP_V`) and a chain's steps (`SP_CHAIN_STEPS`). -/
abbrev spV : ℕ := guest_const% SP_V
abbrev spSteps : ℕ := guest_const% SP_CHAIN_STEPS

/-! ## The commands -/

/-- A name of `sp_layer`. -/
abbrev lv (x : LName) : Tm LName := .v x

/-- The encoding's row: the signed value, then the counter's four bytes and the padding, `ctr + 2^32`,
under the address type of the encoding, into `enc`. -/
def slEncCmd : Cmd LName :=
  thRow (lv .c0) (.add (lv .t) (cn spEncType)) (kn 0) (lv .m) (.add (lv .ctr) (kn (2 ^ 32))) (kn 0) [lv .enc] 0

/-- The digit product after digit `i` (`digit_product`): the first digit alone, then each digit times the
product before. -/
def slProdTerm (i : ℕ) : Tm LName :=
  if i = 0 then lv (.dig 0) else .mul (if i = 1 then lv (.dig 0) else lv (.prod (i - 1))) (lv (.dig i))

/-- The digits' range checks below `16`, each followed by its factor of the product. -/
def slRanges : List (Cmd LName) :=
  unroll 0 spV fun i =>
    .range (lv (.dig i)) (lv (.rc i 0)) (lv (.rc i 1)) (lv (.rc i 2)) (.const bound16W) ::
      (if i = 0 then [] else [.eq (lv (.prod i)) (slProdTerm i)])

/-- The encoding's constant of digit `i` at `v`: the nibble of byte `i / 2`, the high one at an even
`i`. -/
def slEncConst (i v : ℕ) : ℕ := v * 2 ^ (8 * (i / 2) + 4 * (1 - i % 2))

/-- The encoding's word after digit `i` at `v`. -/
def slEncTerm (i v : ℕ) : Tm LName :=
  if i = 0 then cn (slEncConst i v)
  else if v = 0 then lv (.encd (i - 1))
  else .add (lv (.encd (i - 1))) (cn (slEncConst i v))

/-- Chain `i`'s value after `u` steps in arm `v`: its hinted start, then what each step writes. -/
def slVal (i v u : ℕ) : Tm LName := if u = 0 then lv (.start i) else lv (.cv i v u)

/-- **Chain `i` from digit `d` to its end** (`wots_chain`, the shared `wotsChain`). -/
def slChain (i d : ℕ) : List (Cmd LName) :=
  wotsChain (lv .c0) (lv .t) (slVal i d) (fun k => lv (.st k)) i d spSteps

/-- **Arm `v` of digit `i`** (`sp_digit`): chain `i` from `v`, then the encoding. -/
def slDigit (i v : ℕ) : List (Cmd LName) :=
  slChain i v ++ [.eq (lv (.encd i)) (slEncTerm i v)]

/-- The digits' dispatches, then the encoding's word. -/
def slDigits : List (Cmd LName) :=
  unroll 0 spV (fun i => [.match_ (lv (.dig i)) ((List.range 16).map (slDigit i))]) ++
  [.eq (lv .enc) (lv (.encd (spV - 1)))]

/-- **The key's blocks** (`stream_hash`): the leaf. -/
def slKey : List (Cmd LName) :=
  streamHash (lv .c0) (.add (lv .t) (cn spPkType)) (fun k => lv (.st k)) (fun j => lv (.state j)) (lv .leaf) spV

/-- The names the function's parameters are. -/
def spLayerParams : List LName := [.c0, .t, .m, .ctr]

/-- **`sp_layer(c0, t, signed, ctr)`'s reference function**: the encoding, the digits' range checks and
dispatches, the key's blocks; it returns the leaf. -/
def spLayerRef : Func LName where
  params := spLayerParams
  body := [slEncCmd] ++ slRanges ++ [.eq (lv (.prod (spV - 1))) (.const spTargetW)] ++ slDigits ++ slKey
  rets := [lv .leaf]

/-- `sp_layer`'s relation, for the call command. -/
def spLayerR (rd : Reader) (args rets : List E) : Prop := Func.Sem rd spLayerRef args rets

end
end LeanVM.Guest.B1.Sig
