/-
  LeanVM.Guest.B1.Sig.XmssRef

  `verify_lean_xmss`'s reference commands, read from the guest's source.
-/

module

public import LeanVM.Guest.B1.Sig.WotsRef
public import LeanVM.Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts

/-!
# `verify_lean_xmss`, from its source

`xmssRef` is `verify_lean_xmss(signer)` of `guests/lean_ethereum.py`, inline in `main_loop2`, with
its `@inline` helpers (`lx_group`, `wots_chain`, `lx_window`, `lx_top_window`, `lx_nodes`) expanded,
as commands on named words (`LeanVM.Guest.Ref.Lang`): a hint is a name (a `KeccakFree` hint none:
it writes no cell); constants and the words computed from names (the digest's cell `7`, a window's
address cell, the leaf's address cell, the key's XORed message cells) are terms; each `keccak_row`
is one `Cmd.keccak`; each `match` arm assigns the words every arm writes (a digit group's product
and encoding, a window's `his[w]`) by `Cmd.eq`, as does a store into a cell already written (the
stream's padding cells, the digest's cells). What the compiler folds is folded here: `1 * powers[s]`,
`0 + const(v)` and `x + const(0)`.

A chain is `wotsChain` with three steps, its slots per arm (`cv`); the key's blocks write their
states into one run (`state`), the last the leaf's slot, and the path's nodes their slots into
another (`slot`), each node reading the one below it.

The commands are not trusted: the link (`B1/Sig/XmssLinks*.lean`) ties `main_loop2`'s statements
to them.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

@[expose] public section

/-! ## The names -/

/-- The names of `verify_lean_xmss`. -/
inductive XName where
  /-- The claim's pointer. -/
  | signer
  /-- The claim's two cells, read at the pointer. -/
  | sk (j : ℕ)
  /-- The claim's eight hinted cells (`lx_claim`). -/
  | c (i : ℕ)
  /-- `his[w]`, the leaf index shifted by `8 w` bits (`lx_index`). -/
  | his (w : ℕ)
  /-- Window `w` in the exponent (`lx_windows`). -/
  | win (w : ℕ)
  /-- Window `w`'s range check: its complement (`j = 0`) and the two words it reads. -/
  | rcw (w j : ℕ)
  /-- `stream[m]`, `m < 83`: the one-time key's packed stream (`lx_stream`). -/
  | st (m : ℕ)
  /-- The message digest's two cells. -/
  | dig (j : ℕ)
  /-- Digit group `g` in the exponent (`lx_digits`). -/
  | grp (g : ℕ)
  /-- Group `g`'s range check. -/
  | rc (g j : ℕ)
  /-- Slot cell `u` of chain `i`'s `vals` in arm `v` of its group. -/
  | cv (i v u : ℕ)
  /-- `digit_product` after group `g`. -/
  | prod (g : ℕ)
  /-- The digest cell's encoding after group `g`. -/
  | enc (g : ℕ)
  /-- `states[j]`: the key's blocks' states. -/
  | state (j : ℕ)
  /-- `slots[j]`: the leaf's slot and the path's nodes'. -/
  | slot (j : ℕ)

/-- A name as numbers: its constructor and its fields. -/
def XName.toKey : XName → ℕ × ℕ × ℕ × ℕ
  | .signer => (0, 0, 0, 0)
  | .sk j => (1, j, 0, 0)
  | .c i => (2, i, 0, 0)
  | .his w => (3, w, 0, 0)
  | .win w => (4, w, 0, 0)
  | .rcw w j => (5, w, j, 0)
  | .st m => (6, m, 0, 0)
  | .dig j => (7, j, 0, 0)
  | .grp g => (8, g, 0, 0)
  | .rc g j => (9, g, j, 0)
  | .cv i v u => (10, i, v, u)
  | .prod g => (11, g, 0, 0)
  | .enc g => (12, g, 0, 0)
  | .state j => (13, j, 0, 0)
  | .slot j => (14, j, 0, 0)

/-- The name of a key. -/
def XName.ofKey : ℕ × ℕ × ℕ × ℕ → XName
  | (0, _) => .signer
  | (1, j, _) => .sk j
  | (2, i, _) => .c i
  | (3, w, _) => .his w
  | (4, w, _) => .win w
  | (5, w, j, _) => .rcw w j
  | (6, m, _) => .st m
  | (7, j, _) => .dig j
  | (8, g, _) => .grp g
  | (9, g, j, _) => .rc g j
  | (10, i, v, u) => .cv i v u
  | (11, g, _) => .prod g
  | (12, g, _) => .enc g
  | (13, j, _) => .state j
  | (_, j, _) => .slot j

theorem XName.ofKey_key (a : XName) : XName.ofKey a.toKey = a := by
  cases a <;> rfl

/-- Two names compared by their keys, by `Nat.beq`: the kernel's form of their equality. -/
def XName.eqb (a b : XName) : Bool :=
  Nat.beq a.toKey.1 b.toKey.1 && Nat.beq a.toKey.2.1 b.toKey.2.1 &&
    Nat.beq a.toKey.2.2.1 b.toKey.2.2.1 && Nat.beq a.toKey.2.2.2 b.toKey.2.2.2

theorem XName.eqb_iff (a b : XName) : a.eqb b = true ↔ a = b := by
  constructor
  · intro h
    simp only [XName.eqb, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    rw [← XName.ofKey_key a, ← XName.ofKey_key b, Prod.ext (Nat.eq_of_beq_eq_true h1)
      (Prod.ext (Nat.eq_of_beq_eq_true h2) (Prod.ext (Nat.eq_of_beq_eq_true h3)
        (Nat.eq_of_beq_eq_true h4)))]
  · rintro rfl
    simp only [XName.eqb, Nat.beq_refl, Bool.and_self]

instance : DecidableEq XName := fun a b => decidable_of_iff _ (XName.eqb_iff a b)

/-- Dense numbers, so that the link's bit sets stay small; distinct on the names the link owns. -/
instance : Coded XName where
  code
    | .signer => 0
    | .sk j => 1 + j
    | .c i => 3 + i
    | .his w => 11 + w
    | .win w => 15 + w
    | .rcw w j => 19 + 3 * w + j
    | .st m => 31 + m
    | .dig j => 114 + j
    | .grp g => 116 + g
    | .rc g j => 134 + 3 * g + j
    | .prod g => 188 + g
    | .enc g => 206 + g
    | .state j => 224 + j
    | .slot j => 341 + j
    | .cv i v u => 405 + 4 * (256 * i + v) + u

/-! ## Constants -/

/-- A constant `K` word. -/
abbrev kc (n : ℕ) : Tm XName := kn n

/-- `g^147`, the target sum in the exponent, as a word. -/
def xTargetW : E := word 170393600 0

/-- The range checks' bound `g^255`, as a word. -/
def xBound : E := word 9223372036854810629 0

/-- The digest input's lanes `8` and `9` (`LX_FRAME`), the same for every claim. -/
def xFrame : E := wordN (guest_const% LX_FRAME)

/-- `y`, the tower's generator (`Y_TOWER`). -/
def yTowerW : E := wordN (guest_const% Y_TOWER)

/-- Node `r` of window `w` in arm `b`: `x^(r+1) ((8 w + r + 1) x^32 + b / 2^(r+1))`, a product
without reduction. -/
def nodeImm (w b r : ℕ) : ℕ := ((8 * w + r + 1) * 2 ^ 32 + b / 2 ^ (r + 1)) * 2 ^ (r + 1)

/-- Digit `j` of a byte, most significant first. -/
def byteDigit (v j : ℕ) : ℕ := v / 4 ^ (3 - j) % 4

/-- A byte's digit sum (`DIGIT_SUMS`). -/
def digitSum4 (v : ℕ) : ℕ := byteDigit v 0 + byteDigit v 1 + byteDigit v 2 + byteDigit v 3

/-! ## The commands -/

/-- Chain `i` in arm `v` of its group, from its digit `d` to its end (`wots_chain`, three steps):
its slots `cv i v`, its end into the stream. -/
def xChain (i v d : ℕ) : List (Cmd XName) :=
  wotsChain (.v (.c 0)) (.v (.c 1)) (.v (.his 0)) (fun u => .v (.cv i v u)) (fun m => .v (.st m)) i d 3

/-- The encoding's constant for byte `v` of group `g`: `v` at byte `g mod 16` of its cell. -/
def encConst (g v : ℕ) : E :=
  if g % 16 < 8 then word (v * 2 ^ (8 * (g % 16))) 0 else word 0 (v * 2 ^ (8 * (g % 16 - 8)))

/-- The encoding after group `g` at the byte `v`: the cell's first group starts from `0`. -/
def encTerm (g v : ℕ) : Tm XName :=
  if g = 0 ∨ g = 16 then .const (encConst g v)
  else if v = 0 then .v (.enc (g - 1))
  else .add (.v (.enc (g - 1))) (.const (encConst g v))

/-- The product after group `g` at the byte `v`: the first group's is `powers[s]` alone. -/
def prodTerm (g v : ℕ) : Tm XName :=
  if g = 0 then kc (2 ^ digitSum4 v) else .mul (.v (.prod (g - 1))) (kc (2 ^ digitSum4 v))

/-- Arm `v` of group `g` (`lx_group`): the four chains of byte `v`'s digits, then the product and
the encoding. -/
def lxGroup (g v : ℕ) : List (Cmd XName) :=
  unroll 0 4 (fun j => xChain (4 * g + j) v (byteDigit v j)) ++
    [.eq (.v (.prod g)) (prodTerm g v), .eq (.v (.enc g)) (encTerm g v)]

/-- The leaf index's bytes in the digest's cell `7` (`leaf_bytes`), most significant first: byte
`w` of the index is `his[w] + x^8 his[w + 1]`, at the input's byte `121 - w`, lane `14`'s bytes `6`
and `7`, then lane `15`'s `0` and `1` (the high limb, through `y`). -/
def leafBytes : Tm XName :=
  let b (w : ℕ) : Tm XName := .add (.v (.his w)) (.mul (.v (.his (w + 1))) (kc 256))
  .add (.add (.mul (.v (.his 3)) (kc (2 ^ 48))) (.mul (b 2) (kc (2 ^ 56))))
    (.mul (.const yTowerW) (.add (b 1) (.mul (b 0) (kc 256))))

/-- The digest's cell `7`: the claim's, plus the leaf index's bytes. -/
def digCell : Tm XName := .add (.v (.c 7)) leafBytes

/-- The digest's row: the even layout over `R` (its hinted value), the claim's cells `2` to `6`,
`LX_FRAME`, cell `7` with the leaf index's bytes, and lane `16`'s closing byte. -/
def xDigCmd : Cmd XName :=
  .keccak ([kc 0, .v (.c 2), .v (.c 3), .v (.c 4), .const xFrame, .v (.c 5), .v (.c 6), digCell,
      kc (2 ^ 63)] ++ capZero) [.v (.dig 0), .v (.dig 1)] 0
    (.ofBits { dig := true, w0 := true, w1 := true, trunc := true })

/-- The prologue: the claim's cells read and hashed, the stream's padding cells, the digest's row,
the digits' range checks. -/
def xPrologue : List (Cmd XName) :=
  [.load (.v (.sk 0)) (.v .signer) 0, .load (.v (.sk 1)) (.v .signer) 1,
    .keccak ((List.range 8).map (fun i => .v (.c i)) ++ [kc (2 ^ 63 + 1)] ++ capZero)
      [.v (.sk 0), .v (.sk 1)] 0 (.ofBits { w0 := true, w1 := true }),
    .eq (.v (.st 81)) (kc 1), .eq (.v (.st 82)) (kc (2 ^ 63)), xDigCmd] ++
  unroll 0 18 fun g => [.range (.v (.grp g)) (.v (.rc g 0)) (.v (.rc g 1)) (.v (.rc g 2)) (.const xBound)]

/-- The codeword's groups, then the digest's cells and the digit sum pinned. -/
def xGroups : List (Cmd XName) :=
  unroll 0 18 (fun g => [.match_ (.v (.grp g)) ((List.range 256).map (lxGroup g))]) ++
  [.eq (.v (.dig 0)) (.v (.enc 15)), .eq (.v (.dig 1)) (.v (.enc 17)),
    .eq (.v (.prod 17)) (.const xTargetW)]

/-- State cell `j`. -/
abbrev xS (j : ℕ) : Tm XName := .v (.state j)

/-- Block `b`'s state cells, `13` from `13 b`. -/
def xStateRun (b : ℕ) : List (Tm XName) := (List.range 13).map fun j => xS (13 * b + j)

/-- Block `b ≥ 1`'s thirteen read cells: the stream's nine from `(17 b + 1) / 2 - 3` XORed into the
rate of the state block `b - 1` wrote, then that state's capacity. -/
def xBlockIns (b : ℕ) : List (Tm XName) :=
  (List.range 9).map (fun j => .add (.v (.st ((17 * b + 1) / 2 - 3 + j))) (xS (13 * (b - 1) + j))) ++
    (List.range 4).map fun j => xS (13 * (b - 1) + 9 + j)

/-- **The one-time key's ten blocks** over the stream: the first over the QP cells, the leaf's
address and the stream's first six cells; block `b` over its nine stream cells XORed into the state
of the block before, its capacity that state's, a block but the last writing its state in the next
block's layout, the last the leaf's slot. -/
def xLeaf : List (Cmd XName) :=
  .keccak ([.v (.c 0), .v (.c 1), .add (.v (.his 0)) (kc (2 ^ 32)), .v (.st 0), .v (.st 1),
      .v (.st 2), .v (.st 3), .v (.st 4), .v (.st 5)] ++ capZero) (xStateRun 0) 0
    (.ofBits { odd := true, kp := true, st := true }) ::
  (List.range' 1 8).map (fun b =>
    .keccak (xBlockIns b) (xStateRun b) 0 (.ofBits { odd := b % 2 == 0, st := true, outOdd := b % 2 == 1 })) ++
  [.keccak (xBlockIns 9) [.v (.slot 0), .v (.slot 1)] 0 (.ofBits { w0 := true, w1 := true, trunc := true })]

/-- A window's address cell: `(TREE, x^8 his[w + 1])`, the top window's `(TREE, 0)`. -/
def winCell (w : ℕ) : Tm XName :=
  if w = 3 then kc 33554432 else .add (kc 33554432) (.mul (.const (word 0 256)) (.v (.his (w + 1))))

/-- Node `r` of window `w` in arm `b` (`lx_nodes`), node `z = 8 w + r + 1` of the path: the parent
of the slot the row below wrote and the hinted sibling, in the order of `b`'s bit `r`; it writes
its slot, the top node the root into the claim's cells `3` and `4`. -/
def xNode (w b r : ℕ) : Cmd XName :=
  let z := 8 * w + r + 1
  let sh : Option (Fin 8) := some ⟨7 - r, by omega⟩
  let ins : List (Tm XName) :=
    [.v (.c 0), .v (.c 1), winCell w, .v (.slot (2 * z - 2)), .v (.slot (2 * z - 1)), kc (2 ^ 32), kc 0,
      kc 0, kTop] ++ capZero
  let l : Bool := b / 2 ^ r % 2 == 0
  if w = 3 ∧ r = 7 then
    .keccak ins [.v (.c 3), .v (.c 4)] (nodeImm w b r)
      (.ofBits { odd := true, w0 := true, w1 := true, nodeL := l, nodeR := !l, shift := sh, sw := some 2 })
  else
    .keccak ins [.v (.slot (2 * z)), .v (.slot (2 * z + 1))] (nodeImm w b r)
      (.ofBits { odd := true, w0 := true, w1 := true, trunc := true, nodeL := l, nodeR := !l, shift := sh })

/-- `his[w]` as arm `b` writes it: `his[w + 1] x^8 + b`, the top window's `b`. -/
def hisTerm (w b : ℕ) : Tm XName :=
  if w = 3 then kc b
  else if b = 0 then .mul (.v (.his (w + 1))) (kc 256)
  else .add (.mul (.v (.his (w + 1))) (kc 256)) (kc b)

/-- Arm `b` of window `w` (`lx_window`, `lx_top_window`). -/
def xWindowArm (w b : ℕ) : List (Cmd XName) :=
  unroll 0 8 (fun r => [xNode w b r]) ++ [.eq (.v (.his w)) (hisTerm w b)]

/-- Window `w`: its range check and its dispatch. -/
def xWindow (w : ℕ) : List (Cmd XName) :=
  [.range (.v (.win w)) (.v (.rcw w 0)) (.v (.rcw w 1)) (.v (.rcw w 2)) (.const xBound),
    .match_ (.v (.win w)) ((List.range 256).map (xWindowArm w))]

/-- The names the commands start from: the pointer and the index's shifts, which the digest's cell
`7` reads before any command names them. -/
def xPreNames : List XName := [.signer, .his 0, .his 1, .his 2, .his 3]

/-- **`verify_lean_xmss(signer)`'s commands.** -/
def xmssRef : List (Cmd XName) :=
  xPrologue ++ xGroups ++ xLeaf ++ unroll 0 4 xWindow

end
end LeanVM.Guest.B1.Sig
