/-
  LeanVM.Guest.B1.Sig.XmssRef

  `verify_lean_xmss`'s reference commands, read from the guest's source.
-/

module

public import LeanVM.Guest.Ref.Link
public import LeanVM.Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts

/-!
# `verify_lean_xmss`, from its source

`xmssRef` is `verify_lean_xmss(signer)` of `guests/lean_ethereum.py`, inline in `main_loop2`, with
its `@inline` helpers (`lx_group`, `lx_chain`, `lx_window`, `lx_top_window`, `lx_nodes`) expanded,
as commands on named words (`LeanVM.Guest.Ref.Lang`): a hint is a name (a `KeccakFree` hint none:
it writes no cell); constants and the words computed from names (the digest's cell `7`, a window's
address cell, the leaf's address cell) are terms; each `keccak_row` is one `Cmd.keccak`, whose
unused token operand is its last message cell, as the compiler gives it; each `match` arm assigns
the words every arm writes (a digit group's product and encoding, a window's `his[w]`) by
`Cmd.eq`. What the compiler folds is folded here: `1 * powers[s]`, `0 + const(v)` and
`x + const(0)`.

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
  /-- The one-time key's packed stream, grid cell `m + 3` (`lx_stream`), `m < 81`. -/
  | st (m : ℕ)
  /-- A row's written cells, its token at `j = 2` (`sp_layer`'s signed row). -/
  | dt (j : ℕ)
  /-- The message digest's two cells. -/
  | dig (j : ℕ)
  /-- Digit group `g` in the exponent (`lx_digits`). -/
  | grp (g : ℕ)
  /-- Group `g`'s range check. -/
  | rc (g j : ℕ)
  /-- Token cell `j` of group `g`'s arm `v`. -/
  | ctk (g v j : ℕ)
  /-- `digit_product` after group `g`. -/
  | prod (g : ℕ)
  /-- The digest cell's encoding after group `g`. -/
  | enc (g : ℕ)
  /-- Cell `j` of the leaf's and the path's token run. -/
  | tk (j : ℕ)

/-- A name as numbers: its constructor and its fields. -/
def XName.toKey : XName → ℕ × ℕ × ℕ × ℕ
  | .signer => (0, 0, 0, 0)
  | .sk j => (1, j, 0, 0)
  | .c i => (2, i, 0, 0)
  | .his w => (3, w, 0, 0)
  | .win w => (4, w, 0, 0)
  | .rcw w j => (5, w, j, 0)
  | .st m => (6, m, 0, 0)
  | .dt j => (7, j, 0, 0)
  | .dig j => (8, j, 0, 0)
  | .grp g => (9, g, 0, 0)
  | .rc g j => (10, g, j, 0)
  | .ctk g v j => (11, g, v, j)
  | .prod g => (12, g, 0, 0)
  | .enc g => (13, g, 0, 0)
  | .tk j => (14, j, 0, 0)

/-- The name of a key. -/
def XName.ofKey : ℕ × ℕ × ℕ × ℕ → XName
  | (0, _) => .signer
  | (1, j, _) => .sk j
  | (2, i, _) => .c i
  | (3, w, _) => .his w
  | (4, w, _) => .win w
  | (5, w, j, _) => .rcw w j
  | (6, m, _) => .st m
  | (7, j, _) => .dt j
  | (8, j, _) => .dig j
  | (9, g, _) => .grp g
  | (10, g, j, _) => .rc g j
  | (11, g, v, j) => .ctk g v j
  | (12, g, _) => .prod g
  | (13, g, _) => .enc g
  | (_, j, _) => .tk j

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
    | .dt j => 114 + j
    | .dig j => 117 + j
    | .grp g => 119 + g
    | .rc g j => 137 + 3 * g + j
    | .prod g => 191 + g
    | .enc g => 209 + g
    | .tk j => 227 + j
    | .ctk g v j => 270 + 10 * (256 * g + v) + j

/-! ## Constants -/

/-- A constant `K` word. -/
abbrev kc (n : ℕ) : Tm XName := .const (word n 0)

/-- The last cell of a block: its high limb's top bit, lane `16`'s closing `0x80` in the odd
layout (`LX_PAD_LAST`). -/
abbrev kLast : Tm XName := .const (word 0 (2 ^ 63))

/-- `g^147`, the target sum in the exponent, as a word. -/
def xTargetW : E := word 170393600 0

/-- The range checks' bound `g^255`, as a word. -/
def xBound : E := word 9223372036854810629 0

/-- The word of a number below `2^128`, its limbs. -/
def wordN (n : ℕ) : E := word (n % 2 ^ 64) (n / 2 ^ 64)

/-- The digest input's lanes `8` and `9` (`LX_FRAME`), the same for every claim. -/
def xFrame : E := wordN (guest_const% LX_FRAME)

/-- `y`, the tower's generator (`Y_TOWER`). -/
def yTowerW : E := wordN (guest_const% Y_TOWER)

/-- A chain step's immediate: chain `i`, step `j` (`i x^24 + j x^56`). -/
def chainImm (i j : ℕ) : ℕ := i * 2 ^ 24 + j * 2 ^ 56

/-- Node `r` of window `w` in arm `b`: `x^(r+1) ((8 w + r + 1) x^32 + b / 2^(r+1))`, a product
without reduction. -/
def nodeImm (w b r : ℕ) : ℕ := ((8 * w + r + 1) * 2 ^ 32 + b / 2 ^ (r + 1)) * 2 ^ (r + 1)

/-- Digit `j` of a byte, most significant first. -/
def byteDigit (v j : ℕ) : ℕ := v / 4 ^ (3 - j) % 4

/-- A byte's digit sum (`DIGIT_SUMS`). -/
def digitSum4 (v : ℕ) : ℕ := byteDigit v 0 + byteDigit v 1 + byteDigit v 2 + byteDigit v 3

/-- The tokens chain `j` of a group's four starts its run at: `18 // (7 d + 9)` a chain before it. -/
def tokStart (v : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => tokStart v j + 18 / (7 * byteDigit v j + 9)

/-! ## The commands -/

/-- A chain step's message cells: `QP0`, `QP1`, the leaf index's cell, then the value's lanes
(zero or hinted), lane `7`'s `0x01` and lane `16`'s `0x80`. -/
def chainMsgs : List (Tm XName) :=
  [.v (.c 0), .v (.c 1), .v (.his 0), kc 0, kc 65536, kc 0, kc 0, kc 0, kLast]

/-- Chain `i` of group `g`'s arm `v`, from its digit `d` to its end (`lx_chain`), its tokens from
`t`: no row at `d = 3`; one `start` row writing the end at `d = 2`; else a `start` row then the
`chain` rows, the last writing the end into the stream. -/
def lxChain (g v t i d : ℕ) : List (Cmd XName) :=
  let m := (48 + 18 * i) / 16 - 3
  let sw : Option (Fin 8) := some ⟨i % 8, Nat.mod_lt _ (by decide)⟩
  let ends : List (Tm XName) := [.v (.st m), .v (.st (m + 1))]
  let tok (j : ℕ) : Tm XName := .v (.ctk g v j)
  if d = 3 then []
  else if d = 2 then
    [.keccak chainMsgs kLast ends (chainImm i d)
      (.ofBits { odd := true, w0 := true, w1 := true, kp := true, start := true, sw := sw })]
  else
    .keccak chainMsgs kLast [tok t, tok (t + 1), tok (t + 2)] (chainImm i d)
      (.ofBits { odd := true, more := true, kp := true, start := true }) ::
    (List.range' (d + 1) (2 - d)).map fun j =>
      let u := t + j - d - 1
      if j = 2 then
        .keccak chainMsgs (tok (u + 2)) ends (chainImm i j)
          (.ofBits { odd := true, w0 := true, w1 := true, kp := true, chain := true, sw := sw })
      else
        .keccak chainMsgs (tok (u + 2)) [tok (u + 1), tok (u + 2), tok (u + 3)] (chainImm i j)
          (.ofBits { odd := true, more := true, kp := true, chain := true })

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
  unroll 0 4 (fun j => lxChain g v (tokStart v j) (4 * g + j) (byteDigit v j)) ++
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
  .keccak [kc 0, .v (.c 2), .v (.c 3), .v (.c 4), .const xFrame, .v (.c 5), .v (.c 6), digCell,
      kc (2 ^ 63)] (kc (2 ^ 63)) [.v (.dig 0), .v (.dig 1)] 0
    (.ofBits { dig := true, w0 := true, w1 := true, trunc := true })

/-- The prologue: the claim's cells read and hashed, the digest's row, the digits' range checks. -/
def xPrologue : List (Cmd XName) :=
  [.load (.v (.sk 0)) (.v .signer) 0, .load (.v (.sk 1)) (.v .signer) 1,
    .keccak ((List.range 8).map (fun i => .v (.c i)) ++ [kc (2 ^ 63 + 1)]) (kc (2 ^ 63 + 1))
      [.v (.sk 0), .v (.sk 1)] 0 (.ofBits { w0 := true, w1 := true }),
    xDigCmd] ++
  unroll 0 18 fun g => [.range (.v (.grp g)) (.v (.rc g 0)) (.v (.rc g 1)) (.v (.rc g 2)) (.const xBound)]

/-- The codeword's groups, then the digest's cells and the digit sum pinned. -/
def xGroups : List (Cmd XName) :=
  unroll 0 18 (fun g => [.match_ (.v (.grp g)) ((List.range 256).map (lxGroup g))]) ++
  [.eq (.v (.dig 0)) (.v (.enc 15)), .eq (.v (.dig 1)) (.v (.enc 17)),
    .eq (.v (.prod 17)) (.const xTargetW)]

/-- Stream cell `m`: the hinted cell, but the padding's two cells, which the guest stores as
constants (`0x01` at lane `167`, `0x80` at lane `169`). -/
def stCell (m : ℕ) : Tm XName :=
  if m = 81 then kc 1 else if m = 82 then kc (2 ^ 63) else .v (.st m)

/-- The one-time key's ten blocks over the stream, each continuing the one before it. -/
def xLeaf : List (Cmd XName) :=
  .keccak [.v (.c 0), .v (.c 1), .add (.v (.his 0)) (kc (2 ^ 32)), .v (.st 0), .v (.st 1),
      .v (.st 2), .v (.st 3), .v (.st 4), .v (.st 5)] (.v (.st 5)) [.v (.tk 0), .v (.tk 1), .v (.tk 2)] 0
    (.ofBits { odd := true, more := true, kp := true }) ::
  (List.range' 1 9).map fun b =>
    let m := (17 * b + 1) / 2 - 3
    .keccak ((List.range 9).map fun j => stCell (m + j)) (.v (.tk (b + 1)))
      [.v (.tk b), .v (.tk (b + 1)), .v (.tk (b + 2))] 0
      (.ofBits { odd := b % 2 == 0, more := true, cont := true })

/-- A window's address cell: `(TREE, x^8 his[w + 1])`, the top window's `(TREE, 0)`. -/
def winCell (w : ℕ) : Tm XName :=
  if w = 3 then kc 33554432 else .add (kc 33554432) (.mul (.const (word 0 256)) (.v (.his (w + 1))))

/-- Node `r` of window `w` in arm `b` (`lx_nodes`): the parent of the previous row's output and the
hinted sibling, in the order of `b`'s bit `r`; the top node writes the root into the claim's
cells `3` and `4`. -/
def xNode (w b r : ℕ) : Cmd XName :=
  let t := 10 + 8 * w + r + 1
  let sh : Option (Fin 8) := some ⟨7 - r, by omega⟩
  let msgs : List (Tm XName) :=
    [.v (.c 0), .v (.c 1), winCell w, kc 0, kc 0, kc (2 ^ 32), kc 0, kc 0, kLast]
  let l : Bool := b / 2 ^ r % 2 == 0
  if w = 3 ∧ r = 7 then
    .keccak msgs (.v (.tk t)) [.v (.c 3), .v (.c 4)] (nodeImm w b r)
      (.ofBits { odd := true, w0 := true, w1 := true, nodeL := l, nodeR := !l, shift := sh, sw := some 2 })
  else
    .keccak msgs (.v (.tk t)) [.v (.tk (t - 1)), .v (.tk t), .v (.tk (t + 1))] (nodeImm w b r)
      (.ofBits { odd := true, more := true, nodeL := l, nodeR := !l, shift := sh })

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
