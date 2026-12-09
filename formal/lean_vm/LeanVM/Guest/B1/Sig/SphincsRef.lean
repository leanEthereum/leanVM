/-
  LeanVM.Guest.B1.Sig.SphincsRef

  `verify_lean_sphincs`'s reference commands, read from the guest's source.
-/

module

public import LeanVM.Guest.B1.Sig.SpLayerRef
public import LeanVM.Guest.GuestConst
public import LeanVM.Guest.CoreRef
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts
public import LeanVM.Guest.Data.NameStrings

/-!
# `verify_lean_sphincs`, from its source

`sphincsRef` is `verify_lean_sphincs(signer, byte_bits)` of `guests/lean_ethereum.py`, inline in
`main_loop3`, with its `@inline` helpers (`sp_md_bits`, `sp_fors_tree`, `sp_fors_low`,
`sp_fors_low1`, `sp_fors_low2`, `sp_fors_high`, `sp_top`) expanded, as commands on named words
(`LeanVM.Guest.Ref.Lang`): a hint is a name (a `KeccakFree` hint none: it writes no cell);
constants and the words computed from names (a tree's cells, a layer's arguments, the top's
accumulator) are terms; each `keccak_row` is one `Cmd.keccak`, a row with no token operand taking
its last message cell, as the compiler gives it; each `match` arm assigns the words every arm writes
(a digest cell's accumulator, `fh[ch]`, `hx[SP_H3]`) by `Cmd.eq`, as does a store into a cell
already written (`hx`, `d0`, `d1`); `assert log x < n` is `Cmd.range`, `assert_in_k` `Cmd.inK`, a
read of `byte_bits` `Cmd.load`; each `sp_layer(...)` is `Cmd.call` of its reference function's
relation (`spLayerR`). The second cell of `H_msg`'s input is named (`d1c`) by `Cmd.eq`.

What the compiler folds is folded here: `fh[0] + const(0)`, `base + Y_TOWER GEN^8 const(0)`, an
accumulator's `acc + 0` (`acc`) and its first `0 + v` (`v`), and `Y_TOWER GEN^k` and `GEN^k const(c)`
(constants).

A digest cell's accumulator is named by the step that writes it (`spTouch`): step `2 ch + w` for
the window `w` of FORS tree `ch` (`0` the low half), `2 SP_FORS_TREES` for the top window.

The commands are not trusted: the link (`B1/Sig/SphincsLinks*.lean`) ties `main_loop3`'s
statements to them.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

@[expose] public section

/-! ## The names -/

/-- The names of `verify_lean_sphincs`, each a variable of the guest's. -/
inductive SphName where
  /-- `signer`, the claim's pointer. -/
  | signer
  /-- `byte_bits`, the byte table's pointer. -/
  | bb
  /-- `c[i]`, the claim's eight hinted cells (`sp_claim`). -/
  | c (i : ℕ)
  /-- `claim[j]`, the claim's two words read at the pointer. -/
  | sk (j : ℕ)
  /-- `hx[j]`, the index's pieces (`sp_index`, `SP_H3` to `SP_K0`). -/
  | hx (j : ℕ)
  /-- `wins[v]`, the index's bytes in the exponent (`sp_index_windows`). -/
  | win (v : ℕ)
  /-- `wins[v]`'s range check: its complement (`j = 0`) and the two words it reads. -/
  | rcw (v j : ℕ)
  /-- `r0`, `R`'s cell (`sp_rand`). -/
  | r0
  /-- `rt[j]`, `R`'s last two bytes in the exponent (`sp_rand_tail`). -/
  | rt (j : ℕ)
  /-- `rt[j]`'s range check. -/
  | rcr (j i : ℕ)
  /-- `byte_bits[rt[j]]`, the byte read off the table. -/
  | rb (j : ℕ)
  /-- `d1c`, `H_msg`'s second input cell: `c[2]` with `R`'s last two bytes. -/
  | d1c
  /-- `d0[j]`, `H_msg`'s first row's two output cells. -/
  | d0 (j : ℕ)
  /-- `d1[0]`, `H_msg`'s second row's output cell. -/
  | d1
  /-- `fw[i]`, FORS window `i` in the exponent (`sp_fors_windows`): tree `i / 2`'s half `i % 2`. -/
  | fw (i : ℕ)
  /-- `fw[i]`'s range check. -/
  | rcf (i j : ℕ)
  /-- `fh[ch]`, FORS tree `ch`'s high half (`sp_fors_index`). -/
  | fh (ch : ℕ)
  /-- `roots[j]`, the FORS key's stream cells (`sp_roots`, `SP_ROOTS` of them). -/
  | root (j : ℕ)
  /-- `toks[j]` of FORS tree `ch`, its token run. -/
  | ftk (ch j : ℕ)
  /-- Digest cell `q`'s accumulator (`acc0`, `acc1`, `acc2`) as step `s` writes it (`spTouch`). -/
  | acc (q s : ℕ)
  /-- `fk[j]`, the FORS key's token run. -/
  | fk (j : ℕ)
  /-- `t0`, `t1`, `t2`: layer `l`'s call's first return, its last node's token. -/
  | t (l : ℕ)
  /-- `b0`, `b1`, `b2`: layer `l`'s call's second return, its window's byte. -/
  | b (l : ℕ)
  /-- `t[j]` of the top window's arm `h` (`sp_top`), its token run. -/
  | tt (h j : ℕ)
  /-- `junk[j]` (`sp_junk`): `H_msg`'s unused byte in the exponent, and its unused lane in `K`. -/
  | junk (j : ℕ)
  /-- `junk[0]`'s range check. -/
  | rcj (j : ℕ)
  /-- `unused`, `byte_bits[junk[0]]`. -/
  | unused

/-- A name as numbers: its constructor and its fields. -/
def SphName.toKey : SphName → ℕ × ℕ × ℕ
  | .signer => (0, 0, 0)
  | .bb => (1, 0, 0)
  | .c i => (2, i, 0)
  | .sk j => (3, j, 0)
  | .hx j => (4, j, 0)
  | .win v => (5, v, 0)
  | .rcw v j => (6, v, j)
  | .r0 => (7, 0, 0)
  | .rt j => (8, j, 0)
  | .rcr j i => (9, j, i)
  | .rb j => (10, j, 0)
  | .d1c => (11, 0, 0)
  | .d0 j => (12, j, 0)
  | .d1 => (13, 0, 0)
  | .fw i => (14, i, 0)
  | .rcf i j => (15, i, j)
  | .fh ch => (16, ch, 0)
  | .root j => (17, j, 0)
  | .ftk ch j => (18, ch, j)
  | .acc q s => (19, q, s)
  | .fk j => (20, j, 0)
  | .t l => (21, l, 0)
  | .b l => (22, l, 0)
  | .tt h j => (23, h, j)
  | .junk j => (24, j, 0)
  | .rcj j => (25, j, 0)
  | .unused => (26, 0, 0)

/-- The name of a key. -/
def SphName.ofKey : ℕ × ℕ × ℕ → SphName
  | (0, _) => .signer
  | (1, _) => .bb
  | (2, i, _) => .c i
  | (3, j, _) => .sk j
  | (4, j, _) => .hx j
  | (5, v, _) => .win v
  | (6, v, j) => .rcw v j
  | (7, _) => .r0
  | (8, j, _) => .rt j
  | (9, j, i) => .rcr j i
  | (10, j, _) => .rb j
  | (11, _) => .d1c
  | (12, j, _) => .d0 j
  | (13, _) => .d1
  | (14, i, _) => .fw i
  | (15, i, j) => .rcf i j
  | (16, ch, _) => .fh ch
  | (17, j, _) => .root j
  | (18, ch, j) => .ftk ch j
  | (19, q, s) => .acc q s
  | (20, j, _) => .fk j
  | (21, l, _) => .t l
  | (22, l, _) => .b l
  | (23, h, j) => .tt h j
  | (24, j, _) => .junk j
  | (25, j, _) => .rcj j
  | _ => .unused

theorem SphName.ofKey_key (a : SphName) : SphName.ofKey a.toKey = a := by
  cases a <;> rfl

/-- Two names compared by their keys, by `Nat.beq`: the kernel's form of their equality. -/
def SphName.eqb (a b : SphName) : Bool :=
  Nat.beq a.toKey.1 b.toKey.1 && Nat.beq a.toKey.2.1 b.toKey.2.1 && Nat.beq a.toKey.2.2 b.toKey.2.2

theorem SphName.eqb_iff (a b : SphName) : a.eqb b = true ↔ a = b := by
  constructor
  · intro h
    simp only [SphName.eqb, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rw [← SphName.ofKey_key a, ← SphName.ofKey_key b, Prod.ext (Nat.eq_of_beq_eq_true h1)
      (Prod.ext (Nat.eq_of_beq_eq_true h2) (Nat.eq_of_beq_eq_true h3))]
  · rintro rfl
    simp only [SphName.eqb, Nat.beq_refl, Bool.and_self]

instance : DecidableEq SphName := fun a b => decidable_of_iff _ (SphName.eqb_iff a b)

/-- Dense numbers, so that the link's bit sets stay small; distinct on the names the link owns. -/
instance : Coded SphName where
  code
    | .signer => 0
    | .bb => 1
    | .c i => 2 + i
    | .sk j => 10 + j
    | .hx j => 12 + j
    | .win v => 17 + v
    | .rcw v j => 21 + 3 * v + j
    | .r0 => 33
    | .rt j => 34 + j
    | .rcr j i => 36 + 3 * j + i
    | .rb j => 42 + j
    | .d1c => 44
    | .d0 j => 45 + j
    | .d1 => 47
    | .fw i => 48 + i
    | .rcf i j => 104 + 3 * i + j
    | .fh ch => 272 + ch
    | .root j => 300 + j
    | .ftk ch j => 332 + 12 * ch + j
    | .acc q s => 668 + 57 * q + s
    | .fk j => 839 + j
    | .t l => 846 + l
    | .b l => 849 + l
    | .junk j => 852 + j
    | .rcj j => 854 + j
    | .unused => 857
    | .tt h j => 858 + 3 * h + j

/-! ## Constants -/

/-- `SP_FORS_TREES`, `SP_FORS_HEIGHT`, `SP_FORS_HALF`, `SP_FORS_ARMS`, `SP_ROOTS`, `SP_CELL_BITS`. -/
abbrev spTrees : ℕ := guest_const% SP_FORS_TREES
abbrev spHeight : ℕ := guest_const% SP_FORS_HEIGHT
abbrev spHalf : ℕ := guest_const% SP_FORS_HALF
abbrev spArms : ℕ := guest_const% SP_FORS_ARMS
abbrev spRoots : ℕ := guest_const% SP_ROOTS
abbrev spCellBits : ℕ := guest_const% SP_CELL_BITS

/-- The index's pieces (`SP_H3`, `SP_T1`, `SP_T0`, `SP_K1`, `SP_K0`). -/
abbrev spH3 : ℕ := guest_const% SP_H3
abbrev spT1 : ℕ := guest_const% SP_T1
abbrev spT0 : ℕ := guest_const% SP_T0
abbrev spK1 : ℕ := guest_const% SP_K1
abbrev spK0 : ℕ := guest_const% SP_K0

/-- The address types at bit `32` of lane `3` (`SP_TREE_TYPE`, `SP_FORS_TYPE`, `SP_ROOTS_TYPE`). -/
abbrev spTreeType : ℕ := guest_const% SP_TREE_TYPE
abbrev spForsType : ℕ := guest_const% SP_FORS_TYPE
abbrev spRootsType : ℕ := guest_const% SP_ROOTS_TYPE

/-- `Y_TOWER`, `y` as a number, and the paddings `PAD_CHAIN`, `PAD_NODE`. -/
abbrev yTower : ℕ := guest_const% Y_TOWER
abbrev padChain : ℕ := guest_const% PAD_CHAIN
abbrev padNode : ℕ := guest_const% PAD_NODE

/-- The word of a number below `2^128`, its limbs. -/
def spWordN (n : ℕ) : E := word (n % 2 ^ 64) (n / 2 ^ 64)

/-- `y x^k`, the constant `Y_TOWER * GEN ** k`, `k < 64`. -/
def yShl (k : ℕ) : Tm SphName := .const (spWordN (yTower * 2 ^ k))

/-- `SP_FRAME_0`, `SP_FRAME_1`: `FRAME`'s cells in `H_msg`'s input. -/
def spFrame0 : E := spWordN (guest_const% SP_FRAME_0)
def spFrame1 : E := spWordN (guest_const% SP_FRAME_1)

/-- The bound of a dispatch on `SP_FORS_ARMS` arms, `g^(SP_FORS_ARMS - 1)`, as a word. -/
def spArmsBound : E := word (2 ^ (spArms - 1)) 0

/-- A constant word below `2^64`. -/
abbrev nc (n : ℕ) : Tm SphName := .const (word n 0)

/-- The last cell of a block: lane `16`'s closing `0x80` in the odd layout (`PAD_LAST`). -/
abbrev nLast : Tm SphName := .const (word 0 (2 ^ 63))

/-- A shift or a stream slot, below `8`. -/
def fin8 (n : ℕ) : Fin 8 := ⟨n % 8, Nat.mod_lt _ (by decide)⟩

/-! ## The digest's accumulators -/

/-- Bit `p` of the digest that FORS tree `ch`'s window `w` reads lowest (`sp_md_bits`). -/
def spMdP (ch w : ℕ) : ℕ := spHeight * ch + spHeight - 1 - spHalf * w

/-- `sp_md_bits`'s constant: the bits digest cell `q` holds of tree `ch`'s window `w` at value
`k`, in `p`'s byte from bit `7 - p % 8` up, the rest in the byte before from bit `0` up. -/
def spMdBits (ch w k q : ℕ) : ℕ :=
  let p := spMdP ch w
  let n := p % 8 + 1
  if n / spHalf ≠ 0 then
    if p / spCellBits = q then k * 2 ^ (8 * (p / 8 % 16) + 7 - p % 8) else 0
  else
    (if p / spCellBits = q then k % 2 ^ n * 2 ^ (8 * (p / 8 % 16) + 7 - p % 8) else 0) +
      (if (p / 8 - 1) / 16 = q then k / 2 ^ n * 2 ^ (8 * ((p / 8 - 1) % 16)) else 0)

/-- The digest cell FORS tree `ch`'s leaf index starts in. -/
def spCellOf (ch : ℕ) : ℕ := spHeight * ch / spCellBits

/-- FORS tree `ch`'s low half reaches into the next digest cell. -/
def spCrosses (ch : ℕ) : Bool := (spHeight * ch + spHeight - 1) / spCellBits != spCellOf ch

/-- Step `s` writes digest cell `q`'s accumulator: the window `s % 2` of FORS tree `s / 2` its
leaf's cell, and the low window the next one too where the leaf crosses into it; the top window
(`s = 2 SP_FORS_TREES`) the third cell, `H_msg`'s second row's. -/
def spTouch (q s : ℕ) : Bool :=
  if s < 2 * spTrees then
    q == spCellOf (s / 2) || (s % 2 == 0 && spCrosses (s / 2) && q == spCellOf (s / 2) + 1)
  else q == 2

/-- The step before `s` that wrote cell `q`'s accumulator, if any. -/
def spPrevStep (q : ℕ) : ℕ → Option ℕ
  | 0 => none
  | s + 1 => if spTouch q s then some s else spPrevStep q s

/-- Cell `q`'s accumulator before step `s`: `0` before the first. -/
def spAccBefore (q s : ℕ) : Tm SphName :=
  match spPrevStep q s with
  | some s' => .v (.acc q s')
  | none => .const 0

/-- `acc + v` (`v < 2^128`) as the compiler writes it: nothing at `v = 0`, the constant itself
on `acc = 0`. -/
def spAddC (a : Tm SphName) (v : ℕ) : Tm SphName :=
  if v = 0 then a else
    match a with
    | .const _ => .const (spWordN v)
    | _ => .add a (.const (spWordN v))

/-- Step `s`'s accumulator of cell `q`, its constant `v` added. -/
def spAccCmd (q s v : ℕ) : Cmd SphName := .eq (.v (.acc q s)) (spAddC (spAccBefore q s) v)

/-- The accumulators step `s` of FORS tree `s / 2`'s window `s % 2` writes, at value `k`. -/
def spAccCmds (s k : ℕ) : List (Cmd SphName) :=
  (List.range 3).filterMap fun q =>
    if spTouch q s then some (spAccCmd q s (spMdBits (s / 2) (s % 2) k q)) else none

/-! ## Rows -/

/-- A `start` row's message: the claim's QP cells, the address cell, the value's lanes, lane `7`'s
`0x01` and lane `16`'s `0x80`. -/
def spStartMsgs (cell : Tm SphName) : List (Tm SphName) :=
  [.v (.c 0), .v (.c 1), cell, nc 0, nc padChain, nc 0, nc 0, nc 0, nLast]

/-- A node row's message: the QP cells (the second `c1`), the window cell, the children's lanes,
lane `9`'s `0x01` and lane `16`'s `0x80`. -/
def spNodeMsgs (c1 cell : Tm SphName) : List (Tm SphName) :=
  [.v (.c 0), c1, cell, nc 0, nc 0, nc padNode, nc 0, nc 0, nLast]

/-- A node row's flags: the previous row's output on the left (`l`) or the right, the window
cell read under the shift `s`, the token of the next row written. -/
def spNodeFlags (l : Bool) (s : ℕ) : KeccakFlags :=
  .ofBits { odd := true, kp := true, nodeL := l, nodeR := !l, shift := some (fin8 s), more := true }

/-- A tree's top node's flags: as `spNodeFlags`, its output written at the stream's slot `j`. -/
def spTopFlags (l : Bool) (s j : ℕ) : KeccakFlags :=
  .ofBits { odd := true, kp := true, nodeL := l, nodeR := !l, shift := some (fin8 s),
            w0 := true, w1 := true, sw := some (fin8 j) }

/-- `hx[SP_K0] + SP_FORS_TYPE`, the FORS trees' base cell. -/
def spBase : Tm SphName := .add (.v (.hx spK0)) (nc spForsType)

/-- FORS tree `ch`'s low half's window cell: the base and `fh[ch] + SP_FORS_ARMS ch` at `x^8 y`. -/
def spCellL (ch : ℕ) : Tm SphName :=
  .add spBase (.mul (yShl 8) (if ch = 0 then .v (.fh ch) else .add (.v (.fh ch)) (nc (spArms * ch))))

/-- FORS tree `ch`'s high half's window cell: the base and `ch` at `x^8 y`. -/
def spCellH (ch : ℕ) : Tm SphName :=
  if ch = 0 then spBase else .add spBase (.const (spWordN (yTower * 2 ^ 8 * ch)))

/-- Arm `k` of FORS tree `ch`'s low window (`sp_fors_low1`, `sp_fors_low2`): the leaf, a `start`
row over its hinted secret under the shift `SP_FORS_HALF`, then node `z` reading `toks[z + 1]`,
its address under the shift `SP_FORS_HALF - z`; the window's bits into the digest's cells. -/
def spForsLow (ch k : ℕ) : List (Cmd SphName) :=
  let tk (j : ℕ) : Tm SphName := .v (.ftk ch j)
  .keccak (spStartMsgs (spCellL ch)) nLast [tk 0, tk 1, tk 2] (k * 2 ^ (8 - spHalf))
      (.ofBits { odd := true, kp := true, start := true, shift := some (fin8 spHalf), more := true }) ::
    (List.range' 1 spHalf).map (fun z =>
      let l : Bool := k / 2 ^ (z - 1) % 2 == 0
      .keccak (spNodeMsgs (.v (.c 1)) (spCellL ch)) (tk (z + 1)) [tk z, tk (z + 1), tk (z + 2)]
        ((z * 2 ^ 32 + k / 2 ^ z) * 2 ^ (8 - spHalf + z))
        (spNodeFlags l (spHalf - z))) ++
    spAccCmds (2 * ch) k

/-- Arm `h` of FORS tree `ch`'s high window (`sp_fors_high`): node `z` reading `toks[z + 1]`, the top
one writing the root into the FORS key's stream at slot `ch % 8` of cells `m` and `m + 1`;
`fh[ch]` pinned to `h`, the window's bits into the leaf's cell. -/
def spForsHigh (ch h : ℕ) : List (Cmd SphName) :=
  let tk (j : ℕ) : Tm SphName := .v (.ftk ch j)
  let m := (48 + 18 * ch) / 16 - 3
  (List.range' (spHalf + 1) spHalf).map (fun z =>
      let l : Bool := h / 2 ^ (z - 1 - spHalf) % 2 == 0
      if z = spHeight then
        .keccak (spNodeMsgs (.v (.c 1)) (spCellH ch)) (tk (z + 1)) [.v (.root m), .v (.root (m + 1))]
          (z * 2 ^ 32 * 2 ^ 8)
          (spTopFlags l 0 ch)
      else
        .keccak (spNodeMsgs (.v (.c 1)) (spCellH ch)) (tk (z + 1)) [tk z, tk (z + 1), tk (z + 2)]
          ((z * 2 ^ 32 + h / 2 ^ (z - spHalf)) * 2 ^ (z + 8 - spHeight))
          (spNodeFlags l (spHeight - z))) ++
    .eq (.v (.fh ch)) (nc h) :: spAccCmds (2 * ch + 1) h

/-- FORS tree `ch` (`sp_fors_tree`): its two windows' dispatches. -/
def spForsTree (ch : ℕ) : List (Cmd SphName) :=
  [.match_ (.v (.fw (2 * ch))) ((List.range spArms).map (spForsLow ch)),
    .match_ (.v (.fw (2 * ch + 1))) ((List.range spArms).map (spForsHigh ch))]

/-- The FORS key: four blocks over the roots' stream, each continuing the one before it, and the
fifth, padding alone. -/
def spForsKey : List (Cmd SphName) :=
  let fk (j : ℕ) : Tm SphName := .v (.fk j)
  .keccak ([.v (.c 0), .v (.c 1), .add (.v (.hx spK0)) (nc spRootsType)] ++
      (List.range 6).map fun j => .v (.root j)) (.v (.root 5)) [fk 0, fk 1, fk 2] 0
    (.ofBits { odd := true, kp := true, more := true }) ::
  (List.range' 1 3).map (fun b =>
    let m := (17 * b + 1) / 2 - 3
    .keccak ((List.range 9).map fun j => .v (.root (m + j))) (fk (b + 1)) [fk b, fk (b + 1), fk (b + 2)] 0
      (.ofBits { odd := b % 2 == 0, cont := true, more := true })) ++
  [.keccak [yShl 0, nc 0, nc 0, nc 0, nc 0, nc 0, nc 0, nc 0, nLast] (fk 5) [fk 4, fk 5, fk 6] 0
    (.ofBits { odd := true, cont := true, more := true })]

/-! ## The hypertree -/

/-- A layer's window cell `hx[j] x^40 + SP_TREE_TYPE`. -/
def spLayerCell (j : ℕ) : Tm SphName := .add (.mul (.v (.hx j)) (nc (2 ^ 40))) (nc spTreeType)

/-- The second QP cell of layer `1` and of layer `2` and the top: `c[1]` with the layer at bit
`80` (`c1`, `c2`). -/
def spC1 : Tm SphName := .add (.v (.c 1)) (yShl 16)
def spC2 : Tm SphName := .add (.v (.c 1)) (yShl 17)

/-- The three layers' calls of `sp_layer`, each followed by the index pieces it pins. -/
def spLayers : List (Cmd SphName) :=
  [.call fn_idx% «sp_layer» spLayerR
      [.v (.c 0), .v (.c 1), .v (.hx spK0), spLayerCell spT0, .v (.fk 6), .v (.win 0)] [.v (.t 0), .v (.b 0)],
    .eq (.v (.hx spK0)) (.add (.mul (.v (.hx spT0)) (nc (2 ^ 40))) (.v (.b 0))),
    .call fn_idx% «sp_layer» spLayerR
      [.v (.c 0), spC1, .v (.hx spK1), spLayerCell spT1, .v (.t 0), .v (.win 1)] [.v (.t 1), .v (.b 1)],
    .eq (.v (.hx spK1)) (.add (.mul (.v (.hx spT1)) (nc (2 ^ 40))) (.v (.b 1))),
    .eq (.v (.hx spT0)) (.add (.mul (.v (.hx spT1)) (nc 256)) (.v (.b 1))),
    .call fn_idx% «sp_layer» spLayerR
      [.v (.c 0), spC2, .v (.hx spT1), .add (nc spTreeType) (.mul (yShl 8) (.v (.hx spH3))), .v (.t 1),
        .v (.win 2)] [.v (.t 2), .v (.b 2)],
    .eq (.v (.hx spT1)) (.add (.mul (.v (.hx spH3)) (nc 256)) (.v (.b 2)))]

/-- The top step: `2 SP_FORS_TREES`. -/
abbrev spTopStep : ℕ := 2 * spTrees

/-- The third digest cell's accumulator with the layers' bytes, before the top window. -/
def spTopAcc : Tm SphName :=
  .add (.add (.add (spAccBefore 2 spTopStep) (.mul (.v (.b 0)) (nc (2 ^ 48))))
    (.mul (.v (.b 1)) (nc (2 ^ 40)))) (.mul (.v (.b 2)) (nc (2 ^ 32)))

/-- Arm `h` of the top window (`sp_top`): the top tree's levels `9` and `10`, the second writing
`PK.root` into the claim's cells `3` and `4`; `hx[SP_H3]` pinned to `h`'s low two bits, `h` into the
third digest cell. -/
def spTopArm (h : ℕ) : List (Cmd SphName) :=
  let tt (j : ℕ) : Tm SphName := .v (.tt h j)
  [.keccak (spNodeMsgs spC2 (nc spTreeType)) (.v (.t 2)) [tt 0, tt 1, tt 2] ((9 * 2 ^ 32 + h / 2 % 2) * 2 ^ 7)
      (spNodeFlags (h % 2 == 0) 1),
    .keccak (spNodeMsgs spC2 (nc spTreeType)) (tt 2) [.v (.c 3), .v (.c 4)] (10 * 2 ^ 32 * 2 ^ 8)
      (spTopFlags (h / 2 % 2 == 0) 0 2),
    .eq (.v (.hx spH3)) (nc (h % 4)),
    .eq (.v (.acc 2 spTopStep)) (spAddC spTopAcc (h * 2 ^ 24))]

/-! ## The prologue and the digest -/

/-- The claim's words read and its cells hashed into them, the index's bytes range checked,
`H_msg`'s two rows over `R`, its last two bytes read off the byte table, and the FORS windows' range
checks. -/
def spPrologue : List (Cmd SphName) :=
  [.load (.v (.sk 0)) (.v .signer) 0, .load (.v (.sk 1)) (.v .signer) 1,
    .keccak ((List.range 8).map (fun i => .v (.c i)) ++ [nc (2 ^ 63 + 1)]) (nc (2 ^ 63 + 1))
      [.v (.sk 0), .v (.sk 1)] 0 (.ofBits { w0 := true, w1 := true })] ++
  unroll 0 4 (fun v => [.range (.v (.win v)) (.v (.rcw v 0)) (.v (.rcw v 1)) (.v (.rcw v 2)) (.const xBound)]) ++
  unroll 0 2 (fun j => [.range (.v (.rt j)) (.v (.rcr j 0)) (.v (.rcr j 1)) (.v (.rcr j 2)) (.const xBound)]) ++
  [.load (.v (.rb 0)) (.mul (.v .bb) (.v (.rt 0))) 0, .load (.v (.rb 1)) (.mul (.v .bb) (.v (.rt 1))) 0,
    .eq (.v .d1c) (.add (.add (.v (.c 2)) (.v (.rb 0))) (.mul (.v (.rb 1)) (nc 256))),
    .keccak [.v .r0, .v .d1c, .v (.c 3), .v (.c 4), .const spFrame0, .const spFrame1, .v (.c 5), .v (.c 6),
      .v (.c 7)] (.v (.c 7)) [.v (.d0 0), .v (.d0 1)] 0 (.ofBits { w0 := true, w1 := true }),
    .keccak [.v .r0, .v .d1c, .v (.c 3), .v (.c 4), .const spFrame0, .const spFrame1, .v (.c 5), .v (.c 6),
      .add (.v (.c 7)) (nc (2 ^ 40))] (.add (.v (.c 7)) (nc (2 ^ 40))) [.v .d1] 0 (.ofBits { w0 := true })] ++
  unroll 0 (2 * spTrees) (fun i =>
    [.range (.v (.fw i)) (.v (.rcf i 0)) (.v (.rcf i 1)) (.v (.rcf i 2)) (.const spArmsBound)])

/-- The top window's dispatch. -/
def spTop : List (Cmd SphName) := [.match_ (.v (.win 3)) ((List.range 256).map spTopArm)]

/-- The digest: `H_msg`'s unused byte, range checked and read off the byte table, its unused lane
in `K`, and its three cells what the windows spell. -/
def spDigest : List (Cmd SphName) :=
  [.range (.v (.junk 0)) (.v (.rcj 0)) (.v (.rcj 1)) (.v (.rcj 2)) (.const xBound),
    .load (.v .unused) (.mul (.v .bb) (.v (.junk 0))) 0,
    .inK (.v (.junk 1)) (.v .unused),
    .eq (.v (.d0 0)) (spAccBefore 0 spTopStep), .eq (.v (.d0 1)) (spAccBefore 1 spTopStep),
    .eq (.v .d1) (.add (.add (.v (.acc 2 spTopStep)) (.mul (.v .unused) (nc (2 ^ 56))))
      (.mul (.v (.junk 1)) (yShl 0)))]

/-- The names the commands start from: the pointers, and the index's pieces and the FORS trees'
high halves, which definitions read before any command names them. -/
def spPreNames : List SphName :=
  [.signer, .bb] ++ (List.range 5).map .hx ++ (List.range spTrees).map .fh

/-- **`verify_lean_sphincs(signer, byte_bits)`'s commands.** -/
def sphincsRef : List (Cmd SphName) :=
  spPrologue ++ unroll 0 spTrees spForsTree ++ spForsKey ++ spLayers ++ spTop ++ spDigest

end
end LeanVM.Guest.B1.Sig
