/-
  LeanVM.Guest.B1.Sig.SphincsRef

  `verify_lean_sphincs`'s reference commands, read from the guest's source.
-/

module

public import LeanVM.Guest.B1.Sig.SpLayerRef
public import LeanVM.Guest.CoreRef
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts
public import LeanVM.Guest.Data.NameStrings

/-!
# `verify_lean_sphincs`, from its source

`sphincsRef` is `verify_lean_sphincs(signer)` of `guests/lean_ethereum.py`, inline in `main_loop3`,
with its `@inline` helpers (`sp_md_bits`, `sp_fors_tree`, `sp_fors_low`, `sp_fors_low1`,
`sp_fors_low2`, `sp_fors_high`, `sp_window`, `sp_low_path`, `sp_top_window`) expanded, as commands
on named words (`LeanVM.Guest.Ref.Lang`): a hint is a name (a `KeccakFree` hint none: it writes no
cell); constants and the words computed from names (the key cells `k0`, `k1`, a tree's cells, a
window's cell, the layers' QP cells) are terms; each `keccak_row` is one `Cmd.keccak`; each `match`
arm assigns the words every arm writes (a digest cell's accumulator, `fh[ch]`, an index piece
`hx[j]`) by `Cmd.eq`, as does a store into a cell already written (`d[0]`, `d[1]`); `assert log x <
n` is `Cmd.range`, `assert_in_k` `Cmd.inK`; each `sp_layer(...)` is `Cmd.call` of its reference
function's relation (`spLayerR`).

What the compiler folds is folded here: `fh[0] + const(0)`, `base + Y_TOWER GEN^8 const(0)`, an
accumulator's `acc + 0` (`acc`) and its first `0 + v` (`v`), `0 * GEN^n + const(b)` (`b`), and
`Y_TOWER GEN^k` and `GEN^k const(c)` (constants).

A digest cell's accumulator is named by the step that writes it (`spAccLast`): step `2 ch + w` for
the window `w` of FORS tree `ch` (`0` the low half), `32 + l` for the lower layer `l`'s path, `34 +
w` for the top layer's window `w`.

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
  /-- `claim[j]`, the claim's two words read at the pointer. -/
  | sk (j : ℕ)
  /-- `c[i]`, the claim's eight hinted cells (`sp_claim`). -/
  | c (i : ℕ)
  /-- `hx[j]`, the index's pieces (`sp_index`, `SP_L0` to `SP_H11`). -/
  | hx (j : ℕ)
  /-- `wins[j]`, the index's windows in the exponent (`sp_index_windows`). -/
  | win (j : ℕ)
  /-- `wins[j]`'s range check: its complement (`i = 0`) and the two words it reads. -/
  | rcw (j i : ℕ)
  /-- `d[j]`, `H_msg`'s two output cells. -/
  | d (j : ℕ)
  /-- `fw[i]`, FORS window `i` in the exponent (`sp_fors_windows`): tree `i / 2`'s half `i % 2`. -/
  | fw (i : ℕ)
  /-- `fw[i]`'s range check. -/
  | rcf (i j : ℕ)
  /-- `fh[ch]`, FORS tree `ch`'s high half (`sp_fors_index`). -/
  | fh (ch : ℕ)
  /-- `roots[j]`, the FORS key's stream cells (`sp_roots`). -/
  | root (j : ℕ)
  /-- `slots[j]` of FORS tree `ch`. -/
  | fs (ch j : ℕ)
  /-- Digest cell `q`'s accumulator (`acc0`, `acc1`) as step `s` writes it. -/
  | acc (q s : ℕ)
  /-- `fk[j]`, the FORS key's states. -/
  | fk (j : ℕ)
  /-- `fkey[j]`, the FORS key's slot. -/
  | fkey (j : ℕ)
  /-- `t0`, `t1`, `t2`: layer `l`'s call's return `j`, its key's slot. -/
  | t (l j : ℕ)
  /-- `pt0`, `pt1`, `pt2`: layer `l`'s path slots. -/
  | pt (l j : ℕ)
  /-- `junk` (`sp_junk`): the digest's unused lane, in `K`. -/
  | junk

/-- A name as numbers: its constructor and its fields. -/
def SphName.toKey : SphName → ℕ × ℕ × ℕ
  | .signer => (0, 0, 0)
  | .sk j => (1, j, 0)
  | .c i => (2, i, 0)
  | .hx j => (3, j, 0)
  | .win j => (4, j, 0)
  | .rcw j i => (5, j, i)
  | .d j => (6, j, 0)
  | .fw i => (7, i, 0)
  | .rcf i j => (8, i, j)
  | .fh ch => (9, ch, 0)
  | .root j => (10, j, 0)
  | .fs ch j => (11, ch, j)
  | .acc q s => (12, q, s)
  | .fk j => (13, j, 0)
  | .fkey j => (14, j, 0)
  | .t l j => (15, l, j)
  | .pt l j => (16, l, j)
  | .junk => (17, 0, 0)

/-- The name of a key. -/
def SphName.ofKey : ℕ × ℕ × ℕ → SphName
  | (0, _) => .signer
  | (1, j, _) => .sk j
  | (2, i, _) => .c i
  | (3, j, _) => .hx j
  | (4, j, _) => .win j
  | (5, j, i) => .rcw j i
  | (6, j, _) => .d j
  | (7, i, _) => .fw i
  | (8, i, j) => .rcf i j
  | (9, ch, _) => .fh ch
  | (10, j, _) => .root j
  | (11, ch, j) => .fs ch j
  | (12, q, s) => .acc q s
  | (13, j, _) => .fk j
  | (14, j, _) => .fkey j
  | (15, l, j) => .t l j
  | (16, l, j) => .pt l j
  | _ => .junk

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
    | .sk j => 1 + j
    | .c i => 3 + i
    | .hx j => 11 + j
    | .win j => 16 + j
    | .rcw j i => 21 + 3 * j + i
    | .d j => 36 + j
    | .fw i => 38 + i
    | .rcf i j => 70 + 3 * i + j
    | .fh ch => 166 + ch
    | .root j => 182 + j
    | .fs ch j => 200 + 20 * ch + j
    | .acc q s => 520 + 37 * q + s
    | .fk j => 594 + j
    | .fkey j => 620 + j
    | .t l j => 622 + 2 * l + j
    | .pt l j => 628 + 34 * l + j
    | .junk => 730

/-! ## Constants -/

/-- `g^31`, the bound of a range check below `32`. -/
def bound32W : E := word 2147483648 0

/-- `g^7`, the bound of a range check below `8`. -/
def bound8W : E := word 128 0

/-- `H_msg`'s frame cells (`SP_FRAME_0`, `SP_FRAME_1`). -/
def spFrame0 : E := wordN (guest_const% SP_FRAME_0)
def spFrame1 : E := wordN (guest_const% SP_FRAME_1)

/-- The address types (`SP_TREE_TYPE`, `SP_FORS_TYPE`, `SP_ROOTS_TYPE`). -/
abbrev spTreeType : ℕ := guest_const% SP_TREE_TYPE
abbrev spForsType : ℕ := guest_const% SP_FORS_TYPE
abbrev spRootsType : ℕ := guest_const% SP_ROOTS_TYPE

/-- FORS's trees, their height, a half's bits and arms. -/
abbrev spTrees : ℕ := guest_const% SP_FORS_TREES
abbrev spHeight : ℕ := guest_const% SP_FORS_HEIGHT
abbrev spHalf : ℕ := guest_const% SP_FORS_HALF
abbrev spArms : ℕ := guest_const% SP_FORS_ARMS

/-- `Y_TOWER GEN^8 c`, a constant. -/
def yShl8 (c : ℕ) : E := word 0 (256 * c)

/-! ## The prologue -/

/-- A name. -/
abbrev sv (x : SphName) : Tm SphName := .v x

/-- The constant message cells (`k`): two zeros, `PAD_CHAIN`, `PAD_LAST`, `PAD_NODE`, `1`. -/
def spK : ℕ → Tm SphName
  | 2 => kn 65536
  | 3 => kTop
  | 4 => kn (2 ^ 32)
  | 5 => kn 1
  | _ => kn 0

/-- `k0`: the bottom layer's tree at `x^40` (the middle leaf, the top leaf above it) and its leaf. -/
def spK0 : Tm SphName :=
  .add (.mul (.add (sv (.hx 1)) (.mul (sv (.hx 2)) (kn 32))) (kn (2 ^ 40))) (sv (.hx 0))

/-- `k1`: the middle layer's tree at `x^40` (the top leaf) and its leaf. -/
def spK1 : Tm SphName := .add (.mul (sv (.hx 2)) (kn (2 ^ 40))) (sv (.hx 1))

/-- `H_msg`'s row: the even layout over `R` (its hinted value), the claim's cells `2` to `4`, the
frame's two cells, the claim's cells `5` to `7` (`dig`). -/
def spDigCmd : Cmd SphName :=
  .keccak ([kn 0, sv (.c 2), sv (.c 3), sv (.c 4), .const spFrame0, .const spFrame1, sv (.c 5), sv (.c 6),
      sv (.c 7)] ++ capZero) [sv (.d 0), sv (.d 1)] 0 (.ofBits { dig := true, w0 := true, w1 := true })

/-- The windows' range checks' bounds: bytes, then `32`, `8`, then bytes. -/
def spWinBound (j : ℕ) : E := if j = 1 then bound32W else if j = 2 then bound8W else bound256W

/-- The prologue: the claim's words read and its cells hashed, the windows' range checks, `H_msg`,
the FORS windows' range checks. -/
def spPrologue : List (Cmd SphName) :=
  [.load (sv (.sk 0)) (sv .signer) 0, .load (sv (.sk 1)) (sv .signer) 1,
    .keccak ((List.range 8).map (fun i => sv (.c i)) ++ [kn (2 ^ 63 + 1)] ++ capZero) [sv (.sk 0), sv (.sk 1)] 0
      (.ofBits { w0 := true, w1 := true })] ++
  unroll 0 5 (fun j =>
    [.range (sv (.win j)) (sv (.rcw j 0)) (sv (.rcw j 1)) (sv (.rcw j 2)) (.const (spWinBound j))]) ++
  [spDigCmd] ++
  unroll 0 32 fun i => [.range (sv (.fw i)) (sv (.rcf i 0)) (sv (.rcf i 1)) (sv (.rcf i 2)) (.const bound32W)]

/-! ## The digest's bits -/

/-- **`sp_md_bits`'s constant**: what digest cell `q` holds of FORS leaf `ch`'s half `w` at the value
`k`. The leaf's bits run most significant first from digest bit `10 ch`, so the half's lowest is
digest bit `p`, the others below it: in `p`'s byte from bit `7 - p mod 8` up, then in the byte before
from bit `0` up. -/
def spMdBits (ch w k q : ℕ) : ℕ :=
  let p := spHeight * ch + spHeight - 1 - spHalf * w
  let n := p % 8 + 1
  if n / spHalf ≠ 0 then
    if p / 128 = q then k * 2 ^ (8 * (p / 8 % 16) + 7 - p % 8) else 0
  else
    (if p / 128 = q then k % 2 ^ n * 2 ^ (8 * (p / 8 % 16) + 7 - p % 8) else 0) +
      (if (p / 8 - 1) / 16 = q then k / 2 ^ n * 2 ^ (8 * ((p / 8 - 1) % 16)) else 0)

/-- The step that last wrote digest cell `q`'s accumulator before step `s`, if any: cell `0` the FORS
trees' `0` to `12` (steps `0` to `25`), cell `1` tree `12`'s low half (step `24`), then trees `13` to
`15` and the paths (steps `26` on). -/
def spAccLast (q s : ℕ) : Option ℕ :=
  if q = 0 then (if s = 0 then none else some (s - 1))
  else if s ≤ 24 then none else if s ≤ 26 then some 24 else some (s - 1)

/-- Digest cell `q`'s accumulator before step `s`, plus the constant `v`: `v` alone first, `acc`
alone at `v = 0`. -/
def spAccTerm (q s v : ℕ) : Tm SphName :=
  match spAccLast q s with
  | none => .const (wordN v)
  | some s' => if v = 0 then sv (.acc q s') else .add (sv (.acc q s')) (.const (wordN v))

/-- `acc = spAccTerm`: step `s` writes cell `q`'s accumulator. -/
def spAccEq (q s v : ℕ) : Cmd SphName := .eq (sv (.acc q s)) (spAccTerm q s v)

/-! ## FORS -/

/-- The FORS base cell: `k0` with `SP_FORS_TYPE`. -/
def spBase : Tm SphName := .add spK0 (kn spForsType)

/-- Tree `ch`'s window cell for its low half: the base, the tree and the high half at `y x^8`. -/
def spForsCell (ch : ℕ) : Tm SphName :=
  .add spBase (.mul (.const (yShl8 1)) (if ch = 0 then sv (.fh 0) else .add (sv (.fh ch)) (kn (spArms * ch))))

/-- Tree `ch`'s cell for its high half: the base and the tree at `y x^8`. -/
def spForsTop (ch : ℕ) : Tm SphName := if ch = 0 then spBase else .add spBase (.const (yShl8 ch))

/-- A node's message cells: the QP cells, the window cell, the child slot, `PAD_NODE`, zeros and
lane `16`'s `0x80`. -/
def nodeIns (c0 c1 cell a b : Tm SphName) : List (Tm SphName) :=
  [c0, c1, cell, a, b, kn (2 ^ 32), kn 0, kn 0, kTop] ++ capZero

/-- Slot cell `j` of tree `ch`. -/
abbrev spFs (ch j : ℕ) : Tm SphName := sv (.fs ch j)

/-- **Tree `ch`'s low half at the arm `b`** (`sp_fors_low`): the leaf, the `start` row over the
hinted secret, then the nodes at heights `1` to `5`, node `z` the parent of the slot at `2 (z - 1)`
and the hinted sibling, in the order of `b`'s bit `z - 1`. -/
def spForsLow (ch b : ℕ) : List (Cmd SphName) :=
  let cell := spForsCell ch
  .keccak (chainIns (sv (.c 0)) (sv (.c 1)) cell (kn 0) (kn 65536)) [spFs ch 0, spFs ch 1]
      (2 ^ (8 - spHalf) * b)
      (.ofBits { odd := true, w0 := true, w1 := true, trunc := true, kp := true, start := true,
                 shift := some ⟨spHalf, by decide⟩ }) ::
  (List.range' 1 spHalf).map fun z =>
    let l : Bool := b / 2 ^ (z - 1) % 2 == 0
    .keccak (nodeIns (sv (.c 0)) (sv (.c 1)) cell (spFs ch (2 * z - 2)) (spFs ch (2 * z - 1)))
      [spFs ch (2 * z), spFs ch (2 * z + 1)] (2 ^ (8 - spHalf + z) * (z * 2 ^ 32 + b / 2 ^ z))
      (.ofBits { odd := true, w0 := true, w1 := true, trunc := true, kp := true, nodeL := l, nodeR := !l,
                 shift := some ⟨(spHalf - z) % 8, Nat.mod_lt _ (by decide)⟩ })

/-- Tree `ch`'s root's stream cell: its byte `40 + 18 ch`. -/
def spRootCell (ch : ℕ) : ℕ := (48 + 18 * ch) / 16 - 3

/-- **Tree `ch`'s high half at the arm `h`** (`sp_fors_high`): the nodes at heights `6` to `10`, the
top one writing the root into the FORS key's stream (`sw`). -/
def spForsHigh (ch h : ℕ) : List (Cmd SphName) :=
  (List.range' (spHalf + 1) spHalf).map fun z =>
    let l : Bool := h / 2 ^ (z - 1 - spHalf) % 2 == 0
    let ins := nodeIns (sv (.c 0)) (sv (.c 1)) (spForsTop ch) (spFs ch (2 * z - 2)) (spFs ch (2 * z - 1))
    if z = spHeight then
      .keccak ins [sv (.root (spRootCell ch)), sv (.root (spRootCell ch + 1))] (2 ^ 8 * (z * 2 ^ 32))
        (.ofBits { odd := true, w0 := true, w1 := true, kp := true, nodeL := l, nodeR := !l,
                   shift := some 0, sw := some ⟨ch % 8, Nat.mod_lt _ (by decide)⟩ })
    else
      .keccak ins [spFs ch (2 * z), spFs ch (2 * z + 1)]
        (2 ^ (z + 8 - spHeight) * (z * 2 ^ 32 + h / 2 ^ (z - spHalf)))
        (.ofBits { odd := true, w0 := true, w1 := true, trunc := true, kp := true, nodeL := l, nodeR := !l,
                   shift := some ⟨(spHeight - z) % 8, Nat.mod_lt _ (by decide)⟩ })

/-- The digest cell tree `ch`'s leaf starts in. -/
def spCellOf (ch : ℕ) : ℕ := spHeight * ch / 128

/-- Whether tree `ch`'s leaf's low half reaches into the next digest cell. -/
def spCrosses (ch : ℕ) : Bool := (spHeight * ch + spHeight - 1) / 128 != spHeight * ch / 128

/-- Arm `b` of tree `ch`'s low window: its rows, then its accumulators (`sp_fors_low1`,
`sp_fors_low2`). -/
def spForsLowArm (ch b : ℕ) : List (Cmd SphName) :=
  let q := spCellOf ch
  spForsLow ch b ++ [spAccEq q (2 * ch) (spMdBits ch 0 b q)] ++
    (if spCrosses ch then [spAccEq (q + 1) (2 * ch) (spMdBits ch 0 b (q + 1))] else [])

/-- Arm `h` of tree `ch`'s high window: its rows, `fh[ch]`, its accumulator. -/
def spForsHighArm (ch h : ℕ) : List (Cmd SphName) :=
  spForsHigh ch h ++ [.eq (sv (.fh ch)) (kn h), spAccEq (spCellOf ch) (2 * ch + 1) (spMdBits ch 1 h (spCellOf ch))]

/-- **FORS tree `ch`** (`sp_fors_tree`): its low half's dispatch, then its high half's. -/
def spForsTree (ch : ℕ) : List (Cmd SphName) :=
  [.match_ (sv (.fw (2 * ch))) ((List.range spArms).map (spForsLowArm ch)),
    .match_ (sv (.fw (2 * ch + 1))) ((List.range spArms).map (spForsHighArm ch))]

/-- State cell `j` of the FORS key. -/
abbrev spFk (j : ℕ) : Tm SphName := sv (.fk j)

/-- **The FORS key's three blocks**: the QP cells, `k0` with `SP_ROOTS_TYPE` and the stream's first six
cells; the next nine XORed into the state; the last four, `1` and the padding's `0x80`, the state's
cells as they are where its own are zero. -/
def spForsKey : List (Cmd SphName) :=
  [.keccak ([sv (.c 0), sv (.c 1), .add spK0 (kn spRootsType)] ++ (List.range 6).map (fun j => sv (.root j)) ++
      capZero) ((List.range 13).map spFk) 0 (.ofBits { odd := true, kp := true, st := true }),
    .keccak ((List.range 9).map (fun j => .add (sv (.root (6 + j))) (spFk j)) ++
        (List.range 4).map (fun j => spFk (9 + j)))
      ((List.range 13).map fun j => spFk (13 + j)) 0 (.ofBits { st := true, outOdd := true }),
    .keccak ((List.range 4).map (fun j => .add (sv (.root (14 + j))) (spFk (13 + j))) ++
        [.add (kn 1) (spFk 17), spFk 18, spFk 19, spFk 20, .add kTop (spFk 21)] ++
        (List.range 4).map (fun j => spFk (22 + j)))
      [sv (.fkey 0), sv (.fkey 1)] 0 (.ofBits { odd := true, w0 := true, w1 := true, trunc := true })]

/-! ## The hypertree -/

/-- Layer `l`'s second QP cell: `c[1]`, the layer at `y x^16`. -/
def spCl (l : ℕ) : Tm SphName :=
  if l = 0 then sv (.c 1) else .add (sv (.c 1)) (.const (word 0 (2 ^ (15 + l))))

/-- Layer `l`'s call's arguments (`sp_layer(c[0], c_l, k_l, slot)`). -/
def spLayerArgs (l : ℕ) : List (Tm SphName) :=
  if l = 0 then [sv (.c 0), spCl 0, spK0, sv (.fkey 0), sv (.fkey 1)]
  else if l = 1 then [sv (.c 0), spCl 1, spK1, sv (.pt 0 8), sv (.pt 0 9)]
  else [sv (.c 0), spCl 2, sv (.hx 2), sv (.pt 1 8), sv (.pt 1 9)]

/-- Layer `l`'s call. -/
def spLayerCall (l : ℕ) : Cmd SphName :=
  .call fn_idx% «sp_layer» spLayerR (spLayerArgs l) [sv (.t l 0), sv (.t l 1)]

/-- **Levels `lo + 1` to `lo + n` of layer `l`'s tree at the window `b`** (`sp_window`): node `z` the
parent of the slot node `z - 1` wrote (the key's, `t_l`, at the first level) and the hinted sibling,
in the order of `b`'s bit `z - lo - 1`, its address the window cell under the shift `n - 1 - r`;
node `z` writes its slot at `pt_l[2 (z - 1)]`, the tree's top node, when `last`, the root into the
claim's cells `3` and `4`. -/
def spWindow (l : ℕ) (cell : Tm SphName) (lo n : ℕ) (last : Bool) (b : ℕ) : List (Cmd SphName) :=
  (List.range n).map fun r =>
    let z := lo + r + 1
    let (a0, a1) : Tm SphName × Tm SphName :=
      if lo + r = 0 then (sv (.t l 0), sv (.t l 1)) else (sv (.pt l (2 * z - 4)), sv (.pt l (2 * z - 3)))
    let ins := nodeIns (sv (.c 0)) (spCl l) cell a0 a1
    let imm := 2 ^ (9 - n + r) * (z * 2 ^ 32 + b / 2 ^ (r + 1))
    let l' : Bool := b / 2 ^ r % 2 == 0
    let sh : Option (Fin 8) := some ⟨(n - 1 - r) % 8, Nat.mod_lt _ (by decide)⟩
    if last && r + 1 == n then
      .keccak ins [sv (.c 3), sv (.c 4)] imm
        (.ofBits { odd := true, w0 := true, w1 := true, kp := true, nodeL := l', nodeR := !l', shift := sh,
                   sw := some 2 })
    else
      .keccak ins [sv (.pt l (2 * z - 2)), sv (.pt l (2 * z - 1))] imm
        (.ofBits { odd := true, w0 := true, w1 := true, trunc := true, kp := true, nodeL := l', nodeR := !l',
                   shift := sh })

/-- A lower layer's window cell: its tree at `x^40` and `SP_TREE_TYPE`. -/
def spLowCell (l : ℕ) : Tm SphName :=
  if l = 0 then .add (.mul (.add (sv (.hx 1)) (.mul (sv (.hx 2)) (kn 32))) (kn (2 ^ 40))) (kn spTreeType)
  else .add (.mul (sv (.hx 2)) (kn (2 ^ 40))) (kn spTreeType)

/-- **Arm `b` of lower layer `l`'s path** (`sp_low_path`): its five levels at `b mod 32`, its leaf, and
`b` at digest byte `7 - l` of cell `1`. -/
def spLowArm (l b : ℕ) : List (Cmd SphName) :=
  spWindow l (spLowCell l) 0 5 false (b % 32) ++
    [.eq (sv (.hx l)) (kn (b % 32)), spAccEq 1 (32 + l) (b * 2 ^ (8 * (7 - l)))]

/-- The top layer's windows: their low level, their levels, their bits' place in digest cell `1`. -/
def spTopLo (w : ℕ) : ℕ := if w = 0 then 0 else if w = 1 then 3 else 11
def spTopN (w : ℕ) : ℕ := if w = 0 then 3 else if w = 1 then 8 else 7
def spTopAt (w : ℕ) : ℕ := if w = 0 then 53 else if w = 1 then 40 else 32

/-- The top layer's window `w`'s cell: `(TREE, y x^8 h)`, `h` the index above it, the last one's
`TREE` alone. -/
def spTopCell (w : ℕ) : Tm SphName :=
  if w = 2 then kn spTreeType else .add (kn spTreeType) (.mul (.const (yShl8 1)) (sv (.hx (w + 3))))

/-- The index from the top window `w`'s low bit, as arm `b` spells it: `h x^n + b`. -/
def spTopIdx (w b : ℕ) : Tm SphName :=
  let v := b % 2 ^ spTopN w
  if w = 2 then kn v
  else
    let hi : Tm SphName := .mul (sv (.hx (w + 3))) (kn (2 ^ spTopN w))
    if v = 0 then hi else .add hi (kn v)

/-- **Arm `b` of the top layer's window `w`** (`sp_top_window`): its levels, the index piece it
spells, and `b` in digest cell `1`. -/
def spTopArm (w b : ℕ) : List (Cmd SphName) :=
  spWindow 2 (spTopCell w) (spTopLo w) (spTopN w) (w == 2) (b % 2 ^ spTopN w) ++
    [.eq (sv (.hx (w + 2))) (spTopIdx w b), spAccEq 1 (34 + w) (b * 2 ^ spTopAt w)]

/-- The top layer's windows' arms: `8`, then bytes. -/
def spTopArms (w : ℕ) : ℕ := if w = 0 then 8 else 256

/-- **The hypertree**: per layer its call and its path's dispatches. -/
def spLayers : List (Cmd SphName) :=
  [spLayerCall 0, .match_ (sv (.win 0)) ((List.range 256).map (spLowArm 0)),
    spLayerCall 1, .match_ (sv (.win 1)) ((List.range 32).map (spLowArm 1)),
    spLayerCall 2] ++
  unroll 0 3 fun w => [.match_ (sv (.win (w + 2))) ((List.range (spTopArms w)).map (spTopArm w))]

/-- **The digest's cells**: the accumulators, the last lane hinted in `K`. -/
def spDigest : List (Cmd SphName) :=
  [.inK (sv .junk) (sv .junk), .eq (sv (.d 0)) (sv (.acc 0 25)),
    .eq (sv (.d 1)) (.add (sv (.acc 1 36)) (.mul (sv .junk) (.const yW)))]

/-- The names of the values `verify_lean_sphincs`'s statements start from: the claim's pointer, and
the hinted values definitions read before any command names them, the index's pieces and the FORS
trees' high halves. -/
def spPreNames : List SphName := [.signer] ++ (List.range 5).map .hx ++ (List.range spTrees).map .fh

/-- **`verify_lean_sphincs(signer)`'s commands.** -/
def sphincsRef : List (Cmd SphName) :=
  spPrologue ++ unroll 0 spTrees spForsTree ++ spForsKey ++ spLayers ++ spDigest

end
end LeanVM.Guest.B1.Sig
