/-
  LeanVM.Guest.B1.Sig.SpWotsRef

  `sp_wots`'s reference function, read from the guest's source.
-/

module

public import LeanVM.Guest.B1.Sig.SpSponge
public import LeanVM.Guest.B1.Sig.Codeword
public import LeanVM.Guest.Ref.Verified

/-!
# `sp_wots`, from its source

`spWotsRef` is `sp_wots(seed_lo, c1, c2, enc_lo, enc_hi, side)` of `guests/lean_ethereum.py`, with
`sp_group`, `sp_walk`, `sp_leaf`, `wots_digits`, `prefixed_cell`, `value_cell`, `zero_from` and
`pad_last` inline (`LeanVM.Guest.Ref.Lang`): a hint is a name; `keccak_place` and a one-block
`keccak` with `tail=` and `cap=` one `KECCAK` (`Cmd.keccakM`); `keccak_cells` with `len=` and
`window=` the windowed sponge (`spongeW`); each `match` a `match`. What the compiler folds is folded
here: `c2 + const(0)`, a group's digit word's powers and digits (`powers[s]` is the constant
`g^s`), the first group's `1 * powers[s]` and `0 + digits`.

Chain `i` is in group `i / 3` at digit `r = i % 3`; in arm `k` of its group its digit is
`k / 4^r % 4` (`spDigit`), its start the hint `start i k`, its positions `run i k t` before its tip,
which every arm writes (`tip i`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value LeanVM.Guest.Value.Keccak

@[expose] public section

/-! ## The names -/

/-- The names of `sp_wots`. -/
inductive SpName where
  | seedLo
  | c1
  | c2
  | encLo
  | encHi
  | side
  /-- Group `p`'s hinted digit word. -/
  | group (p : ℕ)
  /-- Group `p`'s range check: its complement (`j = 0`) and the two words it reads. -/
  | rc (p j : ℕ)
  /-- Cell `j` of chain `i`'s hinted start in arm `k` of its group. -/
  | start (i k j : ℕ)
  /-- Cell `j` of chain `i`'s window at position `t < 3` in arm `k` of its group. -/
  | run (i k t j : ℕ)
  /-- Cell `j` of chain `i`'s tip, its window in the leaf's input. -/
  | tip (i j : ℕ)
  /-- `digit_product` after the first `p` groups. -/
  | prod (p : ℕ)
  /-- `encoded_lo` after the first `p` groups, `p ≤ 16`, then `encoded_hi` after group `p - 1`. -/
  | enc (p : ℕ)
  /-- The side's range check: its complement (`j = 0`) and the two words it reads. -/
  | sideRc (j : ℕ)
  /-- Cell `c` of the leaf hash's state before block `blk` in arm `b` of the side's `match`. -/
  | st (b blk c : ℕ)
  /-- Cell `j` of the leaf. -/
  | leaf (j : ℕ)
  /-- The side's bit, which the leaf's `match` returns. -/
  | bit

/-- A name as numbers: its constructor and its fields. -/
def SpName.key : SpName → ℕ × ℕ × ℕ × ℕ × ℕ
  | .seedLo => (0, 0, 0, 0, 0)
  | .c1 => (1, 0, 0, 0, 0)
  | .c2 => (2, 0, 0, 0, 0)
  | .encLo => (3, 0, 0, 0, 0)
  | .encHi => (4, 0, 0, 0, 0)
  | .side => (5, 0, 0, 0, 0)
  | .group p => (6, p, 0, 0, 0)
  | .rc p j => (7, p, j, 0, 0)
  | .start i k j => (8, i, k, j, 0)
  | .run i k t j => (9, i, k, t, j)
  | .tip i j => (10, i, j, 0, 0)
  | .prod p => (11, p, 0, 0, 0)
  | .enc p => (12, p, 0, 0, 0)
  | .sideRc j => (13, j, 0, 0, 0)
  | .st b blk c => (14, b, blk, c, 0)
  | .leaf j => (15, j, 0, 0, 0)
  | .bit => (16, 0, 0, 0, 0)

/-- The name of a key. -/
def SpName.ofKey : ℕ × ℕ × ℕ × ℕ × ℕ → SpName
  | (0, _) => .seedLo
  | (1, _) => .c1
  | (2, _) => .c2
  | (3, _) => .encLo
  | (4, _) => .encHi
  | (5, _) => .side
  | (6, p, _) => .group p
  | (7, p, j, _) => .rc p j
  | (8, i, k, j, _) => .start i k j
  | (9, i, k, t, j) => .run i k t j
  | (10, i, j, _) => .tip i j
  | (11, p, _) => .prod p
  | (12, p, _) => .enc p
  | (13, j, _) => .sideRc j
  | (14, b, blk, c, _) => .st b blk c
  | (15, j, _) => .leaf j
  | _ => .bit

theorem SpName.ofKey_key (a : SpName) : SpName.ofKey a.key = a := by
  cases a <;> rfl

/-- Two names compared by their keys, by `Nat.beq`: the kernel's form of their equality. -/
def SpName.eqb (a b : SpName) : Bool :=
  Nat.beq a.key.1 b.key.1 && Nat.beq a.key.2.1 b.key.2.1 && Nat.beq a.key.2.2.1 b.key.2.2.1 &&
    Nat.beq a.key.2.2.2.1 b.key.2.2.2.1 && Nat.beq a.key.2.2.2.2 b.key.2.2.2.2

theorem SpName.eqb_iff (a b : SpName) : a.eqb b = true ↔ a = b := by
  constructor
  · intro h
    simp only [SpName.eqb, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    rw [← SpName.ofKey_key a, ← SpName.ofKey_key b, Prod.ext (Nat.eq_of_beq_eq_true h1)
      (Prod.ext (Nat.eq_of_beq_eq_true h2) (Prod.ext (Nat.eq_of_beq_eq_true h3)
        (Prod.ext (Nat.eq_of_beq_eq_true h4) (Nat.eq_of_beq_eq_true h5))))]
  · rintro rfl
    simp only [SpName.eqb, Nat.beq_refl, Bool.and_self]

instance : DecidableEq SpName := fun a b => decidable_of_iff _ (SpName.eqb_iff a b)

/-- Numbers for the names, dense within their deployed bounds (`p < 24`, `i < 72`, `k < 64`,
`t < 3`, `j < 2`, `b < 2`, `blk < 10`, `c < 13`), so that the link's bit set of owned names
stays small. -/
instance : Coded SpName where
  code
    | .seedLo => 0
    | .c1 => 1
    | .c2 => 2
    | .encLo => 3
    | .encHi => 4
    | .side => 5
    | .bit => 6
    | .leaf j => 7 + j
    | .sideRc j => 9 + j
    | .group p => 12 + p
    | .rc p j => 36 + 3 * p + j
    | .prod p => 108 + p
    | .enc p => 133 + p
    | .tip i j => 158 + 2 * i + j
    | .st b blk c => 302 + 13 * (10 * b + blk) + c
    | .start i k j => 562 + 2 * (64 * i + k) + j
    | .run i k t j => 9778 + 2 * (3 * (64 * i + k) + t) + j

/-! ## The constants -/

/-- The window at byte `2 n` of a `KECCAK` (the source's `window=`, a byte offset, is `2 n`). -/
def spWin (n : ℕ) : Fin 8 := ⟨n % 8, Nat.mod_lt _ (by decide)⟩

/-- Chain `i`'s tip's window: byte `(2 + 2 i) % 16` (`value_cell`'s layout of 18-byte values). -/
def spTipWin (i : ℕ) : Fin 8 := spWin ((1 + i) % 8)

/-- Chain `i`'s digit in arm `k` of its group. -/
def spDigit (i k : ℕ) : ℕ := k / 4 ^ (i % 3) % 4

/-- `SP_WORD2_MUL`, the chain or height's place in cell `c2`. -/
def spWord2 : ℕ := 2 ^ 104

/-- `SP_WOTS_PK`, the leaf's type in cell `c2`. -/
def spWotsPk : ℕ := 2 ^ 40

/-- `SP_F_PAD`: the padding's `0x01` after an `F` input's 68 bytes, cell `4`'s byte `4`. -/
def spFPad : ℕ := 2 ^ 32

/-- `PAD_LAST`: the padding's `0x80`, the block's last byte. -/
def padLastC : ℕ := 2 ^ 63

/-- `SP_LEAF_LEN`, the bytes of a key's leaf input: `PK.seed ‖ ADRS`, then 72 values. -/
def spLeafLen : ℕ := 1346

/-- The target sum `g^142`, as the compiler folds `GEN ** SP_TARGET_SUM`. -/
def spTarget : E := word 5324800 0

/-- `wots_digits(k, rel, at, 1)`: the digits of arm `k` of group `p` where the encoding's cell holds
them, base 4 most significant first in each byte: the first 16 groups in `encoded_lo` from byte
`ENC_AT = 4`, the others in `encoded_hi` from byte `0`. -/
def spDigitsC (p k : ℕ) : ℕ :=
  let rel := if p < 16 then 3 * p else 3 * (p - 16)
  let byte := if p < 16 then 4 else 0
  ∑ r ∈ Finset.range 3, k / 4 ^ r % 4 * 2 ^ (8 * (byte + (rel + r) / 4) + 2 * (3 - (rel + r) % 4))

/-- `c2 + const(n)`, as the compiler folds it: `c2` itself at `n = 0`. -/
def spAddC (a : Tm SpName) (n : ℕ) : Tm SpName := if n = 0 then a else .add a (.const (lit n))

/-! ## The commands -/

/-- The thirteen cells a `keccak_place` of the two cells `v` reads: them, then zeros. -/
def placeIns (v0 v1 : Tm SpName) : List (Tm SpName) :=
  v0 :: v1 :: List.replicate 11 (.const 0)

/-- Chain `i`'s step leaving position `s` in arm `k`: `PK.seed`'s first cell, `c1`, `c2` with the
chain index, the position's window with the hash address `s` before it (its last byte), its second
cell with the padding's `0x01`, zeros (`zero_from`), the padding's `0x80` and the capacity
(`pad_last`). -/
def stepIns (i k s : ℕ) : List (Tm SpName) :=
  [.v .seedLo, .v .c1, spAddC (.v .c2) (i * spWord2),
    if s = 0 then .v (.run i k 0 0) else .add (.v (.run i k s 0)) (.const (lit (256 * s))),
    .add (.v (.run i k s 1)) (.const (lit spFPad)), .const 0, .const 0, .const 0,
    .const (lit padLastC), .const 0, .const 0, .const 0, .const 0]

/-- **`sp_walk(..., i, d)`** in arm `k`: chain `i` from position `d`, its start hinted and placed at
its tip's window at `d = 3`, else at position `d`'s, then a step a position, the last onto the
tip. -/
def spWalk (i k d : ℕ) : List (Cmd SpName) :=
  if d = 3 then
    [.keccakM (placeIns (.v (.start i k 0)) (.v (.start i k 1))) [.v (.tip i 0), .v (.tip i 1)]
      (.place (spTipWin i))]
  else
    .keccakM (placeIns (.v (.start i k 0)) (.v (.start i k 1)))
      [.v (.run i k d 0), .v (.run i k d 1)] (.place (spWin 1)) ::
    unroll d 3 fun s =>
      [if s = 2 then
        .keccakM (stepIns i k s) [.v (.tip i 0), .v (.tip i 1)] (.window false (spTipWin i))
      else
        .keccakM (stepIns i k s) [.v (.run i k (s + 1) 0), .v (.run i k (s + 1) 1)]
          (.window false (spWin 1))]

/-- **`sp_group(..., k, product, encoded)`**, arm `k` of group `p`: its three walks, then the
product and the encoding into the next group's names. -/
def spGroup (p k : ℕ) : List (Cmd SpName) :=
  appR (unroll 0 3 fun r => spWalk (3 * p + r) k (spDigit (3 * p + r) k))
    [.eq (.v (.prod (p + 1))) (if p = 0 then .const (word (2 ^ digitSum k 3) 0)
        else .mul (.v (.prod p)) (.const (word (2 ^ digitSum k 3) 0))),
      .eq (.v (.enc (p + 1))) (if p = 0 ∨ p = 16 then .const (lit (spDigitsC p k))
        else .add (.v (.enc p)) (.const (lit (spDigitsC p k))))]

/-- Cell `r` of a payload of `n` values laid end to end from byte `2`, value `i`'s window the
names `val i 0` and `val i 1` (`value_cell(vals, n, r)`). -/
def valueCell (val : ℕ → ℕ → Tm SpName) (n r : ℕ) : Tm SpName :=
  let a := (16 * r + 15) / 18
  if a = 0 then val 0 0
  else if n ≤ a then val (a - 1) 1
  else if (2 + 18 * a) / 16 ≠ r then val (a - 1) 1
  else if 2 + 18 * a = 16 * r then val a 0
  else .add (val (a - 1) 1) (val a 0)

/-- The leaf's input cells: `PK.seed`'s first, `c1`, `c2 + SP_WOTS_PK`, then the tips' payload
(`prefixed_cell`). -/
def leafMsg : List (Tm SpName) :=
  .v .seedLo :: .v .c1 :: .add (.v .c2) (.const (lit spWotsPk)) ::
    (List.range 82).map (valueCell (fun i j => .v (.tip i j)) 72)

/-- **`sp_leaf(..., b)`**, arm `b` of the side's `match`: `T_v` over the tips, its window at byte
`2 + 2b`, and the bit. -/
def spLeaf (b : ℕ) : List (Cmd SpName) :=
  appR (spongeW (fun blk c => .v (.st b blk c)) leafMsg spLeafLen (spWin (1 + b))
    [.v (.leaf 0), .v (.leaf 1)]) [.eq (.v .bit) (.const (lit b))]

/-- **`sp_wots(seed_lo, c1, c2, enc_lo, enc_hi, side)`.** -/
def spWotsRef : Func SpName where
  params := [.seedLo, .c1, .c2, .encLo, .encHi, .side]
  body :=
    appR (unroll 0 24 fun p =>
      [.range (.v (.group p)) (.v (.rc p 0)) (.v (.rc p 1)) (.v (.rc p 2))
          (.const (word (2 ^ 63) 0)),
        .match_ (.v (.group p)) ((List.range 64).map (spGroup p))])
    [.eq (.v (.enc 16)) (.v .encLo), .eq (.v (.enc 24)) (.v .encHi),
      .eq (.v (.prod 24)) (.const spTarget),
      .range (.v .side) (.v (.sideRc 0)) (.v (.sideRc 1)) (.v (.sideRc 2)) (.const (word 2 0)),
      .match_ (.v .side) [spLeaf 0, spLeaf 1]]
  rets := [.v (.leaf 0), .v (.leaf 1), .v .bit]

/-- The commands' pieces for the link: each group's range check and `match`, then the rest. -/
def spRefCuts : List ℕ := List.replicate 24 2

end
end LeanVM.Guest.B1.Sig
