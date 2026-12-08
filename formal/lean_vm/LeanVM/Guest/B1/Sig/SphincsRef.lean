/-
  LeanVM.Guest.B1.Sig.SphincsRef

  `verify_sig_lean_sphincs`'s reference function, read from the guest's source.
-/

module

public import LeanVM.Guest.B1.Sig.SpSeg
public import LeanVM.Guest.B1.Sig.SpWotsRef
public import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Data.NameStrings

/-!
# `verify_sig_lean_sphincs`, from its source

`sphincsRef` is `verify_sig_lean_sphincs(signer, byte_bits)` of `guests/lean_ethereum.py` with its
inline helpers (`sp_from_bytes`, `sp_md_bit`, `sp_fors_field`, `sp_md_byte`,
`sp_md_cell`, `sp_leaf_bit`, `sp_leaf_shifts`, `sp_be16`, `sp_fors_index`, `sp_node`, `sp_levels`,
`sp_window`, `sp_path`, `sp_fors_tree`, `sp_layer`, `prefixed_cell`, `value_cell`, `zero_from`,
`pad_last`), a segmented reference function (`SegFunc`): its three calls of `sp_wots` and its
`assert_in_k` are segments of their own, the rest runs of commands (`LeanVM.Guest.Ref.Lang`).

What the compiler folds is folded here: a sum with a literal zero, a product with a literal one, a
constant expression (`sp_md_byte`'s places, `sp_be16`'s `GEN ** 8 · 256 + 1`, `sp_fors_index`'s
tree place, the top layer's addresses), so that each term is the one the compiler builds. A value
the source computes without storing it is a term (the digest's shifts `fval`, the leaves' shifts
`lval`, the digest bytes); a hint, a read word and a `KECCAK`'s output are names.

The digest's bits are `bit a b` (bit `b` of the first call's cell `a < 2`, `a = 2` the second
call's); FORS tree `c`'s path is dispatched a window `w` at a time, arm `k`, its node at height `z`
`fpath c z`; layer `l`'s likewise (`lpath l z`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value LeanVM.Guest.Value.Keccak

@[expose] public section

/-! ## The names -/

/-- The names of `verify_sig_lean_sphincs`. -/
inductive SphName where
  | signer
  | byteBits
  /-- `seed_lo`, `PK.seed`'s first cell. -/
  | seedLo
  /-- `seed_tail`, `PK.seed`'s second cell. -/
  | seedTail
  /-- The claim's root cells and message cells. -/
  | pkRoot (j : ℕ)
  | msg (j : ℕ)
  /-- The hinted randomizer's cells. -/
  | rand (j : ℕ)
  /-- `z[j]`, the placed values of `H_msg`'s input. -/
  | zc (j : ℕ)
  /-- `H_msg`'s first call's cells, its second's first cell. -/
  | d0 (j : ℕ)
  | d1
  /-- The digest's hinted bits: bit `b` of the first call's cell `a < 2`, of the second's (`a = 2`). -/
  | bit (a b : ℕ)
  /-- The hinted unused byte, its range check, the byte read. -/
  | unMark
  | unRc (t : ℕ)
  | unByte
  /-- FORS tree `c`'s window `w`: its hinted dispatch word and range check. -/
  | fwin (c w : ℕ)
  | fwinRc (c w t : ℕ)
  /-- FORS tree `c`'s hinted secret in arm `k` of its first window, and its placed window. -/
  | fsec (c k j : ℕ)
  | fsecw (c k j : ℕ)
  /-- FORS tree `c`'s hinted sibling at height `z` in arm `k` of its window, and its placed window. -/
  | fsib (c z k j : ℕ)
  | fsw (c z k j : ℕ)
  /-- FORS tree `c`'s node at height `z < 10` on the opened leaf's path. -/
  | fpath (c z j : ℕ)
  /-- FORS tree `c`'s root. -/
  | root (c j : ℕ)
  /-- The FORS public key's sponge states and its cells. -/
  | fst (blk c : ℕ)
  | fpk (j : ℕ)
  /-- Layer `l`'s counter bytes, hinted in the exponent, their range checks and the bytes read. -/
  | ctr (l t : ℕ)
  | ctrRc (l t u : ℕ)
  | ctrByte (l t : ℕ)
  /-- Layer `l`'s encoding's window. -/
  | enc (l j : ℕ)
  /-- Layer `l`'s hinted side, `g` to the leaf's low bit. -/
  | lside (l : ℕ)
  /-- What layer `l`'s `sp_wots` call returns: the leaf's cells and its side's bit. -/
  | lleaf (l j : ℕ)
  | lbit (l : ℕ)
  /-- Layer `l`'s window `w`: its hinted dispatch word and range check. -/
  | lwin (l w : ℕ)
  | lwinRc (l w t : ℕ)
  /-- Layer `l`'s hinted sibling at height `z` in arm `k` of its window, and its placed window. -/
  | lsib (l z k j : ℕ)
  | lsw (l z k j : ℕ)
  /-- Layer `l`'s node at height `1 ≤ z < h_l` on its key's path. -/
  | lpath (l z j : ℕ)
  /-- Layer `l`'s tree's root. -/
  | lroot (l j : ℕ)
  deriving Lean.ToExpr

/-- A name as numbers: its constructor and its fields. -/
def SphName.key : SphName → ℕ × ℕ × ℕ × ℕ × ℕ
  | .signer => (0, 0, 0, 0, 0)
  | .byteBits => (1, 0, 0, 0, 0)
  | .seedLo => (2, 0, 0, 0, 0)
  | .seedTail => (3, 0, 0, 0, 0)
  | .pkRoot j => (6, j, 0, 0, 0)
  | .msg j => (7, j, 0, 0, 0)
  | .rand j => (8, j, 0, 0, 0)
  | .zc j => (9, j, 0, 0, 0)
  | .d0 j => (10, j, 0, 0, 0)
  | .d1 => (11, 0, 0, 0, 0)
  | .bit a b => (12, a, b, 0, 0)
  | .unMark => (13, 0, 0, 0, 0)
  | .unRc t => (14, t, 0, 0, 0)
  | .unByte => (15, 0, 0, 0, 0)
  | .fwin c w => (16, c, w, 0, 0)
  | .fwinRc c w t => (17, c, w, t, 0)
  | .fsec c k j => (18, c, k, j, 0)
  | .fsecw c k j => (19, c, k, j, 0)
  | .fsib c z k j => (20, c, z, k, j)
  | .fsw c z k j => (21, c, z, k, j)
  | .fpath c z j => (22, c, z, j, 0)
  | .root c j => (23, c, j, 0, 0)
  | .fst blk c => (24, blk, c, 0, 0)
  | .fpk j => (25, j, 0, 0, 0)
  | .ctr l t => (26, l, t, 0, 0)
  | .ctrRc l t u => (27, l, t, u, 0)
  | .ctrByte l t => (28, l, t, 0, 0)
  | .enc l j => (29, l, j, 0, 0)
  | .lside l => (30, l, 0, 0, 0)
  | .lleaf l j => (31, l, j, 0, 0)
  | .lbit l => (32, l, 0, 0, 0)
  | .lwin l w => (33, l, w, 0, 0)
  | .lwinRc l w t => (34, l, w, t, 0)
  | .lsib l z k j => (35, l, z, k, j)
  | .lsw l z k j => (36, l, z, k, j)
  | .lpath l z j => (37, l, z, j, 0)
  | .lroot l j => (38, l, j, 0, 0)

/-- The name of a key. -/
def SphName.ofKey : ℕ × ℕ × ℕ × ℕ × ℕ → SphName
  | (0, _) => .signer
  | (1, _) => .byteBits
  | (2, _) => .seedLo
  | (3, _) => .seedTail
  | (6, j, _) => .pkRoot j
  | (7, j, _) => .msg j
  | (8, j, _) => .rand j
  | (9, j, _) => .zc j
  | (10, j, _) => .d0 j
  | (11, _) => .d1
  | (12, a, b, _) => .bit a b
  | (13, _) => .unMark
  | (14, t, _) => .unRc t
  | (15, _) => .unByte
  | (16, c, w, _) => .fwin c w
  | (17, c, w, t, _) => .fwinRc c w t
  | (18, c, k, j, _) => .fsec c k j
  | (19, c, k, j, _) => .fsecw c k j
  | (20, c, z, k, j) => .fsib c z k j
  | (21, c, z, k, j) => .fsw c z k j
  | (22, c, z, j, _) => .fpath c z j
  | (23, c, j, _) => .root c j
  | (24, blk, c, _) => .fst blk c
  | (25, j, _) => .fpk j
  | (26, l, t, _) => .ctr l t
  | (27, l, t, u, _) => .ctrRc l t u
  | (28, l, t, _) => .ctrByte l t
  | (29, l, j, _) => .enc l j
  | (30, l, _) => .lside l
  | (31, l, j, _) => .lleaf l j
  | (32, l, _) => .lbit l
  | (33, l, w, _) => .lwin l w
  | (34, l, w, t, _) => .lwinRc l w t
  | (35, l, z, k, j) => .lsib l z k j
  | (36, l, z, k, j) => .lsw l z k j
  | (37, l, z, j, _) => .lpath l z j
  | (38, l, j, _) => .lroot l j
  | _ => .signer

theorem SphName.ofKey_key (a : SphName) : SphName.ofKey a.key = a := by
  cases a <;> rfl

/-- Two names compared by their keys, by `Nat.beq`: the kernel's form of their equality. -/
def SphName.eqb (a b : SphName) : Bool :=
  Nat.beq a.key.1 b.key.1 && Nat.beq a.key.2.1 b.key.2.1 && Nat.beq a.key.2.2.1 b.key.2.2.1 &&
    Nat.beq a.key.2.2.2.1 b.key.2.2.2.1 && Nat.beq a.key.2.2.2.2 b.key.2.2.2.2

theorem SphName.eqb_iff (a b : SphName) : a.eqb b = true ↔ a = b := by
  constructor
  · intro h
    simp only [SphName.eqb, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    have e : a.key = b.key := Prod.ext (Nat.eq_of_beq_eq_true h1)
      (Prod.ext (Nat.eq_of_beq_eq_true h2) (Prod.ext (Nat.eq_of_beq_eq_true h3)
        (Prod.ext (Nat.eq_of_beq_eq_true h4) (Nat.eq_of_beq_eq_true h5))))
    rw [← SphName.ofKey_key a, ← SphName.ofKey_key b, e]
  · rintro rfl
    simp only [SphName.eqb, Nat.beq_refl, Bool.and_self]

instance : DecidableEq SphName := fun a b => decidable_of_iff _ (SphName.eqb_iff a b)

/-- Numbers for the names, dense within their deployed bounds (`c < 28`, `w < 3`, `k < 16`,
`z < 10`, `l < 3`, `j < 2`, `t < 4`), so that the link's bit set of owned names stays small; the
names read once per path (the bits, the hinted words) first. -/
instance : Coded SphName where
  code
    | .signer => 0
    | .byteBits => 1
    | .seedLo => 2
    | .d1 => 3
    | .unMark => 4
    | .unByte => 5
    | .unRc t => 6 + t
    | .seedTail => 9
    | .pkRoot j => 19 + j
    | .msg j => 21 + j
    | .rand j => 23 + j
    | .d0 j => 25 + j
    | .zc j => 27 + j
    | .fpk j => 37 + j
    | .bit a b => 39 + 128 * a + b
    | .fwin c w => 351 + 3 * c + w
    | .fwinRc c w t => 435 + 3 * (3 * c + w) + t
    | .root c j => 687 + 2 * c + j
    | .fpath c z j => 743 + 2 * (10 * c + z) + j
    | .fsec c k j => 1303 + 2 * (16 * c + k) + j
    | .fsecw c k j => 2199 + 2 * (16 * c + k) + j
    | .fst blk c => 3095 + 13 * blk + c
    | .ctr l t => 3160 + 4 * l + t
    | .ctrByte l t => 3172 + 4 * l + t
    | .ctrRc l t u => 3184 + 3 * (4 * l + t) + u
    | .enc l j => 3220 + 2 * l + j
    | .lside l => 3226 + l
    | .lleaf l j => 3229 + 2 * l + j
    | .lbit l => 3235 + l
    | .lwin l w => 3238 + 3 * l + w
    | .lwinRc l w t => 3247 + 3 * (3 * l + w) + t
    | .lroot l j => 3274 + 2 * l + j
    | .lpath l z j => 3280 + 2 * (10 * l + z) + j
    | .fsib c z k j => 3340 + 2 * (16 * (10 * c + z) + k) + j
    | .fsw c z k j => 12300 + 2 * (16 * (10 * c + z) + k) + j
    | .lsib l z k j => 21260 + 2 * (16 * (10 * l + z) + k) + j
    | .lsw l z k j => 22220 + 2 * (16 * (10 * l + z) + k) + j

/-! ## Terms -/

/-- A term over the names. -/
abbrev T := Tm SphName

/-- The constant cell of a number below `2^128` (`const(n)`, a literal, `GEN ** k` for
`k < 64`). -/
def cT (n : ℕ) : T := .const (lit n)

/-- A name's term. -/
def vT (x : SphName) : T := .v x

/-- `a + b`, a literal zero dropped (`add_identity`). -/
def addZ (a : T) (n : ℕ) : T := if n = 0 then a else .add a (cT n)

/-- `a * const(n)`, a literal one dropped (`mul_identity`). -/
def mulC (a : T) (n : ℕ) : T := if n = 1 then a else .mul a (cT n)

/-! ## The digest -/

/-- `sp_md_bit(bits0, bits1, bits2, p)`: bit `p` of the digest, each byte's most significant
first. -/
def mdBit (p : ℕ) : T :=
  let q := 8 * (p / 8) + 7 - p % 8
  if q / 128 = 0 then vT (.bit 0 q) else if q / 128 = 1 then vT (.bit 1 (q - 128))
  else vT (.bit 2 (q - 256))

/-- `vals[10 c + 9 - r]` (`sp_fors_field`): FORS tree `c`'s leaf shifted right by `9 - r`, with
the tree's place. -/
def fval (c : ℕ) : ℕ → T
  | 0 => addZ (mdBit (10 * c)) (2 * c)
  | r + 1 => .add (mdBit (10 * c + r + 1)) (.mul (cT 2) (fval c r))

/-- `vals[i]`. -/
def vals (i : ℕ) : T := fval (i / 10) (9 - i % 10)

/-- `sp_leaf_bit(bits2, b)`. -/
def leafBit (b : ℕ) : T := vT (.bit 2 (8 * (6 - b / 8) + b % 8))

/-- `lvals[off + n - 1 - r]` (`sp_leaf_shifts(bits2, lvals, off, n)`). -/
def lshift (off n : ℕ) : ℕ → T
  | 0 => leafBit (off + n - 1)
  | r + 1 => .add (leafBit (off + n - 2 - r)) (.mul (cT 2) (lshift off n r))

/-- `lvals[i]`: the three layers' leaves and their shifts, bottom first. -/
def lval (i : ℕ) : T :=
  if i < 8 then lshift 0 8 (7 - i) else if i < 16 then lshift 8 8 (15 - i) else lshift 16 10 (25 - i)

/-- `a + const`, a zero constant dropped. -/
def addE (a : T) (w : E) : T := bif eEqb w 0 then a else .add a (.const w)

/-- `sp_md_byte(vals, i)`: digest byte `i` where its cell holds it, and the trees' places it
carries, a product of constants in the field (byte `15`'s wraps past the cell). -/
def mdByte (i : ℕ) : T × E :=
  let f := 8 * i / 10
  let at16 := 2 ^ (8 * (i % 16))
  if f = (8 * i + 7) / 10 then
    if 8 * i ≠ 10 * f then
      (mulC (.add (vals (10 * (2 * f + 1) - 8 * i - 8))
        (.mul (vals (10 * (2 * f + 1) - 8 * i)) (cT 256))) at16, 0)
    else
      (mulC (vals (10 * (2 * f + 1) - 8 * i - 8)) at16, lit (f * 256) * lit at16)
  else
    (.add (mulC (.add (vals (10 * f))
        (.mul (vals (10 * (2 * f + 1) - 8 * i)) (cT (2 ^ (10 * (f + 1) - 8 * i)))))
          (2 ^ (8 * (i % 16) + 8 * i + 8 - 10 * (8 * i / 10 + 1))))
      (mulC (vals (10 * (2 * f + 3) - 8 * i - 8)) at16),
      lit ((f + 1) * 2 ^ (8 * i + 8 - 10 * (f + 1))) * lit at16)

/-- `sp_md_cell(vals, first, first + n)`: the bytes' sum, and their places'. -/
def mdCell (first : ℕ) : ℕ → T × E
  | 0 => (cT 0, 0)
  | n + 1 =>
    let acc := mdCell first n
    let b := mdByte (first + n)
    (if n = 0 then b.1 else .add acc.1 b.1, acc.2 + b.2)

/-- The tree index's middle byte: the top leaf's low byte. -/
def treeMid : T := .add (lval 16) (.mul (lval 24) (cT 256))

/-- The tree index's high byte's unused bits. -/
def padBits : ℕ → T
  | 0 => vT (.bit 2 31)
  | b + 1 => .add (vT (.bit 2 (31 - (b + 1)))) (.mul (padBits b) (cT 2))

/-! ## Bytes -/

/-- `byte_bits[marks[k]]` read and its mark range checked (`sp_from_bytes`): the commands. -/
def byteRead (mark : SphName) (rc : ℕ → SphName) (byte : SphName) : List (Cmd SphName) :=
  [.range (vT mark) (vT (rc 0)) (vT (rc 1)) (vT (rc 2)) (.const (word 9223372036854810629 0)),
    .load (vT byte) (.mul (vT .byteBits) (vT mark)) 0]

/-- `seed_tail`, `PK.seed`'s second cell. -/
def tailT : T := vT .seedTail

/-! ## The commands -/

/-- The thirteen cells a `keccak_place` of the cells `v0`, `v1` reads: them, then zeros. -/
def placeInsS (v0 v1 : T) : List T := v0 :: v1 :: List.replicate 11 (.const 0)

/-- `H_msg`'s message cells: the placed values, `counter` added to the last value's cell. -/
def hmsgCells (counter : ℕ) : List T :=
  [vT (.zc 0), .add (vT (.zc 1)) (vT (.zc 2)), .add (vT (.zc 3)) (vT (.zc 4)),
    .add (vT (.zc 5)) (vT (.zc 6)), .add (vT (.zc 7)) (vT (.zc 8)), addZ (vT (.zc 9)) counter,
    .const 0, .const 0]

/-- The head: `PK.seed`'s cells, `H_msg`'s two calls, the digest's bits, cells and unused byte. -/
def headCmds : List (Cmd SphName) :=
  [.load (vT .seedLo) (vT .signer) 0, .load (vT .seedTail) (vT .signer) 1,
    .keccakM (placeInsS (vT (.rand 0)) (vT (.rand 1))) [vT (.zc 0), vT (.zc 1)] (.place (spWin 0)),
    .keccakM (placeInsS (vT .seedLo) tailT) [vT (.zc 2), vT (.zc 3)] (.place (spWin 1)),
    .load (vT (.pkRoot 0)) (vT .signer) 2, .load (vT (.pkRoot 1)) (vT .signer) 3,
    .keccakM (placeInsS (vT (.pkRoot 0)) (vT (.pkRoot 1))) [vT (.zc 4), vT (.zc 5)] (.place (spWin 2)),
    .load (vT (.msg 0)) (vT .signer) 4,
    .keccakM (placeInsS (vT (.msg 0)) (.const 0)) [vT (.zc 6), vT (.zc 7)] (.place (spWin 3)),
    .load (vT (.msg 1)) (vT .signer) 5,
    .keccakM (placeInsS (vT (.msg 1)) (.const 0)) [vT (.zc 8), vT (.zc 9)] (.place (spWin 3)),
    .keccak (spongeIn (fun _ _ => .const 0) (padTerms (hmsgCells 0) 90) 0) [vT (.d0 0), vT (.d0 1)]
      false false,
    .keccak (spongeIn (fun _ _ => .const 0) (padTerms (hmsgCells (2 ^ 72)) 90) 0) [vT .d1]
      false false] ++
  appR (unroll 0 128 fun b =>
    [.eq (vT (.bit 0 b)) (.mul (vT (.bit 0 b)) (vT (.bit 0 b))),
      .eq (vT (.bit 1 b)) (.mul (vT (.bit 1 b)) (vT (.bit 1 b)))])
  (appR (unroll 0 56 fun b => [.eq (vT (.bit 2 b)) (.mul (vT (.bit 2 b)) (vT (.bit 2 b)))])
  [.eq (vT (.d0 0)) (addE (mdCell 0 16).1 (mdCell 0 16).2),
    .eq (vT (.d0 1)) (addE (mdCell 16 16).1 (mdCell 16 16).2),
    .range (vT .unMark) (vT (.unRc 0)) (vT (.unRc 1)) (vT (.unRc 2))
      (.const (word 9223372036854810629 0)),
    .load (vT .unByte) (.mul (vT .byteBits) (vT .unMark)) 0])

/-- `tree`: the tree index's bytes after the FORS leaves, from the layers' leaves. -/
def treeT : T :=
  .add (.add (.mul (.add (lval 24) (.mul (padBits 5) (cT 4))) (cT (2 ^ 24)))
    (.mul treeMid (cT (2 ^ 32)))) (.mul (lval 8) (cT (2 ^ 40)))

/-- `high`: what the second call's cell leaves past the digest, times `Y_INV`. -/
def highT : T :=
  .mul (.add (vT .d1)
    (.add (.add (.add (addE (mdCell 32 3).1 (mdCell 32 3).2) treeT) (.mul (lval 0) (cT (2 ^ 48))))
      (.mul (vT .unByte) (cT (2 ^ 56))))) (cT (2 ^ 64 + 2))

/-! ## The addresses -/

/-- `t2_b`, the bottom tree's cell part. -/
def t2b : T := .add (.mul (lval 8) (cT 256)) treeMid

/-- `key_b`, the bottom key pair. -/
def keyb : T := .mul (lval 0) (cT (2 ^ 72))

/-- `c1_b`, the bottom layer's `c1`. -/
def c1b : T := .add tailT (.mul (lval 24) (cT (2 ^ 120)))

/-- `fors_c2[h]`. -/
def forsC2 (h : ℕ) : T :=
  let c0 : T := .add (.add t2b keyb) (cT 3298534883328)
  if h = 0 then c0 else .add c0 (cT (h * 2 ^ 104))

/-- `sp_be16(vals, at, n)`, at `pos`. -/
def be16 (sh : ℕ → T) (pos n : ℕ) : T :=
  if (n + 7) / 8 = 2 then .add (.mul (sh pos) (cT 256)) (.mul (sh (pos + 8)) (cT 65537))
  else .mul (sh pos) (cT 256)

/-- `sp_fors_index(vals, c, z)`. -/
def forsIdx (c z : ℕ) : T :=
  if z = 10 then cT (256 * c)
  else if z / 2 = 0 then be16 vals (10 * c + z) 16
  else
    let k := c / 2 ^ (z - 2) * 65537
    if k = 0 then be16 vals (10 * c + z) 8 else .add (cT k) (be16 vals (10 * c + z) 8)

/-! ## Paths -/

/-- A path's data: its address cells, its nodes' names, its siblings' and their windows' names,
its root's names and window. -/
structure PathD where
  c1 : T
  c2 : ℕ → T
  idx : ℕ → T
  /-- Cell `j` of the node at height `z`. -/
  node : ℕ → ℕ → T
  /-- The names of the node at height `z ≥ 1`, cell `j`. -/
  nodeN : ℕ → ℕ → SphName
  sib : ℕ → ℕ → ℕ → SphName
  sw : ℕ → ℕ → ℕ → SphName
  rootN : ℕ → SphName
  rootW : ℕ
  height : ℕ

/-- The capacity cells `pad_last` sets: `PAD_LAST`, then zeros. -/
def capT : List T := [cT (2 ^ 63), .const 0, .const 0, .const 0, .const 0]

/-- `sp_node(..., z, out, o, b, s)` in arm `k`: the hinted sibling placed at byte `4` or `2`, then
`H` of the node at height `z` and its sibling, in index order, at the parent's address, into the
parent's cells at byte `2 s`. -/
def spNode (P : PathD) (z k b s : ℕ) : List (Cmd SphName) :=
  let sib0 := vT (P.sib z k 0)
  let sib1 := vT (P.sib z k 1)
  let sw0 := vT (P.sw z k 0)
  let sw1 := vT (P.sw z k 1)
  let out := if z + 1 = P.height then [vT (P.rootN 0), vT (P.rootN 1)]
    else [vT (P.nodeN (z + 1) 0), vT (P.nodeN (z + 1) 1)]
  if b = 0 then
    [.keccakM (placeInsS sib0 sib1) [sw0, sw1] (.place (spWin 2)),
      .keccakM ([vT .seedLo, P.c1, P.c2 (z + 1), .add (P.idx (z + 1)) (P.node z 0),
        .add (P.node z 1) sw0, .add sw1 (cT (2 ^ 48)), .const 0, .const 0] ++ capT) out
        (.window false (spWin s))]
  else
    [.keccakM (placeInsS sib0 sib1) [sw0, sw1] (.place (spWin 1)),
      .keccakM ([vT .seedLo, P.c1, P.c2 (z + 1), .add (P.idx (z + 1)) sw0,
        .add sw1 (P.node z 0), .add (P.node z 1) (cT (2 ^ 48)), .const 0, .const 0] ++ capT) out
        (.window false (spWin s))]

/-- `sp_levels(..., z0, n, height, root_s, k)`: levels `z0` to `z0 + n - 1` in arm `k`. -/
def spLevels (P : PathD) (z0 n k : ℕ) : List (Cmd SphName) :=
  unroll 0 n fun r =>
    spNode P (z0 + r) k (k / 2 ^ r % 2)
      (if z0 + r + 1 = P.height then P.rootW else 1 + k / 2 ^ (r + 1) % 2)

/-- A path's windows: `n` levels from `z0`, `bits` the window's, its spelled word. -/
def winN (height w : ℕ) : ℕ :=
  let nw := (height - 2) / 3 + 1
  if w + 1 = nw then height - 3 * (nw - 1) else 3

/-- The bits a window dispatches on. -/
def winBits (height w : ℕ) : ℕ :=
  if w + 1 = (height - 2) / 3 + 1 then winN height w else winN height w + 1

/-- `spelled[0]` before window `w`'s dispatch: the shifts' bits the digest gives. -/
def spelledT (sh : ℕ → T) (pos top height w : ℕ) : T :=
  let z0 := 3 * w
  let bits := winBits height w
  if w + 1 ≠ (height - 2) / 3 + 1 then .add (sh (pos + z0)) (.mul (sh (pos + z0 + bits)) (cT (2 ^ bits)))
  else if top = 0 then sh (pos + z0)
  else .add (sh (pos + z0)) (cT (top * 2 ^ bits))

/-- One window's commands: its range check and its dispatch, each arm its levels (led, in a FORS
tree's first window, by the leaf, `lead k`), then the arm's word. -/
def spWindow (P : PathD) (win : SphName) (rc : ℕ → SphName) (spelled : T) (lead : ℕ → List (Cmd SphName))
    (w : ℕ) : List (Cmd SphName) :=
  let bits := winBits P.height w
  [.range (vT win) (vT (rc 0)) (vT (rc 1)) (vT (rc 2)) (cT (2 ^ (2 ^ bits - 1))),
    .match_ (vT win) ((List.range (2 ^ bits)).map fun k =>
      appR (appR (lead k) (spLevels P (3 * w) (winN P.height w) k)) [.eq spelled (cT k)])]

/-! ## FORS -/

/-- FORS tree `c`'s path data. -/
def forsPath (c : ℕ) : PathD where
  c1 := c1b
  c2 := forsC2
  idx := forsIdx c
  node z j := vT (.fpath c z j)
  nodeN z j := .fpath c z j
  sib z k j := .fsib c z k j
  sw z k j := .fsw c z k j
  rootN j := .root c j
  rootW := (1 + c) % 8
  height := 10

/-- FORS tree `c`'s leaf in arm `k` of its first window: its hinted secret placed, `F` of it at
the leaf's address into the leaf's cells. -/
def forsLeaf (c k : ℕ) : List (Cmd SphName) :=
  [.keccakM (placeInsS (vT (.fsec c k 0)) (vT (.fsec c k 1))) [vT (.fsecw c k 0), vT (.fsecw c k 1)]
      (.place (spWin 1)),
    .keccakM ([vT .seedLo, c1b, forsC2 0, .add (forsIdx c 0) (vT (.fsecw c k 0)),
      .add (vT (.fsecw c k 1)) (cT (2 ^ 32)), .const 0, .const 0, .const 0] ++ capT)
      [vT (.fpath c 0 0), vT (.fpath c 0 1)] (.window false (spWin (1 + k % 2)))]

/-- **`sp_fors_tree(..., c)`**: FORS tree `c`'s three windows. -/
def forsTree (c : ℕ) : List (Cmd SphName) :=
  unroll 0 3 fun w => spWindow (forsPath c) (.fwin c w) (.fwinRc c w)
    (spelledT vals (10 * c) c 10 w) (fun k => if w = 0 then forsLeaf c k else []) w

/-- Payload cell `r` of `n` values (`value_cell`), the value `i`'s window `val i`. -/
def valueCellS (val : ℕ → ℕ → T) (n r : ℕ) : T :=
  let a := (16 * r + 15) / 18
  if a = 0 then val 0 0
  else if n ≤ a then val (a - 1) 1
  else if (2 + 18 * a) / 16 ≠ r then val (a - 1) 1
  else if 2 + 18 * a = 16 * r then val a 0
  else .add (val (a - 1) 1) (val a 0)

/-- `T_k`'s input cells: `PK.seed`'s first, `c1_b`, the roots' address cell, the roots. -/
def rootsMsg : List T :=
  vT .seedLo :: c1b :: .add (.add t2b keyb) (cT (2 ^ 42)) ::
    (List.range 32).map (valueCellS (fun i j => vT (.root i j)) 28)

/-- The FORS public key: `T_k` over the roots, its window at byte `2`. -/
def forsPkCmds : List (Cmd SphName) :=
  spongeW (fun blk c => vT (.fst blk c)) rootsMsg 554 (spWin 1) [vT (.fpk 0), vT (.fpk 1)]

/-! ## The layers -/

/-- Layer `l`'s data: `c1`, `c2_tree`, its key, the value it signs, its leaves' offset, its height,
its root's window. -/
def layerC1 (l : ℕ) : T := if l = 0 then c1b else .add tailT (cT (l * 2 ^ 40))

/-- `c2_tree` (`0` at the top, a literal). -/
def layerTree (l : ℕ) : T :=
  if l = 0 then t2b else if l = 1 then .add (.mul treeMid (cT 256)) (lval 24) else .const 0

/-- The key pair. -/
def layerKey (l : ℕ) : T :=
  if l = 0 then keyb else if l = 1 then .mul (lval 8) (cT (2 ^ 72))
  else .add (.mul treeMid (cT (2 ^ 72))) (.mul (lval 24) (cT (2 ^ 64)))

/-- `c2 = c2_tree + key`. -/
def layerC2 (l : ℕ) : T := if l = 2 then layerKey l else .add (layerTree l) (layerKey l)

/-- The two cells layer `l` signs: the FORS key, then the root below. -/
def layerSigned (l j : ℕ) : T := if l = 0 then vT (.fpk j) else vT (.lroot (l - 1) j)

/-- The layer's leaves' offset among `lvals` and its height. -/
def layerOff (l : ℕ) : ℕ := 8 * l

def layerHeightN (l : ℕ) : ℕ := if l = 2 then 10 else 8

/-- `c2s[z]`: the tree's cell with the node's type and height (folded at the top). -/
def layerC2s (l z : ℕ) : T :=
  if l = 2 then cT (2 ^ 41 + z * 2 ^ 104) else .add (layerTree l) (cT (2 ^ 41 + z * 2 ^ 104))

/-- `idxs[z]`: the node's index, zero at the root. -/
def layerIdx (l z : ℕ) : T :=
  if z = layerHeightN l then .const 0 else be16 lval (layerOff l + z) (layerHeightN l - z)

/-- Layer `l`'s path data. -/
def layerPath (l : ℕ) : PathD where
  c1 := layerC1 l
  c2 := layerC2s l
  idx := layerIdx l
  node z j := if z = 0 then vT (.lleaf l j) else vT (.lpath l z j)
  nodeN z j := .lpath l z j
  sib z k j := .lsib l z k j
  sw z k j := .lsw l z k j
  rootN j := .lroot l j
  rootW := if l = 2 then 0 else 1
  height := layerHeightN l

/-- Layer `l`'s counter, rebuilt from its four bytes (`sp_from_bytes`). -/
def counterT (l : ℕ) : T :=
  .add (vT (.ctrByte l 0)) (.mul (.add (vT (.ctrByte l 1)) (.mul (.add (vT (.ctrByte l 2))
    (.mul (vT (.ctrByte l 3)) (cT 256))) (cT 256))) (cT 256))

/-- The encoding hash's input cells. -/
def encMsg (l : ℕ) : List T :=
  [vT .seedLo, layerC1 l, .add (layerC2 l) (cT 7696581394432), layerSigned l 0,
    .add (layerSigned l 1) (.mul (counterT l) (cT (2 ^ 32))), .const 0, .const 0, .const 0]

/-- Layer `l` before its `sp_wots` call: its counter's bytes and the encoding. -/
def layerPre (l : ℕ) : List (Cmd SphName) :=
  appR (unroll 0 4 fun t => byteRead (.ctr l (3 - t)) (.ctrRc l (3 - t)) (.ctrByte l (3 - t)))
    (spongeW (fun _ _ => .const 0) (encMsg l) 72 (spWin 2) [vT (.enc l 0), vT (.enc l 1)])

/-- `side[0]`, the leaf's low bit and the next's. -/
def sideT (l : ℕ) : T := .add (lval (layerOff l)) (.mul (lval (layerOff l + 1)) (cT 2))

/-- Layer `l`'s `sp_wots` call. -/
def layerCall (l : ℕ) : Seg SphName :=
  .call fn_idx% «sp_wots» [vT .seedLo, layerC1 l, layerC2 l, vT (.enc l 0), vT (.enc l 1),
    vT (.lside l)] [.lleaf l 0, .lleaf l 1, .lbit l]

/-- Layer `l` after its call: the side's bit, then its path, a window at a time. -/
def layerPost (l : ℕ) : List (Cmd SphName) :=
  .eq (sideT l) (vT (.lbit l)) ::
    unroll 0 3 fun w => spWindow (layerPath l) (.lwin l w) (.lwinRc l w)
      (spelledT lval (layerOff l) 0 (layerHeightN l) w) (fun _ => []) w

/-! ## The function -/

/-- **`verify_sig_lean_sphincs(signer, byte_bits)`**, in segments: the head, the `assert_in_k`,
FORS and the bottom layer's encoding, its call, its path and the middle layer's encoding, its call,
its path and the top layer's encoding, its call, its path and the root's check. -/
def sphincsRef : SegFunc SphName where
  params := [.signer, .byteBits]
  segs :=
    [.cmds headCmds, .inK highT (vT .unByte),
      .cmds (appR (appR (unroll 0 28 forsTree) forsPkCmds) (layerPre 0)), layerCall 0,
      .cmds (appR (layerPost 0) (layerPre 1)), layerCall 1,
      .cmds (appR (layerPost 1) (layerPre 2)), layerCall 2,
      .cmds (appR (layerPost 2) [.load (vT (.lroot 2 0)) (vT .signer) 2,
        .load (vT (.lroot 2 1)) (vT .signer) 3])]
  rets := []

/-- The segments' cuts for the link: the head in two (its bits' checks, then the rest), FORS a tree
a piece then the FORS key and the bottom layer's encoding, each layer's path apart from the next
layer's encoding, the last path apart from the root's check. -/
def sphSegCuts : List (List ℕ) :=
  [[325], [], List.replicate 28 6, [], [7], [], [7], [], [7]]

end
end LeanVM.Guest.B1.Sig
