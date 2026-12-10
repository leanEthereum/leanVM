/-
  LeanVM.Guest.B1.Sig.SpLayerRef

  `sp_layer`'s reference function, read from the guest's source.
-/

module

public import LeanVM.Guest.B1.Sig.WotsRef
public import LeanVM.Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts

/-!
# `sp_layer`, from its source

`spLayerRef` is `sp_layer(c0, c1, kc, m0, m1)` of `guests/lean_ethereum.py`, a function the
leanSPHINCS check calls once a layer, with its `@inline` helpers (`sp_group`, `wots_chain`)
expanded, as commands on named words (`LeanVM.Guest.Ref.Lang`): one WOTS+C key, whose QP cells are
`c0`, `c1` and whose chain cell is `kc`, on the slot `(m0, m1)` the hash below wrote. The encoding's
row reads the slot with its counter hinted (`enc`); the 18 digit groups, each a byte of the
encoding, are range checked and dispatched (`sp_group`, two chains of `15` steps an arm,
`wotsChain`), their digits' sum the target and their bytes the encoding's; the key is
`SP_WOTS_BLOCKS` rows over the packed stream of the chain ends (`SP_WOTS_STREAM` cells, the last
the hinted lane plus the padding's first byte at `y`), a block but the last writing its state, the
next XORing its rate cells into the stream's and reading its capacity; the last block is the
stream's last cell and the padding, and writes the key's slot, which the function returns.

A hint is a name (a `KeccakFree` hint none: it writes no cell); constants and the words computed
from names are terms; each `match` arm assigns the words every arm writes (the encoding, the digit
product) by `Cmd.eq`, as does a store into a cell already written. What the compiler folds is
folded here: `1 * g^s` and `0 + const(v)` (constants), `x * g^0` and `x + const(0)` (`x`).

The commands are not trusted: the link (`B1/Sig/SpLayerLinks*.lean`) ties `sp_layer`'s statements
to them.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

@[expose] public section

/-! ## The names -/

/-- The names of `sp_layer`. -/
inductive LName where
  /-- `c0`, `c1`: the QP cells (`c[0]`, `c[1]`). -/
  | c (i : ℕ)
  /-- `kc`: the chain cell, the key's tree and leaf. -/
  | kc
  /-- `m0`, `m1`: the slot the key signs. -/
  | m (j : ℕ)
  /-- `enc[j]`: the encoding's two cells. -/
  | enc (j : ℕ)
  /-- `stream[m]`, `m < 40`: the packed stream's hinted cells (`sp_stream`). -/
  | st (m : ℕ)
  /-- The stream's last cell's low limb (`sp_stream_lane`). -/
  | lane
  /-- `groups[g]`: digit group `g` in the exponent (`sp_digits`). -/
  | grp (g : ℕ)
  /-- Group `g`'s range check: its complement (`j = 0`) and the two words it reads. -/
  | rc (g j : ℕ)
  /-- Slot cell `u` of chain `i`'s `vals` in arm `v` of its group. -/
  | cv (i v u : ℕ)
  /-- `digit_product` after group `g`. -/
  | prod (g : ℕ)
  /-- The encoding's cell after group `g` (`encoded_lo`, `encoded_hi`). -/
  | encd (g : ℕ)
  /-- `states[j]`: the key's blocks' states. -/
  | state (j : ℕ)
  /-- `key[j]`: the key's slot. -/
  | key (j : ℕ)

/-- A name as numbers: its constructor and its fields. -/
def LName.toKey : LName → ℕ × ℕ × ℕ × ℕ
  | .c i => (0, i, 0, 0)
  | .kc => (1, 0, 0, 0)
  | .m j => (2, j, 0, 0)
  | .enc j => (3, j, 0, 0)
  | .st k => (4, k, 0, 0)
  | .lane => (5, 0, 0, 0)
  | .grp g => (6, g, 0, 0)
  | .rc g j => (7, g, j, 0)
  | .cv i v u => (8, i, v, u)
  | .prod g => (9, g, 0, 0)
  | .encd g => (10, g, 0, 0)
  | .state j => (11, j, 0, 0)
  | .key j => (12, j, 0, 0)

/-- The name of a key. -/
def LName.ofKey : ℕ × ℕ × ℕ × ℕ → LName
  | (0, i, _) => .c i
  | (1, _) => .kc
  | (2, j, _) => .m j
  | (3, j, _) => .enc j
  | (4, k, _) => .st k
  | (5, _) => .lane
  | (6, g, _) => .grp g
  | (7, g, j, _) => .rc g j
  | (8, i, v, u) => .cv i v u
  | (9, g, _) => .prod g
  | (10, g, _) => .encd g
  | (11, j, _) => .state j
  | (_, j, _) => .key j

theorem LName.ofKey_key (a : LName) : LName.ofKey a.toKey = a := by
  cases a <;> rfl

/-- Two names compared by their keys, by `Nat.beq`: the kernel's form of their equality. -/
def LName.eqb (a b : LName) : Bool :=
  Nat.beq a.toKey.1 b.toKey.1 && Nat.beq a.toKey.2.1 b.toKey.2.1 &&
    Nat.beq a.toKey.2.2.1 b.toKey.2.2.1 && Nat.beq a.toKey.2.2.2 b.toKey.2.2.2

theorem LName.eqb_iff (a b : LName) : a.eqb b = true ↔ a = b := by
  constructor
  · intro h
    simp only [LName.eqb, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    rw [← LName.ofKey_key a, ← LName.ofKey_key b, Prod.ext (Nat.eq_of_beq_eq_true h1)
      (Prod.ext (Nat.eq_of_beq_eq_true h2) (Prod.ext (Nat.eq_of_beq_eq_true h3)
        (Nat.eq_of_beq_eq_true h4)))]
  · rintro rfl
    simp only [LName.eqb, Nat.beq_refl, Bool.and_self]

instance : DecidableEq LName := fun a b => decidable_of_iff _ (LName.eqb_iff a b)

/-- Numbers distinct on the names the link owns, ascending in the order the link's map meets their
owners (`LeanVM.Guest.Ref.ascending`): the parameters, the encoding, the stream, the groups and their
range checks; then group `g`'s arms, a block of `58` an arm, chain `2 g`'s slots, chain `2 g + 1`'s,
and in arm `0` the encoding and the product after them; then the key's blocks. -/
instance : Coded LName where
  code
    | .c i => i
    | .kc => 2
    | .m j => 3 + j
    | .enc j => 5 + j
    | .st k => 7 + k
    | .lane => 47
    | .grp g => 48 + g
    | .rc g j => 66 + 3 * g + j
    | .cv i v u => 120 + 14848 * (i / 2) + 58 * v + 28 * (i % 2) + u
    | .encd g => 120 + 14848 * g + 56
    | .prod g => 120 + 14848 * g + 57
    | .state j => 267384 + j
    | .key j => 267449 + j

/-! ## Constants -/

/-- `y`, the tower's generator (`Y_TOWER`). -/
def yW : E := wordN (guest_const% Y_TOWER)

/-- `g^255`, the bound of a range check below `256`, as a word. -/
def bound256W : E := word 9223372036854810629 0

/-- `g^340`, leanSPHINCS's target sum in the exponent (`SP_TARGET_SUM`), as a word. -/
def spTargetW : E := word 1834398777344 0

/-- The encoding's address type (`SP_ENC_TYPE`). -/
abbrev spEncType : ℕ := guest_const% SP_ENC_TYPE

/-- The key's address type (`SP_PK_TYPE`). -/
abbrev spPkType : ℕ := guest_const% SP_PK_TYPE

/-- The stream's cells (`SP_WOTS_STREAM`), the last one computed. -/
abbrev spStreamCells : ℕ := guest_const% SP_WOTS_STREAM

/-- The key's blocks (`SP_WOTS_BLOCKS`). -/
abbrev spBlocks : ℕ := guest_const% SP_WOTS_BLOCKS

/-! ## The commands -/

/-- Stream cell `m`: the hinted cell, but the last one, the hinted lane plus the padding's first
byte at `y`. -/
def spSt (m : ℕ) : Tm LName :=
  if m = spStreamCells - 1 then .add (.v .lane) (.const yW) else .v (.st m)

/-- The encoding's row: the key's QP cells and its chain cell with `SP_ENC_TYPE`, the signed slot,
the counter hinted (`enc`), its truncated output into the two cells. -/
def spEncCmd : Cmd LName :=
  .keccak ([.v (.c 0), .v (.c 1), .add (.v .kc) (kn spEncType), .v (.m 0), .v (.m 1), kn 0, kn 0,
      kn 0, kTop] ++ capZero) [.v (.enc 0), .v (.enc 1)] 0
    (.ofBits { odd := true, w0 := true, w1 := true, trunc := true, kp := true, enc := true })

/-- Chain `i` of the key in arm `v` of its group, from digit `d`. -/
def spChain (i v d : ℕ) : List (Cmd LName) :=
  wotsChain (.v (.c 0)) (.v (.c 1)) (.v .kc) (fun u => .v (.cv i v u)) spSt i d 15

/-- The encoding's constant for byte `v` of group `g`: `v` at byte `g mod 16` of its cell. -/
def spEncConst (g v : ℕ) : E :=
  if g % 16 < 8 then word (v * 2 ^ (8 * (g % 16))) 0 else word 0 (v * 2 ^ (8 * (g % 16 - 8)))

/-- The encoding after group `g` at the byte `v`: a cell's first group starts from `0`. -/
def spEncTerm (g v : ℕ) : Tm LName :=
  if g % 16 = 0 then .const (spEncConst g v)
  else if v = 0 then .v (.encd (g - 1))
  else .add (.v (.encd (g - 1))) (.const (spEncConst g v))

/-- A byte's two digits' sum. -/
def spDigitSum (v : ℕ) : ℕ := v / 16 + v % 16

/-- The product after group `g` at the byte `v`: the first group's is `g^s` alone. -/
def spProdTerm (g v : ℕ) : Tm LName :=
  if g = 0 then kn (2 ^ spDigitSum v)
  else if spDigitSum v = 0 then .v (.prod (g - 1))
  else .mul (.v (.prod (g - 1))) (kn (2 ^ spDigitSum v))

/-- Arm `v` of group `g` (`sp_group`): the chains `2 g` and `2 g + 1` at the digits `v / 16` and
`v mod 16`, then the encoding and the product. -/
def spGroup (g v : ℕ) : List (Cmd LName) :=
  spChain (2 * g) v (v / 16) ++ spChain (2 * g + 1) v (v % 16) ++
    [.eq (.v (.encd g)) (spEncTerm g v), .eq (.v (.prod g)) (spProdTerm g v)]

/-- The groups' range checks. -/
def spRanges : List (Cmd LName) :=
  unroll 0 18 fun g => [.range (.v (.grp g)) (.v (.rc g 0)) (.v (.rc g 1)) (.v (.rc g 2)) (.const bound256W)]

/-- The groups' dispatches, then the encoding's cells and the digit sum pinned. -/
def spGroups : List (Cmd LName) :=
  unroll 0 18 (fun g => [.match_ (.v (.grp g)) ((List.range 256).map (spGroup g))]) ++
  [.eq (.v (.enc 0)) (.v (.encd 15)), .eq (.v (.enc 1)) (.v (.encd 17)),
    .eq (.v (.prod 17)) (.const spTargetW)]

/-- State cell `j`. -/
abbrev spS (j : ℕ) : Tm LName := .v (.state j)

/-- Block `b`'s state cells, `13` from `13 b`. -/
def spStateRun (b : ℕ) : List (Tm LName) := (List.range 13).map fun j => spS (13 * b + j)

/-- The key's last block: the stream's last cell and the padding over the state of the block before,
its cells as they are where the block's own are zero; it writes the key's slot. -/
def spKeyLast : Cmd LName :=
  let a0 := 13 * (spBlocks - 2)
  .keccak ([.add (spSt (spStreamCells - 1)) (spS a0)] ++ (List.range 7).map (fun j => spS (a0 + 1 + j)) ++
      [.add (kn (2 ^ 63)) (spS (a0 + 8))] ++ (List.range 4).map (fun j => spS (a0 + 9 + j)))
    [.v (.key 0), .v (.key 1)] 0 (.ofBits { w0 := true, w1 := true, trunc := true })

/-- **The key's blocks**: the first over the QP cells, the key's address and the stream's first six
cells; block `b < 5` over the stream's nine cells from `(17 b + 1) / 2 - 3` XORed into the state's
rate, its capacity the state's; the last (`spKeyLast`). -/
def spKey : List (Cmd LName) :=
  .keccak ([.v (.c 0), .v (.c 1), .add (.v .kc) (kn spPkType), spSt 0, spSt 1, spSt 2, spSt 3, spSt 4,
      spSt 5] ++ capZero) (spStateRun 0) 0 (.ofBits { odd := true, kp := true, st := true }) ::
  (List.range' 1 (spBlocks - 2)).map (fun b =>
    let m := (17 * b + 1) / 2 - 3
    let a0 := 13 * (b - 1)
    .keccak ((List.range 9).map (fun j => .add (spSt (m + j)) (spS (a0 + j))) ++
        (List.range 4).map (fun j => spS (a0 + 9 + j))) (spStateRun b) 0
      (.ofBits { odd := b % 2 == 0, st := true, outOdd := b % 2 == 1 })) ++ [spKeyLast]

/-- The names the function's parameters are. -/
def spLayerParams : List LName := [.c 0, .c 1, .kc, .m 0, .m 1]

/-- **`sp_layer(c0, c1, kc, m0, m1)`'s reference function**: the encoding, the stream's last lane in
`K`, the groups' range checks and dispatches, the key's blocks; it returns the key's slot. -/
def spLayerRef : Func LName where
  params := spLayerParams
  body := spEncCmd :: .inK (.v .lane) (.v .lane) :: spRanges ++ spGroups ++ spKey
  rets := [.v (.key 0), .v (.key 1)]

/-- `sp_layer`'s relation, for the call command. -/
def spLayerR (rd : Reader) (args rets : List E) : Prop := Func.Sem rd spLayerRef args rets

end
end LeanVM.Guest.B1.Sig
