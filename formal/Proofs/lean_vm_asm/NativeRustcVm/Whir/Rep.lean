module

public import NativeRustcVm.Arrays.Read
public import NativeRustcVm.Transcript.Merkle
public import NativeVm.Model.Whir

/-!
# WHIR's working area in memory

The crate's `#[repr(C)]` structs of `whir.rs` (offsets: `offset_of!`) represent the model's values
(`NativeVm/Model/Whir.lean`):

| struct | bytes | fields | represents |
|---|---|---|---|
| `Level` | `24` | `fold` `0`, `log_inv_rate` `8`, `queries` `16` | `Whir.Level` (`LevelAt`) |
| `GluedClaimW` | `2576` | `lambda` `0`, `fold_start` `24`, `p: Buf<EW, 30>` `32`, `queries: Buf<u64, 226>` `760` | `GluedClaimW` (`GluedAt`) |
| `WhirStateW` | `13640` | `claim` `0`, `alphas: Buf<EW, 30>` `24`, `glued: Buf<GluedClaimW, 5>` `752` | `WhirStateW` (`WhirStateAt`) |
| `WhirW` | `35344` | `state` `0`, `queries: Buf<u64, 226>` `13640`, `merkle: MerkleW` `15456` | `WhirAt` |
| `Buf<(u64, u64), 31>` | `504` | `len` `0`, `items` `8` | `subspaceTable μ` (`PairsAt`) |
| `ScalesW = Buf<EW, 162>` | `3896` | `len` `0`, `items` `8` | the batching scales |

The entries past a buffer's count are unconstrained.

`lanesOf index row` is `whirLevels`' `lanesOf`: level `0`'s row reversed, a later level's triples.
-/

namespace NativeRustcVm.Whir

open NativeVm.Model LeanVM.Parameters
open NativeRustcVm.Transcript (off)

@[expose] public section

/-! ## Sizes -/

/-- `STACK_CAP`: the most fold rounds over the stack, a point on it. -/
def stackCap : Nat := 30
-- `QUERY_CAP`: a level's query positions, the openings' (`NativeRustcVm.Transcript.queryCap`).
export NativeRustcVm.Transcript (queryCap)
/-- `GLUED_CAP`: one pair of glued claims per non-final level. -/
def gluedCap : Nat := 5
/-- The maximum number of fold rounds per level (the initial fold). -/
def roundCap : Nat := 6
/-- `ROOT_CAP`: the roots of `subspaceRoots μ`, `μ ≤ 30`. -/
def rootCap : Nat := 31
/-- `LANE_CAP`: an opened row's lanes. -/
def laneCap : Nat := 64
/-- `FOLDED_CAP`: the final level's residual polynomial. -/
def foldedCap : Nat := 32
/-- `STACK_CLAIM_CAP`: the stack claims. -/
def stackClaimCap : Nat := 162

/-- `Level`'s bytes. -/
def levelBytes : Nat := 24
/-- `GluedClaimW`'s bytes. -/
def gluedBytes : Nat := 2576
/-- `WhirStateW`'s bytes. -/
def stateBytes : Nat := 13640
/-- `WhirW`'s bytes. -/
def whirBytes : Nat := 35344
/-- `Buf<u64, 226>`'s bytes. -/
def queryBufBytes : Nat := 8 + 8 * queryCap
/-- `Buf<(u64, u64), 31>`'s bytes. -/
def tableBytes : Nat := 8 + 16 * rootCap
/-- `Buf<u64, 31>`'s bytes. -/
def whatBytes : Nat := 8 + 8 * rootCap
/-- `ScalesW`'s bytes. -/
def scalesBytes : Nat := 8 + 24 * stackClaimCap
/-- `[EW; LANE_CAP]`'s bytes. -/
def lanesBytes : Nat := 24 * laneCap
/-- The residual polynomial buffer’s bytes. -/
def foldedBytes : Nat := 24 * foldedCap

/-- Offset of `WhirW.queries`. -/
def queriesOff : Nat := 13640
/-- Offset of `WhirW.merkle` (a `MerkleW`, `NativeRustcVm.Transcript.MerkleAt`). -/
def merkleOff : Nat := 15456
/-- Offset of `WhirStateW.alphas`. -/
def alphasOff : Nat := 24
/-- Offset of `WhirStateW.glued`. -/
def gluedOff : Nat := 752

theorem stateBytes_eq : stateBytes = gluedOff + 8 + gluedBytes * gluedCap := rfl
theorem merkleOff_eq : merkleOff = queriesOff + queryBufBytes := rfl
theorem whirBytes_eq : whirBytes = merkleOff + NativeRustcVm.Transcript.merkleBytes := rfl

/-! ## Values -/

/-- `whirLevels`' `lanesOf`: level `0`'s words reversed as `K` elements, a later level's triples of
words. -/
def lanesOf (index : Nat) (row : Array UInt64) : Array EW :=
  if index = 0 then row.reverse.map EW.ofK else extRow row

/-- The words of `(u64, u64)` pairs, end to end. -/
def pairWords (ps : List (UInt64 × UInt64)) : List UInt64 := ps.flatMap fun p ↦ [p.1, p.2]

/-- The `n` pairs `(u64, u64)` from `a`. -/
def pairsOf (d : Mem 64) (a : BitVec 64) (n : Nat) : List (UInt64 × UInt64) :=
  (List.range n).map fun i ↦ (wordOf d (off a (16 * i)), wordOf d (off a (16 * i + 8)))

/-! ## The structs -/

/-- **A level** at `p` (`Level`, 24 bytes): its fold, rate exponent and query count. -/
def LevelAt (d : Mem 64) (p : BitVec 64) (l : Whir.Level) : Prop :=
  l.fold < 2 ^ 64 ∧ l.logInvRate < 2 ^ 64 ∧ l.queries < 2 ^ 64 ∧
    WordsAt d p [l.fold.toUInt64, l.logInvRate.toUInt64, l.queries.toUInt64]

/-- The levels from `p` (a `&[Level]`). -/
def LevelsAt (d : Mem 64) (p : BitVec 64) (ls : List Whir.Level) : Prop :=
  ∀ i (h : i < ls.length), LevelAt d (off p (levelBytes * i)) ls[i]

/-- The pairs `(u64, u64)` from `p`, end to end. -/
def PairsAt (d : Mem 64) (p : BitVec 64) (ps : List (UInt64 × UInt64)) : Prop :=
  WordsAt d p (pairWords ps)

/-- A `Buf<(u64, u64), N>` at `p` holding `ps`. -/
def BufPairsAt (d : Mem 64) (p : BitVec 64) (N : Nat) (ps : List (UInt64 × UInt64)) : Prop :=
  ps.length ≤ N ∧ WordAt d p ps.length.toUInt64 ∧ PairsAt d (off p 8) ps

/-- A non-final level's glued claim: its batching scalar, suffix offset, point and queries. -/
def GluedAt (d : Mem 64) (p : BitVec 64) (g : GluedClaimW) : Prop :=
  EWAt d p g.lambda ∧ g.foldStart < 2 ^ 64 ∧ WordAt d (off p 24) g.foldStart.toUInt64 ∧
    BufEWAt d (off p 32) stackCap g.p.toList ∧ BufWordsAt d (off p 760) queryCap g.queries.toList

/-- **WHIR's state** at `p` (`WhirStateW`, 13640 bytes): the claim, the `α`s (a `Buf<EW, 30>`),
the glued claims (a `Buf<GluedClaimW, 5>`, claim `i` at byte `760 + 2576 i`). -/
structure WhirStateAt (d : Mem 64) (p : BitVec 64) (s : WhirStateW) : Prop where
  claim : EWAt d p s.claim
  alphas : BufEWAt d (off p alphasOff) stackCap s.alphas.toList
  glued_le : s.glued.size ≤ gluedCap
  glued_len : WordAt d (off p gluedOff) s.glued.size.toUInt64
  glued : ∀ i (h : i < s.glued.size), GluedAt d (off p (gluedOff + 8 + gluedBytes * i)) s.glued[i]

/-- WHIR's state in the working area; its query and Merkle scratch are not constrained. -/
abbrev WhirAt (d : Mem 64) (w : BitVec 64) (s : WhirStateW) : Prop := WhirStateAt d w s

end

end NativeRustcVm.Whir
