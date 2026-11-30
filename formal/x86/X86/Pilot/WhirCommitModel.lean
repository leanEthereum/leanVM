module

public import X86.Pilot.F64Inv
public import X86.Pilot.TransformCacheModel
public import X86.Pilot.HashBytesModel

/-!
# `stable_pcs::whir::commit_words`: the model

`commit_words(message, row_words, leaf_words, log_domain, log_inv_rate, lane_major)`
(`crates/stable_prover/pcs/src/whir.rs`) with everything it inlines, as functions of the arguments (`Args`):

- `LeafHasher::new`: `zb` zero blocks of the leaf's prefix absorbed from the zero state (`hst`, `zero_prefix_state`),
  `image` bytes hashed per leaf (`img`);
- `AdditiveNttF64::standard(log_domain)`: `s` after the outer steps `< i` (`sSt`), row `i`'s word at column `j > i`
  (`rowW`), the twiddle as the subset sum of a row (`twP`, `twiddle`);
- `encode`: the codeword `written` from the message (`cw0`, row `r` of lane `t` at word `r rw + t`), then the layers
  `log_inv_rate..log_domain` on each block of layer `log_inv_rate` (`cwM`, by `TransformCache.tic`);
- the leaves: leaf `i` Keccak-256 from `hst` over `image - 8 rw` zeros and row `i`'s bytes (`leafSt`);
- `MerkleTree::from_leaves`: level `k + 1`'s node `t` Keccak-256 from the zero state over nodes `2 t`, `2 t + 1` of
  level `k` (`node`).
-/

namespace X86.Pilot.WhirCommit

open X86.Sym X86.Model.Keccak
open X86.Pilot.XmulXAt (mulF64)
open X86.Pilot.F64Inv (invM)
open X86.Pilot.HashBytesModel (digestL)

@[expose] public section

/-- The arguments as values: `row_words`, `leaf_words`, `log_domain`, `log_inv_rate`, the message's length in words
and its words, `lane_major`. -/
structure Args where
  rw : Nat
  lw : Nat
  ld : Nat
  lir : Nat
  ml : Nat
  msg : Nat → BitVec 64
  lm : Bool

namespace Args

variable (a : Args)

/-! ## `LeafHasher::new` -/

/-- Whole zero blocks in front of a leaf's row. -/
def zb : Nat := (8 * a.lw - 8 * a.rw) / 136
/-- The bytes a leaf hashes past them. -/
def img : Nat := 8 * a.lw - 136 * a.zb

/-- The zero state. -/
def zeroSt : KeccakState := Vector.replicate 25 0

/-- `zero_prefix_state(zb)`: `keccak_f` `n` times from the zero state. -/
def permN : Nat → KeccakState
  | 0 => zeroSt
  | n + 1 => keccakF1600 (permN n)

/-- The hasher's shared state. -/
def hst : KeccakState := permN a.zb

end Args

/-! ## `AdditiveNttF64::standard` -/

/-- `s` after the outer steps `< i` of `standard(dim)`: `s[j] = x^j` at first, step `i` multiplying every `s[j]`,
`i < j < dim`, by `s[j] + s[i]`. -/
def sSt (dim : Nat) : Nat → Nat → BitVec 64
  | 0 => fun j => if j < 63 then BitVec.ofNat 64 (2 ^ j) else 0
  | i + 1 => fun j => if i < j ∧ j < dim then mulF64 (sSt dim i j) (sSt dim i j ^^^ sSt dim i i) else sSt dim i j

/-- Row `i`'s word at column `j` (`i < j < dim`): `s[j] / s[i]` after the steps `< i`. -/
def rowW (dim i j : Nat) : BitVec 64 := mulF64 (sSt dim i j) (invM (sSt dim i i))

/-- Row `i`'s first word in `rows`: after `(dim - 1) + ... + (dim - i)` words. -/
def rowAt (dim i : Nat) : Nat := i * dim - i * (i + 1) / 2

/-- XOR of `f j`, `j < n`. -/
def xsum : Nat → (Nat → BitVec 64) → BitVec 64
  | 0, _ => 0
  | n + 1, f => xsum n f ^^^ f n

/-- `twiddle(L, x)`: row `dim - L - 1`'s words at the set bits `j < L` of `x`. -/
def twP (dim L : Nat) (x : BitVec 64) : BitVec 64 :=
  xsum L fun j => if x.getLsbD (j % 64) then rowW dim (dim - L - 1) (dim - L + j) else 0

namespace Args

variable (a : Args)

/-! ## `encode` -/

/-- The message's rows. -/
def mr : Nat := a.ml / a.rw
/-- The codeword's length in words. -/
def cwLen : Nat := a.ml * 2 ^ a.lir
/-- A block of layer `log_inv_rate`: `rw 2^(log_domain - log_inv_rate)` words. -/
def blk : Nat := a.rw * 2 ^ (a.ld - a.lir)

/-- `lane(t)` and the row stride. -/
def laneIx (t : Nat) : Nat := if a.lm then (a.rw - 1 - t) * a.mr else t
def stride : Nat := if a.lm then 1 else a.rw

/-- The codeword `written`: word `w` is lane `w % rw` at row `w / rw`, its message row taken modulo the rows. -/
def cw0 (w : Nat) : BitVec 64 := a.msg (a.laneIx (w % a.rw) + w / a.rw % a.mr * a.stride)

/-- **The codeword**: the layers from `log_inv_rate` on each block of that layer. -/
def cwM (i : Nat) : BitVec 64 :=
  TransformCache.tic (fun L x => twP a.ld L x) a.rw (a.ld - a.lir) a.lir (BitVec.ofNat 64 (i / a.blk))
    (fun j => a.cw0 (i / a.blk * a.blk + j)) (i % a.blk)

/-! ## The leaves and the tree -/

/-- A word's eight bytes, little-endian. -/
def wBytes (w : BitVec 64) : List UInt8 := (List.range 8).map (byteOf w)

/-- Row `i` of the codeword as bytes. -/
def rowBytes (i : Nat) : List UInt8 := ((List.range a.rw).map fun t => a.cwM (a.rw * i + t)).flatMap wBytes

/-- Leaf `i`'s state: Keccak-256 from `hst` over its image. -/
def leafSt (i : Nat) : KeccakState := digestL a.hst (List.replicate (a.img - 8 * a.rw) 0 ++ a.rowBytes i)

/-- A digest's 32 bytes: the state's first four lanes. -/
def dig (S : KeccakState) : List UInt8 := (List.range 4).flatMap fun j => wBytes (lane S j).toBitVec

/-- Node `t` of level `k`: the leaves, then each parent Keccak-256 from the zero state over its two children. -/
def node : Nat → Nat → KeccakState
  | 0, t => a.leafSt t
  | k + 1, t => digestL zeroSt (dig (node k (2 * t)) ++ dig (node k (2 * t + 1)))

/-- Word `j < 4` of node `t` of level `k`. -/
def nodeW (k t j : Nat) : BitVec 64 := (lane (a.node k t) j).toBitVec

end Args

end

end X86.Pilot.WhirCommit
