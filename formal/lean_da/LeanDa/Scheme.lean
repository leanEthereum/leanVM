module

public import CompPoly.Fields.Binary.AdditiveNTT.NovelPolynomialBasis
public import VCVio.OracleComp.Constructions.SampleableType
public import Mathlib.Algebra.Algebra.ZMod
public import Statement.LeanDa
public import Common.FieldLaws
public import LeanDa.WithHash

/-!
# Scheme

In parts:

* The fields `K = GF(2^64)` and `E = GF(2^192)`
* LeanDA
-/

section

/-!
## The fields `K = GF(2^64)` and `E = GF(2^192)`

The statement's fields (`formal/Statement/Field.lean`): `K`, a 64-bit word whose bit `i` is the
coefficient of `x^i` in `GF(2)[x]/(x^64 + x^4 + x^3 + x + 1)`
(`crates/primitives/src/field/gf2_64.rs`, `F64`), and `E = K[y]/(y^3 + y + 1)` (`F192`, limbs
`c0 + c1·y + c2·y^2`). `Common.FieldLaws` makes them Mathlib fields, `K` through CompPoly's `BF64`
and `E` on its limbs, the modulus of `E` irreducible over `K` (`BF64.ext3Poly_irreducible`,
`Common.FieldModulus`).

The domain of the Reed-Solomon code is spanned over `GF(2)` by `e_c = x^c`
(`doc/leanvm/body/d-novel-basis.tex`, the basis of Annex D), so its point of index `b` is the
element whose bits are `b` (`point`). The novel basis of CompPoly's `AdditiveNTT` is built on
the first sixteen of them (`basis`).

Part of `lean_da`, which instantiates Benedikt Wagner's framework for erasure code commitments
(`PqDas`, ported from https://github.com/b-wagn/fv-pq-da) with LeanDA.
-/

namespace LeanDa

@[expose] public section

instance : Fact (Nat.Prime (ringChar (ZMod 2))) := ⟨by rw [ZMod.ringChar_zmod_n]; exact Nat.prime_two⟩

instance : Fact (Fintype.card (ZMod 2) = 2) := ⟨ZMod.card 2⟩

/-- `K` is a `GF(2)`-algebra, being of characteristic two. -/
instance : Algebra (ZMod 2) K := ZMod.algebra K 2

/-- The embedding `K ↪ E` as the `y^0` limb, a ring map (`ofK`). -/
abbrev ι : K →+* E := algebraMap K E

/-- A symbol as its two limbs. -/
def Symbol.equivProd : Symbol ≃ K × K where
  toFun a := (a.lo, a.hi)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Finite Symbol := Finite.of_equiv (K × K) Symbol.equivProd.symm

/-- A proof-only enumeration of the symbols. -/
noncomputable instance : Fintype Symbol := Fintype.ofFinite Symbol

/-- `e_c = x^c` for `c < 16`, the start of the basis of Annex D. -/
def basis (c : Fin 16) : K := K.ofBits (2 ^ (c : ℕ))

end

end LeanDa

end

section

/-!
## LeanDA

The erasure code commitment of `crates/lean_da`,
specified in `doc/leanvm/body/10-ethereum.tex`
§sec:leanda, for a matrix of `r` rows.

* **The code** (`encode.rs`). A symbol is a 128-bit word, two limbs of `K` (`Symbol`), the memory
  word `lo + hi·y` (`Symbol.toE`). A row's payload is `2^13` symbols, the evaluations on the
  domain points `0 … 2^13 - 1` (in `K`) of the polynomial of degree below `2^13` they determine,
  limb by limb. Its codeword is that polynomial's evaluations on all `2^14` points (`encodeRow`):
  the inverse additive NTT interpolates, the forward one evaluates, each on both limbs, so the
  payload is the codeword's first half. The transforms compute these maps (Annex D, Proposition
  prop:ntt); they are not transcribed here.
* **Cells** (`lib.rs`). A codeword is `128` cells of `128` symbols, cell `j` its symbols
  `128 j … 128 j + 127`. A matrix of `r` codewords has `128 r` cells, cell `j` of row `i` at
  position `128 i + j`: the positions of the erasure code commitment are the cells sampling
  opens.
* **The commitment** (`commit.rs`). The rows are padded to `maxRows` with zero
  codewords. A cell's digest is the hash of its symbols' little-endian bytes. Each padded row, a
  blob, has the Merkle root of its `128` cell digests (`blob_merkle_nodes`), and the commitment hashes
  the Merkle root of the padded rows' blob roots with the row count (`BlobMatrix::commitment`,
  `mix_in_count`); a padding row's blob root is the zero codeword's (`root_of_padding_blob`). A tree
  hashes neighbours in pairs, level by level (`fill_levels`).
* **Openings.** A cell is opened by its path in its blob's tree, then its blob root's in the tree
  over the blob roots: the path of leaf `128 i + j` in the one tree of depth `7 + logMaxRows` the
  two make (`BlobMatrix::merkle_path_for_cell`), checked by `verify_cell`, which hashes the row count
  in last.
* **Membership** (`verifier/src/da.rs`, the guest program's `da_vector`). One challenge `z ∈ E` gives
  the dual codeword `L(x) = ∏_j (1 + z^(2^j) Ŵ_j(x))` on the domain (Annex D, eq. dual-product,
  at the challenges `z^(2^j)`), with `Ŵ_j` the normalized subspace polynomial of the span of
  `e_0 … e_(j-1)`. A matrix passes when every row, its symbols as words of `E`, is orthogonal to
  `L` (the guest program's `da_verify`). The challenge is drawn
  from the root by leanVM's transcript (`membership_challenge`, `verifier/src/da.rs`), its
  sponge over Keccak-f[1600] seeded with the label's hash and the root, squeezed once; the
  security game models it as one random oracle on the root.
* **The deployed algorithms** (`commit.rs`, `vhat` in `aggregation`'s `placeholders.rs`,
  `verifier/src/da.rs`, `verifier/src/transcript.rs`). The crate's computations,
  transcribed computably on lists, for `lean_vm` to state the aggregation node's DA claim with:
  `commitCodewords`, the tree of blob trees level by level, which is `commitCells` of the matrix
  (`commitCodewords_eq_commitCells`, `LeanDa.Commitment`); the challenge's sponge
  (`membershipChallengeMWithHash`, `LeanDa.WithHash`); the table of the subspace polynomials at
  the basis (`subspaceRow`, the NTT's `twiddle`), which `LeanDa.Subspace` proves is `W_i`.

The row count `r` is a parameter. The crate takes `1 ≤ r ≤ maxRows` (`BlobMatrix::build` rejects any other
count with a `BlobCountError`, `commit.rs`, `lib.rs`);
the statements hold for `r ≤ maxRows`. So are the hash `H` and the sponge's permutation `P`: the
crate's are Keccak-256 (Ethereum's: rate `136` bytes, padding `0x01 ‖ 0^* ‖ 0x80`,
`verifier/src/hash.rs`) and the Keccak-f[1600] it is built on, which `lean_vm` supplies,
and the statements hold for every `H` and `P`.

Part of `lean_da`, which instantiates Benedikt Wagner's framework for erasure code commitments
(`PqDas`, ported from https://github.com/b-wagn/fv-pq-da) with LeanDA.
-/

open Polynomial

namespace LeanDa

@[expose] public section

/-! ## Membership (`verifier/src/da.rs`, the guest program's `da_vector`) -/

/-- The tensor `⊗_j (1, z_j)`: coefficient `u` is the product of the `z_j` over the bits of `u`;
at `z_j = z^(2^j)` it is `z^u`. -/
def tensor (z : Fin 13 → E) (u : Fin (2 ^ 13)) : E :=
  ∏ j : Fin 13, if (u : ℕ).testBit j then z j else 1

/-! ## The NTT's twiddles (`vhat` in `aggregation`'s `placeholders.rs`) -/

/-- Row `i` of the subspace evaluations before scaling: `s_i` at the basis elements `x^j`,
`j ≥ i` (`AdditiveNttF64::twiddle`, the stable prover's `pcs/src/ntt.rs`). -/
def subspaceRow : ℕ → List K
  | 0 => (List.range logM).map fun j ↦ K.ofBits (2 ^ j)
  | i + 1 =>
    let previous := subspaceRow i
    (previous.drop 1).map fun value ↦ value * (value + previous.headD 0)

end

end LeanDa

end
