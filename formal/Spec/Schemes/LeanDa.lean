module

public import Spec.Field
public import Spec.Verifier.Transcript

/-!
# LeanDA

LeanDA (`LeanDa`) as leanVM's statements read it: a matrix's cells, their commitment, the membership
challenge and the membership test.
-/
@[expose] public section

/-! ## LeanDA's fields -/

namespace LeanDa

export LeanVM.Parameters (K E K.ofBits K.ofLane K.lane)
open LeanVM.Parameters (K.toBytes ofK)
open LeanVM.Semantics (KeccakState)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.KeccakHash (keccak256With digestBytes)
open LeanVM.Protocol.Compile (squeeze seedInput)

/-- The point of index `b` of an additive domain: `Σ_c b_c e_c` with `e_c = x^c`, the basis of
Annex D (`doc/leanvm/body/d-novel-basis.tex`). -/
def point (b : Nat) : K := K.ofBits b

/-!
## LeanDA

The erasure code commitment specified in `doc/leanvm/body/10-ethereum.tex` §sec:leanda, for a
matrix of `r` rows.

* **The code**. A symbol is a 128-bit word, two limbs of `K`: the memory word `lo + hi·y` whose
  limb `2` is zero (`Symbol`). A row's payload is `2^13` symbols, the evaluations on the domain
  points `0 … 2^13 - 1` (in `K`) of the polynomial of degree below `2^13` they determine, limb by
  limb; its codeword (`Row`) is that polynomial's evaluations on all `2^14` points, so the payload
  is the codeword's first half. The encoding (Annex D's additive NTTs) is not defined here: the
  statements read a matrix's rows as given.
* **Cells**. A codeword is `128` cells of `128` symbols; cell `j` of row `i` is at position
  `128 i + j`, the positions of the erasure code commitment.
* **The commitment**. The rows are padded to `maxRows` with zero codewords. A cell's digest is
  the hash of its symbols' bytes, each symbol its two limbs' little-endian bytes, `y^0` first. Each
  padded row, a blob, has the Merkle root of its `128` cell digests (`blobRootWith`), a padding
  row's that of the zero codeword. A tree hashes neighbours in pairs, level by level. The
  commitment hashes the root of the tree over the padded rows' blob roots with the row count, a
  32-byte little-endian word (`commitCellsWith`, `countDigest`).
* **Membership** (the guest program's `da_vector`). The root's challenge `z ∈ E`
  (`membershipChallengeWith`) gives the dual codeword `L(x) = ∏_j (1 + z^(2^j) Ŵ_j(x))`
  on the domain (Annex D, eq. dual-product, at the challenges `z^(2^j)`), with
  `Ŵ_j = W_j / W_j(e_j)` the normalized subspace polynomial of the span of `e_0 … e_(j-1)`,
  `W_j(x) = ∏_u (x + u)` over that span. A matrix passes when every row, its symbols as words of
  `E`, is orthogonal to `L` (the guest program's `da_verify`).

The row count `r` is a parameter: the deployed algorithms take `1 ≤ r ≤ maxRows`. The algorithms
take a permutation `π` of the Keccak state as a parameter and hash with Keccak-256 over it
(`keccak256With`, the hash `H` below): the deployed `π` is Keccak-f[1600], the hash Keccak-256. A
digest is leanVM's (`Digest256`, four 64-bit words), hashed as its 32 little-endian
bytes (`digestBytes`).
-/

/-! ### Shapes -/

/-- Codeword symbols per row, as a logarithm: rate one half. -/
abbrev logM : Nat := 14

abbrev cellSymbols : Nat := 128

abbrev cellsPerRow : Nat := 128

/-- The log of the most rows a commitment holds. -/
def logMaxRows : Nat := 5

def maxRows : Nat := 2 ^ logMaxRows

local macro "cell_omega" : tactic =>
  `(tactic| (dsimp only [cellSymbols, cellsPerRow, logM] at *; omega))

/-- A symbol: a 128-bit word whose low and high halves are the limbs `lo`, `hi` of the memory word
`lo + hi·y` (`Symbol.toE`), its limb `2` zero. -/
structure Symbol where
  lo : K
  hi : K
  deriving DecidableEq, Inhabited

instance : Zero Symbol := ⟨⟨0, 0⟩⟩

/-- The memory word of a symbol, `lo + hi·y`. -/
def Symbol.toE (a : Symbol) : E := ⟨a.lo, a.hi, 0⟩

/-- The sixteen bytes of a symbol: its two limbs' little-endian bytes, `lo` first. -/
def Symbol.toBytes (a : Symbol) : List UInt8 := K.toBytes a.lo ++ K.toBytes a.hi

/-- A codeword, in domain order. -/
abbrev Row := Fin (2 ^ logM) → Symbol

/-- A sampling cell. -/
abbrev Cell := Fin cellSymbols → Symbol

def cellPosition {r : Nat} (i : Fin r) (j : Fin cellsPerRow) : Fin (r * cellsPerRow) :=
  ⟨cellsPerRow * i + j, by cell_omega⟩

/-- The cells of the matrix whose rows are `rows`, codewords as lists of symbols: cell `j` of row
`i` at position `128 i + j`, a symbol a row lacks `0`. -/
def cellsOfRows (rows : List (List Symbol)) : Fin (rows.length * cellsPerRow) → Cell :=
  fun p s ↦ (rows.getD (p / cellsPerRow) []).getD (cellSymbols * (p % cellsPerRow) + s) 0

/-! ### The commitment

The commitment and the membership challenge over a permutation `π` in any monad, the hash
Keccak-256 over `π`, or over `Id` the deployed algorithm (`commitCells`). -/

/-- A cell's bytes: its symbols' sixteen bytes in order (`Symbol.toBytes`). -/
def cellBytes (cell : Cell) : List UInt8 := (List.ofFn cell).flatMap Symbol.toBytes

/-- The row count as the commitment hashes it: a 32-byte little-endian word, as the digest of those
bytes. -/
def countDigest (r : Nat) : Digest256 :=
  Vector.ofFn fun i : Fin 4 ↦ UInt64.ofNat (r / 2 ^ (64 * (i : Nat)))

/-- Cell `j` of row `i` of the matrix padded to `maxRows` rows: zero below the `r` rows. -/
def paddedCell {r : Nat} (cells : Fin (r * cellsPerRow) → Cell) (i j : Nat) : Cell :=
  if h : i < r ∧ j < cellsPerRow then cells (cellPosition ⟨i, h.1⟩ ⟨j, h.2⟩) else fun _ ↦ 0

/-- The label of the membership challenge's transcript. -/
def membershipLabel : List UInt8 := "leanDA/rs-membership/v1".toUTF8.toList

section Monadic

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

def merkleLevelUpWith (nodeAt : Nat → m Digest256) (i : Nat) : m Digest256 := do
  let a ← nodeAt (2 * i)
  let b ← nodeAt (2 * i + 1)
  keccak256With π (digestBytes a ++ digestBytes b)

/-- The root of the Merkle tree over the leaves `nodeAt 0 … nodeAt (2^d - 1)`. -/
def merkleRootWith : Nat → (Nat → m Digest256) → m Digest256
  | 0, nodeAt => nodeAt 0
  | d + 1, nodeAt => merkleRootWith d (merkleLevelUpWith π nodeAt)

/-- The leaves of padded row `i`'s tree: its `128` cell digests, `e_{i,j} = H(W_{i,j})`. -/
def cellLeavesWith {r : Nat} (cells : Fin (r * cellsPerRow) → Cell) (i j : Nat) : m Digest256 :=
  keccak256With π (cellBytes (paddedCell cells i j))

/-- **The blob root of padded row `i`**: the Merkle root of its cell digests (for a padding row,
those of the zero codeword). -/
def blobRootWith {r : Nat} (cells : Fin (r * cellsPerRow) → Cell) (i : Nat) : m Digest256 :=
  merkleRootWith π 7 (cellLeavesWith π cells i)

def commitCellsWith {r : Nat} (cells : Fin (r * cellsPerRow) → Cell) : m Digest256 := do
  let tree ← merkleRootWith π logMaxRows (blobRootWith π cells)
  keccak256With π (digestBytes tree ++ digestBytes (countDigest r))

/-! ### The membership challenge

The root's challenge is drawn by leanVM's transcript: its duplex sponge (`Verifier/Transcript.lean`:
`seedInput`, `squeeze`) over the permutation `π`, Keccak-f[1600] in the deployed verifier, seeded
with the label's hash as its IV and the root as its public input, then squeezed once. -/

def membershipChallengeWith (root : Digest256) : m E := do
  let iv ← keccak256With π membershipLabel
  let state ← π (seedInput iv root)
  let (z, _) ← squeeze π ⟨state, [], none⟩
  pure z

end Monadic

def commitCells (π : KeccakState → KeccakState) {r : Nat} (cells : Fin (r * cellsPerRow) → Cell) :
    Digest256 :=
  Id.run (commitCellsWith (fun x ↦ pure (π x)) cells)

/-! ### Membership (the guest program's `da_vector`) -/

/-- The subspace polynomial `W_i` at `x`: `W_i(x) = ∏_(u ∈ S_i) (x + u)`, `S_i` the span of
`e_0 … e_(i-1)`, whose elements are the points `0 … 2^i - 1` (Annex D §sec:ntt-subspaces). -/
def subspacePolynomial (i : Fin 13) (x : K) : K :=
  (List.ofFn fun v : Fin (2 ^ (i : Nat)) ↦ x + point v).prod

/-- The normalized subspace polynomial `Ŵ_j = W_j / W_j(e_j)` at `x`, `e_j = point (2^j)`
(Annex D §sec:ntt-subspaces): it vanishes on the span of `e_0 … e_(j-1)` and is one at `e_j`. -/
def normalizedSubspacePolynomial (j : Fin 13) (x : K) : K :=
  subspacePolynomial j x * (subspacePolynomial j (point (2 ^ (j : Nat))))⁻¹

/-- **The dual codeword of the challenge `z`** (the guest program's `da_vector`):
`L(x) = ∏_j (1 + z^(2^j) Ŵ_j(x))` on the domain (Annex D, eq. dual-product). -/
def dualCodewordAt (z : E) (b : Fin (2 ^ logM)) : E :=
  (List.ofFn fun j : Fin 13 ↦
    1 + z ^ 2 ^ (j : Nat) * ofK (normalizedSubspacePolynomial j (point b))).prod

/-- The inner product of the dual codeword with a row, its symbols as words of `E`:
`Σ_x L(x) row(x)` (the guest program's `da_verify`). -/
def innerProduct (L : Fin (2 ^ logM) → E) (row : Row) : E :=
  (List.ofFn fun b ↦ L b * (row b).toE).sum

end LeanDa

end
