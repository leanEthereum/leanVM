module

public import Spec.Field
public import Spec.Verifier.Transcript

/-!
# LeanDA

LeanDA (`LeanDa`: the code, the commitment, the membership test, the deployed algorithms) and its
relation (`relationWith`). What it guarantees in the random-permutation model, its commitment
complete and position binding and its membership test sound, is `Security/LeanDa.lean`'s.
-/
@[expose] public section

/-! ## LeanDA's fields -/

namespace LeanDa

export LeanVM.Parameters (K E K.ofBits K.ofLane K.lane)
open LeanVM.Parameters (K.toBytes ofK)
open LeanVM.Semantics (KeccakState)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.KeccakHash (keccak256With digestBytes)
open LeanVM.Protocol.Compile (squeeze seedInput climb)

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
  limb. Its codeword is that polynomial's evaluations on all `2^14` points, by Lagrange's formula
  (`encodeRow`): the inverse additive NTT interpolates, the forward one evaluates, so the payload
  is the codeword's first half. The points and the novel basis lie in `K`, so both transforms act
  on the symbols' two limbs apart. The transforms compute these maps (Annex D, Proposition
  prop:ntt); they are not defined here.
* **Cells**. A codeword is `128` cells of `128` symbols; cell `j` of row `i` is at position
  `128 i + j`, the positions of the erasure code commitment.
* **The commitment**. The rows are padded to `maxRows` with zero codewords. A cell's digest is
  the hash of its symbols' bytes, each symbol its two limbs' little-endian bytes, `y^0` first. Each
  padded row, a blob, has the Merkle root of its `128` cell digests (`blobRootWith`), a padding
  row's that of the zero codeword. A tree hashes neighbours in pairs, level by level. The
  commitment hashes the root of the tree over the padded rows' blob roots with the row count, a
  32-byte little-endian word (`commitCellsWith`, `countDigest`).
* **Openings.** A cell is opened by its authentication path in its blob's tree, then its blob
  root's in the tree over the blob roots: the path of leaf `128 i + j` in the one tree of depth
  `7 + logMaxRows` that the two make (`openCellWith`), checked by `verifyCellWith`, which climbs
  it and then hashes in the row count.
* **Membership** (the guest program's `da_vector`). The root's challenge `z ∈ E`
  (`membershipChallengeWith`) gives the dual codeword `L(x) = ∏_j (1 + z^(2^j) Ŵ_j(x))`
  on the domain (Annex D, eq. dual-product, at the challenges `z^(2^j)`), with
  `Ŵ_j = W_j / W_j(e_j)` the normalized subspace polynomial of the span of `e_0 … e_(j-1)`,
  `W_j(x) = ∏_u (x + u)` over that span. A matrix passes when every row, its symbols as words of
  `E`, is orthogonal to `L` (the guest program's `da_verify`).

The row count `r` is a parameter: the deployed algorithms take `1 ≤ r ≤ maxRows`; position binding
holds for every `r`, completeness for `r ≤ maxRows`, the membership test's soundness for
`r ≤ maxRows`. The algorithms take a permutation `π` of the Keccak state as a parameter and hash
with Keccak-256 over it (`keccak256With`, the hash `H` below): the deployed `π` is Keccak-f[1600],
the hash Keccak-256; in the end statements `π` is the random permutation. A digest is leanVM's
(`Digest256`, four 64-bit words), hashed and climbed as its 32 little-endian bytes (`digestBytes`).
-/

/-! ### Shapes -/

/-- Payload symbols per row, as a logarithm. -/
abbrev logK : Nat := 13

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

/-- The sum, limb by limb. -/
instance : Add Symbol := ⟨fun a b ↦ ⟨a.lo + b.lo, a.hi + b.hi⟩⟩

/-- The product by a scalar `w` of `K`, limb by limb. -/
def Symbol.smul (w : K) (a : Symbol) : Symbol := ⟨w * a.lo, w * a.hi⟩

/-- The memory word of a symbol, `lo + hi·y`. -/
def Symbol.toE (a : Symbol) : E := ⟨a.lo, a.hi, 0⟩

/-- The sixteen bytes of a symbol: its two limbs' little-endian bytes, `lo` first. -/
def Symbol.toBytes (a : Symbol) : List UInt8 := K.toBytes a.lo ++ K.toBytes a.hi

/-- A row's payload. -/
abbrev Payload := Fin (2 ^ logK) → Symbol

/-- A codeword, in domain order. -/
abbrev Row := Fin (2 ^ logM) → Symbol

/-- A sampling cell. -/
abbrev Cell := Fin cellSymbols → Symbol

/-! ### The code -/

/-- The Lagrange basis polynomial `ℓ_a` of the payload points `x_a' = point a'`, `a' < 2^13`, at
`x`: `ℓ_a(x) = ∏_(a' ≠ a) (x + x_a') / (x_a + x_a')` (`x - y = x + y` in characteristic two). It
is one at `x_a` and zero at the other payload points. -/
def lagrangeBasis (a : Fin (2 ^ logK)) (x : K) : K :=
  (List.ofFn fun a' : Fin (2 ^ logK) ↦
    if a' = a then 1 else (x + point a') * (point a + point a')⁻¹).prod

/-- **The systematic encoding of a payload** (`doc/leanvm/body/10-ethereum.tex` §sec:da-commit):
the values on all `2^14` points of the polynomial of degree below `2^13` that takes the payload's
values on the points `0 … 2^13 - 1`, limb by limb, by Lagrange's formula: `Σ_a ℓ_a(x_b) · p(a)` at
point `b`, the weights `ℓ_a(x_b)` in `K`. -/
def encodeRow (p : Payload) : Row := fun b ↦
  (List.ofFn fun a : Fin (2 ^ logK) ↦ Symbol.smul (lagrangeBasis a (point b)) (p a)).sum

def rowCell (row : Row) (j : Fin cellsPerRow) : Cell :=
  fun s ↦ row ⟨cellSymbols * j + s, by cell_omega⟩

def cellPosition {r : Nat} (i : Fin r) (j : Fin cellsPerRow) : Fin (r * cellsPerRow) :=
  ⟨cellsPerRow * i + j, by cell_omega⟩

def positionRow {r : Nat} (p : Fin (r * cellsPerRow)) : Fin r :=
  ⟨p / cellsPerRow, by cell_omega⟩

def positionCell {r : Nat} (p : Fin (r * cellsPerRow)) : Fin cellsPerRow :=
  ⟨p % cellsPerRow, by cell_omega⟩

def encodeMatrix {r : Nat} (message : Fin r → Payload) : Fin (r * cellsPerRow) → Cell :=
  fun p ↦ rowCell (encodeRow (message (positionRow p))) (positionCell p)

def matrixRow {r : Nat} (cells : Fin (r * cellsPerRow) → Cell) (i : Fin r) : Row :=
  fun b ↦ cells (cellPosition i ⟨b / cellSymbols, by cell_omega⟩)
    ⟨b % cellSymbols, by cell_omega⟩

/-- The cells of the matrix whose rows are `rows`, codewords as lists of symbols: cell `j` of row
`i` at position `128 i + j`, a symbol a row lacks `0`. -/
def cellsOfRows (rows : List (List Symbol)) : Fin (rows.length * cellsPerRow) → Cell :=
  fun p s ↦ (rows.getD (p / cellsPerRow) []).getD (cellSymbols * (p % cellsPerRow) + s) 0

/-! ### The commitment

The commitment, the openings and their check, and the membership challenge over a permutation `π`
in any monad, the hash Keccak-256 over `π`: the games' oracles, or over `Id` the deployed
algorithms (`commitCells`, `openCell`). -/

/-- A cell's bytes: its symbols' sixteen bytes in order (`Symbol.toBytes`). -/
def cellBytes (cell : Cell) : List UInt8 := (List.ofFn cell).flatMap Symbol.toBytes

/-- The row count as the commitment hashes it: a 32-byte little-endian word, as the digest of those
bytes. -/
def countDigest (r : Nat) : Digest256 :=
  Vector.ofFn fun i : Fin 4 ↦ UInt64.ofNat (r / 2 ^ (64 * (i : Nat)))

/-- Cell `j` of row `i` of the matrix padded to `maxRows` rows: zero below the `r` rows. -/
def paddedCell {r : Nat} (cells : Fin (r * cellsPerRow) → Cell) (i j : Nat) : Cell :=
  if h : i < r ∧ j < cellsPerRow then cells (cellPosition ⟨i, h.1⟩ ⟨j, h.2⟩) else fun _ ↦ 0

def sibling (index : Nat) : Nat := if index % 2 = 0 then index + 1 else index - 1

/-- The opening of a cell: its path in its blob's tree, then its blob root's in the tree over the
blob roots. -/
structure CellOpening where
  /-- The siblings from the cell's leaf up to the commitment, `7 + logMaxRows` of them. -/
  path : List Digest256
deriving Inhabited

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

/-- The authentication path of leaf `index`, siblings from the bottom. -/
def merklePathWith : Nat → (Nat → m Digest256) → Nat → m (List Digest256)
  | 0, _, _ => pure []
  | d + 1, nodeAt, index => do
    let s ← nodeAt (sibling index)
    let rest ← merklePathWith d (merkleLevelUpWith π nodeAt) (index / 2)
    pure (s :: rest)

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

def openCellWith {r : Nat} (cells : Fin (r * cellsPerRow) → Cell) (p : Fin (r * cellsPerRow)) :
    m CellOpening := do
  let low ← merklePathWith π 7 (cellLeavesWith π cells (positionRow p)) (positionCell p)
  let high ← merklePathWith π logMaxRows (blobRootWith π cells) (positionRow p)
  pure ⟨low ++ high⟩

/-- **Verification of a cell opening**: a path of `7 + logMaxRows` siblings, then the row count's
word, climbs (`climb`, the verifier's Merkle climb) from the cell's digest, at index `128 i + j`
(the position: `j` in its blob's tree, then `i` in the tree over the blob roots), to the
commitment. For `r ≤ maxRows` rows the last step is at index `0`, the hash of the tree's root with
the row count. The deployed verifier also refuses `r > maxRows` rows. -/
def verifyCellWith (r : Nat) (commitment : Digest256) (position : Fin (r * cellsPerRow))
    (cell : Cell) (opening : CellOpening) : m Bool := do
  let d ← keccak256With π (cellBytes cell)
  let root ← climb π d position (opening.path ++ [countDigest r])
  pure (decide (opening.path.length = 7 + logMaxRows) && decide (root = commitment))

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

def openCell (π : KeccakState → KeccakState) {r : Nat} (cells : Fin (r * cellsPerRow) → Cell)
    (p : Fin (r * cellsPerRow)) : CellOpening :=
  Id.run (openCellWith (fun x ↦ pure (π x)) cells p)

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

def membershipCheck {r : Nat} (z : E) (cells : Fin (r * cellsPerRow) → Cell) : Bool :=
  decide (∀ i : Fin r, innerProduct (dualCodewordAt z) (matrixRow cells i) = 0)

/-! ## The relation: a matrix commits to a root and passes the root's membership test -/

/-- **LeanDA's relation**, over a permutation `π` in any monad: the cells commit to the root and
pass the membership test on the root's challenge (`membershipChallengeWith`), the hash
Keccak-256 over `π`. In the games `π` is the model's (`Rpm.queryPermutation`). -/
def relationWith {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)
    {r : Nat} (root : Digest256) (cells : Fin (r * cellsPerRow) → Cell) : m Bool := do
  let z ← membershipChallengeWith π root
  let d ← commitCellsWith π cells
  pure (decide (d = root) && membershipCheck z cells)

end LeanDa

end
