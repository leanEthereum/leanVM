module

public import Statement.Field
public import Statement.Verifier.Transcript
public import Statement.Probability

/-!
# LeanDA

LeanDA, and what it guarantees in the random-permutation model: its commitment is complete and
position binding, and its membership test is sound.

**Credit.** The notions these statements come from are Benedikt Wagner's framework for erasure
code commitments, https://github.com/b-wagn/fv-pq-da (his post:
https://ethresear.ch/t/formally-verified-security-for-pq-das-leanda/25746), under the Apache
License 2.0. Position binding is his vector commitment's. The membership test's soundness is his
committed soundness, the non-interactive game of his code-binding proof (the adversary outputs a
commitment and a vector, and wins if the vector is not a codeword, passes the code check on the
randomness derived from the commitment, and commits to it); the grind and the bound are LeanDA's.
Both are moved to the random-permutation model and proved in `lean_da`, on the definitions of his
that it keeps (`lean_da/PqDas/Defs.lean`, `lean_da/NOTICE`); his theorems and proofs are in his
repository. His code binding composes them with an argument of knowledge for the relation. It is
not stated here: the deployed argument is leanVM, whose relation is over the deployed
Keccak-f[1600], not `relationWith` over the model's permutation, so it cannot be that argument.

The file: LeanDA (`LeanDa`: the code, the commitment, the membership test, the deployed
algorithms), its relation (`relationWith`), the games in the random-permutation model (Keccak-256
and the membership challenge over `π`; no random oracle, no argument), and the end statements
(last section).
-/

@[expose] public section

/-! ## LeanDA's fields -/

namespace LeanDa

export LeanVM.Parameters (K E K.ofBits K.ofLane K.lane)
open LeanVM.Parameters (E.toBytes ofK)
open LeanVM.Semantics (KeccakState)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.KeccakHash (keccak256With digestBytes)
open LeanVM.Protocol.Compile (Sponge absorbNonce squeeze seedInput climb)

/-- The point of index `b` of an additive domain: `Σ_c b_c e_c` with `e_c = x^c`, the basis of
Annex D (`doc/leanvm/body/d-novel-basis.tex`). -/
def point (b : Nat) : K := K.ofBits b

/-!
## LeanDA

The erasure code commitment specified in `doc/leanvm/body/10-ethereum.tex` §sec:leanda, for a
matrix of `r` rows.

* **The code**. A row's payload is `2^13` symbols of `E`, the evaluations on the domain points
  `0 … 2^13 - 1` (in `K`) of the polynomial of `E[X]` of degree below `2^13` they determine. Its
  codeword is that polynomial's evaluations on all `2^14` points, by Lagrange's formula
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
  `W_j(x) = ∏_u (x + u)` over that span. A matrix passes when every row is orthogonal to `L` (the
  guest program's `da_verify`).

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

/-- Symbols per cell. -/
abbrev cellSymbols : Nat := 128

/-- Cells per codeword. -/
abbrev cellsPerRow : Nat := 128

/-- The log of the most rows a commitment holds. -/
def logMaxRows : Nat := 5

/-- The most rows a commitment holds, a power of two. -/
def maxRows : Nat := 2 ^ logMaxRows

/-- `omega` on the shapes' constants, unfolded. -/
local macro "cell_omega" : tactic =>
  `(tactic| (dsimp only [cellSymbols, cellsPerRow, logM] at *; omega))

/-- A row's payload: symbols of `E`, each a 128-bit word whose low and high halves are the limbs
`c0`, `c1` of `c0 + c1·y`. -/
abbrev Payload := Fin (2 ^ logK) → E

/-- A codeword, in domain order. -/
abbrev Row := Fin (2 ^ logM) → E

/-- A sampling cell. -/
abbrev Cell := Fin cellSymbols → E

/-! ### The code -/

/-- The Lagrange basis polynomial `ℓ_a` of the payload points `x_a' = point a'`, `a' < 2^13`, at
`x`: `ℓ_a(x) = ∏_(a' ≠ a) (x + x_a') / (x_a + x_a')` (`x - y = x + y` in characteristic two). It
is one at `x_a` and zero at the other payload points. -/
def lagrangeBasis (a : Fin (2 ^ logK)) (x : K) : K :=
  (List.ofFn fun a' : Fin (2 ^ logK) ↦
    if a' = a then 1 else (x + point a') * (point a + point a')⁻¹).prod

/-- **The systematic encoding of a payload** (`doc/leanvm/body/10-ethereum.tex` §sec:da-commit):
the values on all `2^14` points of the polynomial of `E[X]` of degree below `2^13` that takes the
payload's values on the points `0 … 2^13 - 1`, by Lagrange's formula: `Σ_a ℓ_a(x_b) · p(a)` at
point `b`, the weights `ℓ_a(x_b)` in `K` embedded in `E` (`ofK`). -/
def encodeRow (p : Payload) : Row := fun b ↦
  (List.ofFn fun a : Fin (2 ^ logK) ↦ ofK (lagrangeBasis a (point b)) * p a).sum

/-- Cell `j` of a codeword: its symbols `128 j … 128 j + 127`. -/
def rowCell (row : Row) (j : Fin cellsPerRow) : Cell :=
  fun s ↦ row ⟨cellSymbols * j + s, by cell_omega⟩

/-- The position of cell `j` of row `i`. -/
def cellPosition {r : Nat} (i : Fin r) (j : Fin cellsPerRow) : Fin (r * cellsPerRow) :=
  ⟨cellsPerRow * i + j, by cell_omega⟩

/-- The row of a position. -/
def positionRow {r : Nat} (p : Fin (r * cellsPerRow)) : Fin r :=
  ⟨p / cellsPerRow, by cell_omega⟩

/-- The cell of a position within its row. -/
def positionCell {r : Nat} (p : Fin (r * cellsPerRow)) : Fin cellsPerRow :=
  ⟨p % cellsPerRow, by cell_omega⟩

/-- The cells of a matrix of encoded payloads. -/
def encodeMatrix {r : Nat} (message : Fin r → Payload) :
    Fin (r * cellsPerRow) → Cell :=
  fun p ↦ rowCell (encodeRow (message (positionRow p))) (positionCell p)

/-- Row `i` of a matrix given by its cells. -/
def matrixRow {r : Nat} (cells : Fin (r * cellsPerRow) → Cell) (i : Fin r) : Row :=
  fun b ↦ cells (cellPosition i ⟨b / cellSymbols, by cell_omega⟩)
    ⟨b % cellSymbols, by cell_omega⟩

/-- The cells of the matrix whose rows are `rows`, codewords as lists of symbols: cell `j` of row
`i` at position `128 i + j`. -/
def cellsOfRows (rows : List (List E)) : Fin (rows.length * cellsPerRow) → Cell :=
  fun p s ↦ (rows.getD (p / cellsPerRow) []).getD (cellSymbols * (p % cellsPerRow) + s) 0

/-! ### The commitment

The commitment, the openings and their check, and the membership challenge over a permutation `π`
in any monad, the hash Keccak-256 over `π`: the games' oracles, or over `Id` the deployed
algorithms (`commitCells`, `openCell`). -/

/-- A cell's bytes: its symbols' sixteen bytes in order, each symbol its two limbs' little-endian
bytes, `y^0` first. -/
def cellBytes (cell : Cell) : List UInt8 := (List.ofFn cell).flatMap E.toBytes

/-- The row count as the commitment hashes it: a 32-byte little-endian word, as the digest of those
bytes. -/
def countDigest (r : Nat) : Digest256 := Vector.ofFn fun i : Fin 4 ↦ UInt64.ofNat (r / 2 ^ (64 * (i : Nat)))

/-- Cell `j` of row `i` of the matrix padded to `maxRows` rows: zero below the `r` rows. -/
def paddedCell {r : Nat} (cells : Fin (r * cellsPerRow) → Cell) (i j : Nat) : Cell :=
  if h : i < r ∧ j < cellsPerRow then cells (cellPosition ⟨i, h.1⟩ ⟨j, h.2⟩) else fun _ ↦ 0

/-- The other node of the pair of node `index`. -/
def sibling (index : Nat) : Nat := if index % 2 = 0 then index + 1 else index - 1

/-- The opening of a cell: its path in its blob's tree, then its blob root's in the tree over the
blob roots. -/
structure CellOpening where
  /-- The siblings from the cell's leaf up to the commitment, `7 + logMaxRows` of them. -/
  path : List Digest256
deriving Inhabited

/-- `leanDA/rs-membership/v1`, the label of the challenge's transcript. -/
def membershipLabel : List UInt8 := "leanDA/rs-membership/v1".toUTF8.toList

section Monadic

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- One level up a Merkle tree: node `i` hashes nodes `2i` and `2i + 1`, their 64 bytes. -/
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

/-- **The commitment to a matrix**: the Merkle root of the padded rows' blob roots, hashed with the
row count (`countDigest`). -/
def commitCellsWith {r : Nat} (cells : Fin (r * cellsPerRow) → Cell) : m Digest256 := do
  let tree ← merkleRootWith π logMaxRows (blobRootWith π cells)
  keccak256With π (digestBytes tree ++ digestBytes (countDigest r))

/-- The honest opening of a position: the cell's path in its blob's tree, then its blob root's in
the tree over the blob roots. -/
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
def verifyCellWith (r : Nat) (commitment : Digest256) (position : Fin (r * cellsPerRow)) (cell : Cell)
    (opening : CellOpening) : m Bool := do
  let d ← keccak256With π (cellBytes cell)
  let root ← climb π d position (opening.path ++ [countDigest r])
  pure (decide (opening.path.length = 7 + logMaxRows) && decide (root = commitment))

/-! ### The membership challenge

The root's challenge is drawn by leanVM's transcript: its duplex sponge (`Verifier/Transcript.lean`:
`Sponge`, `seedInput`, `absorbNonce`, `squeeze`) over the permutation `π`, Keccak-f[1600] in the
deployed verifier, seeded with the label's hash as its IV and the root as its public input, then a
grind whose nonce is not sent: the smallest valid one, which anyone deriving the challenge finds,
and the ground challenge it draws. -/

/-- The membership challenge's grind, `grindingBits (2^13 - 1)`: the grind for the membership
test's error `(2^13 - 1) / 2^128`. -/
def membershipGrindingBits : Nat := 10

/-- A nonce's proof of work is valid when its low `membershipGrindingBits` bits are zero. -/
def powValid (pow : UInt64) : Bool := pow.toNat % 2 ^ membershipGrindingBits = 0

/-- The nonces the search tries: the values of a 64-bit word, each in limb `0` (`eOfNat`). -/
def nonceCount : Nat := 2 ^ 64

section Search

variable (sponge : Sponge)

/-- **The nonce search** from `nonce`, `fuel` nonces left: absorb the nonce into a copy of the
seeded sponge and permute (`absorbNonce`); a valid proof of work stops the search with the ground
challenge (`squeeze`). Past the last nonce there is no challenge (`none`), where the deployed
verifier's search never ends. -/
def grindWith : Nat → Nat → m (Option E)
  | _, 0 => pure none
  | nonce, fuel + 1 => do
    let (pow, ground) ← absorbNonce π sponge (LeanVM.Protocol.Verifier.eOfNat nonce)
    if powValid pow then
      let (z, _) ← squeeze π ground
      pure (some z)
    else grindWith (nonce + 1) fuel

end Search

/-- **The challenge `z` of a root**, as this section draws it: the sponge seeded with the label's
hash and the root, then `grindWith` from nonce `0`. -/
def membershipChallengeWith (root : Digest256) : m (Option E) := do
  let iv ← keccak256With π membershipLabel
  let state ← π (seedInput iv root)
  grindWith π ⟨state, [], none⟩ 0 nonceCount

end Monadic

/-- **The commitment to a matrix** over a permutation `π` (`commitCellsWith` over `Id`). -/
def commitCells (π : KeccakState → KeccakState) {r : Nat} (cells : Fin (r * cellsPerRow) → Cell) :
    Digest256 :=
  Id.run (commitCellsWith (fun x ↦ pure (π x)) cells)

/-- The honest opening of a position over a permutation `π` (`openCellWith` over `Id`). -/
def openCell (π : KeccakState → KeccakState) {r : Nat} (cells : Fin (r * cellsPerRow) → Cell)
    (p : Fin (r * cellsPerRow)) : CellOpening :=
  Id.run (openCellWith (fun x ↦ pure (π x)) cells p)

/-! ### Membership (the guest program's `da_vector`) -/

/-- The subspace polynomial `W_i` at `x`: `W_i(x) = ∏_(u ∈ S_i) (x + u)`, `S_i` the span of
`e_0 … e_(i-1)`, whose elements are the points `0 … 2^i - 1` (Annex D §sec:ntt-subspaces). -/
def subspacePolynomial (i : Nat) (x : K) : K := (List.ofFn fun v : Fin (2 ^ i) ↦ x + point v).prod

/-- The normalized subspace polynomial `Ŵ_j = W_j / W_j(e_j)` at `x`, `e_j = point (2^j)`
(Annex D §sec:ntt-subspaces): it vanishes on the span of `e_0 … e_(j-1)` and is one at `e_j`. -/
def normalizedSubspacePolynomial (j : Fin 13) (x : K) : K :=
  subspacePolynomial j x * (subspacePolynomial j (point (2 ^ (j : Nat))))⁻¹

/-- **The dual codeword of the challenge `z`** (the guest program's `da_vector`):
`L(x) = ∏_j (1 + z^(2^j) Ŵ_j(x))` on the domain (Annex D, eq. dual-product). -/
def dualCodewordAt (z : E) (b : Fin (2 ^ logM)) : E :=
  (List.ofFn fun j : Fin 13 ↦
    1 + z ^ 2 ^ (j : Nat) * ofK (normalizedSubspacePolynomial j (point b))).prod

/-- The inner product of the dual codeword with a row: `Σ_x L(x) row(x)` (the guest program's
`da_verify`). -/
def innerProduct (L : Fin (2 ^ logM) → E) (row : Row) : E := (List.ofFn fun b ↦ L b * row b).sum

/-- **The membership check**: every row is orthogonal to the dual codeword of `z`. -/
def membershipCheck {r : Nat} (z : E) (cells : Fin (r * cellsPerRow) → Cell) :
    Bool :=
  decide (∀ i : Fin r, innerProduct (dualCodewordAt z) (matrixRow cells i) = 0)

/-- **The membership check of a root's challenge**: the check on the challenge, or, for a root
with no valid nonce (where the deployed verifier never returns), the check on every challenge,
which only codewords pass. -/
noncomputable def membershipCheckOpt {r : Nat} (z : Option E) (cells : Fin (r * cellsPerRow) → Cell) :
    Bool :=
  match z with
  | some z => membershipCheck z cells
  | none => @decide (∀ z : E, membershipCheck z cells = true) (Classical.propDecidable _)

/-! ## The relation: a matrix commits to a root and passes the root's membership test -/

/-- **A matrix of codewords**: the cells of `r` encoded payloads. -/
def IsCodewordMatrix {r : Nat} (cells : Fin (r * cellsPerRow) → Cell) : Prop :=
  ∃ message : Fin r → Payload, cells = encodeMatrix message

/-- **LeanDA's relation**, over a permutation `π` in any monad: the cells commit to the root and
pass the membership test on the root's challenge (`membershipChallengeWith`), the hash
Keccak-256 over `π`. In the games `π` is the model's (`Rpm.queryPermutation`). -/
noncomputable def relationWith {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState) {r : Nat}
    (root : Digest256) (cells : Fin (r * cellsPerRow) → Cell) : m Bool := do
  let z ← membershipChallengeWith π root
  let d ← commitCellsWith π cells
  pure (decide (d = root) && membershipCheckOpt z cells)

/-! ## The games in the random-permutation model

The adversary is a computation of the model (`Rpm.RpmComp`): it flips coins and calls `π` and
`π⁻¹`, and LeanDA's verifier hashes with Keccak-256 over `π` (`keccak256With Rpm.queryPermutation`).
A game is run against the lazily sampled random permutation (`Rpm.run`), and the probability of
its event is in `Rat` (`Rpm.Pr`). No argument system appears: these are the guarantees of LeanDA's
commitment and of its membership test. An argument that proves the relation with knowledge, over
the same `π`, composes them into Wagner's code binding, which is not stated here; leanVM's, whose
relation uses the deployed Keccak-f[1600], does not. -/

attribute [local instance] decEqFinFunction

/-- A position-binding adversary: a commitment, a position, and two cells with their openings. -/
abbrev PositionBindingAdversary (r : Nat) :=
  Rpm.RpmComp (Digest256 × Fin (r * cellsPerRow) × Cell × CellOpening × Cell × CellOpening)

/-- **The position-binding game**: the adversary, then the two openings' verifications; it wins
when both verify, at two different cells. -/
def positionBindingGame (r : Nat) (adversary : PositionBindingAdversary r) : Rpm.RpmComp Bool := do
  let (commitment, position, cell, opening, cell', opening') ← adversary
  let b ← verifyCellWith Rpm.queryPermutation r commitment position cell opening
  let b' ← verifyCellWith Rpm.queryPermutation r commitment position cell' opening'
  pure (decide (cell ≠ cell') && b && b')

/-- A membership adversary: a root and a matrix. -/
abbrev MembershipAdversary (r : Nat) := Rpm.RpmComp (Digest256 × (Fin (r * cellsPerRow) → Cell))

/-- **The membership game**: the adversary, then the relation's check of its root and matrix
(`relationWith` over `π`); the verdict and the matrix. -/
noncomputable def membershipGame (r : Nat) (adversary : MembershipAdversary r) :
    Rpm.RpmComp (Bool × (Fin (r * cellsPerRow) → Cell)) := do
  let (root, cells) ← adversary
  let accepted ← relationWith Rpm.queryPermutation root cells
  pure (accepted, cells)

/-! ### The end statements -/

/-- **LeanDA is complete, for every function `π`.** For at most `maxRows` rows and every function
`π` on the Keccak state, the hash Keccak-256 over `π`: every position of the commitment to a matrix
opens and verifies, and the matrix of encoded payloads satisfies the relation at its commitment
(it passes the membership test on its root's challenge, whatever that is). No probability: holding
for each `π`, it holds for every outcome of the binding statements' random permutation. Proved by
`LeanDa.leanDa_complete`. -/
abbrev LeanDaComplete : Prop :=
  ∀ (r : Nat) (π : KeccakState → KeccakState), r ≤ maxRows →
    (∀ (cells : Fin (r * cellsPerRow) → Cell) (position : Fin (r * cellsPerRow)),
      Id.run (verifyCellWith (fun x ↦ pure (π x)) r (commitCells π cells) position (cells position)
        (openCell π cells position)) = true) ∧
    ∀ message : Fin r → Payload,
      Id.run (relationWith (fun x ↦ pure (π x)) (commitCells π (encodeMatrix message))
        (encodeMatrix message)) = true

/-- **LeanDA is position binding in the random-permutation model.** For every adversary whose game,
the two verifications included, makes at most `Q` calls of `π` and `π⁻¹` on every path
(`Rpm.permutationCallCost`; a hash of `n` bytes, Keccak-256 over `π`, makes `⌊n / 136⌋ + 1`), the
probability, against the lazily sampled random permutation, of opening a position to two different
cells is at most `(Q + 1)² / 2^256`, for every `Q` (past `2^128` the bound exceeds one). Proved by
`LeanDa.leanDa_positionBinding_rpm`. -/
abbrev LeanDaPositionBinding : Prop :=
  ∀ (r : Nat) (adversary : PositionBindingAdversary r) (Q : Nat),
    (positionBindingGame r adversary).QueryCostAtMost Rpm.permutationCallCost Q →
      Rpm.Pr (Rpm.run (positionBindingGame r adversary)) (· = true) ≤ ((Q : Rat) + 1) ^ 2 / 2 ^ 256

open Classical in
/-- **LeanDA's membership test is sound in the random-permutation model** (Wagner's committed
soundness, with LeanDA's grind): for at most `maxRows` rows and every adversary that itself makes
at most `Q` calls of `π` and `π⁻¹` on every path (the relation's check, the game's, is not
charged), the probability, against the lazily sampled random permutation, that its matrix
satisfies the relation at its root and yet is not a matrix of codewords is at most
`(Q + 2^10) / 2^125 + (Q + 2^19)² / 2^247`. Being a matrix of codewords is decided classically.
Proved by `LeanDa.leanDa_membershipSound_rpm`. -/
abbrev LeanDaMembershipSound : Prop :=
  ∀ (r : Nat), r ≤ maxRows → ∀ (adversary : MembershipAdversary r) (Q : Nat),
    adversary.QueryCostAtMost Rpm.permutationCallCost Q →
      Rpm.Pr (Rpm.run (membershipGame r adversary))
          (fun out ↦ out.1 = true ∧ ¬ IsCodewordMatrix out.2) ≤
        ((Q : Rat) + 2 ^ 10) / 2 ^ 125 + ((Q : Rat) + 2 ^ 19) ^ 2 / 2 ^ 247

end LeanDa

end
