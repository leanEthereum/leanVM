module

public import Spec.Iop.Prover.Script

/-!
# Running a prover's script against the verifier's program

`runFrom F fuel P S sp cs` runs the script `S` against the verifier's program `P` through the
Fiat-Shamir sponge `sp`, over the permutation `F` (Keccak-256 the sponge over `F`), and returns the
proof's bytes: a script's scalar is absorbed and sent at each `read` of `P`, a challenge squeezed
at each `sample`; a `grind` takes the smallest nonce below `fuel` that passes, and whose challenge
lies outside `K` where the script asks it, the proof failing if none does, absorbs it and permutes
(`absorbNonce`), the permutation's challenge kept for the next `sample`; a `commit` builds the
matrix's Merkle tree once and sends its root; a `query` gives the script the rows at the positions
and puts their pruned opening, read off the tree, after the rest of the proof, the verifier reading
openings from the back. Where the script's move is not the program's, the run sends `0`, commits
the empty matrix and gives the script nothing more; a script that follows the program never meets
it.
-/

@[expose] public section

namespace Snark.Prover

open Common.Parameters Common Common.KeccakHash Iop.Prover
open Common.Transcript Iop

/-! ## Merkle trees -/

/-- A committed matrix with its Merkle tree: the height, the rows, and the tree's levels, the
`2^height` leaf digests first and the root, alone, last. -/
structure Tree where
  height : Nat
  word : Word
  levels : Array (Array Digest256)

/-- The sibling of node `i` of a level. -/
def sibling (i : Nat) : Nat := if i % 2 = 0 then i + 1 else i - 1

/-- The root of a tree. -/
def Tree.root (t : Tree) : Digest256 := (t.levels.getD t.height #[]).getD 0 default

/-- The pruned opening of a tree at `positions` (`openWith`), a token at a time in the order the
verifier reads them: the last `row` words of the leaf at each distinct position, ascending; then, a
level at a time from the leaves up, the sibling of each node the paths climb through that no other
path gives. -/
def Tree.openingTokens (t : Tree) (row : Nat) (positions : List Nat) : List Bytes :=
  let distinct := positions.eraseDups.mergeSort (· ≤ ·)
  let rows := distinct.map fun q ↦
    ((t.word (q % 2 ^ t.height)).drop ((t.word (q % 2 ^ t.height)).length - row)).flatMap K.toBytes
  let siblings := (List.range t.height).foldl (fun (acc : List Bytes × List Nat) l ↦
      let nodes := acc.2
      (acc.1 ++ (nodes.filter fun i ↦ sibling i ∉ nodes).map fun i ↦
          digestBytes ((t.levels.getD l #[]).getD (sibling i) default),
        (nodes.map (· / 2)).eraseDups))
    ([], distinct)
  rows ++ siblings.1

/-- The pruned opening's bytes, which the verifier reads from the back: its tokens, the last read
first. -/
def Tree.openingBytes (t : Tree) (row : Nat) (positions : List Nat) : Bytes :=
  (t.openingTokens row positions).reverse.flatten

section Monadic

variable {m : Type → Type} [Monad m] (F : KeccakState → m KeccakState)

/-- The leaf digests of the `2^height` rows of a matrix. -/
def leafDigestsM (height : Nat) (word : Word) : m (Array Digest256) :=
  (Array.range (2 ^ height)).mapM fun i ↦ keccak256With F ((word i).flatMap K.toBytes)

/-- The first `n` parents of a level: parent `j` hashes nodes `2j` and `2j + 1`. -/
def parentsM (level : Array Digest256) (n : Nat) : m (Array Digest256) :=
  (Array.range n).mapM fun j ↦
    keccak256With F
      (digestBytes (level.getD (2 * j) default) ++ digestBytes (level.getD (2 * j + 1) default))

/-- The levels of a tree from a level of `2^k` nodes up to the root. -/
def levelsM : Nat → Array Digest256 → m (List (Array Digest256))
  | 0, level => pure [level]
  | k + 1, level => do
    let up ← parentsM F level (2 ^ k)
    let rest ← levelsM k up
    pure (level :: rest)

/-- The Merkle tree of the `2^height` rows of a matrix. -/
def buildTreeM (height : Nat) (word : Word) : m Tree := do
  let leaves ← leafDigestsM F height word
  let levels ← levelsM F height leaves
  pure ⟨height, word, levels.toArray⟩

/-! ## Proofs of work -/

/-- The nonce `n` as a scalar: limb `0` holds the 64-bit word `n`. -/
def nonceOf (n : Nat) : E := E.ofLimbs (K.ofBits n) 0

/-- A nonce's challenge `c` is usable: any challenge, or with `outsideK` one outside `K`, its
second limb nonzero, as the Keccak GKR's `s` asks. -/
def nonceUsable (outsideK : Bool) (c : E) : Bool := !outsideK || c.limb 1 != 0

/-- The nonce search from `n`, trying `count` nonces: the first that passes and whose challenge is
usable, each absorbed with tag `4` into the sponge `sp` and permuted, the permutation's third lane
checked (`powOk`) and its first two, the challenge, read. -/
def searchM (bits : Nat) (outsideK : Bool) (sp : Sponge) : Nat → Nat → m (Option E)
  | _, 0 => pure none
  | n, count + 1 => do
    let r ← absorbNonce F sp (nonceOf n)
    if powOk bits r.1 && nonceUsable outsideK (challengeOf r.2.state) then pure (some (nonceOf n))
    else searchM bits outsideK sp (n + 1) count

/-- The proof-of-work search: the smallest nonce below `fuel` that passes, if one does; with
`outsideK`, the smallest that passes and whose challenge lies outside `K`, stepping past the
passing nonces whose challenge is not usable. -/
def findNonceM (bits : Nat) (outsideK : Bool) (sp : Sponge) (fuel : Nat) : m (Option E) :=
  searchM F bits outsideK sp 0 fuel

end Monadic

/-! ## The script's moves -/

section

open Iop.Prover.Script

variable {β : Type}

/-- The scalar a script sends, `0` if it does not send one. -/
def _root_.Iop.Prover.Script.msgOf : Option (Script β) → E
  | some (.send x _) => x
  | _ => 0

/-- The script after sending. -/
def _root_.Iop.Prover.Script.afterSend : Option (Script β) → Option (Script β)
  | some (.send _ k) => some k
  | _ => none

/-- The script after receiving the challenge `c`. -/
def _root_.Iop.Prover.Script.afterSample (c : E) : Option (Script β) → Option (Script β)
  | some (.sample k) => some (k c)
  | _ => none

/-- Whether a script's proof of work asks for a challenge outside `K`, `false` if it does not
grind. -/
def _root_.Iop.Prover.Script.outsideKOf : Option (Script β) → Bool
  | some (.grind o _) => o
  | _ => false

/-- The script after a proof of work. -/
def _root_.Iop.Prover.Script.afterGrind : Option (Script β) → Option (Script β)
  | some (.grind _ k) => some k
  | _ => none

/-- The matrix a script commits, the empty rows if it does not commit one. -/
def _root_.Iop.Prover.Script.wordOf : Option (Script β) → Word
  | some (.commit w _) => w
  | _ => fun _ ↦ []

/-- The script after committing. -/
def _root_.Iop.Prover.Script.afterCommit : Option (Script β) → Option (Script β)
  | some (.commit _ k) => some k
  | _ => none

/-- The script after receiving the rows `rows`. -/
def _root_.Iop.Prover.Script.afterQuery (rows : List (List K)) : Option (Script β) → Option (Script β)
  | some (.query k) => some (k rows)
  | _ => none

end

/-! ## The run -/

section Run

variable {m : Type → Type} [Monad m] (F : KeccakState → m KeccakState)

/-- **The script `S` against the program `P`**, from the sponge `sp` and the trees `cs` committed
so far, each with its row width: the bytes the proof holds from there on, what the verifier reads
from the front, then the openings, the later ones first, or `none` if a proof-of-work search finds
no nonce below `fuel`. A rejection, and an opening of a missing commitment, end the proof. -/
def runFrom (fuel : Nat) {α β : Type} :
    VerifierProgram α → Option (Script β) → Sponge → List (Tree × Nat) → m (Option Bytes)
  | .ret _, _, _, _ => pure (some [])
  | .fail, _, _, _ => pure (some [])
  | .read k, S, sp, cs => do
    let sp' ← absorb F sp (Script.msgOf S) dsObserve
    let r ← runFrom fuel (k (Script.msgOf S)) (Script.afterSend S) sp' cs
    pure (r.map ((Script.msgOf S).toBytes ++ ·))
  | .sample k, S, sp, cs => do
    let r ← squeeze F sp
    runFrom fuel (k r.1) (Script.afterSample r.1 S) r.2 cs
  | .grind bits k, S, sp, cs => do
    match ← findNonceM F bits (Script.outsideKOf S) sp fuel with
    | none => pure none
    | some n => do
      let r ← absorbNonce F sp n
      let t ← runFrom fuel k (Script.afterGrind S) r.2 cs
      pure (t.map (n.toBytes ++ ·))
  | .commit ht _ row k, S, sp, cs => do
    let tree ← buildTreeM F ht (Script.wordOf S)
    let sp0 ← absorb F sp (digestHalves tree.root).1 dsObserve
    let sp1 ← absorb F sp0 (digestHalves tree.root).2 dsObserve
    let r ← runFrom fuel k (Script.afterCommit S) sp1 (cs ++ [(tree, row)])
    pure (r.map (digestBytes tree.root ++ ·))
  | .query i ps k, S, sp, cs => match cs[i]? with
    | none => pure (some [])
    | some (tree, row) => do
      let rows := ps.map fun q ↦ tree.word (q % 2 ^ tree.height)
      let r ← runFrom fuel (k rows) (Script.afterQuery rows S) sp cs
      pure (r.map (· ++ tree.openingBytes row ps))

/-- **A proof from a script**: the script run against the program from the seed, or `none` if a
proof-of-work search finds no nonce below `fuel`. -/
def runScript (P : VerifierProgram Bool) {β : Type} (S : Script β) (seed : KeccakState)
    (fuel : Nat) : m (Option Proof) :=
  runFrom F fuel P (some S) ⟨seed, [], none⟩ []

end Run

end Snark.Prover

end
