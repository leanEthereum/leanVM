/-
  LeanVM.Guest.B1.LeanPcs.Roles

  What each role of the in-guest leanPCS verifier establishes, on the typed run of the verifier.
-/

module

public import LeanVM.Guest.B1.LeanPcs.Interface
public import LeanVM.Guest.B1.LeanPcs.Records
public import LeanVM.Guest.B1.LeanPcs.Programs
public import LeanVM.Guest.B1.Opening.Interface
public import LeanVM.Protocol.LeanPcs.AgreeOwned
public import LeanVM.Guest.ClaimCells
import LeanVM.Protocol.KeccakHash
import LeanVM.Protocol.Verifier.EqKernel
import LeanVM.Core.Value.Bits
import LeanVM.Core.Value.FieldBits
import Mathlib.Tactic.Ring

/-!
# The roles of the leanPCS verifier

This module states what each role of `verify_lean_pcs_statement`'s some forty functions
(`LeanVM/Guest/Program/`) establishes, in the terms of the verifier's typed run and its levels
(`LeanVM/Guest/LeanPcs`, `LeanVM/Protocol/LeanPcs`) and of the records (`Records.lean`), and proves
the joints between the roles. A `Meaning…` is on a function's arguments and returns, in the guest's
order. The guest's running claim is the Spec's less a deficit: a level's query batch joins the
claim in `lean_pcs_glued`, after the later rounds (`LevelRuns.run`, `FinalRuns.run`).
`lean_pcs_statement`'s role (`StatementRole`) is the one both a raw statement's check and the
merge take, and the counted loops of both go by `loop_calls`.
-/

@[expose] public section

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Protocol.Compile (Bytes Proof VerifierProgram Sponge mapM_id)
open LeanVM.Core.Value.Keccak (cellsBytes)
open LeanVM.Guest.B1.Whir (WhirEnd)
open _root_.LeanPcs

/-- SHAKE256-320 over Keccak-f[1600], the hash of leanPCS's trees. -/
abbrev treeHash : Bytes → Digest320 := shake256_320With (M := Id) keccakF1600

/-! ## The statement: its hash, and one claim of it -/

/-- The tag of a claim's hash. -/
def claimTag : Bytes := "leanPCS-claim".toUTF8.toList

/-- The tag of a statement's hash. -/
def statementTag : Bytes := "leanPCS-statement".toUTF8.toList

/-- **The `40`-byte hash `x` lies at `hl`**, as five words of `K`. -/
def HashAt (rd : Reader) (hl : E) (x : Bytes) : Prop :=
  ReadsAt rd hl (digestLanes (digestOfBytes x))

/-- Where claim `c`'s hash lies in a statement's hashes at `hl`. -/
def hashPtr (hl : E) (c : ℕ) : E := hl * gen ^ (5 * c)

/-- `x^5` at `x = g^k`, as the guest computes a hash's place. -/
theorem gen_pow_five (k : ℕ) : gen ^ (5 * k) = gen ^ k * gen ^ k * (gen ^ k * gen ^ k) * gen ^ k := by
  ring

/-- **What `lean_pcs_claim_opening_proof(hl, tabs)` establishes for a claim's bytes and its opening
proof**: the claim's hash lies at `hl`, and the opening proof is accepted. -/
def ClaimOpeningProofOut (rd : Reader) (hl : E) (o : OpenedLeanPcsClaim) : Prop :=
  HashAt rd hl (h40 claimTag o.1) ∧ LeanPcs.verify o.1 o.2 = true

/-- A tagged hash has `40` bytes. -/
theorem length_h40 (tag x : Bytes) : (h40 tag x).length = 40 := by
  rw [h40_eq, LeanPcs.digestBytes_length]

/-- **The bytes a statement hashes after its tag**: the claims' hashes in order, then their count,
one byte. -/
def statementInput (hashes : List Bytes) : Bytes := hashes.flatten ++ [hashes.length.toUInt8]

/-- **The statement of claim hashes, each as its bytes**: `LeanPcs.statementOfHashes` over any bytes
(`statementOfHashes_eq`), to which the statement of a list of claims reduces (`statement_eq`). -/
def statementOfBytes (hashes : List Bytes) : Option LeanPcs.Statement :=
  (Id.run (statementOfHashesWith (M := Id) keccakF1600 hashes)).map bytes40

theorem statementOfHashes_eq (hs : List ClaimHash) :
    statementOfHashes hs = statementOfBytes (hs.map (·.toList)) := rfl

/-- **The statement of a list of claims** is that of their hashes. -/
theorem statement_eq (claims : List Bytes) :
    LeanPcs.statement claims = statementOfBytes (claims.map (h40 claimTag)) := by
  unfold LeanPcs.statement statementWith
  rw [mapM_id]
  rfl

/-- **`1` to `maxClaimsPerStatement` hashes have a statement.** -/
theorem statementOfBytes_isSome {hashes : List Bytes} (h1 : 1 ≤ hashes.length)
    (h255 : hashes.length ≤ maxClaimsPerStatement) : ∃ st, statementOfBytes hashes = some st :=
  ⟨_, congrArg (Option.map bytes40) (statementOfHashesWith_keccakF1600 hashes h1 h255)⟩

/-- **The cells written for the statement of claim hashes** are the cells of the tagged hash of the
hashes and their count, then eight zero bytes. -/
theorem leanPcsWritten_of {hashes : List Bytes} {st : LeanPcs.Statement}
    (h : statementOfBytes hashes = some st) :
    leanPcsWritten st = LeanVM.Guest.Prover.cellsOfBytes
      (h40 statementTag (statementInput hashes) ++ List.replicate 8 0) := by
  obtain ⟨h1, h255⟩ : 1 ≤ hashes.length ∧ hashes.length ≤ maxClaimsPerStatement := by
    unfold statementOfBytes statementOfHashesWith at h
    split at h
    · rename_i hc
      exact hc
    · cases h
  have e : statementOfBytes hashes = some (bytes40 (h40 statementTag (statementInput hashes))) :=
    congrArg (Option.map bytes40) (statementOfHashesWith_keccakF1600 hashes h1 h255)
  obtain rfl := Option.some.inj (h.symm.trans e)
  have hx := length_h40 statementTag (statementInput hashes)
  rw [leanPcsWritten_eq, show bytes40 _ = bytesVector 40 _ from rfl, toList_bytesVector hx.ge,
    List.take_of_length_le hx.le]

/-! ## `lean_pcs_statement`'s role -/

/-- **What a `lean_pcs_statement(hl, slot, ksel, tabs)` call establishes**: `ksel = g^(k - 1)` for a
count `1 ≤ k ≤ LEAN_PCS_MAX_CLAIMS`, and for any `k` hashes of `40` bytes whose lanes lie at `hl`,
the three cells at `slot` hold the tagged hash of the hashes and their count (`statementInput`),
then `8` zero bytes. -/
def StatementHashOut (rd : Reader) (hl slot ksel : E) : Prop :=
  ∃ k, 1 ≤ k ∧ k ≤ leanPcsMaxClaims ∧ ksel = gen ^ (k - 1) ∧
    ∀ hashes : List Bytes, hashes.length = k → (∀ x ∈ hashes, x.length = 40) →
      (∀ c (hc : c < hashes.length), HashAt rd (hashPtr hl c) hashes[c]) →
      ReadsAt rd slot (LeanVM.Guest.Prover.cellsOfBytes
        (h40 statementTag (statementInput hashes) ++ List.replicate 8 0))

/-- **`lean_pcs_statement`'s role under the call relation `C`**: a call on the bit-window table
returns nothing and establishes `StatementHashOut`. `lean_pcs_statement_sound` proves it under
`coreProgram.Rel` on every memory image a grind can run on; a raw statement's check and the merge
take it. -/
def StatementRole (rd : Reader) (C : CallRel) : Prop :=
  ∀ hl slot ksel tabs rets, C fn_idx% «lean_pcs_statement» [hl, slot, ksel, tabs] rets →
    WinTabs rd tabs → rets = [] ∧ StatementHashOut rd hl slot ksel

/-- **The cells `StatementHashOut` gives for hashes of its count.** -/
theorem StatementHashOut.reads {rd : Reader} {hl slot ksel : E} (h : StatementHashOut rd hl slot ksel)
    {hashes : List Bytes} (hsel : ksel = gen ^ (hashes.length - 1)) (h1 : 1 ≤ hashes.length)
    (h255 : hashes.length ≤ leanPcsMaxClaims) (hb40 : ∀ x ∈ hashes, x.length = 40)
    (hat : ∀ c (hc : c < hashes.length), HashAt rd (hashPtr hl c) hashes[c]) :
    ReadsAt rd slot (LeanVM.Guest.Prover.cellsOfBytes
      (h40 statementTag (statementInput hashes) ++ List.replicate 8 0)) := by
  obtain ⟨k, hk1, hk, hk', hcells⟩ := h
  simp only [leanPcsMaxClaims] at h255 hk
  have := gen_pow_inj (by omega) (by omega) (hsel.symm.trans hk')
  exact hcells hashes (by omega) hb40 hat

/-! ## Counted loops -/

/-- Two distinct powers of `g` below its order do not add to zero. -/
theorem gen_pow_add_ne {a b : ℕ} (ha : a < 2 ^ 64 - 1) (hb : b < 2 ^ 64 - 1) (hab : a ≠ b) :
    gen ^ a + gen ^ b ≠ 0 :=
  fun h ↦ hab (gen_pow_inj ha hb (e_add_eq_zero_iff.mp h))

/-- **A counted loop's calls**: where a call at the counter `j < m` gives `P j` and, unless
`j + 1 = m`, the call at `j + 1`, a call at `j` gives `P k` for every `j ≤ k < m`. -/
theorem loop_calls {C : CallRel} {f : FnId} {m : ℕ} {P : ℕ → Prop} {A : ℕ → List E}
    (step : ∀ j, j < m → C f (A j) [] → P j ∧ (j + 1 < m → C f (A (j + 1)) [])) :
    ∀ j, j < m → C f (A j) [] → ∀ k, j ≤ k → k < m → P k := by
  suffices h : ∀ d j, j + d = m → j < m → C f (A j) [] → ∀ k, j ≤ k → k < m → P k from
    fun j hj ↦ h (m - j) j (by omega) hj
  intro d
  induction d with
  | zero => intro j hjd hjm; omega
  | succ d ih =>
    intro j hjd hjm hc k hjk hkm
    obtain ⟨hp, hn⟩ := step j hjm hc
    rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
    · exact hp
    · exact ih (j + 1) (by omega) (by omega) (hn (by omega)) k hlt hkm

/-! ## The claim: its bytes, its hashes, its out-of-domain point -/

/-- A piece of at most eight bytes as a word of `K`, its first byte the lowest. -/
def bytePiece (bs : Bytes) : E := ofK (K.ofLane (littleEndianLane bs 0))

/-- **The four pieces of an element's `24` big-endian bytes** (`elementBytes`), as a claim's lanes
take them: its bytes `0` to `5` at bytes `2` to `7` of a lane, its bytes `6` to `13`, its bytes `14`
to `21`, and its bytes `22` and `23` at bytes `0` and `1` of a lane. -/
def elementPieces (x : E) : List E :=
  [bytePiece ([0, 0] ++ (elementBytes x).take 6), bytePiece (((elementBytes x).drop 6).take 8),
    bytePiece (((elementBytes x).drop 14).take 8), bytePiece ((elementBytes x).drop 22)]

/-- **Claim hashes** (`lean_pcs_shake`'s three words of the claim, then its three of the tag and the
claim), of the bytes `b` the claim's cells hold: the first two cells of the SHAKE256-320 hash of
`b` in the even layout and its fifth word in the third's low limb, and the `40`-byte hash of `b`
tagged `leanPCS-claim` as the limbs of the last three, four words then one. -/
def MeaningClaimHashes (b : Bytes) : List E → Prop
  | [s01, s23, s45, h01, h23, h45] =>
      [s01, s23] = (digestEven (shake256_320 b)).take 2 ∧
        s45.limb 0 = K.ofLane (shake256_320 b)[4] ∧
        digestOfBytes (h40 claimTag b) =
          #v[(h01.limb 0).lane, (h01.limb 1).lane, (h23.limb 0).lane, (h23.limb 1).lane,
            (h45.limb 0).lane]
  | _ => False

/-- **What `lean_pcs_claim` establishes of the claim `claim`**, of `2^n` words: its record at
`crec`, its point at `point` and the commitment's out-of-domain point at `oodp`. -/
structure ClaimOut (rd : Reader) (n : ℕ) (point oodp crec : E) (claim : LeanPcs.Claim) : Prop where
  size : claim.point.length = n
  record : ClaimRecAt rd crec (claimRecOf claim)
  point : ReadsAt rd point claim.point
  oodPoint : ReadsAt rd oodp (oodPointWith (M := Id) keccakF1600 n claim.commitment.root)

/-! ## The shape and one opening proof -/

/-- **One claim of a statement from its roles**: the claim's hash's five words copied to `hl` and
a run of its opening proof give `ClaimOpeningProofOut` of the claim's bytes and the proof written
from the run. -/
theorem claimOpeningProofOut_of_open {rd : Reader} {n : ℕ} {hl : E} {claim : LeanPcs.Claim}
    {xs : List E} {os : List (List LeanPcs.Opening)}
    (hh : ReadsAt rd hl (digestLanes (claimRecOf claim).hash))
    (hr : OpenRun n claim xs os) :
    ClaimOpeningProofOut rd hl
      ⟨claim.encode, proofOfRead n claim.commitment.root xs os⟩ :=
  ⟨hh, hr.verify⟩

/-! ## Fold rounds -/

/-- **The reader is a memory image's**, of `2^κ` words, `8 ≤ κ ≤ 32`: what a grind's window range
checks ask (`grind_check`). -/
def GrindImage (rd : Reader) : Prop := ∃ κ, 8 ≤ κ ∧ κ ≤ 32 ∧ ∃ L : MemoryImage κ, rd = L.read

/-! ## Windows -/

/-- Window `i` of a position below the cap: its `QW` bits from bit `QW · i`. -/
def pathWindow (q i : ℕ) : ℕ := q / 2 ^ (qw * i) % 2 ^ qw

/-! ## Cap and tree, paths and ties -/

/-- **The cap's checks, in memory** (`lean_pcs_cap`): the cap of `cd` levels at `cap`, its nodes
numbered from the root, node `x` of digest `node x` at the cells `3 x` on and of flag `flag x` at
the cell `x` of `flags`. The root is flagged, a flagged node is the hash of its children and lies
at its cells, and an unflagged one has unflagged children. -/
structure CapHeap (rd : Reader) (cap flags : E) (cd : ℕ) (node : ℕ → Digest320)
    (flag : ℕ → Prop) : Prop where
  root : flag 1
  hashed : ∀ x, 1 ≤ x → x < 2 ^ cd → flag x →
    node x = treeHash (digestBytes (node (2 * x)) ++ digestBytes (node (2 * x + 1)))
  idle : ∀ x, 1 ≤ x → x < 2 ^ cd → ¬ flag x → ¬ flag (2 * x) ∧ ¬ flag (2 * x + 1)
  nodeAt : ∀ x, 1 ≤ x → x < 2 ^ (cd + 1) → flag x → NodeAt rd (cap * gen ^ (3 * x)) (node x)
  flagAt : ∀ x, 1 ≤ x → x < 2 ^ (cd + 1) → ∀ f, LoadHolds rd flags x f → (flag x ↔ f ≠ 0)

/-- The cap's node at level `k` and index `i` of a tree whose cap's leaves are at level `pd`. -/
def capLevel (node : ℕ → Digest320) (pd cd : ℕ) (k i : ℕ) : Digest320 :=
  node (2 ^ (pd + cd - k) + i)

/-- The cap's flag at level `k` and index `i`. -/
def flagLevel (flag : ℕ → Prop) (pd cd : ℕ) (k i : ℕ) : Prop := flag (2 ^ (pd + cd - k) + i)

/-- **The cap's checks in memory are `LeanPcs.CapOk`**, of the root's node, the cap's leaves at any
level `pd`. -/
theorem CapHeap.capOk {rd : Reader} {cap flags : E} {cd : ℕ} {node : ℕ → Digest320}
    {flag : ℕ → Prop} (h : CapHeap rd cap flags cd node flag) (pd : ℕ) :
    CapOk treeHash (node 1) pd (pd + cd) (capLevel node pd cd) (flagLevel flag pd cd) :=
  CapOk.of_heap treeHash rfl h.hashed h.idle

/-- **The paths of a level's queries** (`lean_pcs_queries`): the walked paths `ws`, in the order of
the walk, pass the guest's checks against the cap (`LeanPcs.WalkOk`), every row has `width` words,
and query `j`, of position `positions[j]`, is the walked path `slots[j]`, whose rebuilt opening's
row folds into the query's fold cell at the challenges `alphas`. -/
structure PathsOut (rd : Reader) (queries : E) (base : ℕ) (alphas : List E)
    (pd height width : ℕ) (capK : ℕ → ℕ → Digest320) (flagK : ℕ → ℕ → Prop) (positions : List ℕ)
    (ws : List Walked) (slots : List ℕ) : Prop where
  walk : WalkOk treeHash capK flagK pd height ws
  width : ∀ w ∈ ws, w.leaf.length = width
  length : slots.length = positions.length
  slot : ∀ j (hj : j < slots.length), slots[j] < ws.length
  position : ∀ j (hj : j < positions.length),
    ((fullOpenings capK pd height ws).getD (slots.getD j 0) default).leafIndex = positions[j]
  fold : ∀ j < positions.length, LoadHolds rd queries (qFold + j)
    (foldRow (lanesOf base ((fullOpenings capK pd height ws).getD (slots.getD j 0) default).leaf)
      alphas)

/-- The phase of a level's queries, in the order they were sampled: each one's rebuilt opening. -/
def phaseOf (capK : ℕ → ℕ → Digest320) (pd height : ℕ) (ws : List Walked) (slots : List ℕ) :
    List LeanPcs.Opening :=
  slots.map fun s ↦ (fullOpenings capK pd height ws).getD s default

/-- **A level's tree, opened**: the phase `phase` of openings at the positions `positions`, each
accepted against `root` at its own position in a tree of `depth` levels and leaves of `width`
words, any two agreeing, and each one's row's fold at the challenges `alphas` in its query's fold
cell. -/
structure TreeOpens (rd : Reader) (queries : E) (base : ℕ) (alphas : List E) (root : Digest320)
    (depth width : ℕ) (positions : List ℕ) (phase : List LeanPcs.Opening) : Prop where
  index : phase.map (·.leafIndex) = positions
  opens : ∀ o ∈ phase,
    openOneWithHash (m := Id) treeHash root depth width o.leafIndex o = true
  agrees : PhaseAgrees treeHash phase
  fold : ∀ j (hj : j < phase.length), LoadHolds rd queries (qFold + j)
    (foldRow (lanesOf base phase[j].leaf) alphas)

/-- **A level's tree from its cap and its paths**: the rebuilt openings of the walked paths, in
the order the queries were sampled, open the tree. -/
theorem treeOpens_of_paths {rd : Reader} {queries : E} {base : ℕ} {alphas : List E}
    {root : Digest320} {pd height width : ℕ} {capK : ℕ → ℕ → Digest320} {flagK : ℕ → ℕ → Prop}
    {positions : List ℕ} {ws : List Walked} {slots : List ℕ}
    (hcap : CapOk treeHash root pd height capK flagK) (hd : pd ≤ height)
    (hp : PathsOut rd queries base alphas pd height width capK flagK positions ws slots) :
    TreeOpens rd queries base alphas root height width positions
      (phaseOf capK pd height ws slots) := by
  have hmem : ∀ o ∈ phaseOf capK pd height ws slots, o ∈ fullOpenings capK pd height ws := by
    intro o ho
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ho
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
    have hlt : slots[j] < (fullOpenings capK pd height ws).length := by
      rw [length_fullOpenings]
      exact hp.slot j hj
    rw [List.getD_eq_getElem _ _ hlt]
    exact List.getElem_mem hlt
  refine ⟨?_, fun o ho ↦ openOne_fullOpenings hcap hd hp.walk hp.width (hmem o ho),
    phaseAgrees_fullOpenings hcap hd hp.walk hmem, fun j hj ↦ ?_⟩
  · refine List.ext_getElem (by simp [phaseOf, hp.length]) fun j h1 h2 ↦ ?_
    have hj : j < slots.length := by simpa [phaseOf] using h1
    simp only [phaseOf, List.getElem_map]
    rw [← hp.position j h2, List.getD_eq_getElem _ _ hj]
  · have hjs : j < slots.length := by simpa [phaseOf] using hj
    have h := hp.fold j (by rw [← hp.length]; exact hjs)
    rw [List.getD_eq_getElem _ _ hjs] at h
    simp only [phaseOf, List.getElem_map]
    exact h

/-- **An opened tree passes the typed run's check of its phase**, with its rows. -/
theorem TreeOpens.openPhase {rd : Reader} {queries : E} {base : ℕ} {alphas : List E}
    {root : Digest320} {depth width : ℕ} {positions : List ℕ} {phase : List LeanPcs.Opening}
    (h : TreeOpens rd queries base alphas root depth width positions phase) :
    LeanPcs.openPhaseWithHash (m := Id) treeHash root depth width width positions phase =
      some (phase.map (·.leaf)) := by
  obtain ⟨hidx, hopens, -, -⟩ := h
  subst hidx
  refine LeanPcs.openPhase_eq_leaves treeHash (by simp) (fun o _ ↦ by simp) (fun k hk ho ↦ ?_) rfl
  rw [Nat.sub_self, Nat.zero_add, List.getElem_map]
  exact hopens _ (List.getElem_mem ho)

/-! ## A level, the final level, the glued weights -/

/-- The base of level `i`: `1` at level `0`, whose rows are words of `K`, else `0`. -/
def levelBase (i : ℕ) : ℕ := if i = 0 then 1 else 0

/-- **The words a level's rows fold by**, at its challenges: what `FoldTabAt` reads at their
pointer, level `0`'s weights or a later level's eq table. -/
def foldTabW (base : ℕ) (alphas : List E) : List E :=
  if base = 1 then l0Weights alphas else eqKernel alphas

theorem length_foldTabW {base folds : ℕ} {alphas : List E} (hb6 : base = 1 → folds = 6)
    (hal : alphas.length = folds) : (foldTabW base alphas).length = foldTabLen base folds := by
  unfold foldTabW foldTabLen
  split
  · next hb => exact length_l0Weights (hal.trans (hb6 hb))
  · rw [eqKernel_length, hal]

/-- A fold table at a pointer is its words there. -/
theorem readsAt_foldTabW {rd : Reader} {eqw : E} {base : ℕ} {alphas : List E}
    (h : FoldTabAt rd base eqw alphas) : ReadsAt rd eqw (foldTabW base alphas) := by
  by_cases hb : base = 1
  · rw [FoldTabAt, ite_eq_left hb] at h
    rw [foldTabW, ite_eq_left hb]
    intro c hc
    rw [← List.getD_eq_getElem _ 0 hc]
    exact h c hc
  · rw [FoldTabAt, ite_eq_right hb] at h
    rw [foldTabW, ite_eq_right hb]
    intro c hc
    rw [← List.getD_eq_getElem _ 0 hc]
    exact h c (by rwa [eqKernel_length] at hc)

/-- The tree level `i` of `2^n` words opens, as a run keeps its commitment. -/
def levelRoot (n i : ℕ) (root : Digest320) : Digest320 × ℕ × ℕ × ℕ :=
  (root, levelDepth n i, levelWidth i, levelWidth i)

/-- **A level's query records lie at `queries`**: query `j`'s position and its row's fold. -/
def QueriesAt (rd : Reader) (queries : E) (positions : List ℕ) (folds : List E) : Prop :=
  folds.length = positions.length ∧ ∀ j (hj : j < positions.length),
    LoadHolds rd queries j (eOfNat positions[j]) ∧ LoadHolds rd queries (qFold + j) (folds.getD j 0)

/-- **What a level before the final one read and drew.** -/
structure LevelData where
  /-- The scalars it read, in order. -/
  xs : List E
  /-- Its fold challenges. -/
  alphas : List E
  /-- Its queries' openings, in the order they were sampled. -/
  phase : List LeanPcs.Opening
  /-- Its queries' positions, in the order they were sampled. -/
  queries : List ℕ
  /-- Its batching challenge `λ`. -/
  lam : E
  /-- Its out-of-domain point. -/
  oodPoint : List E
  /-- The value read at its out-of-domain point. -/
  oodValue : E
  /-- The sponge after it. -/
  state : KeccakState
  /-- The root of the next level's tree. -/
  nextRoot : Digest320

/-- A level's rows' folds at its challenges. -/
def LevelData.folds (d : LevelData) (i : ℕ) : List E :=
  d.phase.map fun o ↦ foldRow (lanesOf (levelBase i) o.leaf) d.alphas

/-- A level's query batch: its rows' folds by the powers of `λ`. -/
def LevelData.batched (d : LevelData) (i : ℕ) : E :=
  sumE (List.zipWith (fun fold weight ↦ weight * fold) (d.folds i) (powers d.lam d.queries.length))

/-- **Level `i` of `2^n` words, before the final one, run from its record** at `lv`, the sponge
`S` its pointer names, with what it read and drew `d`, the next level's start `next` and its glued
part `g`. `run`: from any Spec state whose folds so far leave the level its variables, the Spec's
`levelStep` reads `d.xs` and `d.phase` from `⟨S, []⟩` and glues the level's claims onto a state of
claim `c`, and the next start's claim is `c` plus `λ` times the out-of-domain value, less the
deficit of the claim the level started from times its fold challenges. -/
structure LevelRuns (rd : Reader) (n i : ℕ) (lv pt : E) (S : KeccakState) (st : LevelStart)
    (d : LevelData) (next : LevelStart) (g : LevelGlue) : Prop where
  stream : ReadsAt rd st.cursor d.xs
  alphas : ReadsAt rd pt d.alphas
  agrees : PhaseAgrees treeHash d.phase
  shape : d.alphas.length = levelFold i ∧ d.oodPoint.length = levelVars n i ∧
    d.queries.length = levelQueries n i ∧ d.phase.map (·.leafIndex) = d.queries
  run : ∀ (ws : WhirState) (roots : List (Digest320 × ℕ × ℕ × ℕ)),
    ws.alphas.length + levelFold i + levelVars n i = n → roots[i]? = some (levelRoot n i st.root) →
    ∃ c : E,
      RunsWith (levelStep n i (levelAt n i) (levelAt n (i + 1)).whir ws) ⟨S, []⟩ d.xs [d.phase]
        roots
        (glueLevel { ws with claim := c, alphas := ws.alphas ++ d.alphas } d.lam (levelVars n i)
          d.oodPoint d.oodValue d.queries (powers d.lam d.queries.length) (d.batched i))
        ⟨d.state, []⟩ (roots ++ [levelRoot n (i + 1) d.nextRoot]) ∧
      c - (next.claim - d.lam * d.oodValue) = (ws.claim - st.claim) * d.alphas.prod
  next : LevelStartAt rd (lv * gen ^ leanPcsLv) next ∧ PtrOf rd next.fs d.state ∧
    next.cursor = st.cursor * gen ^ d.xs.length ∧ next.root = d.nextRoot
  glue : LevelGlueAt rd lv g ∧ g.lam = d.lam ∧ (d.lam ≠ 0 → g.lamInv = d.lam⁻¹) ∧
    g.scale = d.lam * d.lam * d.lam ^ d.queries.length ∧ ReadsAt rd g.ood d.oodPoint ∧
    QueriesAt rd g.queries d.queries (d.folds i)

/-- **What the final level read and drew.** -/
structure FinalData where
  /-- The scalars it read, in order. -/
  xs : List E
  /-- Its fold challenges. -/
  alphas : List E
  /-- The closing rounds' challenges. -/
  tail : List E
  /-- Its queries' openings, in the order they were sampled. -/
  phase : List LeanPcs.Opening

/-- The glued claims' weight at the closing point `point`, every fold and closing challenge in
order: each claim's scalar times its weight at the coordinates past the folds before its level. -/
def gluedWeight (glued : List GluedClaim) (point : List E) : E :=
  glued.foldl (fun weight g ↦ weight + g.scalar * g.weightAt (point.drop g.foldStart)) 0

/-- **The final level, level `i` of `2^n` words, run from its record's start** `st`, the sponge `S`
its pointer names, with what it read and drew `d`, the closing claim `claim` and the final
polynomial's value `residual` it returns. `run`: the Spec's `finalStep` reads `d.xs` and `d.phase`
from `⟨S, []⟩` and returns an end whose point is every challenge rotated left by level `0`'s folds,
whose inner weight is the state's glued claims' (`gluedWeight`), whose residual is `residual`, and
whose target is `claim` plus the deficit of the claim the level started from times its
challenges. -/
structure FinalRuns (rd : Reader) (n i : ℕ) (pt : E) (S : KeccakState) (st : LevelStart)
    (d : FinalData) (claim residual : E) : Prop where
  stream : ReadsAt rd st.cursor d.xs
  point : ReadsAt rd pt (d.alphas ++ d.tail)
  agrees : PhaseAgrees treeHash d.phase
  shape : d.alphas.length = levelFold i ∧ d.tail.length = levelVars n i
  run : ∀ (ws : WhirState) (roots : List (Digest320 × ℕ × ℕ × ℕ)),
    ws.alphas.length + levelFold i + levelVars n i = n → roots[i]? = some (levelRoot n i st.root) →
    ∃ (opened : WhirEnd) (s' : Fs),
      RunsWith (finalStep n (levelFold 0) i (levelAt n i) ws) ⟨S, []⟩ d.xs [d.phase] roots opened
        s' roots ∧
      opened.residual = residual ∧
      opened.inner = gluedWeight ws.glued (ws.alphas ++ d.alphas ++ d.tail) ∧
      opened.point = (ws.alphas ++ d.alphas ++ d.tail).drop (levelFold 0) ++
        (ws.alphas ++ d.alphas ++ d.tail).take (levelFold 0) ∧
      opened.target - claim = (ws.claim - st.claim) * (d.alphas ++ d.tail).prod

/-- **A level's glued weights**, of level `i` leaving `mu` variables, at the closing point's
coordinates `x` after the level's folds: `acc`'s cell `2` is the running weight of cell `0` plus
the level's two glued claims' weights, and cell `3` the running claim of cell `1` plus the level's
deficit, its query batch times `λ²` and the challenges `x`. -/
def GluedOut (rd : Reader) (acc : E) (d : LevelData) (i mu : ℕ) (x : List E) : Prop :=
  ∀ a0 a1 : E, LoadHolds rd acc 0 a0 → LoadHolds rd acc 1 a1 →
    LoadHolds rd acc 2 (a0 + d.lam * eqEval d.oodPoint x +
      d.lam * d.lam * inducedWeight mu d.queries (powers d.lam d.queries.length) x) ∧
    LoadHolds rd acc 3 (a1 + d.lam * d.lam * d.batched i * x.prod)

/-- **`lean_pcs_glued(lv, ls, pts, pts1, acc)`** at level `i` of `2^n` words: on the level's glued
part (`LevelRuns.glue`), its counts (`LevelRuns.shape`), its shape, and the closing point's
coordinates `x` after its folds at `pts` and each plus one at `pts1`, it returns nothing and adds
the level's glued weights (`GluedOut`). -/
def MeaningLeanPcsGlued (n i : ℕ) (rd : Reader) : List E → List E → Prop
  | [lv, ls, pts, pts1, acc], rets => rets = [] ∧
      ∀ (d : LevelData) (g : LevelGlue) (x : List E), LevelGlueAt rd lv g → g.lam = d.lam →
        (d.lam ≠ 0 → g.lamInv = d.lam⁻¹) →
        g.scale = d.lam * d.lam * d.lam ^ d.queries.length → ReadsAt rd g.ood d.oodPoint →
        QueriesAt rd g.queries d.queries (d.folds i) → d.oodPoint.length = levelVars n i →
        d.queries.length = levelQueries n i → LevelShapeAt rd ls n i →
        x.length = levelVars n i → ReadsAt rd pts x → ReadsAt rd pts1 (x.map (1 + ·)) →
        GluedOut rd acc d i (levelVars n i) x
  | _, _ => False

end LeanVM.Guest.B1.LeanPcs

end
