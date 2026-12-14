/-
  LeanVM.Guest.B1.Sig.SphincsHonestWords

  The honest words of `verify_lean_sphincs`'s names, from a key, a message and a signature.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsHonestPath
public import LeanVM.Guest.B1.Sig.SphincsMdBits
public import LeanVM.Guest.B1.Sig.SphincsDigest
public import LeanVM.Guest.B1.Sig.ClaimCanonHonest
import LeanVM.Guest.B1.Sig.SpValues
import LeanVM.Guest.B1.Sig.SphincsVerify
import LeanVM.Protocol.KeccakHash
import LeanVM.Guest.Value.Tower
import LeanVM.Guest.B1.Common.Basic
import Mathlib.Tactic.IntervalCases

/-!
# `verify_lean_sphincs`'s honest words

From a key `pk`, a message `m` and a signature `σ`, what the honest prover computes
(`Prover.sphincsHints`): the digest and what it spells (`shDigest`, `shIndex`, `shIndices`, the index
windows `shWin`, the FORS halves `shFw`), the FORS trees' openings and nodes (`shFors`), their roots
and the FORS key, each layer's part of the signature and the slot it signs (`shSigned`, `shD`), its
path's nodes. `sphHonest` gives every name of `sphincsRef` its word: the hints as
`Prover.sphincsHints` pushes them (the claim's as `Prover.spClaimHint`), `canonical_claim`'s state
and the check row A's output as Keccak-f of their rows' inputs, the slots as their values' canonical
cells, the accumulators as their constants' sums, the FORS key's states as the honest states, the
range checks' witnesses from memory. A name no command reads is `0`.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Protocol.Verifier LeanVM.Guest.Value.Keccak LeanVM.Protocol.KeccakHash

@[expose] public section

variable (pk : Sphincs.PublicKey) (m : HashSig.Message) (σ : Sphincs.Signature)

/-! ## The digest -/

/-- The key's `P` and root, the signature's bytes and its randomizer. -/
def shP : List UInt8 := pk.bytes.toList.take Sphincs.OverPermutation.valueBytes
def shRoot : List UInt8 := pk.bytes.toList.drop Sphincs.OverPermutation.valueBytes
def shSig : List UInt8 := σ.bytes.toList
def shR : List UInt8 := (shSig σ).take Sphincs.OverPermutation.valueBytes

/-- `H_msg`'s input and its digest. -/
def shInput : List UInt8 := Sphincs.OverPermutation.messageDigestInput (shR σ) (shP pk) (shRoot pk) m.bytes.toList
def shDigest : List UInt8 := Id.run (Sphincs.OverPermutation.keccak (m := Id) keccakF1600 (shInput pk m σ))

/-- The index and the FORS leaf indices the digest spells. -/
def shIndex : ℕ := (spMdOf (shDigest pk m σ)).1
def shIndices : List ℕ := (spMdOf (shDigest pk m σ)).2

/-- The digest's byte `b`. -/
def shByte (b : ℕ) : ℕ := ((shDigest pk m σ).getD b 0).toNat

/-- The index windows' values (`sp_index_windows`). -/
def shWin (j : ℕ) : ℕ :=
  [shByte pk m σ 23, shByte pk m σ 22 % 2 ^ 5, shByte pk m σ 22 / 2 ^ 5, shByte pk m σ 21, shByte pk m σ 20].getD j 0

/-- FORS tree `ch`'s leaf index, and window `i`'s value: tree `i / 2`'s half `i % 2` (`sp_fors_windows`). -/
def shS (ch : ℕ) : ℕ := (shIndices pk m σ).getD ch 0
def shFw (i : ℕ) : ℕ := if i % 2 = 0 then shS pk m σ (i / 2) % 2 ^ 5 else shS pk m σ (i / 2) / 2 ^ 5

/-- Step `s`'s value: a FORS half, then an index window (`spKv`'s honest form). -/
def shKv (s : ℕ) : ℕ := if s < 32 then shFw pk m σ s else shWin pk m σ (s - 32)

/-- The index's pieces (`sp_index`): the bottom leaf, the middle leaf, the top leaf, its parts above
bits `3` and `11`. -/
def shHx (j : ℕ) : ℕ :=
  let i := shIndex pk m σ
  [i % 2 ^ 5, i / 2 ^ 5 % 2 ^ 5, i / 2 ^ 10, i / 2 ^ 10 / 2 ^ 3, i / 2 ^ 10 / 2 ^ 11].getD j 0

/-! ## FORS -/

/-- The bottom layer's key's tree and leaf. -/
def shTree : ℕ := (Sphincs.position (shIndex pk m σ) 0).1
def shLeaf : ℕ := (Sphincs.position (shIndex pk m σ) 0).2

/-- FORS tree `ch`'s opening: its secret, then its siblings. -/
def shOpen (ch : ℕ) : List UInt8 :=
  (Sphincs.OverPermutation.chunks (((shSig σ).drop Sphincs.OverPermutation.valueBytes).take
    (Sphincs.forsTreeCount * ((Sphincs.forsTreeHeight + 1) * Sphincs.OverPermutation.valueBytes)))
    ((Sphincs.forsTreeHeight + 1) * Sphincs.OverPermutation.valueBytes)).getD ch []
def shSec (ch : ℕ) : List UInt8 := (shOpen σ ch).take Sphincs.OverPermutation.valueBytes
def shFsib (ch z : ℕ) : List UInt8 :=
  (Sphincs.OverPermutation.chunks ((shOpen σ ch).drop Sphincs.OverPermutation.valueBytes) Sphincs.OverPermutation.valueBytes).getD z []

/-- FORS tree `ch`'s node `z`. -/
def shFors (ch z : ℕ) : List UInt8 :=
  forsAt (shP pk) (shTree pk m σ) (shLeaf pk m σ) ch (shS pk m σ ch) (shSec σ ch) (shFsib σ ch) z

/-- The FORS trees' roots and the FORS key. -/
def shRoots : List UInt8 := (List.range Sphincs.forsTreeCount).flatMap fun ch => shFors pk m σ ch 10
def shForsKey : List UInt8 :=
  kHash (shP pk ++ HashSig.address 0 (shTree pk m σ) Sphincs.OverPermutation.AddressType.forsRoots (shLeaf pk m σ) ++
    shRoots pk m σ)

/-! ## The hypertree -/

/-- Layer `l`'s part of the signature: its WOTS+C signature, then its path. -/
def shPart (l : ℕ) : List UInt8 :=
  let layers := (shSig σ).drop (Sphincs.OverPermutation.valueBytes +
    Sphincs.forsTreeCount * ((Sphincs.forsTreeHeight + 1) * Sphincs.OverPermutation.valueBytes))
  let lower := 4 + Sphincs.chainCount * Sphincs.OverPermutation.valueBytes + 5 * Sphincs.OverPermutation.valueBytes
  [layers.take lower, (layers.drop lower).take lower, layers.drop (2 * lower)].getD l []

/-- Layer `l`'s path's sibling `z`. -/
def shPathSib (l z : ℕ) : List UInt8 :=
  (Sphincs.OverPermutation.chunks ((shPart σ l).drop (4 + Sphincs.chainCount * Sphincs.OverPermutation.valueBytes)) Sphincs.OverPermutation.valueBytes).getD z []

/-- Layer `l`'s key's tree and leaf, its path's height. -/
def shLTree (l : ℕ) : ℕ := (Sphincs.position (shIndex pk m σ) l).1
def shLLeaf (l : ℕ) : ℕ := (Sphincs.position (shIndex pk m σ) l).2
def shHeight (l : ℕ) : ℕ := if l = 2 then 18 else 5

/-- The slot layer `l` signs: the FORS key, then the root each layer below reaches. -/
def shSigned : ℕ → List UInt8
  | 0 => shForsKey pk m σ
  | l + 1 => pathAt (shP pk) l (shLTree pk m σ l) (shLLeaf pk m σ l)
      (SlData.key ⟨shP pk, shIndex pk m σ, l, shPart σ l, shSigned l⟩) (shPathSib σ l) (shHeight l)

/-- Layer `l`'s call's data. -/
def shD (l : ℕ) : SlData := ⟨shP pk, shIndex pk m σ, l, shPart σ l, shSigned pk m σ l⟩

/-- Layer `l`'s path node `z`. -/
def shPath (l z : ℕ) : List UInt8 :=
  pathAt (shP pk) l (shLTree pk m σ l) (shLLeaf pk m σ l) (shD pk m σ l).key (shPathSib σ l) z

/-! ## The words -/

/-- A value's slot cell `j`. -/
def slotCell (v : List UInt8) (j : ℕ) : E := (Prover.bytesCells v).getD j 0

/-- The claim's cells. -/
def shCells : List E := Node.LeanSphincsClaim.cells (pk, m)

/-- The claim's hint (`sp_claim`), cell `i`. -/
def shHint (i : ℕ) : E := (Prover.spClaimHint (shCells pk m)).getD i 0

/-- The input of `canonical_claim`'s rows V1 and Q1, and of the check row A, at the honest hint. -/
noncomputable def shCanonIn : KeccakState :=
  (keccakInput (.mk { val := true, outAll := true }) (cellsOf (canonV1 (shHint pk m)))).getD
    (Vector.replicate 25 0)
noncomputable def shCanonAIn : KeccakState :=
  (keccakInput (.mk { val := true }) (cellsOf (spCanonA (shHint pk m)))).getD (Vector.replicate 25 0)

/-- `canonical_claim`'s state cell `j < 13`, Keccak-f of its rows' input, and the check row A's output
cell, at `13`. -/
noncomputable def shTmp (j : ℕ) : E :=
  if h : j < 13 then cellsOfState (keccakF1600 (shCanonIn pk m)) false ⟨j, h⟩
  else cellsOfState (keccakF1600 (shCanonAIn pk m)) false 0

/-- The FORS key's T cell `c[1] + y (key0 + SP_ROOTS_TYPE)`. -/
def shTr : E :=
  (shCells pk m).getD 1 0 + yW * (Prover.treeWord (shTree pk m σ) + Prover.indexWord (shLeaf pk m σ) +
    word spRootsType 0)

/-- Digest cell `q`'s accumulator after step `s`: the steps' constants up to `s`. -/
def shAcc (q s : ℕ) : E := wordN (xorL ((List.range (s + 1)).map fun s' => spCst s' (shKv pk m σ s') q))

/-- **The honest words of `verify_lean_sphincs`'s names** on the reader `rd`, the byte table at
`bb`, the claim at `p`. -/
noncomputable def sphHonest (rd : Reader) (bb p : E) (pk : Sphincs.PublicKey) (m : HashSig.Message)
    (σ : Sphincs.Signature) : SphName → E
  | .signer => p
  | .bb => bb
  | .c i => shHint pk m i
  | .hx j => Prover.lowWord (shHx pk m σ j)
  | .win j => Prover.count (shWin pk m σ j)
  | .rcw j k => rcWord rd (spWinMax j) (shWin pk m σ j) k
  | .rand j => (Prover.randomizerHint (shR σ)).getD j 0
  | .rcr j k => rcWord rd 255 ((shR σ).getD (16 + j) 0).toNat k
  | .rbyte j => word ((shR σ).getD (16 + j) 0).toNat 0
  | .d j => [(digestHalves (keccak256 (shInput pk m σ))).1, (digestHalves (keccak256 (shInput pk m σ))).2].getD j 0
  | .g j => (Prover.spTopWindows.map fun mask => Prover.treeWord (shIndex pk m σ / 2 ^ 10 &&& mask)).getD j 0
  | .fw i => Prover.count (shFw pk m σ i)
  | .rcf i k => rcWord rd 31 (shFw pk m σ i) k
  | .roots k => (Prover.keyGrid (shRoots pk m σ)).1.getD (k - 1) 0
  | .re j => (Prover.keyGrid (shRoots pk m σ)).2.getD j 0
  | .fsec ch j => slotCell (shSec σ ch) j
  | .fsib ch k => slotCell (shFsib σ ch (k / 2)) (k % 2)
  | .fq ch z => Prover.indexWord (shS pk m σ ch / 2 ^ 5 * 2 ^ 5 / 2 ^ z)
  | .fcur ch k => slotCell (shFors pk m σ ch (k / 2)) (k % 2)
  | .acc q s => shAcc pk m σ q s
  | .fk j => keyStates ((shCells pk m).getD 0 0 :: shTr pk m σ :: forsKeyCells (honestGrid (shRoots pk m σ))) j
  | .signed l j => slotCell (shSigned pk m σ l) j
  | .sib l k => slotCell (shPathSib σ l (k / 2)) (k % 2)
  | .cur l k => slotCell (shPath pk m σ l (k / 2)) (k % 2)
  | .leaf l j => slotCell (shD pk m σ l).key j
  | .qt k => (Prover.windowQ (shIndex pk m σ / 2 ^ 10) (Prover.spTopWindows.getD 1 0) 3 ++
      Prover.windowQ (shIndex pk m σ / 2 ^ 10) (Prover.spTopWindows.getD 2 0) 11).getD k 0
  | .junk => ofK (K.ofLane (littleEndianLane (shDigest pk m σ) 3))
  | .tmp j => shTmp pk m j
  | _ => 0

/-! ## The index's words -/

section Facts

variable {pk m σ} {rd : Reader} {bb p : E}

theorem shIndex_lt : shIndex pk m σ < 2 ^ 28 := by
  simp only [shIndex, spMdOf]
  have := (((shDigest pk m σ).getD 23 0).toNat_lt)
  have : Sphincs.OverPermutation.toNat (((shDigest pk m σ).drop 20).take 3) % 2 ^ 23 < 2 ^ 23 := Nat.mod_lt _ (by norm_num)
  omega

/-- The top leaf's three windows' bits, joined. -/
theorem top_masks {l : ℕ} (h : l < 2 ^ 18) : (l &&& 7) ^^^ (l &&& 255 * 8) ^^^ (l &&& 127 * 2 ^ 11) = l := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor, Nat.testBit_and]
  by_cases hi : i < 18
  · interval_cases i <;> (generalize l.testBit _ = t; cases t <;> decide)
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp

/-- **The bottom tree's word** at the honest pieces. -/
theorem sph_tree0 : spTree0.eval (sphHonest rd bb p pk m σ) = Prover.treeWord (shIndex pk m σ / 2 ^ 5) :=
  tree0_honest shIndex_lt

/-- **The top leaf's word** `top = g[0] + g[1] + g[2]` at the honest `G` cells. -/
theorem sph_top : spTop.eval (sphHonest rd bb p pk m σ) = Prover.treeWord (shIndex pk m σ / 2 ^ 10) := by
  show Prover.treeWord _ + Prover.treeWord _ + Prover.treeWord _ = _
  rw [← treeWord_xor, ← treeWord_xor]
  congr 1
  exact top_masks (by have := shIndex_lt (pk := pk) (m := m) (σ := σ); omega)

/-- **Layer `l`'s key word**: its tree's word and its leaf's. -/
theorem sph_key {l : ℕ} (hl : l < 3) : (spKeyTm l).eval (sphHonest rd bb p pk m σ) =
    Prover.treeWord (shLTree pk m σ l) + Prover.indexWord (shLLeaf pk m σ l) := by
  have hi := shIndex_lt (pk := pk) (m := m) (σ := σ)
  interval_cases l
  · exact key0_honest (t0 := spTree0.eval (sphHonest rd bb p pk m σ)) sph_tree0
  · exact key1_honest (top := spTop.eval (sphHonest rd bb p pk m σ)) sph_top
  · show spTop.eval _ * word (2 ^ 40) 0 = _
    rw [mul_comm]
    exact key2_honest hi (top := spTop.eval (sphHonest rd bb p pk m σ)) sph_top

/-! ## The T cells -/

/-- The honest claim cells are the claim's: `canonical_claim` rebuilds them from the hint. -/
theorem sph_cs : spCs (sphHonest rd bb p pk m σ) = Node.LeanSphincsClaim.cells (pk, m) :=
  (sp_canon_complete (pk, m) (c := fun i => sphHonest rd bb p pk m σ (.c i)) fun _ => rfl).2.2.2.2

/-- `canonical_claim`'s state cell `j` at the honest words, and the check row A's output. -/
theorem sph_tmp {j : ℕ} (h : j < 13) :
    sphHonest rd bb p pk m σ (.tmp j) = cellsOfState (keccakF1600 (shCanonIn pk m)) false ⟨j, h⟩ :=
  show shTmp pk m j = _ by simp only [shTmp, h, ↓reduceDIte]
theorem sph_tmpA : sphHonest rd bb p pk m σ (.tmp 13) = cellsOfState (keccakF1600 (shCanonAIn pk m)) false 0 :=
  show shTmp pk m 13 = _ from rfl

/-- `ep + y (x + t)`'s limbs, with `ep`'s high limb zero and `x` in `K`. -/
theorem sph_tcell_limbs {ep x : E} (hep : ep.limb 1 = 0) (hx : IsInK x) (t : ℕ) :
    (ep + yW * (x + word t 0)).limb 0 = ep.limb 0 ∧ (ep + yW * (x + word t 0)).limb 1 = x.limb 0 + K.ofBits t := by
  have hX : x + word t 0 = E.ofLimbs (x.limb 0 + K.ofBits t) 0 0 := by
    conv_lhs => rw [eq_ofK_limb hx]
    rw [ofK_eq_ofLimbs]
    show E.ofLimbs (x.limb 0 + K.ofBits t) (0 + K.ofBits 0) (0 + K.ofBits 0) = _
    rw [show K.ofBits 0 = 0 from rfl, add_zero]
  rw [hX, show yW = word 0 1 from rfl, sp_y_mul_low, limb_add, limb_add]
  simp [hep]

theorem sph_inK_tree_index (a b : ℕ) : IsInK (Prover.treeWord a + Prover.indexWord b) :=
  (isInK_iff _).mpr ⟨_, (ofK_add _ _).symm⟩

theorem shTree_lt : shTree pk m σ < 2 ^ 24 := by
  have := shIndex_lt (pk := pk) (m := m) (σ := σ)
  simp only [shTree, Sphincs.position, Sphincs.layerHeights]
  norm_num
  omega

/-- **A FORS T cell** `c[1] + y (key0 + t x^24)`: the address of the bottom layer's tree and leaf
at the type `t`. -/
theorem sph_tcell_fors {T t : ℕ} (hT : T = t * 2 ^ 24) (ht : t < 256) :
    SpTCell ((sphHonest rd bb p pk m σ) (.c 0)) ((spT0 T).eval (sphHonest rd bb p pk m σ)) (spP pk) 0
      (shTree pk m σ) t (shLeaf pk m σ) := by
  obtain ⟨hep, hep1⟩ := sp_ep_bytes (sph_cs (rd := rd) (bb := bb) (p := p) (σ := σ)) (l := 0) (by omega)
  have hk0 := sph_key (rd := rd) (bb := bb) (p := p) (pk := pk) (m := m) (σ := σ) (l := 0) (by omega)
  have hl := sph_tcell_limbs (ep := (sphHonest rd bb p pk m σ) (.c 1)) hep1
    (hk0 ▸ sph_inK_tree_index _ _) T
  refine ⟨shTree_lt, sp_c0_bytes sph_cs, ?_, ?_⟩
  · show K.toBytes ((sphHonest rd bb p pk m σ (.c 1) +
      yW * ((spKeyTm 0).eval (sphHonest rd bb p pk m σ) + word T 0)).limb 0) = _
    rw [hl.1]
    exact hep
  · show K.toBytes ((sphHonest rd bb p pk m σ (.c 1) +
      yW * ((spKeyTm 0).eval (sphHonest rd bb p pk m σ) + word T 0)).limb 1) = _
    rw [hl.2, hk0, hT]
    exact keyLane_bytes _ ht _

/-- **A path's T cell** `ep_l + y (tree_l + SP_TREE_TYPE)`: the address of layer `l`'s tree. -/
theorem sph_tcell_path {l : ℕ} (hl : l < 3) :
    SpTCell ((sphHonest rd bb p pk m σ) (.c 0)) ((spTl l).eval (sphHonest rd bb p pk m σ)) (spP pk) l
      (shLTree pk m σ l) Sphincs.OverPermutation.AddressType.tree 0 := by
  have hi := shIndex_lt (pk := pk) (m := m) (σ := σ)
  obtain ⟨hep, hep1⟩ := sp_ep_bytes (sph_cs (rd := rd) (bb := bb) (p := p) (pk := pk) (m := m) (σ := σ)) hl
  have hkl : ∀ tree : ℕ, K.toBytes ((Prover.treeWord tree).limb 0 + K.ofBits spTreeType) =
      HashSig.bigEndian 3 tree ++ HashSig.bigEndian 1 Sphincs.OverPermutation.AddressType.tree ++ HashSig.bigEndian 4 0 := by
    intro tree
    have e := keyLane_bytes tree (t := 2) (by norm_num) 0
    rwa [show Prover.indexWord 0 = 0 by simp [indexWord_eq, word_zero], add_zero] at e
  have hz : Prover.indexWord 0 = 0 := by simp [indexWord_eq, word_zero]
  have hp0 : shLTree pk m σ 0 = shIndex pk m σ / 2 ^ 5 := by
    simp [shLTree, Sphincs.position, Sphincs.layerHeights]
  have hp1 : shLTree pk m σ 1 = shIndex pk m σ / 2 ^ 10 := by
    simp [shLTree, Sphincs.position, Sphincs.layerHeights, Nat.div_div_eq_div_mul]
  have hp2 : shLTree pk m σ 2 = 0 := by
    simp [shLTree, Sphincs.position, Sphincs.layerHeights, Nat.div_div_eq_div_mul]
    omega
  interval_cases l
  · have hx : IsInK (spTree0.eval (sphHonest rd bb p pk m σ)) := by
      have := sph_inK_tree_index (shIndex pk m σ / 2 ^ 5) 0
      rw [hz, add_zero] at this
      rw [sph_tree0]; exact this
    have hT := sph_tcell_limbs (ep := (spEpTm 0).eval (sphHonest rd bb p pk m σ)) hep1 hx spTreeType
    refine ⟨by rw [hp0]; omega, sp_c0_bytes sph_cs, ?_, ?_⟩
    · show K.toBytes (((spEpTm 0).eval _ + yW * (spTree0.eval _ + word spTreeType 0)).limb 0) = _
      rw [hT.1]; exact hep
    · show K.toBytes (((spEpTm 0).eval _ + yW * (spTree0.eval _ + word spTreeType 0)).limb 1) = _
      rw [hT.2, sph_tree0, hp0]; exact hkl _
  · have hx : IsInK (spTop.eval (sphHonest rd bb p pk m σ)) := by
      have := sph_inK_tree_index (shIndex pk m σ / 2 ^ 10) 0
      rw [hz, add_zero] at this
      rw [sph_top]; exact this
    have hT := sph_tcell_limbs (ep := (spEpTm 1).eval (sphHonest rd bb p pk m σ)) hep1 hx spTreeType
    refine ⟨by rw [hp1]; omega, sp_c0_bytes sph_cs, ?_, ?_⟩
    · show K.toBytes (((spEpTm 1).eval _ + yW * (spTop.eval _ + word spTreeType 0)).limb 0) = _
      rw [hT.1]; exact hep
    · show K.toBytes (((spEpTm 1).eval _ + yW * (spTop.eval _ + word spTreeType 0)).limb 1) = _
      rw [hT.2, sph_top, hp1]; exact hkl _
  · refine ⟨by rw [hp2]; omega, sp_c0_bytes sph_cs, ?_, ?_⟩
    · show K.toBytes (((spEpTm 2).eval _ + word 0 spTreeType).limb 0) = _
      rw [limb_add]
      show K.toBytes (((spEpTm 2).eval _).limb 0 + K.ofBits 0) = _
      rw [show K.ofBits 0 = 0 from rfl, add_zero]
      exact hep
    · show K.toBytes (((spEpTm 2).eval _ + word 0 spTreeType).limb 1) = _
      rw [limb_add, hep1, zero_add, hp2]
      have e := hkl 0
      rw [show Prover.treeWord 0 = 0 by simp [treeWord_eq, word_zero], show (0 : E).limb 0 = 0 from rfl,
        zero_add] at e
      exact e

/-! ## The FORS key -/

theorem length_shRoots : (shRoots pk m σ).length = 18 * 16 := by
  rw [shRoots]
  exact (length_flatMap_range (f := fun ch => shFors pk m σ ch 10) (k := 18) (fun _ => length_forsAt _) 16).trans
    (Nat.mul_comm _ _)

/-- **The FORS key's grid** at the honest words: the honest grid of the roots. -/
theorem sph_root_grid {k : ℕ} (hk : k < 19) :
    (spRoot k).eval (sphHonest rd bb p pk m σ) = honestGrid (shRoots pk m σ) k := by
  have hl := length_shRoots (pk := pk) (m := m) (σ := σ)
  have h19 : spRootCells = 19 := rfl
  unfold spRoot
  by_cases h0 : k = 0
  · subst h0
    rw [ite_eq_left rfl, honestGrid_zero (by rw [hl]; norm_num)]
    show yW * (Prover.keyGrid (shRoots pk m σ)).2.getD 0 0 = _
    simp only [Prover.keyGrid, List.getD_cons_zero]
    rw [y_mul_ofK]
    rfl
  · rw [ite_eq_right h0]
    by_cases h18 : k = spRootCells - 1
    · rw [ite_eq_left h18, h19] at *
      subst h18
      rw [honestGrid_edge (by rw [hl]) (by rw [hl]; decide) (by norm_num)]
      show (Prover.keyGrid (shRoots pk m σ)).2.getD 1 0 + word 0 1 = _
      have hx : IsInK ((Prover.keyGrid (shRoots pk m σ)).2.getD 1 0) := by
        simp only [Prover.keyGrid, hl, show (8 + 18 * 16) % 16 = 8 from rfl, ↓reduceIte, List.getD_cons_succ,
          List.getD_cons_zero]
        exact Value.ofK_isInK _
      conv_lhs => rw [eq_ofK_limb hx]
      rw [ofK_eq_ofLimbs]
      show E.ofLimbs (_ + K.ofBits 0) (0 + K.ofBits 1) (0 + K.ofBits 0) = _
      rw [show K.ofBits 0 = 0 from rfl]
      simp only [add_zero, zero_add]
    · rw [ite_eq_right h18]
      exact honestGrid_hint _ (by omega) (by rw [hl]; omega)

/-- The FORS key's T cell at the honest words is `shTr`. -/
theorem sph_tr : (spT0 spRootsType).eval (sphHonest rd bb p pk m σ) = shTr pk m σ := by
  show _ + yW * ((spKeyTm 0).eval _ + word spRootsType 0) = _
  rw [sph_key (by omega)]
  rfl

/-! ### Top limbs -/

theorem slotCell_limb2 (v : List UInt8) (j : ℕ) : (slotCell v j).limb 2 = 0 := bytesCells_limb2 _ _

theorem word_isInK (n : ℕ) : IsInK (word n 0) := (isInK_iff _).mpr ⟨K.ofBits n, by rw [ofK_eq_ofLimbs]; rfl⟩

theorem sph_c_top (i : ℕ) : (sphHonest rd bb p pk m σ (.c i)).limb 2 = 0 := sp_hint_limb2 _ i

theorem sph_root_top (k : ℕ) : ((spRoot k).eval (sphHonest rd bb p pk m σ)).limb 2 = 0 := by
  by_cases hk : k < 19
  · rw [sph_root_grid hk]
    rfl
  · simp only [spRoot, show k ≠ 0 by omega, show k ≠ spRootCells - 1 by (show k ≠ 18; omega), ↓reduceIte, Tm.eval]
    show ((Prover.keyGrid (shRoots pk m σ)).1.getD (k - 1) 0).limb 2 = 0
    simp only [Prover.keyGrid]
    exact map_getD_limb2 (fun _ ↦ rfl) _ _

theorem sph_ep_top (l : ℕ) : ((spEpTm l).eval (sphHonest rd bb p pk m σ)).limb 2 = 0 := by
  unfold spEpTm
  split
  · exact sph_c_top 1
  · simp only [Tm.eval]
    rw [limb_add, sph_c_top, show (word (l * 2 ^ 16) 0).limb 2 = 0 from rfl, add_zero]

theorem sph_T0_top (t : ℕ) : ((spT0 t).eval (sphHonest rd bb p pk m σ)).limb 2 = 0 := by
  show (sphHonest rd bb p pk m σ (.c 1) + yW * ((spKeyTm 0).eval _ + word t 0)).limb 2 = 0
  rw [limb_add, sph_c_top, sph_key (by omega),
    yW_mul_limb2 (isInK_add (sph_inK_tree_index _ _) (word_isInK _)), add_zero]

theorem sph_Tl_top {l : ℕ} (hl : l < 3) : ((spTl l).eval (sphHonest rd bb p pk m σ)).limb 2 = 0 := by
  have hz : Prover.indexWord 0 = 0 := by simp [indexWord_eq, word_zero]
  have hK : ∀ a, IsInK (Prover.treeWord a) := fun a ↦ by
    have := sph_inK_tree_index a 0
    rwa [hz, add_zero] at this
  interval_cases l
  · show ((spEpTm 0).eval _ + yW * (spTree0.eval _ + word spTreeType 0)).limb 2 = 0
    rw [limb_add, sph_ep_top, sph_tree0, yW_mul_limb2 (isInK_add (hK _) (word_isInK _)), add_zero]
  · show ((spEpTm 1).eval _ + yW * (spTop.eval _ + word spTreeType 0)).limb 2 = 0
    rw [limb_add, sph_ep_top, sph_top, yW_mul_limb2 (isInK_add (hK _) (word_isInK _)), add_zero]
  · show ((spEpTm 2).eval _ + word 0 spTreeType).limb 2 = 0
    rw [limb_add, sph_ep_top, show (word 0 spTreeType).limb 2 = 0 from rfl, add_zero]

/-- **The FORS key's rows hold at the honest words.** -/
theorem sph_fors_key : Cmd.SatList rd (sphHonest rd bb p pk m σ) spForsKey := by
  have hl := length_shRoots (pk := pk) (m := m) (σ := σ)
  have hcells : forsKeyCells (fun k => (spRoot k).eval (sphHonest rd bb p pk m σ)) =
      forsKeyCells (honestGrid (shRoots pk m σ)) := by
    unfold forsKeyCells
    congr 1
    exact List.map_congr_left fun k hk => sph_root_grid (List.mem_range.mp hk)
  have hflat : (List.range 16).flatMap (gridValue fun k => (spRoot k).eval (sphHonest rd bb p pk m σ)) =
      shRoots pk m σ := by
    rw [← gridValues_honest hl]
    refine List.flatMap_congr fun i hi => ?_
    have hi := List.mem_range.mp hi
    unfold gridValue
    dsimp only
    rw [sph_root_grid (k := (8 + 18 * i) / 16) (by omega), sph_root_grid (k := (8 + 18 * i) / 16 + 1) (by omega)]
  have hre : ∀ j, IsInK ((sphHonest rd bb p pk m σ) (.re j)) := fun j => by
    show IsInK ((Prover.keyGrid (shRoots pk m σ)).2.getD j 0)
    simp only [Prover.keyGrid, hl, show (8 + 18 * 16) % 16 = 8 from rfl, ↓reduceIte]
    rcases j with _ | _ | j
    · exact Value.ofK_isInK _
    · exact Value.ofK_isInK _
    · exact (isInK_iff _).mpr ⟨0, rfl⟩
  have hlen : (shForsKey pk m σ).length = 18 := by
    simp [shForsKey, kHash, digestBytes_length]
  have hpre := (sph_tcell_fors (rd := rd) (bb := bb) (p := p) (pk := pk) (m := m) (σ := σ)
    (T := spRootsType) (t := 4) rfl (by norm_num)).zero
  refine sph_fors_key_holds (hre 0) (hre 1) (fun k _ => by rw [sph_tr, hcells]; rfl) ?_ (sph_c_top 0)
    (sph_T0_top _) sph_root_top (slotCell_limb2 _ _) (slotCell_limb2 _ _)
  refine ((bytesCells_slot hlen).1).trans ?_
  rw [hpre, hflat]
  rfl

end Facts

end
end LeanVM.Guest.B1.Sig
