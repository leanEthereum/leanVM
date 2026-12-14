/-
  LeanVM.Guest.B1.Sig.SphincsHints

  A leanSPHINCS signature's hints, as `verify_lean_sphincs` and its layers' calls pop them.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsHonestWords
public import LeanVM.Guest.Pops
import LeanVM.Guest.B1.Sig.SphincsHonestFors
import LeanVM.Guest.B1.Sig.SphincsHonestVerify
import LeanVM.Guest.B1.Sig.SpRows
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

/-!
# A leanSPHINCS signature's hints, in the guest's order

`Prover.sphincsHints` pushes a signature's hints stream by stream; `verify_lean_sphincs` pops them
in its own order, each layer's call popping that layer's (`slHints`): the claim's hint, the
index's pieces and windows, the randomizer, the top windows' parts, the FORS windows, the FORS key's
grid and edges, the FORS trees, then each layer's path siblings before the layer's own entries, the
top layer's `Q` cells and the digest's unused lane (`sphSegPops`). Each entry is written as the
honest words of the names it fills (`sphHonest`), which are the hints (`sphincsHints_eq`), so the
two orders agree stream by stream (`sphSegPops_sameStreams`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Protocol.Verifier LeanVM.Guest.Memory LeanVM.Guest.Value.Keccak LeanVM.Protocol.KeccakHash

@[expose] public section

/-! ## Lists -/

theorem range_map_getD {α : Type} {l : List α} {n : ℕ} (d : α) (h : l.length = n) :
    (List.range n).map (fun i => l.getD i d) = l := by
  subst h
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-- Pairs over `n` are a run over `2 n`. -/
theorem flatMap_pair {α : Type} (f : ℕ → ℕ → α) :
    ∀ n, (List.range n).flatMap (fun z => [f z 0, f z 1]) = (List.range (2 * n)).map fun k => f (k / 2) (k % 2)
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, flatMap_pair f n, show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
      List.range_succ, List.range_succ, List.map_append, List.map_append, List.append_assoc]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil,
      List.singleton_append]
    rw [show 2 * n / 2 = n by omega, show 2 * n % 2 = 0 by omega, show (2 * n + 1) / 2 = n by omega,
      show (2 * n + 1) % 2 = 1 by omega]

theorem zip_range {α β : Type} {a : List α} {b : List β} {n : ℕ} (da : α) (db : β) (ha : a.length = n)
    (hb : b.length = n) : a.zip b = (List.range n).map fun i => (a.getD i da, b.getD i db) := by
  refine List.ext_getElem (by simp [ha, hb]) fun i h1 h2 => ?_
  simp only [List.length_zip, ha, hb, Nat.min_self] at h1
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < a.length by omega),
    List.getElem?_eq_getElem (show i < b.length by omega)]

/-- `n` chunks of `k` bytes. -/
theorem length_chunks_mul {x : HashSig.HashInput} {k n : ℕ} (hk : 0 < k) (hx : x.length = k * n) :
    (Sphincs.OverPermutation.chunks x k).length = n := by
  simp only [Sphincs.OverPermutation.chunks, List.length_map, List.length_range, hx]
  rw [show k * n + k - 1 = (k - 1) + k * n by omega, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt (by omega),
    Nat.zero_add]

theorem chunks_range {x : HashSig.HashInput} {k n : ℕ} (hk : 0 < k) (hx : x.length = k * n) :
    Sphincs.OverPermutation.chunks x k = (List.range n).map fun z => (Sphincs.OverPermutation.chunks x k).getD z [] :=
  (range_map_getD [] (length_chunks_mul hk hx)).symm

/-- A value's two cells. -/
theorem length_bytesCells (v : List UInt8) : (Prover.bytesCells v).length = 2 := by
  simp only [Prover.bytesCells, Prover.cellsOfBytes, List.length_map, List.length_range, List.length_append,
    List.length_take, List.length_replicate]
  omega

theorem bytesCells_pair (v : List UInt8) : Prover.bytesCells v = [slotCell v 0, slotCell v 1] :=
  (range_map_getD 0 (length_bytesCells v)).symm

/-- Values' cells, in turn. -/
theorem flatMap_bytesCells {L : List (List UInt8)} {n : ℕ} (hL : L.length = n) :
    L.flatMap Prover.bytesCells = (List.range (2 * n)).map fun k => slotCell (L.getD (k / 2) []) (k % 2) := by
  conv_lhs => rw [← range_map_getD [] hL, List.flatMap_map]
  simp only [bytesCells_pair]
  exact flatMap_pair (fun z j => slotCell (L.getD z []) j) n

/-! ## A layer's entries -/

/-- **A layer's entries as `sp_layer` pops them**: its counter's bytes in the exponent, its key's
grid and edge, its digits in the exponent, then every chain's start. -/
def slHints (D : SlData) : List Pop :=
  [("sp_ctr", Prover.exponentBytes D.ctr), ("sp_stream", (Prover.keyGrid D.ends).1),
    ("sp_stream_lane", (Prover.keyGrid D.ends).2), ("sp_digits", D.digits.map Prover.count),
    ("wots_chain", D.values.flatMap Prover.bytesCells)]

/-- **One layer's hints** are its entries, then its path's siblings; it reaches the climb from its
key. -/
theorem sphincsLayer_eq (P : List UInt8) (index l : ℕ) (sig signed : List UInt8)
    (hs : sig.length = 652 + 18 * Sphincs.layerHeights.getD l 0) :
    Prover.sphincsLayer P index l sig signed =
      (slHints ⟨P, index, l, sig, signed⟩ ++
        [("sp_sibs", (Sphincs.OverPermutation.chunks (sig.drop (4 + Sphincs.chainCount * Sphincs.OverPermutation.valueBytes))
          Sphincs.OverPermutation.valueBytes).flatMap Prover.bytesCells)],
        Id.run (Sphincs.OverPermutation.climb (Sphincs.OverPermutation.treeNode (m := Id) keccakF1600 P l (SlData.tree ⟨P, index, l, sig, signed⟩))
          (SlData.key ⟨P, index, l, sig, signed⟩) (SlData.leaf ⟨P, index, l, sig, signed⟩)
          (Sphincs.OverPermutation.chunks (sig.drop (4 + Sphincs.chainCount * Sphincs.OverPermutation.valueBytes)) Sphincs.OverPermutation.valueBytes))) := by
  have hpath : HashSig.chunks (Sphincs.layerHeights.getD l 0) HashSig.valueBytes
      (sig.drop (4 + Sphincs.chainCount * HashSig.valueBytes)) =
      Sphincs.OverPermutation.chunks (sig.drop (4 + Sphincs.chainCount * Sphincs.OverPermutation.valueBytes))
        Sphincs.OverPermutation.valueBytes := by
    rw [Sphincs.Bridge.oldChunks_eq]
    simp only [List.length_drop, hs, show HashSig.valueBytes = 18 from rfl,
      show Sphincs.OverPermutation.valueBytes = 18 from rfl, show Sphincs.chainCount = 36 from rfl]
    congr 1; omega
  have hval : HashSig.chunks Sphincs.chainCount HashSig.valueBytes (sig.drop 4) =
      Sphincs.OverPermutation.chunks ((sig.take 652).drop 4) Sphincs.OverPermutation.valueBytes := by
    simp only [Sphincs.Bridge.oldChunks_eq, List.drop_take, List.length_take,
      List.length_drop, show HashSig.valueBytes = 18 from rfl,
      show Sphincs.OverPermutation.valueBytes = 18 from rfl, show Sphincs.chainCount = 36 from rfl]
    rw [show (min (652 - 4) (sig.length - 4) + 18 - 1) / 18 = 36 by omega,
      Sphincs.Bridge.chunks_take 36 18 _ _ (by omega)]
  unfold Prover.sphincsLayer slHints SlData.ends SlData.key SlData.values SlData.ctr SlData.wots
    SlData.digits SlData.tree SlData.leaf
  simp only [hpath, hval, SlData.ctr, SlData.wots, SlData.ends, SlData.values, SlData.digits,
    SlData.tree, SlData.leaf,
    show 4 + Sphincs.chainCount * Sphincs.OverPermutation.valueBytes = 652 from rfl,
    List.take_take, show min 4 652 = 4 from rfl, ← Sphincs.Bridge.sphincs_digits_eq,
    ← Sphincs.Bridge.sphincs_chain_eq]
  generalize Sphincs.position index l = q
  obtain ⟨tree, leaf⟩ := q
  dsimp only
  rw [← Sphincs.Bridge.treeNode_eq, ← Sphincs.Bridge.climb_eq]
  rfl

/-! ## The entries in the guest's order -/

variable (pk : Sphincs.PublicKey) (m : HashSig.Message) (σ : Sphincs.Signature)

/-- Layer `l`'s entries. -/
def spLayerPops (l : ℕ) : List Pop := slHints (shD pk m σ l)

/-- The first entries: the claim's hint, the index's pieces and windows, the randomizer, the top
windows' parts, the FORS windows, the FORS key's grid and edges. -/
def eClaim : Pop := ("sp_claim", (List.range 18).map fun i => (Prover.spClaimHint (shCells pk m)).getD i 0)
def eIndex : Pop := ("sp_index", (List.range 5).map fun j => Prover.lowWord (shHx pk m σ j))
def eWins : Pop := ("sp_index_windows", (List.range 5).map fun j => Prover.count (shWin pk m σ j))
def eRand : Pop := ("sp_rand", (List.range 3).map fun j => (Prover.randomizerHint (shR σ)).getD j 0)
def eG : Pop := ("sp_g", (List.range 3).map fun j =>
  (Prover.spTopWindows.map fun mask => Prover.treeWord (shIndex pk m σ / 2 ^ 10 &&& mask)).getD j 0)
def eFw : Pop := ("sp_fors_windows", (List.range 32).map fun i => Prover.count (shFw pk m σ i))
def eRoots : Pop := ("sp_roots", (List.range 17).map fun k => (Prover.keyGrid (shRoots pk m σ)).1.getD (k + 1 - 1) 0)
def eEdges : Pop := ("sp_roots_edges", (List.range 2).map fun j => (Prover.keyGrid (shRoots pk m σ)).2.getD j 0)

/-- FORS tree `ch`'s entries: its secret, its siblings, its `Q` cells. -/
def eFors (ch : ℕ) : List Pop :=
  [("sp_fors", (List.range 2).map fun j => slotCell (shSec σ ch) j),
    ("sp_fors_sibs", (List.range 20).map fun k => slotCell (shFsib σ ch (k / 2)) (k % 2)),
    ("sp_fors_q", (List.range 6).map fun z => Prover.indexWord (shS pk m σ ch / 2 ^ 5 * 2 ^ 5 / 2 ^ z))]

/-- Layer `l`'s path siblings. -/
def eSibs (l : ℕ) : Pop := ("sp_sibs", (List.range (2 * shHeight l)).map fun k => slotCell (shPathSib σ l (k / 2)) (k % 2))

/-- The top layer's `Q` cells and the digest's unused lane. -/
def eTopQ : Pop := ("sp_top_q", (List.range 14).map fun k =>
  (Prover.windowQ (shIndex pk m σ / 2 ^ 10) (Prover.spTopWindows.getD 1 0) 3 ++
    Prover.windowQ (shIndex pk m σ / 2 ^ 10) (Prover.spTopWindows.getD 2 0) 11).getD k 0)
def eJunk : Pop := ("sp_junk", (List.range 1).map fun _ => ofK (K.ofLane (littleEndianLane (shDigest pk m σ) 3)))

/-- **`verify_lean_sphincs`'s entries in its order**, each layer's own spliced in after its path's
siblings. -/
def sphSegPops : List Pop :=
  [eClaim pk m, eIndex pk m σ, eWins pk m σ, eRand σ, eG pk m σ, eFw pk m σ, eRoots pk m σ, eEdges pk m σ] ++
    (List.range 16).flatMap (eFors pk m σ) ++
    (eSibs σ 0 :: (spLayerPops pk m σ 0 ++ (eSibs σ 1 :: (spLayerPops pk m σ 1 ++ (eSibs σ 2 ::
      (spLayerPops pk m σ 2 ++ [eTopQ pk m σ, eJunk pk m σ]))))))

/-- The hints in their order, in the same entries. -/
def sphHintsNF : List Pop :=
  [eClaim pk m, eIndex pk m σ, eWins pk m σ, eRand σ, eFw pk m σ, eJunk pk m σ, eG pk m σ, eTopQ pk m σ] ++
    (List.range 16).flatMap (eFors pk m σ) ++ [eRoots pk m σ, eEdges pk m σ] ++
    ((spLayerPops pk m σ 0 ++ [eSibs σ 0]) ++ (spLayerPops pk m σ 1 ++ [eSibs σ 1]) ++
      (spLayerPops pk m σ 2 ++ [eSibs σ 2]))

/-! ## The hints, entry by entry -/

section Hints

variable {pk m σ}

/-- The FORS openings, `11` values each. -/
def shOpenings (σ : Sphincs.Signature) : List (List UInt8) :=
  Sphincs.OverPermutation.chunks (((shSig σ).drop Sphincs.OverPermutation.valueBytes).take
    (Sphincs.forsTreeCount * ((Sphincs.forsTreeHeight + 1) * Sphincs.OverPermutation.valueBytes)))
    ((Sphincs.forsTreeHeight + 1) * Sphincs.OverPermutation.valueBytes)

theorem shOpenings_range : shOpenings σ = (List.range 16).map (shOpen σ) := shFors_chunks

theorem length_shIndices : (shIndices pk m σ).length = 16 := by
  simp [shIndices, spMdOf, Sphincs.forsTreeCount]

/-- **The FORS trees' roots** as the hints compute them. -/
theorem roots_eq :
    (((shIndices pk m σ).zip (shOpenings σ)).zipIdx.map fun (q : (ℕ × List UInt8) × ℕ) ↦
      Id.run (Sphincs.OverPermutation.climb (Sphincs.OverPermutation.forsNode (m := Id) keccakF1600 (shP pk) (shTree pk m σ) (shLeaf pk m σ) q.2)
        (Id.run (Sphincs.OverPermutation.forsNode (m := Id) keccakF1600 (shP pk) (shTree pk m σ) (shLeaf pk m σ) q.2 0 q.1.1
          (q.1.2.take Sphincs.OverPermutation.valueBytes))) q.1.1
        (Sphincs.OverPermutation.chunks (q.1.2.drop Sphincs.OverPermutation.valueBytes) Sphincs.OverPermutation.valueBytes))).flatten = shRoots pk m σ := by
  rw [zip_range 0 [] length_shIndices (by rw [shOpenings_range]; simp), zipIdx_map_range, List.map_map,
    shRoots, List.flatMap_def]
  congr 1
  refine List.map_congr_left fun ch hch => ?_
  have hch := List.mem_range.mp hch
  show Id.run (Sphincs.OverPermutation.climb _ _ (shS pk m σ ch)
    (Sphincs.OverPermutation.chunks ((shOpen σ ch).drop Sphincs.OverPermutation.valueBytes) Sphincs.OverPermutation.valueBytes)) = _
  rw [shOpen_chunks hch]
  exact climb_climbAt _ _ _ _ 10

/-- The FORS windows' entry. -/
theorem fw_eq : (shIndices pk m σ).flatMap (fun s ↦
    [Prover.count (s % 2 ^ (Sphincs.forsTreeHeight / 2)), Prover.count (s / 2 ^ (Sphincs.forsTreeHeight / 2))]) =
    (List.range 32).map fun i => Prover.count (shFw pk m σ i) := by
  rw [shIndices_eq, List.flatMap_map]
  have e := flatMap_pair (fun z j => Prover.count (if j = 0 then shS pk m σ z % 2 ^ 5 else shS pk m σ z / 2 ^ 5)) 16
  simp only [↓reduceIte, one_ne_zero] at e
  refine e.trans (List.map_congr_left fun i _ => ?_)
  simp only [shFw]

/-- The FORS trees' entries. -/
theorem fors_eq : ((shIndices pk m σ).zip (shOpenings σ)).flatMap (fun (q : ℕ × List UInt8) ↦
    [("sp_fors", Prover.bytesCells (q.2.take Sphincs.OverPermutation.valueBytes)),
      ("sp_fors_sibs", (Sphincs.OverPermutation.chunks (q.2.drop Sphincs.OverPermutation.valueBytes) Sphincs.OverPermutation.valueBytes).flatMap Prover.bytesCells),
      ("sp_fors_q", (List.range (Sphincs.forsTreeHeight / 2 + 1)).map fun z ↦
        Prover.indexWord (q.1 / 2 ^ (Sphincs.forsTreeHeight / 2) * 2 ^ (Sphincs.forsTreeHeight / 2) / 2 ^ z))]) =
    (List.range 16).flatMap (eFors pk m σ) := by
  rw [zip_range 0 [] length_shIndices (by rw [shOpenings_range]; simp), List.flatMap_map]
  refine List.flatMap_congr fun ch hch => ?_
  have hch := List.mem_range.mp hch
  have h5 : Sphincs.forsTreeHeight / 2 = 5 := rfl
  simp only [h5, show (shOpenings σ).getD ch [] = shOpen σ ch from rfl,
    show (shIndices pk m σ).getD ch 0 = shS pk m σ ch from rfl, shOpen_chunks hch, List.flatMap_map,
    bytesCells_pair]
  rw [flatMap_pair (fun z j => slotCell (shFsib σ ch z) j) 10]
  rfl

/-- The FORS key, as the hints compute it, signed by the bottom layer. -/
theorem forsKey_eq : Id.run (Sphincs.OverPermutation.tweakableHash (m := Id) keccakF1600 (shP pk)
    (HashSig.address 0 (shTree pk m σ) Sphincs.OverPermutation.AddressType.forsRoots (shLeaf pk m σ)) (shRoots pk m σ)) =
    shSigned pk m σ 0 := rfl

theorem length_shPart_drop {l : ℕ} (hl : l < 3) :
    ((shPart σ l).drop (4 + Sphincs.chainCount * Sphincs.OverPermutation.valueBytes)).length = Sphincs.OverPermutation.valueBytes * shHeight l := by
  interval_cases l <;>
    simp [shPart, shHeight, length_shSig, Sphincs.chainCount, Sphincs.OverPermutation.valueBytes, Sphincs.forsTreeCount,
      Sphincs.forsTreeHeight]

/-- **Layer `l`'s hints**: its entries, its path's siblings; it reaches the slot the layer above
signs. -/
theorem layer_hints {l : ℕ} (hl : l < 3) :
    Prover.sphincsLayer (shP pk) (shIndex pk m σ) l (shPart σ l) (shSigned pk m σ l) =
      (spLayerPops pk m σ l ++ [eSibs σ l], shSigned pk m σ (l + 1)) := by
  have hc := chunks_range (by decide) (length_shPart_drop (σ := σ) hl)
  rw [sphincsLayer_eq _ _ _ _ _ (by rw [length_shPart (σ := σ) hl]; interval_cases l <;> rfl), flatMap_bytesCells (n := shHeight l) (by rw [hc]; simp)]
  refine Prod.ext rfl ?_
  show Id.run (Sphincs.OverPermutation.climb _ _ _ (Sphincs.OverPermutation.chunks ((shPart σ l).drop (4 + Sphincs.chainCount * Sphincs.OverPermutation.valueBytes))
    Sphincs.OverPermutation.valueBytes)) = _
  rw [hc]
  exact climb_climbAt _ _ _ _ _

/-- The top layer's `Q` cells' entry. -/
theorem topQ_eq : Prover.windowQ (shIndex pk m σ / 2 ^ 10) (Prover.spTopWindows.getD 1 0) 3 ++
    Prover.windowQ (shIndex pk m σ / 2 ^ 10) (Prover.spTopWindows.getD 2 0) 11 = (eTopQ pk m σ).2 :=
  (range_map_getD 0 (by simp [Prover.windowQ])).symm

theorem roots_entry : (Prover.keyGrid (shRoots pk m σ)).1 = (eRoots pk m σ).2 := by
  refine (range_map_getD 0 ?_).symm
  simp [Prover.keyGrid, length_shRoots]

theorem edges_entry : (Prover.keyGrid (shRoots pk m σ)).2 = (eEdges pk m σ).2 := by
  refine (range_map_getD 0 ?_).symm
  simp [Prover.keyGrid, length_shRoots]

/-- The FORS trees' roots as the hints compute them. -/
def rawRoots : List (List UInt8) :=
  ((shIndices pk m σ).zip (shOpenings σ)).zipIdx.map fun (q : (ℕ × List UInt8) × ℕ) ↦
    Id.run (Sphincs.OverPermutation.climb (Sphincs.OverPermutation.forsNode (m := Id) keccakF1600 (shP pk) (shTree pk m σ) (shLeaf pk m σ) q.2)
      (Id.run (Sphincs.OverPermutation.forsNode (m := Id) keccakF1600 (shP pk) (shTree pk m σ) (shLeaf pk m σ) q.2 0 q.1.1
        (q.1.2.take Sphincs.OverPermutation.valueBytes))) q.1.1
      (Sphincs.OverPermutation.chunks (q.1.2.drop Sphincs.OverPermutation.valueBytes) Sphincs.OverPermutation.valueBytes))

theorem rawRoots_eq : (rawRoots (pk := pk) (m := m) (σ := σ)).flatten = shRoots pk m σ := roots_eq

/-- A layer's hints and the slot it reaches, from the slot it signs. -/
def rawLayer (l : ℕ) (s : List UInt8) : List Pop × List UInt8 :=
  Prover.sphincsLayer (shP pk) (shIndex pk m σ) l (shPart σ l) s

/-- The FORS key from the roots `r`. -/
def rawKey (r : List UInt8) : List UInt8 :=
  Id.run (Sphincs.OverPermutation.tweakableHash (m := Id) keccakF1600 (shP pk)
    (HashSig.address 0 (shTree pk m σ) Sphincs.OverPermutation.AddressType.forsRoots (shLeaf pk m σ)) r)

theorem index_entry : [shIndex pk m σ % 2 ^ 5, shIndex pk m σ / 2 ^ 5 % 2 ^ 5, shIndex pk m σ / 2 ^ 10,
    shIndex pk m σ / 2 ^ 10 / 2 ^ 3, shIndex pk m σ / 2 ^ 10 / 2 ^ 11].map Prover.lowWord = (eIndex pk m σ).2 := rfl

theorem wins_entry : [shByte pk m σ 23, shByte pk m σ 22 % 2 ^ 5, shByte pk m σ 22 / 2 ^ 5, shByte pk m σ 21,
    shByte pk m σ 20].map Prover.count = (eWins pk m σ).2 := rfl

theorem claim_entry : Prover.spClaimHint (Node.LeanSphincsClaim.cells (pk, m)) = (eClaim pk m).2 := rfl

theorem rand_entry : Prover.randomizerHint (shR σ) = (eRand σ).2 := rfl

theorem g_entry : Prover.spTopWindows.map (fun mask ↦ Prover.treeWord (shIndex pk m σ / 2 ^ 10 &&& mask)) =
    (eG pk m σ).2 := rfl

theorem junk_entry : [ofK (K.ofLane (littleEndianLane (shDigest pk m σ) 3))] = (eJunk pk m σ).2 := rfl

/-- The signature's FORS openings, as the statement reads them, are `shOpenings`. -/
theorem forsOpenings_eq : σ.forsOpenings = shOpenings σ := by
  have hs := length_shSig (σ := σ)
  simp only [Sphincs.Signature.forsOpenings, shOpenings, shSig] at hs ⊢
  rw [Sphincs.Bridge.oldChunks_eq]
  simp only [List.length_take, List.length_drop, hs, show HashSig.valueBytes = 18 from rfl,
    show Sphincs.OverPermutation.valueBytes = 18 from rfl, show Sphincs.forsOpeningBytes = 198 from rfl,
    show Sphincs.forsTreeCount = 16 from rfl, show Sphincs.forsTreeHeight = 10 from rfl]
  rw [show (min (16 * ((10 + 1) * 18)) (5646 - 18) + (10 + 1) * 18 - 1) / ((10 + 1) * 18) = 16 from rfl,
    Sphincs.Bridge.chunks_take 16 198 _ _ (by decide)]

/-- An opening's siblings, as the statement reads them. -/
theorem siblings_eq {o : List UInt8} (ho : o ∈ shOpenings σ) :
    HashSig.chunks Sphincs.forsTreeHeight HashSig.valueBytes (o.drop HashSig.valueBytes) =
      Sphincs.OverPermutation.chunks (o.drop Sphincs.OverPermutation.valueBytes)
        Sphincs.OverPermutation.valueBytes := by
  rw [shOpenings_range] at ho
  obtain ⟨ch, hch, rfl⟩ := List.mem_map.mp ho
  have hl := length_shOpen (σ := σ) (List.mem_range.mp hch)
  rw [Sphincs.Bridge.oldChunks_eq]
  simp only [List.length_drop, hl, show HashSig.valueBytes = 18 from rfl,
    show Sphincs.OverPermutation.valueBytes = 18 from rfl, show Sphincs.forsTreeHeight = 10 from rfl]

/-- Layer `l`'s part of the signature, as the statement reads it. -/
theorem layer_eq_shPart : (List.range Sphincs.layerHeights.length).map σ.layer =
    [shPart σ 0, shPart σ 1, shPart σ 2] := by
  have hs := length_shSig (σ := σ)
  simp only [shSig] at hs
  have h2 : (σ.bytes.toList.drop 4670).take 976 = σ.bytes.toList.drop 4670 :=
    List.take_of_length_le (by simp [hs])
  simp only [show List.range Sphincs.layerHeights.length = [0, 1, 2] from rfl, List.map_cons,
    List.map_nil, Sphincs.Signature.layer, shPart, shSig, List.drop_drop, List.getD_cons_zero,
    List.getD_cons_succ]
  simp only [show HashSig.valueBytes = 18 from rfl, show Sphincs.OverPermutation.valueBytes = 18 from rfl,
    show Sphincs.forsOpeningBytes = 198 from rfl, show Sphincs.forsTreeCount = 16 from rfl,
    show Sphincs.forsTreeHeight = 10 from rfl, show Sphincs.chainCount = 36 from rfl,
    show Sphincs.layerBytes 0 = 742 from rfl, show Sphincs.layerBytes 1 = 742 from rfl,
    show Sphincs.layerBytes 2 = 976 from rfl,
    show ((List.range 0).map Sphincs.layerBytes).sum = 0 from rfl,
    show ((List.range 1).map Sphincs.layerBytes).sum = 742 from rfl,
    show ((List.range 2).map Sphincs.layerBytes).sum = 1484 from rfl, Nat.reduceAdd, Nat.reduceMul, h2]

/-- **The signature's hints**, in the entries of `sphSegPops`. -/
theorem sphincsHints_eq : Prover.sphincsHints pk m σ = sphHintsNF pk m σ := by
  have e : Prover.sphincsHints pk m σ =
      [("sp_claim", Prover.spClaimHint (Node.LeanSphincsClaim.cells (pk, m))),
        ("sp_index", [shIndex pk m σ % 2 ^ 5, shIndex pk m σ / 2 ^ 5 % 2 ^ 5, shIndex pk m σ / 2 ^ 10,
          shIndex pk m σ / 2 ^ 10 / 2 ^ 3, shIndex pk m σ / 2 ^ 10 / 2 ^ 11].map Prover.lowWord),
        ("sp_index_windows", [shByte pk m σ 23, shByte pk m σ 22 % 2 ^ 5, shByte pk m σ 22 / 2 ^ 5, shByte pk m σ 21,
          shByte pk m σ 20].map Prover.count),
        ("sp_rand", Prover.randomizerHint (shR σ)),
        ("sp_fors_windows", (shIndices pk m σ).flatMap (fun s ↦
          [Prover.count (s % 2 ^ (Sphincs.forsTreeHeight / 2)), Prover.count (s / 2 ^ (Sphincs.forsTreeHeight / 2))])),
        ("sp_junk", [ofK (K.ofLane (littleEndianLane (shDigest pk m σ) 3))]),
        ("sp_g", Prover.spTopWindows.map fun mask ↦ Prover.treeWord (shIndex pk m σ / 2 ^ 10 &&& mask)),
        ("sp_top_q", Prover.windowQ (shIndex pk m σ / 2 ^ 10) (Prover.spTopWindows.getD 1 0) 3 ++
          Prover.windowQ (shIndex pk m σ / 2 ^ 10) (Prover.spTopWindows.getD 2 0) 11)] ++
      ((shIndices pk m σ).zip (shOpenings σ)).flatMap (fun (q : ℕ × List UInt8) ↦
        [("sp_fors", Prover.bytesCells (q.2.take Sphincs.OverPermutation.valueBytes)),
          ("sp_fors_sibs", (Sphincs.OverPermutation.chunks (q.2.drop Sphincs.OverPermutation.valueBytes) Sphincs.OverPermutation.valueBytes).flatMap Prover.bytesCells),
          ("sp_fors_q", (List.range (Sphincs.forsTreeHeight / 2 + 1)).map fun z ↦
            Prover.indexWord (q.1 / 2 ^ (Sphincs.forsTreeHeight / 2) * 2 ^ (Sphincs.forsTreeHeight / 2) / 2 ^ z))]) ++
      [("sp_roots", (Prover.keyGrid (rawRoots (pk := pk) (m := m) (σ := σ)).flatten).1),
        ("sp_roots_edges", (Prover.keyGrid (rawRoots (pk := pk) (m := m) (σ := σ)).flatten).2)] ++
      ((([] ++ (rawLayer (pk := pk) (m := m) (σ := σ) 0 (rawKey (pk := pk) (m := m) (σ := σ) (rawRoots (pk := pk) (m := m) (σ := σ)).flatten)).1) ++
        (rawLayer (pk := pk) (m := m) (σ := σ) 1 (rawLayer (pk := pk) (m := m) (σ := σ) 0 (rawKey (pk := pk) (m := m) (σ := σ) (rawRoots (pk := pk) (m := m) (σ := σ)).flatten)).2).1) ++
        (rawLayer (pk := pk) (m := m) (σ := σ) 2 (rawLayer (pk := pk) (m := m) (σ := σ) 1 (rawLayer (pk := pk) (m := m) (σ := σ) 0 (rawKey (pk := pk) (m := m) (σ := σ) (rawRoots (pk := pk) (m := m) (σ := σ)).flatten)).2).2).1) := by
    have hmd : Sphincs.messageDigest σ.randomizer pk.seed pk.root m = (shIndex pk m σ, shIndices pk m σ) := by
      rw [← Sphincs.Bridge.messageDigest_eq]; rfl
    have hsib : ∀ x ∈ (shIndices pk m σ).zip (shOpenings σ),
        HashSig.chunks Sphincs.forsTreeHeight HashSig.valueBytes (List.drop HashSig.valueBytes x.2) =
          Sphincs.OverPermutation.chunks (x.2.drop Sphincs.OverPermutation.valueBytes)
            Sphincs.OverPermutation.valueBytes :=
      fun x hx ↦ siblings_eq (List.of_mem_zip hx).2
    have hF : List.flatMap
        (fun x =>
          [("sp_fors", Prover.bytesCells (List.take HashSig.valueBytes x.2)),
            ("sp_fors_sibs",
              List.flatMap Prover.bytesCells
                (HashSig.chunks Sphincs.forsTreeHeight HashSig.valueBytes (List.drop HashSig.valueBytes x.2))),
            ("sp_fors_q",
              List.map
                (fun z =>
                  Prover.indexWord
                    (x.1 / 2 ^ (Sphincs.forsTreeHeight / 2) * 2 ^ (Sphincs.forsTreeHeight / 2) / 2 ^ z))
                (List.range (Sphincs.forsTreeHeight / 2 + 1)))])
        ((shIndices pk m σ).zip (shOpenings σ)) =
        ((shIndices pk m σ).zip (shOpenings σ)).flatMap (fun (q : ℕ × List UInt8) ↦
          [("sp_fors", Prover.bytesCells (q.2.take Sphincs.OverPermutation.valueBytes)),
            ("sp_fors_sibs", (Sphincs.OverPermutation.chunks (q.2.drop Sphincs.OverPermutation.valueBytes)
              Sphincs.OverPermutation.valueBytes).flatMap Prover.bytesCells),
            ("sp_fors_q", (List.range (Sphincs.forsTreeHeight / 2 + 1)).map fun z ↦
              Prover.indexWord (q.1 / 2 ^ (Sphincs.forsTreeHeight / 2) * 2 ^ (Sphincs.forsTreeHeight / 2) /
                2 ^ z))]) := by
      rw [List.flatMap_def, List.flatMap_def]
      congr 1
      apply List.map_congr_left
      intro x hx
      rw [hsib x hx]
      rfl
    have hR : List.map
        (fun x =>
          HashSig.climb
            (Sphincs.forsNode pk.seed (Sphincs.position (shIndex pk m σ) 0).1 (Sphincs.position (shIndex pk m σ) 0).2 x.2)
            (Sphincs.forsNode pk.seed (Sphincs.position (shIndex pk m σ) 0).1 (Sphincs.position (shIndex pk m σ) 0).2
              x.2 0 x.1.1 (List.take HashSig.valueBytes x.1.2))
            x.1.1 (HashSig.chunks Sphincs.forsTreeHeight HashSig.valueBytes (List.drop HashSig.valueBytes x.1.2)))
        ((shIndices pk m σ).zip (shOpenings σ)).zipIdx = rawRoots (pk := pk) (m := m) (σ := σ) := by
      unfold rawRoots
      apply List.map_congr_left
      intro x hx
      rw [hsib x.1 (List.fst_mem_of_mem_zipIdx hx), ← Sphincs.Bridge.forsNode_eq, Sphincs.Bridge.climb_eq]
      rfl
    unfold Prover.sphincsHints
    simp only [forsOpenings_eq, layer_eq_shPart, hmd]
    rw [hF, hR]
    rfl
  have hk : rawKey (pk := pk) (m := m) (σ := σ) (shRoots pk m σ) = shSigned pk m σ 0 := rfl
  have hl : ∀ l < 3, rawLayer (pk := pk) (m := m) (σ := σ) l (shSigned pk m σ l) =
      (spLayerPops pk m σ l ++ [eSibs σ l], shSigned pk m σ (l + 1)) := fun l hl => layer_hints hl
  rw [e, rawRoots_eq, hk, hl 0 (by decide), hl 1 (by decide), hl 2 (by decide), fw_eq, fors_eq, topQ_eq,
    roots_entry, edges_entry, index_entry, wins_entry, claim_entry, rand_entry, g_entry, junk_entry]
  simp only [sphHintsNF, List.append_assoc, List.cons_append, List.nil_append]
  rfl

end Hints

/-! ## Stream by stream -/

/-- A list's entries of a stream it does not have. -/
theorem filter_streams_nil {l : List Pop} {N : List String} (h : ∀ p ∈ l, p.1 ∈ N) {s : String} (hs : s ∉ N) :
    l.filter (·.1 == s) = [] :=
  List.filter_eq_nil_iff.mpr fun p hp e => hs (by rw [← beq_iff_eq.mp e]; exact h p hp)

theorem eFors_streams : ∀ p ∈ (List.range 16).flatMap (eFors pk m σ), p.1 ∈ ["sp_fors", "sp_fors_sibs", "sp_fors_q"] := by
  intro p hp
  obtain ⟨_, -, hp⟩ := List.mem_flatMap.mp hp
  simp only [eFors, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> simp

theorem slHints_streams (D : SlData) :
    ∀ p ∈ slHints D, p.1 ∈ ["sp_ctr", "sp_stream", "sp_stream_lane", "sp_digits", "wots_chain"] := by
  intro p hp
  simp only [slHints, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp

/-- **Entries reordered across distinct streams**: the guest's order and the hints', over
entries named only by their streams. -/
theorem streams_reorder {c i w r g fw ro ed tq j S0 S1 S2 : Pop} {F K0 K1 K2 : List Pop}
    (hc : c.1 = "sp_claim") (hi : i.1 = "sp_index") (hw : w.1 = "sp_index_windows") (hr : r.1 = "sp_rand")
    (hg : g.1 = "sp_g") (hfw : fw.1 = "sp_fors_windows") (hro : ro.1 = "sp_roots") (hed : ed.1 = "sp_roots_edges")
    (htq : tq.1 = "sp_top_q") (hj : j.1 = "sp_junk") (h0 : S0.1 = "sp_sibs") (h1 : S1.1 = "sp_sibs")
    (h2 : S2.1 = "sp_sibs") (hF : ∀ p ∈ F, p.1 ∈ ["sp_fors", "sp_fors_sibs", "sp_fors_q"])
    (hK : ∀ K ∈ [K0, K1, K2], ∀ p ∈ K, p.1 ∈ ["sp_ctr", "sp_stream", "sp_stream_lane", "sp_digits", "wots_chain"]) :
    SameStreams ([c, i, w, r, g, fw, ro, ed] ++ F ++ (S0 :: (K0 ++ (S1 :: (K1 ++ (S2 :: (K2 ++ [tq, j])))))))
      ([c, i, w, r, fw, j, g, tq] ++ F ++ [ro, ed] ++ ((K0 ++ [S0]) ++ (K1 ++ [S1]) ++ (K2 ++ [S2]))) := by
  intro s
  have hK0 := hK K0 (by simp)
  have hK1 := hK K1 (by simp)
  have hK2 := hK K2 (by simp)
  simp only [List.filter_append, List.filter_cons, List.filter_nil, hc, hi, hw, hr, hg, hfw, hro, hed, htq, hj, h0,
    h1, h2]
  by_cases e1 : s ∈ ["sp_fors", "sp_fors_sibs", "sp_fors_q"]
  · have hk : ∀ K : List Pop, (∀ p ∈ K, p.1 ∈ ["sp_ctr", "sp_stream", "sp_stream_lane", "sp_digits", "wots_chain"]) →
        K.filter (·.1 == s) = [] := fun K hk =>
      filter_streams_nil hk (by simp at e1; rcases e1 with rfl | rfl | rfl <;> decide)
    rw [hk K0 hK0, hk K1 hK1, hk K2 hK2]
    simp at e1
    rcases e1 with rfl | rfl | rfl <;> simp
  · rw [filter_streams_nil hF e1]
    by_cases e2 : s ∈ ["sp_ctr", "sp_stream", "sp_stream_lane", "sp_digits", "wots_chain"]
    · simp at e2
      rcases e2 with rfl | rfl | rfl | rfl | rfl <;> simp
    · rw [filter_streams_nil hK0 e2, filter_streams_nil hK1 e2, filter_streams_nil hK2 e2]
      by_cases f1 : s = "sp_claim"; · subst f1; simp
      by_cases f2 : s = "sp_index"; · subst f2; simp
      by_cases f3 : s = "sp_index_windows"; · subst f3; simp
      by_cases f4 : s = "sp_rand"; · subst f4; simp
      by_cases f5 : s = "sp_g"; · subst f5; simp
      by_cases f6 : s = "sp_fors_windows"; · subst f6; simp
      by_cases f7 : s = "sp_roots"; · subst f7; simp
      by_cases f8 : s = "sp_roots_edges"; · subst f8; simp
      by_cases f9 : s = "sp_sibs"; · subst f9; simp
      by_cases f10 : s = "sp_top_q"; · subst f10; simp
      by_cases f11 : s = "sp_junk"; · subst f11; simp
      simp [Ne.symm f1, Ne.symm f2, Ne.symm f3, Ne.symm f4, Ne.symm f5, Ne.symm f6, Ne.symm f7, Ne.symm f8,
        Ne.symm f9, Ne.symm f10, Ne.symm f11]

/-- **`verify_lean_sphincs`'s entries are the signature's hints, stream by stream.** -/
theorem sphSegPops_sameStreams : SameStreams (sphSegPops pk m σ) (Prover.sphincsHints pk m σ) := by
  rw [sphincsHints_eq]
  exact streams_reorder rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (eFors_streams pk m σ)
    fun K hK => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hK
      rcases hK with rfl | rfl | rfl <;> exact slHints_streams _

end
end LeanVM.Guest.B1.Sig
