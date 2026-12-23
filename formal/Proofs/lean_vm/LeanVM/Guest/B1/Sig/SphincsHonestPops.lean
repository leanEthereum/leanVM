/-
  LeanVM.Guest.B1.Sig.SphincsHonestPops

  What `verify_lean_sphincs` pops at the honest words: the names' runs are the signature's hints.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsHonestCall
public import LeanVM.Guest.B1.Sig.SphincsHints
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value LeanVM.Guest.Value.Keccak

@[expose] public section

/-!
# `verify_lean_sphincs`'s pops, honestly

`sphincsHints_eq` writes the signature's hints (`Prover.sphincsHints`) in the data of the honest
words (`shHintsOf`), the layers' reads folded by `Prover.sphincsLayer` being each layer's digits, key
stream and path (`sphincsLayer_eq`, given that the signature verifies). The check's expected pops
(`expPops_sphEx_eq`) read each run off the names; the runs are the hints' entries stream by stream
(`stream_*`), and a layer's call's entries are the four it pops (`spLayerPops_eq`). So the names'
runs spell the hints (`honestPops`).
-/

variable {pk : Sphincs.PublicKey} {m : HashSig.Message} {σ : Sphincs.Signature}

/-! ## The statement's bytes as the honest data -/

/-- The statement's digest is the honest words'. -/
theorem shMd_eq :
    Sphincs.messageDigest σ.randomizer pk.seed pk.root m = (shIndex pk m σ, shIndices pk m σ) :=
  (Sphincs.Bridge.messageDigest_eq σ.randomizer pk.seed pk.root m).symm.trans rfl

/-- The FORS openings, tree by tree. -/
theorem forsOpenings_eq : σ.forsOpenings = (List.range 17).map (shOpen σ) := by
  rw [← shFors_chunks, Sphincs.Bridge.overPermutationChunks_eq, length_forsSig,
    Sphincs.Bridge.chunks_take _ _ _ _ (by native_decide)]
  rfl

/-- A FORS opening's siblings. -/
theorem siblings_eq {ch : ℕ} (hch : ch < 17) :
    HashSig.chunks Sphincs.forsTreeHeight HashSig.valueBytes ((shOpen σ ch).drop HashSig.valueBytes) =
      (List.range 10).map (shFsib σ ch) := by
  rw [← shOpen_chunks hch, Sphincs.Bridge.overPermutationChunks_eq, List.length_drop, length_shOpen hch]
  rfl

/-- Layer `l` of the signature. -/
theorem layer_eq {l : ℕ} (hl : l < 3) : σ.layer l = shPart σ l := by
  have h := length_shSig (σ := σ)
  interval_cases l
  · rfl
  · simp [Sphincs.Signature.layer, shPart, shSig, Sphincs.layerBytes, Sphincs.layerHeights, Sphincs.forsOpeningBytes,
      Sphincs.forsTreeCount, Sphincs.forsTreeHeight, Sphincs.chainCount, HashSig.valueBytes, List.drop_drop]
  · simp [Sphincs.Signature.layer, shPart, shSig, Sphincs.layerBytes, Sphincs.layerHeights, Sphincs.forsOpeningBytes,
      Sphincs.forsTreeCount, Sphincs.forsTreeHeight, Sphincs.chainCount, HashSig.valueBytes, List.drop_drop,
      List.range_succ]
    native_decide

/-- A layer's path's siblings. -/
theorem path_eq {l : ℕ} (hl : l < 3) :
    HashSig.chunks (Sphincs.layerHeights.getD l 0) HashSig.valueBytes
      ((shPart σ l).drop (4 + Sphincs.chainCount * HashSig.valueBytes)) = (List.range (shHeight l)).map (shPathSib σ l) := by
  rw [← shPath_chunks hl, Sphincs.Bridge.overPermutationChunks_eq, List.length_drop, length_shPart hl]
  interval_cases l <;> rfl

/-- The FORS trees' roots, as `Prover.sphincsHints` computes them. -/
def shRootsRaw (pk : Sphincs.PublicKey) (m : HashSig.Message) (σ : Sphincs.Signature) : List (List UInt8) :=
  ((shIndices pk m σ).zip σ.forsOpenings).zipIdx.map fun ((s, opening), c) =>
    let node := Sphincs.forsNode (shP pk) (shTree pk m σ) (shLeaf pk m σ) c
    HashSig.climb node (node 0 s (opening.take HashSig.valueBytes)) s
      (HashSig.chunks Sphincs.forsTreeHeight HashSig.valueBytes (opening.drop HashSig.valueBytes))

/-- The hints' top windows' parts. -/
def shTopParts (pk : Sphincs.PublicKey) (m : HashSig.Message) (σ : Sphincs.Signature) : List E :=
  Prover.spTopWindows.flatMap fun w =>
    let v := Prover.spTopBits (shTop pk m σ) w
    let kp := HashSig.bigEndian 4 v
    [Prover.treeWord (v * 2 ^ 5), Prover.treeWord v, Prover.lowBytesWord (List.replicate 7 0 ++ [kp.getD 1 0]),
      Prover.lowBytesWord [kp.getD 2 0, kp.getD 3 0]]

/-- A climb of the statement over a path of siblings is `climbAt`. -/
theorem climb_stmt (node : ℕ → ℕ → List UInt8 → Id (List UInt8)) (v : List UInt8) (s : ℕ)
    (sib : ℕ → List UInt8) (n : ℕ) :
    HashSig.climb (fun z i x => Id.run (node z i x)) v s ((List.range n).map sib) = climbAt node v s sib n := by
  rw [← climb_climbAt, Sphincs.Bridge.climb_eq]

/-- The roots as `Prover.sphincsHints` computes them are the FORS trees' top nodes. -/
theorem shRootsRaw_eq : shRootsRaw pk m σ = (List.range 17).map fun ch => shFors pk m σ ch 10 := by
  unfold shRootsRaw
  rw [forsOpenings_eq, shIndices_eq, zip_map_range', zipIdx_map_range', List.map_map]
  refine List.map_congr_left fun ch hc => ?_
  show HashSig.climb (Sphincs.forsNode (shP pk) (shTree pk m σ) (shLeaf pk m σ) ch)
    (Sphincs.forsNode (shP pk) (shTree pk m σ) (shLeaf pk m σ) ch 0 (shS pk m σ ch)
      ((shOpen σ ch).take HashSig.valueBytes)) (shS pk m σ ch)
    (HashSig.chunks Sphincs.forsTreeHeight HashSig.valueBytes ((shOpen σ ch).drop HashSig.valueBytes)) = _
  rw [siblings_eq (List.mem_range.mp hc)]
  exact climb_stmt (Sphincs.OverPermutation.forsNode (m := Id) keccakF1600 (shP pk) (shTree pk m σ) (shLeaf pk m σ) ch)
    _ _ _ 10

theorem shRoots_flatten : (shRootsRaw pk m σ).flatten = shRoots pk m σ := by
  rw [shRootsRaw_eq, shRoots, List.flatMap_def]
  rfl

/-- The FORS key, as `Prover.sphincsHints` computes it. -/
def shForsKeyRaw (pk : Sphincs.PublicKey) (m : HashSig.Message) (σ : Sphincs.Signature) : List UInt8 :=
  HashSig.th (shP pk) (HashSig.address 0 (shTree pk m σ) 4 (shLeaf pk m σ)) (shRootsRaw pk m σ).flatten

/-- It is the bottom layer's signed slot. -/
theorem shForsKeyRaw_eq : shForsKeyRaw pk m σ = shSigned pk m σ 0 := by
  unfold shForsKeyRaw
  rw [shRoots_flatten]
  rfl

/-- A layer's read of `Prover.sphincsHints`. -/
abbrev ShRead : Type := (List ℕ × (List E × List E) × List (List UInt8)) × List UInt8

/-- The layers as `Prover.sphincsHints` folds them. -/
def shLayersRaw (pk : Sphincs.PublicKey) (m : HashSig.Message) (σ : Sphincs.Signature) :
    List (((List ℕ × (List E × List E) × List (List UInt8))) × List UInt8) :=
  (((List.range Sphincs.layerHeights.length).map σ.layer).zipIdx.foldl
    (fun (acc : List ((List ℕ × (List E × List E) × List (List UInt8)) × List UInt8) × List UInt8)
        (part, layer) ↦
      let (read, next) := Prover.sphincsLayer (shP pk) (shIndex pk m σ) layer part acc.2
      (acc.1 ++ [(read, part)], next)) ([], shForsKeyRaw pk m σ)).1

/-- The layers' reads in the data of the honest words. -/
def shLayers (pk : Sphincs.PublicKey) (m : HashSig.Message) (σ : Sphincs.Signature) :
    List (((List ℕ × (List E × List E) × List (List UInt8))) × List UInt8) :=
  (List.range 3).map fun l => ((shDigits pk m σ l, Prover.keyStream (shEnds pk m σ l).flatten,
    (List.range (shHeight l)).map (shPathSib σ l)), shPart σ l)

/-- A layer's call's entries: the counter, the key's stream, the digits, the chains' starts. -/
def shLayerPops4 (digits : List ℕ) (stream : List E × List E) (part : List UInt8) : List Pop :=
  [("sp_ctr", Prover.exponentBytes (part.take 4)),
    ("sp_stream", stream.1),
    ("sp_digits", digits.map Prover.count),
    ("wots_chain", (HashSig.chunks Sphincs.chainCount HashSig.valueBytes (part.drop 4)).flatMap
      Prover.bytesCells)]

/-- **A leanSPHINCS signature's hints**, from the layers' reads. -/
def shHintsOf (pk : Sphincs.PublicKey) (m : HashSig.Message) (σ : Sphincs.Signature)
    (layers : List (((List ℕ × (List E × List E) × List (List UInt8))) × List UInt8)) : List Pop :=
  [("sp_claim", Prover.claimHint (shRoot pk) (shP pk) (shMsg m)),
    ("sp_rand", Prover.randomizerHint (shR σ)),
    ("sp_junk", [Prover.lowBytesWord (((shDigest pk m σ).drop 27).take 4), Prover.count (shByte pk m σ 31),
      Prover.count (shByte pk m σ 21 % 2 ^ 6), Prover.count (shByte pk m σ 22 / 2),
      Prover.count (shByte pk m σ 26 / 2 ^ 5)]),
    ("sp_edges", (Prover.keyStream (shRootsRaw pk m σ).flatten).2 ++ layers.flatMap fun ((_, stream, _), _) =>
      stream.2),
    ("sp_index", [Prover.lowWord (shL0 pk m σ), Prover.lowWord (shL1 pk m σ)] ++ shTopParts pk m σ),
    ("sp_index_windows", [Prover.count (shL0 pk m σ), Prover.count (shL1 pk m σ)] ++
      Prover.spTopWindows.map fun w => Prover.count (Prover.spTopBits (shTop pk m σ) w / 2 ^ w.1)),
    ("sp_fors_windows", (shIndices pk m σ).flatMap fun s =>
      [Prover.count (s % 2 ^ (Sphincs.forsTreeHeight / 2)), Prover.count (s / 2 ^ (Sphincs.forsTreeHeight / 2))]),
    ("sp_roots", (Prover.keyStream (shRootsRaw pk m σ).flatten).1)] ++
    (List.range 17).flatMap (fun ch =>
      [("sp_fors", Prover.bytesCells (shSec σ ch)),
        ("sp_fors_sibs", ((List.range 10).map (shFsib σ ch)).flatMap Prover.bytesCells),
        ("sp_fors_q", (List.range (Sphincs.forsTreeHeight / 2 + 1)).map fun z =>
          Prover.indexWord (shS pk m σ ch / 2 ^ (Sphincs.forsTreeHeight / 2) * 2 ^ (Sphincs.forsTreeHeight / 2) /
            2 ^ z))]) ++
    layers.flatMap (fun ((digits, stream, path), part) =>
      ("sp_sibs", path.flatMap Prover.bytesCells) :: shLayerPops4 digits stream part) ++
    [("sp_top_q", (Prover.spTopWindows.drop 1).flatMap fun w =>
      (List.range' 1 w.1).map fun z => Prover.indexWord (Prover.spTopBits (shTop pk m σ) w / 2 ^ z))]

/-- A layer's chain values, in the statement's chunks. -/
theorem shValues_eq {l : ℕ} (hl : l < 3) :
    HashSig.chunks Sphincs.chainCount HashSig.valueBytes ((shPart σ l).drop 4) =
      Sphincs.OverPermutation.chunks (((shPart σ l).take (4 + Sphincs.chainCount * HashSig.valueBytes)).drop 4)
        HashSig.valueBytes := by
  have hlen := length_shPart (σ := σ) hl
  rw [List.drop_take, Sphincs.Bridge.overPermutationChunks_eq]
  have : (((shPart σ l).drop 4).take (4 + Sphincs.chainCount * HashSig.valueBytes - 4)).length = 800 := by
    rw [show 4 + Sphincs.chainCount * HashSig.valueBytes - 4 = 800 from rfl]
    simp only [List.length_take, List.length_drop]
    split_ifs at hlen <;> omega
  rw [this, Sphincs.Bridge.chunks_take _ _ _ _ (by native_decide)]
  rfl

/-- A layer's chains' ends, in the statement's chunks and chains. -/
theorem shEnds_eq {l : ℕ} (hl : l < 3) :
    shEnds pk m σ l = (HashSig.chunks Sphincs.chainCount HashSig.valueBytes ((shPart σ l).drop 4)).zipIdx.map
      fun (v, i) => HashSig.chain (shP pk) l (shTreeL pk m σ l) (shLeafL pk m σ l) i v
        ((shDigits pk m σ l).getD i 0) (Sphincs.chainLength - 1) := by
  unfold shEnds
  rw [shValues_eq hl]
  exact List.map_congr_left fun x _ => Sphincs.Bridge.sphincs_chain_eq _ _ _ _ _ _ _ _

/-- **A layer as `Prover.sphincsLayer` reads it**: its digits, its key's stream, its path, and the root
it reaches. -/
theorem sphincsLayer_eq (hv : Sphincs.OverPermutation.verifyWithKeccak pk m σ = true) {l : ℕ} (hl : l < 3)
    {S : List UInt8} (hS : S = shSigned pk m σ l) :
    Prover.sphincsLayer (shP pk) (shIndex pk m σ) l (shPart σ l) S =
      ((shDigits pk m σ l, Prover.keyStream (shEnds pk m σ l).flatten,
        (List.range (shHeight l)).map (shPathSib σ l)), shSigned pk m σ (l + 1)) := by
  have hk := shKey_tweak hv hl
  have hd : Sphincs.digits (shP pk) l (Sphincs.position (shIndex pk m σ) l).1 (Sphincs.position (shIndex pk m σ) l).2
      (shSigned pk m σ l) ((shPart σ l).take 4) = shDigits pk m σ l :=
    (Sphincs.Bridge.sphincs_digits_eq _ _ _ _ _ _).symm
  subst hS
  unfold Prover.sphincsLayer
  dsimp only
  have he : ((HashSig.chunks Sphincs.chainCount HashSig.valueBytes ((shPart σ l).drop 4)).zipIdx.map fun (v, i) =>
      HashSig.chain (shP pk) l (Sphincs.position (shIndex pk m σ) l).1 (Sphincs.position (shIndex pk m σ) l).2 i v
        ((shDigits pk m σ l).getD i 0) (Sphincs.chainLength - 1)) = shEnds pk m σ l := (shEnds_eq hl).symm
  have hk' : HashSig.th (shP pk) (HashSig.address l (Sphincs.position (shIndex pk m σ) l).1 1
      (Sphincs.position (shIndex pk m σ) l).2) (shEnds pk m σ l).flatten = shKey pk m σ l := hk
  rw [hd, he, hk', path_eq hl]
  refine Prod.ext rfl ?_
  exact climb_stmt (Sphincs.OverPermutation.treeNode (m := Id) keccakF1600 (shP pk) l (shTreeL pk m σ l)) _ _ _ _

/-- **The FORS trees' hints** as `Prover.sphincsHints` pushes them, tree by tree. -/
theorem fors_hints_eq :
    ((shIndices pk m σ).zip σ.forsOpenings).flatMap (fun x =>
      [("sp_fors", Prover.bytesCells (x.2.take HashSig.valueBytes)),
        ("sp_fors_sibs", (HashSig.chunks Sphincs.forsTreeHeight HashSig.valueBytes
          (x.2.drop HashSig.valueBytes)).flatMap Prover.bytesCells),
        ("sp_fors_q", (List.range (Sphincs.forsTreeHeight / 2 + 1)).map fun z =>
          Prover.indexWord (x.1 / 2 ^ (Sphincs.forsTreeHeight / 2) * 2 ^ (Sphincs.forsTreeHeight / 2) /
            2 ^ z))]) =
      (List.range 17).flatMap (fun ch =>
      [("sp_fors", Prover.bytesCells (shSec σ ch)),
        ("sp_fors_sibs", ((List.range 10).map (shFsib σ ch)).flatMap Prover.bytesCells),
        ("sp_fors_q", (List.range (Sphincs.forsTreeHeight / 2 + 1)).map fun z =>
          Prover.indexWord (shS pk m σ ch / 2 ^ (Sphincs.forsTreeHeight / 2) * 2 ^ (Sphincs.forsTreeHeight / 2) /
            2 ^ z))]) := by
  rw [forsOpenings_eq, shIndices_eq, zip_map_range', List.flatMap_map]
  refine List.flatMap_congr fun ch hc => ?_
  show [("sp_fors", Prover.bytesCells ((shOpen σ ch).take HashSig.valueBytes)),
    ("sp_fors_sibs", (HashSig.chunks Sphincs.forsTreeHeight HashSig.valueBytes
      ((shOpen σ ch).drop HashSig.valueBytes)).flatMap Prover.bytesCells), _] = _
  rw [siblings_eq (List.mem_range.mp hc)]
  rfl

theorem shLayersRaw_eq (hv : Sphincs.OverPermutation.verifyWithKeccak pk m σ = true) : shLayersRaw pk m σ = shLayers pk m σ := by
  unfold shLayersRaw shLayers
  rw [show (List.map σ.layer (List.range Sphincs.layerHeights.length)).zipIdx =
    [(σ.layer 0, 0), (σ.layer 1, 1), (σ.layer 2, 2)] by simp [Sphincs.layerHeights, List.range_succ],
    layer_eq (by norm_num : 0 < 3), layer_eq (by norm_num : 1 < 3), layer_eq (by norm_num : 2 < 3)]
  simp only [List.foldl_cons, List.foldl_nil]
  rw [sphincsLayer_eq hv (l := 0) (by norm_num) shForsKeyRaw_eq,
    sphincsLayer_eq hv (l := 1) (by norm_num) rfl, sphincsLayer_eq hv (l := 2) (by norm_num) rfl]
  rfl

theorem sphincsHints_eq (hv : Sphincs.OverPermutation.verifyWithKeccak pk m σ = true) :
    Prover.sphincsHints pk m σ = shHintsOf pk m σ (shLayers pk m σ) := by
  rw [← shLayersRaw_eq hv]
  unfold Prover.sphincsHints shHintsOf
  dsimp only
  rw [shMd_eq]
  dsimp only
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) ?_) ?_
  · refine congrArg₂ List.cons ?a (congrArg₂ List.cons ?b (congrArg₂ List.cons ?c (congrArg₂ List.cons ?d
      (congrArg₂ List.cons ?e (congrArg₂ List.cons ?f (congrArg₂ List.cons ?g (congrArg₂ List.cons ?h rfl)))))))
    case a => exact rfl
    case b => exact rfl
    case c => exact rfl
    case d => exact rfl
    case e => exact rfl
    case f => exact rfl
    case g => exact rfl
    case h => exact rfl
  · exact fors_hints_eq
  · rfl
  · rfl
/-! ## Streams -/

theorem map_getD_range' {α : Type} (l : List α) (d : α) {n : ℕ} (hn : l.length = n) :
    (List.range n).map (fun i => l.getD i d) = l := by
  subst hn
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range]
  exact List.getD_eq_getElem _ _ h2

/-- Slot cells, two to a value, are the values' hinted cells. -/
theorem map_slots_flatMap (f : ℕ → List UInt8) : ∀ n : ℕ,
    (List.range (2 * n)).map (fun j => slotCell (f (j / 2)) (j % 2)) =
      (List.range n).flatMap (fun z => Prover.bytesCells (f z))
  | 0 => rfl
  | n + 1 => by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, List.range_succ, List.range_succ, List.map_append,
      List.map_append, map_slots_flatMap f n, List.range_succ, List.flatMap_append]
    simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.append_assoc, List.cons_append, List.nil_append]
    rw [show 2 * n / 2 = n by omega, show 2 * n % 2 = 0 by omega, show (2 * n + 1) / 2 = n by omega,
      show (2 * n + 1) % 2 = 1 by omega]
    rfl

section Streams

variable {rd : Reader} {bb p : E}

theorem stream_claim :
    (List.range 13).map (fun j => sphHonest pk m σ rd bb p (.h j)) =
      Prover.claimHint (shRoot pk) (shP pk) (shMsg m) :=
  map_getD_range' _ 0 (by rw [shClaimHint_eq]; rfl)

theorem stream_rand :
    (List.range 2).map (fun j => sphHonest pk m σ rd bb p (.rnd j)) = Prover.randomizerHint (shR σ) :=
  map_getD_range' _ 0 rfl

theorem stream_junk :
    (List.range 5).map (fun j => sphHonest pk m σ rd bb p (.junk j)) =
      [Prover.lowBytesWord (((shDigest pk m σ).drop 27).take 4), Prover.count (shByte pk m σ 31),
        Prover.count (shByte pk m σ 21 % 2 ^ 6), Prover.count (shByte pk m σ 22 / 2),
        Prover.count (shByte pk m σ 26 / 2 ^ 5)] := rfl

theorem stream_edge :
    (List.range 8).map (fun j => sphHonest pk m σ rd bb p (.edge j)) =
      (Prover.keyStream (shRootsRaw pk m σ).flatten).2 ++ (shLayers pk m σ).flatMap fun ((_, stream, _), _) =>
        stream.2 := by
  rw [shRoots_flatten]
  exact map_getD_range' ((Prover.keyStream (shRoots pk m σ)).2 ++ ((List.range 3).flatMap fun l =>
    (Prover.keyStream (shEnds pk m σ l).flatten).2)) 0 rfl

theorem stream_index :
    (List.range 14).map (fun j => sphHonest pk m σ rd bb p (.hx j)) =
      [Prover.lowWord (shL0 pk m σ), Prover.lowWord (shL1 pk m σ)] ++ shTopParts pk m σ :=
  map_getD_range' ([Prover.lowWord (shL0 pk m σ), Prover.lowWord (shL1 pk m σ)] ++ shTopParts pk m σ) 0 rfl

theorem stream_windows :
    (List.range 5).map (fun j => sphHonest pk m σ rd bb p (.win j)) =
      [Prover.count (shL0 pk m σ), Prover.count (shL1 pk m σ)] ++
        Prover.spTopWindows.map fun w => Prover.count (Prover.spTopBits (shTop pk m σ) w / 2 ^ w.1) := by
  simp [List.range_succ, Prover.spTopWindows, spTopBits_eq, sphHonest, shWin]

theorem map_pairs {α : Type} (f g : ℕ → α) : ∀ n : ℕ,
    (List.range (2 * n)).map (fun i => if i % 2 = 0 then f (i / 2) else g (i / 2)) =
      (List.range n).flatMap fun k => [f k, g k]
  | 0 => rfl
  | n + 1 => by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, List.range_succ, List.range_succ, List.map_append,
      List.map_append, map_pairs f g n, List.range_succ, List.flatMap_append]
    simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.append_assoc, List.cons_append, List.nil_append]
    rw [show 2 * n / 2 = n by omega, show 2 * n % 2 = 0 by omega, show (2 * n + 1) / 2 = n by omega,
      show (2 * n + 1) % 2 = 1 by omega]
    simp

theorem stream_forsWindows :
    (List.range (2 * spTrees)).map (fun j => sphHonest pk m σ rd bb p (.fw j)) =
      (shIndices pk m σ).flatMap fun s =>
        [Prover.count (s % 2 ^ (Sphincs.forsTreeHeight / 2)), Prover.count (s / 2 ^ (Sphincs.forsTreeHeight / 2))] := by
  rw [shIndices_eq, List.flatMap_map]
  have := map_pairs (fun k => Prover.count (shS pk m σ k % 2 ^ 5)) (fun k => Prover.count (shS pk m σ k / 2 ^ 5)) 17
  refine Eq.trans (Eq.trans ?_ this) rfl
  refine List.map_congr_left fun i _ => ?_
  show Prover.count (shFw pk m σ i) = _
  unfold shFw
  split_ifs <;> rfl

theorem stream_roots :
    (List.range (spRootsLast - gridStart - 1)).map (fun j => sphHonest pk m σ rd bb p (.rg (j + 1))) =
      (Prover.keyStream (shRootsRaw pk m σ).flatten).1 := by
  rw [shRoots_flatten]
  have hl : ((Prover.keyStream (shRoots pk m σ)).1).length = spRootsLast - gridStart - 1 := by
    simp only [Prover.keyStream, length_shRoots, Prover.grid0, List.length_map, List.length_range']
    rfl
  refine Eq.trans ?_ (map_getD_range' _ 0 hl)
  refine List.map_congr_left fun j _ => ?_
  show ((Prover.keyStream (shRoots pk m σ)).1).getD (j + 1 - 1) 0 = _
  rw [Nat.add_sub_cancel]

theorem stream_fsec (ch : ℕ) :
    (List.range 2).map (fun j => sphHonest pk m σ rd bb p (.fsec ch j)) = Prover.bytesCells (shSec σ ch) :=
  map_getD_range' _ 0 rfl

theorem stream_fsib (ch : ℕ) :
    (List.range (2 * spHeight)).map (fun j => sphHonest pk m σ rd bb p (.fsib ch j)) =
      ((List.range 10).map (shFsib σ ch)).flatMap Prover.bytesCells := by
  rw [List.flatMap_map]
  exact map_slots_flatMap (shFsib σ ch) 10

theorem stream_fq (ch : ℕ) :
    (List.range (spHalf + 1)).map (fun j => sphHonest pk m σ rd bb p (.fq ch j)) =
      (List.range (Sphincs.forsTreeHeight / 2 + 1)).map fun z =>
        Prover.indexWord (shS pk m σ ch / 2 ^ (Sphincs.forsTreeHeight / 2) * 2 ^ (Sphincs.forsTreeHeight / 2) /
          2 ^ z) := rfl

theorem stream_sib (l : ℕ) :
    (List.range (2 * shHeight l)).map (fun j => sphHonest pk m σ rd bb p (.sib l j)) =
      ((List.range (shHeight l)).map (shPathSib σ l)).flatMap Prover.bytesCells := by
  rw [List.flatMap_map]
  exact map_slots_flatMap (shPathSib σ l) (shHeight l)

theorem stream_topQ :
    (List.range 21).map (fun j => sphHonest pk m σ rd bb p (.q j)) =
      (Prover.spTopWindows.drop 1).flatMap fun w =>
        (List.range' 1 w.1).map fun z => Prover.indexWord (Prover.spTopBits (shTop pk m σ) w / 2 ^ z) := by
  simp [List.range_succ, List.range', Prover.spTopWindows, spTopBits_eq, sphHonest, qH, topPart]

end Streams

/-! ## The names' runs -/

theorem expPops_sphEx_eq (ρ : SphName → E) (k0 k1 k2 : List Pop) :
    expPops ρ sphEx [k0, k1, k2] =
      [("sp_claim", (List.range 13).map fun j => ρ (.h j)), ("sp_rand", (List.range 2).map fun j => ρ (.rnd j)),
        ("sp_junk", (List.range 5).map fun j => ρ (.junk j)), ("sp_edges", (List.range 8).map fun j => ρ (.edge j)),
        ("sp_index", (List.range 14).map fun j => ρ (.hx j)),
        ("sp_index_windows", (List.range 5).map fun j => ρ (.win j)),
        ("sp_fors_windows", (List.range (2 * spTrees)).map fun j => ρ (.fw j)),
        ("sp_roots", (List.range (spRootsLast - gridStart - 1)).map fun j => ρ (.rg (j + 1)))] ++
      (List.range spTrees).flatMap (fun ch =>
        [("sp_fors", (List.range 2).map fun j => ρ (.fsec ch j)),
          ("sp_fors_sibs", (List.range (2 * spHeight)).map fun j => ρ (.fsib ch j)),
          ("sp_fors_q", (List.range (spHalf + 1)).map fun j => ρ (.fq ch j))]) ++
      ([("sp_sibs", (List.range 10).map fun j => ρ (.sib 0 j))] ++ k0 ++
        [("sp_sibs", (List.range 10).map fun j => ρ (.sib 1 j))] ++ k1 ++
        [("sp_sibs", (List.range 40).map fun j => ρ (.sib 2 j))] ++ k2 ++
        [("sp_top_q", (List.range 21).map fun j => ρ (.q j))]) := by
  have hf : ∀ ch, expCalls (sphForsEx ch) = 0 := fun _ => rfl
  rw [sphEx, expPops_append_nc _ _ _ (by rw [expCalls_append, expCalls_flatMap_nc _ hf]; rfl),
    expPops_append_nc _ _ _ rfl, expPops_flatMap_nc _ hf]
  simp only [runI, matN, expPops, expItem, runE, List.map_map, List.headD_cons, List.tail_cons,
    List.map_nil, sphForsEx, List.nil_append, List.cons_append, List.append_assoc]
  rfl

/-! ## The pops -/

/-- **A layer's call's entries** are the four it pops, in the layer's data. -/
theorem spLayerPops_eq (hv : Sphincs.OverPermutation.verifyWithKeccak pk m σ = true) {l : ℕ} (hl : l < 3) :
    spLayerPops pk m σ l = shLayerPops4 (shDigits pk m σ l) (Prover.keyStream (shEnds pk m σ l).flatten)
      (shPart σ l) := by
  unfold spLayerPops
  rw [sphincsHints_eq hv]
  interval_cases l <;> rfl

/-- **The names' runs are the signature's hints** at the honest words of a verifying signature. -/
theorem honestPops {rd : Reader} {bb p : E} (hv : Sphincs.OverPermutation.verifyWithKeccak pk m σ = true) :
    HonestPops (sphHonest pk m σ rd bb p) pk m σ := by
  unfold HonestPops
  rw [expPops_sphEx_eq, sphSegPops, sphincsHints_eq hv, spLayerPops_eq hv (l := 0) (by norm_num),
    spLayerPops_eq hv (l := 1) (by norm_num), spLayerPops_eq hv (l := 2) (by norm_num)]
  unfold shHintsOf
  rw [stream_claim, stream_rand, stream_junk, stream_edge, stream_index, stream_windows, stream_forsWindows,
    stream_roots]
  have s0 : (List.range 10).map (fun j => sphHonest pk m σ rd bb p (.sib 0 j)) =
      ((List.range (shHeight 0)).map (shPathSib σ 0)).flatMap Prover.bytesCells := stream_sib 0
  have s1 : (List.range 10).map (fun j => sphHonest pk m σ rd bb p (.sib 1 j)) =
      ((List.range (shHeight 1)).map (shPathSib σ 1)).flatMap Prover.bytesCells := stream_sib 1
  have s2 : (List.range 40).map (fun j => sphHonest pk m σ rd bb p (.sib 2 j)) =
      ((List.range (shHeight 2)).map (shPathSib σ 2)).flatMap Prover.bytesCells := stream_sib 2
  have hF : (List.range spTrees).flatMap (fun ch =>
      [("sp_fors", (List.range 2).map fun j => sphHonest pk m σ rd bb p (.fsec ch j)),
        ("sp_fors_sibs", (List.range (2 * spHeight)).map fun j => sphHonest pk m σ rd bb p (.fsib ch j)),
        ("sp_fors_q", (List.range (spHalf + 1)).map fun j => sphHonest pk m σ rd bb p (.fq ch j))]) =
      (List.range 17).flatMap (fun ch =>
        [("sp_fors", Prover.bytesCells (shSec σ ch)),
          ("sp_fors_sibs", ((List.range 10).map (shFsib σ ch)).flatMap Prover.bytesCells),
          ("sp_fors_q", (List.range (Sphincs.forsTreeHeight / 2 + 1)).map fun z =>
            Prover.indexWord (shS pk m σ ch / 2 ^ (Sphincs.forsTreeHeight / 2) *
              2 ^ (Sphincs.forsTreeHeight / 2) / 2 ^ z))]) :=
    List.flatMap_congr fun ch _ => by rw [stream_fsec, stream_fsib, stream_fq]
  rw [s0, s1, s2, stream_topQ, hF]
  simp only [List.append_assoc]
  rfl

end
end LeanVM.Guest.B1.Sig
