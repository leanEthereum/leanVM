module

public import LeanVM.Guest.B1.Sig.SphincsHonestCall
public import LeanVM.Guest.B1.Sig.SphincsHints
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value LeanVM.Guest.Value.Keccak

@[expose] public section

variable {pk : Sphincs.PublicKey} {m : HashSig.Message} {σ : Sphincs.Signature}

/-- The FORS trees' roots, as `Prover.sphincsHints` computes them. -/
def shRootsRaw (pk : Sphincs.PublicKey) (m : HashSig.Message) (σ : Sphincs.Signature) : List (List UInt8) :=
  ((shIndices pk m σ).zip (Sphincs.chunks (((shSig σ).drop Sphincs.valueBytes).take
    (Sphincs.forsTreeCount * ((Sphincs.forsTreeHeight + 1) * Sphincs.valueBytes)))
    ((Sphincs.forsTreeHeight + 1) * Sphincs.valueBytes))).zipIdx.map fun ((s, opening), c) =>
    let node := Sphincs.forsNode (m := Id) keccakF1600 (shP pk) (shTree pk m σ) (shLeaf pk m σ) c
    Id.run (Sphincs.climb node (Id.run (node 0 s (opening.take Sphincs.valueBytes))) s
      (Sphincs.chunks (opening.drop Sphincs.valueBytes) Sphincs.valueBytes))

/-- The hints' top windows' parts. -/
def shTopParts (pk : Sphincs.PublicKey) (m : HashSig.Message) (σ : Sphincs.Signature) : List E :=
  Prover.spTopWindows.flatMap fun w =>
    let v := Prover.spTopBits (shTop pk m σ) w
    let kp := HashSig.bigEndian 4 v
    [Prover.treeWord (v * 2 ^ 5), Prover.treeWord v, Prover.lowBytesWord (List.replicate 7 0 ++ [kp.getD 1 0]),
      Prover.lowBytesWord [kp.getD 2 0, kp.getD 3 0]]

/-- The roots as `Prover.sphincsHints` computes them are the FORS trees' top nodes. -/
theorem shRootsRaw_eq : shRootsRaw pk m σ = (List.range 17).map fun ch => shFors pk m σ ch 10 := by
  unfold shRootsRaw
  rw [shFors_chunks, shIndices_eq, zip_map_range', zipIdx_map_range', List.map_map]
  refine List.map_congr_left fun ch hc => ?_
  show Id.run (Sphincs.climb (Sphincs.forsNode (m := Id) keccakF1600 (shP pk) (shTree pk m σ) (shLeaf pk m σ) ch)
    (Id.run (Sphincs.forsNode (m := Id) keccakF1600 (shP pk) (shTree pk m σ) (shLeaf pk m σ) ch 0
      (shS pk m σ ch) ((shOpen σ ch).take Sphincs.valueBytes))) (shS pk m σ ch)
    (Sphincs.chunks ((shOpen σ ch).drop Sphincs.valueBytes) Sphincs.valueBytes)) = _
  rw [shOpen_chunks (List.mem_range.mp hc), climb_climbAt]
  rfl

theorem shRoots_flatten : (shRootsRaw pk m σ).flatten = shRoots pk m σ := by
  rw [shRootsRaw_eq, shRoots, List.flatMap_def]
  rfl

/-- The FORS key, as `Prover.sphincsHints` computes it. -/
def shForsKeyRaw (pk : Sphincs.PublicKey) (m : HashSig.Message) (σ : Sphincs.Signature) : List UInt8 :=
  Id.run (Sphincs.tweakableHash (m := Id) keccakF1600 (shP pk)
    (HashSig.address 0 (shTree pk m σ) Sphincs.AddressType.forsRoots (shLeaf pk m σ))
    (shRootsRaw pk m σ).flatten)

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
  ([shPart σ 0, shPart σ 1, shPart σ 2].zipIdx.foldl
    (fun (acc : List ((List ℕ × (List E × List E) × List (List UInt8)) × List UInt8) × List UInt8)
        (part, layer) ↦
      let (read, next) := Prover.sphincsLayer (shP pk) (shIndex pk m σ) layer part acc.2
      (acc.1 ++ [(read, part)], next)) ([], shForsKeyRaw pk m σ)).1

/-- The layers' reads in the data of the honest words. -/
def shLayers (pk : Sphincs.PublicKey) (m : HashSig.Message) (σ : Sphincs.Signature) :
    List (((List ℕ × (List E × List E) × List (List UInt8))) × List UInt8) :=
  (List.range 3).map fun l => ((shDigits pk m σ l, Prover.keyStream (shEnds pk m σ l).flatten,
    (List.range (shHeight l)).map (shPathSib σ l)), shPart σ l)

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
      [("sp_sibs", path.flatMap Prover.bytesCells),
        ("sp_ctr", Prover.exponentBytes (part.take 4)),
        ("sp_stream", stream.1),
        ("sp_digits", digits.map Prover.count),
        ("wots_chain", (Sphincs.chunks ((part.take (4 + Sphincs.chainCount * Sphincs.valueBytes)).drop 4)
          Sphincs.valueBytes).flatMap Prover.bytesCells)]) ++
    [("sp_top_q", (Prover.spTopWindows.drop 1).flatMap fun w =>
      (List.range' 1 w.1).map fun z => Prover.indexWord (Prover.spTopBits (shTop pk m σ) w / 2 ^ z))]

/-- **A layer as `Prover.sphincsLayer` reads it**: its digits, its key's stream, its path, and the root
it reaches. -/
theorem sphincsLayer_eq (hv : Sphincs.verifyWithKeccak pk m σ = true) {l : ℕ} (hl : l < 3)
    {S : List UInt8} (hS : S = shSigned pk m σ l) :
    Prover.sphincsLayer (shP pk) (shIndex pk m σ) l (shPart σ l) S =
      ((shDigits pk m σ l, Prover.keyStream (shEnds pk m σ l).flatten,
        (List.range (shHeight l)).map (shPathSib σ l)), shSigned pk m σ (l + 1)) := by
  have e : ((shPart σ l).take (4 + Sphincs.chainCount * Sphincs.valueBytes)).take 4 =
      (shPart σ l).take 4 := by rw [List.take_take]; rfl
  have hk := shKey_tweak hv hl
  subst hS
  unfold Prover.sphincsLayer
  dsimp only
  rw [e]
  refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) ?_
  · exact shPath_chunks hl
  · show Id.run (Sphincs.climb _ _ _ _) = _
    rw [shPath_chunks hl, climb_climbAt]
    refine Eq.trans (congrArg (fun K => climbAt (Sphincs.treeNode (m := Id) keccakF1600 (shP pk) l
      (shTreeL pk m σ l)) K (shLeafL pk m σ l) (shPathSib σ l) (shHeight l)) hk) ?_
    rfl

/-- **The FORS trees' hints** as `Prover.sphincsHints` pushes them, tree by tree. -/
theorem fors_hints_eq :
    ((shIndices pk m σ).zip (Sphincs.chunks (((shSig σ).drop Sphincs.valueBytes).take
      (Sphincs.forsTreeCount * ((Sphincs.forsTreeHeight + 1) * Sphincs.valueBytes)))
      ((Sphincs.forsTreeHeight + 1) * Sphincs.valueBytes))).flatMap (fun x =>
      [("sp_fors", Prover.bytesCells (x.2.take Sphincs.valueBytes)),
        ("sp_fors_sibs", (Sphincs.chunks (x.2.drop Sphincs.valueBytes) Sphincs.valueBytes).flatMap
          Prover.bytesCells),
        ("sp_fors_q", (List.range (Sphincs.forsTreeHeight / 2 + 1)).map fun z =>
          Prover.indexWord (x.1 / 2 ^ (Sphincs.forsTreeHeight / 2) * 2 ^ (Sphincs.forsTreeHeight / 2) /
            2 ^ z))]) =
      (List.range 17).flatMap (fun ch =>
      [("sp_fors", Prover.bytesCells (shSec σ ch)),
        ("sp_fors_sibs", ((List.range 10).map (shFsib σ ch)).flatMap Prover.bytesCells),
        ("sp_fors_q", (List.range (Sphincs.forsTreeHeight / 2 + 1)).map fun z =>
          Prover.indexWord (shS pk m σ ch / 2 ^ (Sphincs.forsTreeHeight / 2) * 2 ^ (Sphincs.forsTreeHeight / 2) /
            2 ^ z))]) := by
  rw [shFors_chunks, shIndices_eq, zip_map_range', List.flatMap_map]
  refine List.flatMap_congr fun ch hc => ?_
  show [("sp_fors", Prover.bytesCells ((shOpen σ ch).take Sphincs.valueBytes)),
    ("sp_fors_sibs", (Sphincs.chunks ((shOpen σ ch).drop Sphincs.valueBytes) Sphincs.valueBytes).flatMap
      Prover.bytesCells), _] = _
  rw [shOpen_chunks (List.mem_range.mp hc)]
  rfl

theorem shLayersRaw_eq (hv : Sphincs.verifyWithKeccak pk m σ = true) : shLayersRaw pk m σ = shLayers pk m σ := by
  unfold shLayersRaw shLayers
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons, List.foldl_nil]
  rw [sphincsLayer_eq hv (l := 0) (by norm_num) shForsKeyRaw_eq,
    sphincsLayer_eq hv (l := 1) (by norm_num) rfl, sphincsLayer_eq hv (l := 2) (by norm_num) rfl]
  rfl

theorem sphincsHints_eq (hv : Sphincs.verifyWithKeccak pk m σ = true) :
    Prover.sphincsHints pk m σ = shHintsOf pk m σ (shLayers pk m σ) := by
  rw [← shLayersRaw_eq hv]
  unfold Prover.sphincsHints shHintsOf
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
end
end LeanVM.Guest.B1.Sig
