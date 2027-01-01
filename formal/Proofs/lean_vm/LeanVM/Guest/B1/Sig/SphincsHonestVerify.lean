/-
  LeanVM.Guest.B1.Sig.SphincsHonestVerify

  A verifying leanSPHINCS signature, by parts: what its layers sign and reach.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsHonestWords
import LeanVM.Guest.B1.Sig.SpVerifyParts
import Mathlib.Tactic.IntervalCases

/-!
# A verifying signature, by parts

The converse of `verifyBytes_of`, at the honest values of `SphincsHonestWords`:

* the signature's parts have their lengths (`length_shSig`, `length_shOpen`, `length_shPart`), and
  cut back into their pieces (`shOpen_chunks`, `shPath_chunks`);
* the digest gives `shIndex` and `shIndices`, the FORS signature the FORS key `shForsKey`
  (`sph_forsKey`);
* a layer reaches the top of its path from the key its WOTS+C signature reaches (`verifyLayer_eq`);
* so a verifying signature's layers each reach their key with digits summing to the target and the
  top layer's path reaches the key's root (`sph_verify_parts`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref
open LeanVM.Protocol.Verifier LeanVM.Core.Value.Keccak LeanVM.Protocol.KeccakHash
open Sphincs.OverPermutation (chunks climb digits forsNode forsPublicKeyFromSignature messageDigest treeNode verify
  verifyBytes verifyLayer verifyWithKeccak wotsPublicKeyFromSignature)
open HashSig (Message valueBytes)

@[expose] public section

/-- A list of `n` entries is its entries. -/
theorem eq_range_getD' {α : Type} {L : List (List α)} {n : ℕ} (hn : L.length = n) :
    L = (List.range n).map fun z => L.getD z [] := by
  subst hn
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    Option.getD_some]

theorem length_chunks' (x : List UInt8) (k : ℕ) : (chunks x k).length = (x.length + k - 1) / k := by
  simp [chunks]

/-- Chunk `i` of `x` is whole when `x` holds it. -/
theorem length_chunks_getD' {x : List UInt8} {k i : ℕ} (hi : i < (x.length + k - 1) / k)
    (hk : k * i + k ≤ x.length) : ((chunks x k).getD i []).length = k := by
  rw [chunks, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  simp only [Option.map_some, Option.getD_some, List.length_take, List.length_drop]
  omega

section Parts

variable {pk : Sphincs.PublicKey} {m : Message} {σ : Sphincs.Signature}

/-- The FORS signature's bytes. -/
theorem length_forsSig : (((shSig σ).drop valueBytes).take
    (Sphincs.forsTreeCount * ((Sphincs.forsTreeHeight + 1) * valueBytes))).length = 3740 := by
  simp only [List.length_take, List.length_drop, length_shSig]
  decide

theorem length_shOpen {ch : ℕ} (hch : ch < 17) : (shOpen σ ch).length = 220 := by
  have hk : (Sphincs.forsTreeHeight + 1) * valueBytes = 220 := rfl
  unfold shOpen
  apply length_chunks_getD' <;> rw [length_forsSig, hk] <;> omega

theorem length_shSec {ch : ℕ} (hch : ch < 17) : (shSec σ ch).length = 20 := by
  rw [shSec, List.length_take, length_shOpen hch]; rfl

/-- FORS tree `ch`'s opening's siblings. -/
theorem shOpen_chunks {ch : ℕ} (hch : ch < 17) :
    chunks ((shOpen σ ch).drop valueBytes) valueBytes =
      (List.range 10).map (shFsib σ ch) := by
  refine eq_range_getD' ?_
  rw [length_chunks', List.length_drop, length_shOpen hch]
  decide

theorem length_shFsib {ch z : ℕ} (hch : ch < 17) (hz : z < 10) : (shFsib σ ch z).length = 20 := by
  unfold shFsib
  apply length_chunks_getD' <;> rw [List.length_drop, length_shOpen hch] <;>
    simp only [valueBytes] <;> omega

/-- The FORS signature's openings. -/
theorem shFors_chunks :
    chunks (((shSig σ).drop valueBytes).take
        (Sphincs.forsTreeCount * ((Sphincs.forsTreeHeight + 1) * valueBytes)))
      ((Sphincs.forsTreeHeight + 1) * valueBytes) = (List.range 17).map (shOpen σ) := by
  refine eq_range_getD' ?_
  rw [length_chunks', length_forsSig]
  decide

theorem shIndices_eq : shIndices pk m σ = (List.range 17).map (shS pk m σ) := by
  refine List.ext_getElem (by simp [shIndices, spMdOf, Sphincs.forsTreeCount]) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range, shS, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    Option.getD_some]

theorem length_forsAt {P : List UInt8} {tree leaf ch s : ℕ} {sib : ℕ → List UInt8} {sec : List UInt8} (z : ℕ) :
    (climbAt (forsNode (m := Id) keccakF1600 P tree leaf ch)
      (Id.run (forsNode (m := Id) keccakF1600 P tree leaf ch 0 s sec)) s sib z).length = 20 := by
  cases z <;> exact length_tweakableHash _ _ _

/-! ### The hypertree's parts -/

theorem length_shPart {l : ℕ} (hl : l < 3) : (shPart σ l).length = if l = 2 then 1204 else 904 := by
  have h := length_shSig (σ := σ)
  interval_cases l
  · show (((shSig σ).drop 3760).take 904).length = 904
    simp only [List.length_take, List.length_drop, h]
    decide
  · show ((((shSig σ).drop 3760).drop 904).take 904).length = 904
    simp only [List.length_take, List.length_drop, h]
    decide
  · show (((shSig σ).drop 3760).drop 1808).length = 1204
    simp only [List.length_drop, h]

/-- Layer `l`'s path is its siblings. -/
theorem shPath_chunks {l : ℕ} (hl : l < 3) :
    chunks ((shPart σ l).drop (4 + Sphincs.chainCount * valueBytes)) valueBytes =
      (List.range (shHeight l)).map (shPathSib σ l) := by
  refine eq_range_getD' ?_
  rw [length_chunks', List.length_drop, length_shPart hl]
  simp only [shHeight, valueBytes, Sphincs.chainCount]
  split_ifs <;> rfl

theorem length_shPathSib {l z : ℕ} (hl : l < 3) (hz : z < shHeight l) : (shPathSib σ l z).length = 20 := by
  unfold shPathSib
  have h := length_shPart (σ := σ) hl
  unfold shHeight at hz
  apply length_chunks_getD' <;> rw [List.length_drop, h] <;>
    simp only [valueBytes, Sphincs.chainCount] <;> split_ifs at hz ⊢ <;> omega

/-! ### The FORS key -/

/-- **The FORS signature reaches the FORS key.** -/
theorem sph_forsKey :
    Id.run (forsPublicKeyFromSignature (m := Id) keccakF1600 (shP pk) (shTreeL pk m σ 0)
      (shLeafL pk m σ 0) (shIndices pk m σ) (((shSig σ).drop valueBytes).take
        (Sphincs.forsTreeCount * ((Sphincs.forsTreeHeight + 1) * valueBytes)))) =
      shForsKey pk m σ := by
  have hroots : Id.run (((shIndices pk m σ).zip (chunks (((shSig σ).drop valueBytes).take
        (Sphincs.forsTreeCount * ((Sphincs.forsTreeHeight + 1) * valueBytes)))
      ((Sphincs.forsTreeHeight + 1) * valueBytes))).zipIdx.mapM
        fun (x : (ℕ × List UInt8) × ℕ) => do
        let lh ← forsNode (m := Id) keccakF1600 (shP pk) (shTreeL pk m σ 0) (shLeafL pk m σ 0) x.2 0 x.1.1
          (x.1.2.take valueBytes)
        climb (forsNode (m := Id) keccakF1600 (shP pk) (shTreeL pk m σ 0) (shLeafL pk m σ 0) x.2)
          lh x.1.1 (chunks (x.1.2.drop valueBytes) valueBytes)) =
      (List.range 17).map fun ch => shFors pk m σ ch 10 := by
    rw [shFors_chunks, shIndices_eq, zip_map_range, zipIdx_map_range, mapM_id, List.map_map]
    refine List.map_congr_left fun ch hc => ?_
    show Id.run (forsNode (m := Id) keccakF1600 (shP pk) (shTreeL pk m σ 0) (shLeafL pk m σ 0) ch 0
      (shS pk m σ ch) ((shOpen σ ch).take valueBytes) >>= fun lh =>
        climb (forsNode (m := Id) keccakF1600 (shP pk) (shTreeL pk m σ 0) (shLeafL pk m σ 0) ch) lh
          (shS pk m σ ch) (chunks ((shOpen σ ch).drop valueBytes) valueBytes)) = _
    rw [shOpen_chunks (List.mem_range.mp hc), Id.run_bind, climb_climbAt]
    rfl
  unfold forsPublicKeyFromSignature
  simp only [Id.run_bind] at hroots ⊢
  rw [hroots]
  rfl

/-! ### A layer -/

/-- The key layer `l`'s WOTS+C signature reaches from the value `M`, if it does. -/
def shWots (pk : Sphincs.PublicKey) (m : Message) (σ : Sphincs.Signature) (l : ℕ) (M : List UInt8) :
    Option (List UInt8) :=
  Id.run (wotsPublicKeyFromSignature (m := Id) keccakF1600 (shP pk) l (shTreeL pk m σ l)
    (shLeafL pk m σ l) M ((shPart σ l).take (4 + Sphincs.chainCount * valueBytes)))

/-- **A layer reaches the top of its path** from the key its signature reaches. -/
theorem verifyLayer_eq {M : List UInt8} {l : ℕ} (hl : l < 3) :
    Id.run (verifyLayer (m := Id) keccakF1600 (shP pk) (shIndex pk m σ) l M (shPart σ l)) =
      (shWots pk m σ l M).map fun pk' => climbAt (treeNode (m := Id) keccakF1600 (shP pk) l
        (shTreeL pk m σ l)) pk' (shLeafL pk m σ l) (shPathSib σ l) (shHeight l) := by
  have hpos : Sphincs.position (shIndex pk m σ) l = (shTreeL pk m σ l, shLeafL pk m σ l) := rfl
  unfold verifyLayer
  rw [hpos]
  simp only [Id.run_bind]
  rcases hw : shWots pk m σ l M with _ | pk'
  · have : Id.run (wotsPublicKeyFromSignature (m := Id) keccakF1600 (shP pk) l (shTreeL pk m σ l)
        (shLeafL pk m σ l) M ((shPart σ l).take (4 + Sphincs.chainCount * valueBytes))) = none := hw
    simp [this]
  · have : Id.run (wotsPublicKeyFromSignature (m := Id) keccakF1600 (shP pk) l (shTreeL pk m σ l)
        (shLeafL pk m σ l) M ((shPart σ l).take (4 + Sphincs.chainCount * valueBytes))) = some pk' := hw
    simp [this, shPath_chunks hl, climb_climbAt]

/-- The value above a layer whose signature reaches `pk'`: the climb from it. -/
theorem shSigned_succ {l : ℕ} {pk' : List UInt8} (hw : shWots pk m σ l (shSigned pk m σ l) = some pk') :
    shSigned pk m σ (l + 1) = climbAt (treeNode (m := Id) keccakF1600 (shP pk) l (shTreeL pk m σ l))
      pk' (shLeafL pk m σ l) (shPathSib σ l) (shHeight l) := by
  have hk : shKeyOf pk m σ l (shSigned pk m σ l) = pk' := by
    unfold shKeyOf
    exact congrArg (fun o => o.getD []) hw
  show climbAt _ (shKeyOf pk m σ l (shSigned pk m σ l)) _ _ _ = _
  rw [hk]

/-- **A verifying signature, by parts**: each layer's WOTS+C signature reaches its key, and the top
layer's path reaches the key's root. -/
theorem sph_verify_parts (hv : verifyWithKeccak pk m σ = true) :
    (∀ l < 3, shWots pk m σ l (shSigned pk m σ l) = some (shKey pk m σ l)) ∧
      shSigned pk m σ 3 = shRoot pk := by
  have hd : Id.run (messageDigest (m := Id) keccakF1600 (σ.bytes.toList.take valueBytes)
      (pk.bytes.toList.take valueBytes) (pk.bytes.toList.drop valueBytes) m.bytes.toList) =
      (shIndex pk m σ, shIndices pk m σ) := rfl
  have hpos : Sphincs.position (shIndex pk m σ) 0 = (shTreeL pk m σ 0, shLeafL pk m σ 0) := rfl
  have hF : Id.run (forsPublicKeyFromSignature (m := Id) keccakF1600
      (pk.bytes.toList.take valueBytes) (shTreeL pk m σ 0) (shLeafL pk m σ 0) (shIndices pk m σ)
      ((σ.bytes.toList.drop valueBytes).take
        (Sphincs.forsTreeCount * (Sphincs.forsTreeHeight + 1) * valueBytes))) = shSigned pk m σ 0 :=
    sph_forsKey
  have h0 : Id.run (verifyLayer (m := Id) keccakF1600 (pk.bytes.toList.take valueBytes)
      (shIndex pk m σ) 0 (shSigned pk m σ 0)
      ((σ.bytes.toList.drop (valueBytes + Sphincs.forsTreeCount * (Sphincs.forsTreeHeight + 1) *
        valueBytes)).take (4 + Sphincs.chainCount * valueBytes + 5 * valueBytes))) =
      (shWots pk m σ 0 (shSigned pk m σ 0)).map fun pk' => climbAt (treeNode (m := Id) keccakF1600
        (shP pk) 0 (shTreeL pk m σ 0)) pk' (shLeafL pk m σ 0) (shPathSib σ 0) (shHeight 0) :=
    verifyLayer_eq (by decide)
  have h1 : Id.run (verifyLayer (m := Id) keccakF1600 (pk.bytes.toList.take valueBytes)
      (shIndex pk m σ) 1 (shSigned pk m σ 1)
      ((((σ.bytes.toList.drop (valueBytes + Sphincs.forsTreeCount * (Sphincs.forsTreeHeight + 1) *
        valueBytes)).drop (4 + Sphincs.chainCount * valueBytes + 5 * valueBytes))).take
          (4 + Sphincs.chainCount * valueBytes + 5 * valueBytes))) =
      (shWots pk m σ 1 (shSigned pk m σ 1)).map fun pk' => climbAt (treeNode (m := Id) keccakF1600
        (shP pk) 1 (shTreeL pk m σ 1)) pk' (shLeafL pk m σ 1) (shPathSib σ 1) (shHeight 1) :=
    verifyLayer_eq (by decide)
  have h2 : Id.run (verifyLayer (m := Id) keccakF1600 (pk.bytes.toList.take valueBytes)
      (shIndex pk m σ) 2 (shSigned pk m σ 2)
      ((((σ.bytes.toList.drop (valueBytes + Sphincs.forsTreeCount * (Sphincs.forsTreeHeight + 1) *
        valueBytes)).drop (4 + Sphincs.chainCount * valueBytes + 5 * valueBytes))).drop
          (4 + Sphincs.chainCount * valueBytes + 5 * valueBytes))) =
      (shWots pk m σ 2 (shSigned pk m σ 2)).map fun pk' => climbAt (treeNode (m := Id) keccakF1600
        (shP pk) 2 (shTreeL pk m σ 2)) pk' (shLeafL pk m σ 2) (shPathSib σ 2) (shHeight 2) := by
    rw [List.drop_drop]
    exact verifyLayer_eq (by decide)
  unfold verifyWithKeccak verify verifyBytes at hv
  rw [ite_eq_right (by simp only [Vector.length_toList]; decide)] at hv
  simp only [Id.run_bind, hd, hpos, hF, h0] at hv
  rcases hW0 : shWots pk m σ 0 (shSigned pk m σ 0) with _ | pk0
  · simp [hW0] at hv
  simp only [hW0, Option.map_some] at hv
  rw [← shSigned_succ hW0] at hv
  simp only [Id.run_bind, h1] at hv
  rcases hW1 : shWots pk m σ 1 (shSigned pk m σ 1) with _ | pk1
  · simp [hW1] at hv
  simp only [hW1, Option.map_some] at hv
  rw [← shSigned_succ hW1] at hv
  simp only [Id.run_bind, h2] at hv
  rcases hW2 : shWots pk m σ 2 (shSigned pk m σ 2) with _ | pk2
  · simp [hW2] at hv
  simp only [hW2, Option.map_some] at hv
  rw [← shSigned_succ hW2] at hv
  have hroot : shSigned pk m σ 3 = shRoot pk := by
    simpa [shRoot] using hv
  refine ⟨fun l hl => ?_, hroot⟩
  have hk : ∀ l, ∀ pk' : List UInt8, shWots pk m σ l (shSigned pk m σ l) = some pk' →
      shKey pk m σ l = pk' := fun l pk' hw => by
    show shKeyOf pk m σ l (shSigned pk m σ l) = _
    unfold shKeyOf
    exact congrArg (fun o => o.getD []) hw
  interval_cases l
  · rw [hW0, hk 0 _ hW0]
  · rw [hW1, hk 1 _ hW1]
  · rw [hW2, hk 2 _ hW2]

/-! ### What reaching a key says -/

/-- **A WOTS+C signature that reaches a key**: the key is a hash's `20` bytes, and the digits sum to
the target. -/
theorem shWots_some {l : ℕ} {M pk' : List UInt8} (h : shWots pk m σ l M = some pk') :
    pk'.length = 20 ∧ (Id.run (digits (m := Id) keccakF1600 (shP pk) l (shTreeL pk m σ l)
      (shLeafL pk m σ l) M ((shPart σ l).take 4))).sum = Sphincs.targetSum := by
  unfold shWots wotsPublicKeyFromSignature at h
  simp only [Id.run_bind] at h
  by_cases hs : (Id.run (digits (m := Id) keccakF1600 (shP pk) l (shTreeL pk m σ l)
      (shLeafL pk m σ l) M ((((shPart σ l).take (4 + Sphincs.chainCount * valueBytes))).take 4))).sum =
      Sphincs.targetSum
  · have e : ((shPart σ l).take (4 + Sphincs.chainCount * valueBytes)).take 4 = (shPart σ l).take 4 := by
      rw [List.take_take]; rfl
    have hs' := hs
    rw [e] at hs'
    refine ⟨?_, hs'⟩
    simp only [hs, ne_eq, not_true_eq_false, ↓reduceIte, Id.run_bind] at h
    simp only [Id.run_map, Option.some.injEq] at h
    rw [← h]
    exact length_tweakableHash _ _ _
  · simp [hs] at h

theorem length_shKey_of {l : ℕ} (h : shWots pk m σ l (shSigned pk m σ l) = some (shKey pk m σ l)) :
    (shKey pk m σ l).length = 20 := (shWots_some h).1

end Parts

end
end LeanVM.Guest.B1.Sig
