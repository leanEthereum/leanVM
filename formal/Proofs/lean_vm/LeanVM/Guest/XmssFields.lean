module

public import Spec.Prover.Guest
public import Common.LeanXmss.Bridge
public import Common.LeanXmss.Codec
import Mathlib.Data.List.FinRange

/-!
# The leanXMSS hints and claim cells on the fields

The statement's guest prover writes a leanXMSS claim's cells and a signature's hints from the key's
and the signature's bytes (`Node.LeanXmssClaim.cells`, `Prover.xmssHints`). The guest proofs read
them on the fields (`Common.LeanXmss.Fields`): the cells of the key's fields
(`LeanXmssClaim.cells_eq_fields`) and the hints of the fields over Keccak-f[1600]
(`Prover.xmssHintsFields`, `Prover.xmssHints_eq_fields`).
-/

@[expose] public section

namespace LeanVM.Node

/-- **A leanXMSS claim's cells on its key's fields**: `P`'s bytes and the digest's input with the
randomizer and the leaf index zero. -/
theorem LeanXmssClaim.cells_eq_fields (claim : LeanXmssClaim) :
    claim.cells = packedClaimCells (HashSig.littleEndianBytes 18 claim.1.fields.parameter)
      (LeanXmss.digestInputFields 0 claim.1.fields.parameter claim.1.fields.root claim.2
        ⟨0, by decide⟩) 10 := by
  obtain ⟨⟨pk⟩, ⟨m⟩⟩ := claim
  dsimp only
  rw [LeanXmss.Bridge.digestInput_eq, LeanXmss.Bridge.pk_parameter, LeanXmss.Bridge.pk_root,
    show HashSig.littleEndianBytes 18 (LeanXmss.PublicKey.fields ⟨pk⟩).parameter = _ from
      LeanXmss.Bridge.pk_parameter pk]
  unfold LeanXmssClaim.cells
  congr 2

end LeanVM.Node

namespace LeanVM.Guest.Prover

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Node

/-- **A leanXMSS signature's hints on the fields** (`xmssHints`, on the key's and the signature's
fields): the digits of the digest over Keccak-f[1600] and each chain recovered from its value. -/
def xmssHintsFields (pk : LeanXmss.PublicKeyFields) (message : HashSig.Message)
    (σ : LeanXmss.SignatureFields) : List (String × Entry) :=
  let index := σ.leafIndex
  let shifts := (List.range (LeanXmss.logLifetime / lxWindow)).map fun v ↦
    index.val / 2 ^ (lxWindow * v)
  let digest := Id.run (LeanXmss.Fields.messageDigest (m := Id) keccakF1600 pk.parameter
    pk.root index message σ.randomizer)
  let chains := List.finRange LeanXmss.chainCount
  let digit (i : LeanXmss.ChainIndex) : HashSig.WinternitzDigit := HashSig.digestDigits digest i
  let ends := chains.map fun i ↦ Id.run (LeanXmss.Fields.recoverChain (m := Id) keccakF1600
    pk.parameter index i (digit i) (σ.chainValues i))
  let grid := keyGrid (ends.flatMap (HashSig.littleEndianBytes 18))
  [("lx_claim", lxClaimHint (LeanXmssClaim.cells (pk.toPublicKey, message))),
    ("lx_index", shifts.map lowWord),
    ("lx_windows", shifts.map fun x ↦ count (x % 2 ^ lxWindow)),
    ("lx_q", lxQ index.val),
    ("lx_stream", grid.1),
    ("lx_stream_edges", grid.2),
    ("lx_sibs", (List.finRange LeanXmss.logLifetime).flatMap fun l ↦
      bytesCells (HashSig.littleEndianBytes 18 (σ.authenticationPath l))),
    ("lx_rand", randomizerHint (HashSig.littleEndianBytes 18 σ.randomizer)),
    ("lx_digits", digitHints (chains.map fun i ↦ (digit i).val)),
    ("wots_chain", chains.flatMap fun i ↦
      bytesCells (HashSig.littleEndianBytes 18 (σ.chainValues i)))]

open LeanXmss.Bridge in
/-- **The hints are the fields' hints.** -/
theorem xmssHints_eq_fields (pk : LeanXmss.PublicKey) (message : HashSig.Message)
    (σ : LeanXmss.Signature) : xmssHints pk message σ = xmssHintsFields pk.fields message σ.fields := by
  obtain ⟨pkv⟩ := pk
  obtain ⟨m⟩ := message
  obtain ⟨sv⟩ := σ
  have hP := pk_parameter pkv
  have hR := pk_root pkv
  have hρ := sig_randomizer sv
  have he := sig_leafIndex sv
  have hc := sig_chainValues sv
  have hp := sig_path sv
  generalize hF : LeanXmss.PublicKey.fields ⟨pkv⟩ = F at hP hR
  generalize hS : LeanXmss.Signature.fields ⟨sv⟩ = S at hρ he hc hp
  have hpk : (⟨pkv⟩ : LeanXmss.PublicKey) = F.toPublicKey := by
    rw [← hF, LeanXmss.PublicKey.fields_toPublicKey]
  unfold xmssHints xmssHintsFields
  dsimp only
  rw [messageDigest_xmss, ← he, ← hP, ← hR, ← hρ, hpk]
  generalize hd : HashSig.keccak _ = d
  have hdl : d.length = 32 := hd ▸ HashSig.length_keccak _
  have hdig : ∀ i : LeanXmss.ChainIndex, (HashSig.base2b d 2 LeanXmss.chainCount).getD i 0 =
      (HashSig.digestDigits (BitVec.ofNat 144 (ofLittleEndian d)) i : HashSig.WinternitzDigit).val :=
    digestDigits_getD d hdl
  have hlist : (List.finRange LeanXmss.chainCount).map (fun i ↦
      (HashSig.digestDigits (BitVec.ofNat 144 (ofLittleEndian d)) i : HashSig.WinternitzDigit).val) =
      HashSig.base2b d 2 LeanXmss.chainCount := by
    rw [← List.ofFn_eq_map]; exact digits_list d hdl
  have hvals : LeanXmss.Signature.chainValues ⟨sv⟩ = List.ofFn fun i ↦ valueBytesOf (S.chainValues i) := by
    apply List.ext_getElem (by simp [LeanXmss.Signature.chainValues, HashSig.chunks,
      LeanXmss.chainCount])
    intro i h1 h2
    rw [List.getElem_ofFn]
    exact (hc ⟨i, h2⟩).symm
  have hends := ends_eq F.parameter S.leafIndex
    (fun i ↦ HashSig.digestDigits (BitVec.ofNat 144 (ofLittleEndian d)) i) S.chainValues
    (HashSig.base2b d 2 LeanXmss.chainCount) (LeanXmss.Signature.chainValues ⟨sv⟩)
    (by simp [LeanXmss.Signature.chainValues, HashSig.chunks, LeanXmss.chainCount]) hdig
    (fun i ↦ (hc i).symm)
  have hold : ((List.finRange LeanXmss.chainCount).map fun i ↦
      Id.run (LeanXmss.Fields.recoverChain (m := Id) keccakF1600 F.parameter S.leafIndex i
        (HashSig.digestDigits (BitVec.ofNat 144 (ofLittleEndian d)) i) (S.chainValues i))).flatMap
          (HashSig.littleEndianBytes 18) =
      (List.ofFn fun i ↦ valueBytesOf (Id.run (LeanXmss.Fields.recoverChain (m := Id) keccakF1600
        F.parameter S.leafIndex i (HashSig.digestDigits (BitVec.ofNat 144 (ofLittleEndian d)) i)
        (S.chainValues i)))).flatten := by
    simp only [List.ofFn_eq_map]; rfl
  simp only [List.cons.injEq, Prod.mk.injEq, true_and, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hends, ← hold]
  · rw [hends, ← hold]
  · simp only [← hp, List.flatMap_def, List.map_map, List.ofFn_eq_map]; rfl
  · rw [hlist]
  · simp only [hvals, List.flatMap_def, List.map_map, List.ofFn_eq_map]; rfl

end LeanVM.Guest.Prover
