module

public import X86Bridge.WitMatchIn6

/-!
# The children's statement digests

`pis_fields`: where the model's `statement_digest` is `sdV` over `da::digest`'s model (`DaPin`), the digest the node
computes for child `k` (`cPis`) is `statementDigest` of the child `aggregate` built, as elements.
-/

@[expose] public section

namespace X86Bridge.Wit

open X86 LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.FvEntry LeanVM.Node
open LeanVM.Protocol.Verifier LeanVM.Guest.Prover
open X86.Pilot.NodeAggModel (Fns In Region Defer cPis)
open X86Bridge.BatchAD (vE)

theorem chs_length {I : In} {d : Input} {table : Array K} {seed : Digest} {chs : List (Child × Array E × Array E)}
    (R : ChRel I d table seed chs) : chs.length = d.children.length ∧ I.children.length = d.children.length := by
  refine ⟨R.fa.length_eq.symm, ?_⟩
  have := congrArg List.length R.da
  simpa using this.symm

/-- **The children's digests**: child `k`'s `statement_digest` is `statementDigest` of its statement. -/
theorem pis_fields {F : Fns} (hD : F.digest = X86Bridge.Digest.sdV F.daDigest) (hDa : X86Bridge.Digest.DaPin F)
    {I : In} {d : Input} {table : Array K} {seed : Digest} {chs : List (Child × Array E × Array E)}
    (R : ChRel I d table seed chs) (hiv : I.iv = digestBytes seed) {carried : List Defer}
    {pis : List (List X86.Model.V)}
    (hpis : cPis F I carried = some pis)
    (hcar : ∀ k (hk : k < I.children.length), ∃ v, carried.getD k ([], 0) = (I.children[k].point, v) ∧
      vE v = (Batch.claimFromSums (I.children[k].point.map vE)
        (Batch.bytecodeSums table (I.children[k].point.map vE))).bytecodeValue)
    (hlc : carried.length = I.children.length) :
    ∀ k (hk : k < chs.length), eV (pis.getD k []) = digestCells (statementDigest seed chs[k].1.statement) := by
  intro k hk
  obtain ⟨hl1, hl2⟩ := chs_length R
  have hkI : k < I.children.length := by omega
  have hkd : k < d.children.length := by omega
  have h := mapM_forall₂ hpis
  have hlen := h.length_eq
  simp only [List.length_zip] at hlen
  have a := (List.forall₂_iff_get.mp h).2 k (by simp only [List.length_zip]; omega) (by omega)
  simp only [List.get_eq_getElem, List.getElem_zip] at a
  have hco := (List.forall₂_iff_get.mp R.fa).2 k hkd hk
  simp only [List.get_eq_getElem] at hco
  obtain ⟨-, hx, hs, hdd, -, hdc, -⟩ := childOf_ok hco
  obtain ⟨v, hc, hv⟩ := hcar k hkI
  have exm := getElem_map_eq (l2 := d.children) (g := fun c => c.1.leanXmss.map xmssKey)
    (by rw [R.xmss, List.map_map]; rfl) hkI hkd
  have esp := getElem_map_eq (l2 := d.children) (g := fun c => c.1.leanSphincs.map sphincsKey)
    (by rw [R.sph, List.map_map]; rfl) hkI hkd
  have eda := getElem_map_eq R.da hkd hkI
  have ept := getElem_map_eq R.pt hkd hkI
  rw [hD] at a
  have hdaM : F.daDigest I.children[k].da = some (digestBytes (daDigest (d.children[k].1.daCommitment))) := by
    rw [hDa, eda]
    rfl
  rw [List.getD_eq_getElem _ _ (by omega)] at hc
  rw [hc, hiv, exm, esp] at a
  have key := X86Bridge.Digest.sdV_eq (daD := F.daDigest) seed chs[k].1.statement (da := I.children[k].da)
    (defer := (I.children[k].point, v)) (by rw [hdaM, hdd])
    (by
      rw [hdc, ept]
      simp only [DeferredBytecodeClaim.cells, Batch.claimFromSums, List.map_append, List.map_singleton] at hv ⊢
      rw [hv])
  rw [hx, hs] at key
  have a' : X86Bridge.Digest.sdV F.daDigest (digestBytes seed)
      (d.children[k].1.leanXmss.map (claimBytes xmssPublicKeyBytes))
      (d.children[k].1.leanSphincs.map (claimBytes Sphincs.PublicKey.toBytes)) I.children[k].da
      (I.children[k].point, v) = some pis[k] := a
  rw [a'] at key
  have e := Option.some.inj key
  rw [List.getD_eq_getElem _ _ (by omega), e]
  exact X86Bridge.Digest.h2s_digestBytes _

end X86Bridge.Wit

end
