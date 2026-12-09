/-
  LeanVM.Guest.B1.Sig.SphincsFree

  A leanSPHINCS signature's pushes of `KECCAK` hinted values, in turn: the FORS trees' secrets and siblings, then each
  layer's counter, chains' values and siblings.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsHonest

/-!
# The hinted values' pushes

`forsH`, `layerF`: the FORS trees' and layer `l`'s pushes of hinted values (`spFreeStreams`). `filter_layerF`: a layer's
pushes keep those; `sph_freeHints`: `sphincsHints` keeps `forsH` then each layer's.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Protocol LeanVM.Protocol.KeccakHash

@[expose] public section

/-- **The FORS trees' hinted values' pushes**: each tree's secret, then its siblings. -/
def forsH (sig : Sphincs.SignatureFields) : List (String × Prover.Entry) :=
  (List.finRange Sphincs.forsTreeCount).flatMap fun c => ("sp_fors", Prover.valueCells (sig.forsOpening c).secret) ::
    (List.finRange Sphincs.forsTreeHeight).map fun z => ("sp_fors", Prover.valueCells ((sig.forsOpening c).path z))

/-- **Layer `l`'s hinted values' pushes**: its counter, its chains' values, its siblings. -/
def layerF (sig : Sphincs.SignatureFields) (l : Sphincs.Layer) : List (String × Prover.Entry) :=
  ("sp_ctr", Prover.cellsOfBytes (HashSig.bigEndianBytes 4 (sig.layers l).counter ++ List.replicate 28 0)) ::
    ((List.finRange Sphincs.chainCount).map fun i =>
      ("wots_chain", Prover.valueCells ((sig.layers l).chainValues i))) ++
    (List.finRange (Sphincs.layerHeight l)).map fun z =>
      ("sp_sib", Prover.valueCells ((sig.layers l).authenticationPath z))

variable {sig : Sphincs.SignatureFields}

/-- Entries of one stream of hinted values are all kept. -/
theorem filter_map_free {α : Type} (S : String) (hS : spFreeStreams.contains S = true) (l : List α)
    (f : α → Prover.Entry) :
    (l.map fun x => (S, f x)).filter (fun p => spFreeStreams.contains p.1) = l.map fun x => (S, f x) :=
  List.filter_eq_self.mpr fun p hp => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hp
    exact hS

/-- **A layer's pushes of hinted values.** -/
theorem filter_layerF (P : HashSig.PublicParameter) (idx : Sphincs.Index) (l : Sphincs.Layer) (S : HashSig.Digest) :
    (Prover.sphincsLayer P idx sig l S).1.filter (fun p => spFreeStreams.contains p.1) = layerF sig l := by
  obtain ⟨-, c_ctr, c_ch, c_sib, -, -, -, -, -, -, -, -, c_st, c_dg, -⟩ := spFree_lits
  unfold Prover.sphincsLayer layerF
  simp only [List.filter_append, List.filter_cons, c_ctr, c_st, c_dg, ↓reduceIte, Bool.false_eq_true,
    filter_map_free "wots_chain" c_ch, filter_map_free "sp_sib" c_sib, List.nil_append, List.cons_append]

/-- The pushes along the layers' walk, of hinted values. -/
theorem foldl_layers_free (P : HashSig.PublicParameter) (idx : Sphincs.Index) :
    ∀ (ls : List Sphincs.Layer) (acc : List (String × Prover.Entry) × HashSig.Digest),
      (ls.foldl (fun acc b => ((acc.1 ++ (Prover.sphincsLayer P idx sig b acc.2).1),
        (Prover.sphincsLayer P idx sig b acc.2).2)) acc).1.filter (fun p => spFreeStreams.contains p.1) =
        acc.1.filter (fun p => spFreeStreams.contains p.1) ++ ls.flatMap (layerF sig)
  | [], _ => by simp
  | l :: ls, acc => by
    rw [List.foldl_cons, foldl_layers_free P idx ls, List.filter_append, filter_layerF, List.flatMap_cons,
      List.append_assoc]

/-- **`sphincsHints`' pushes of hinted values**: the FORS trees', then each layer's. -/
theorem sph_freeHints (pk : Sphincs.PublicKeyFields) (m : HashSig.Message) :
    (Prover.sphincsHints pk m sig).filter (fun p => spFreeStreams.contains p.1) =
      forsH sig ++ (List.finRange Sphincs.layerCount).flatMap (layerF sig) := by
  obtain ⟨c_fors, -, -, -, c1, c2, c3, c4, c5, c6, c7, c_roots, -, -, c_junk⟩ := spFree_lits
  unfold Prover.sphincsHints
  dsimp only
  simp only [List.filter_append]
  -- `erw`: the unfolded hints' values are typed up to unfolding `Sphincs.Digest`.
  erw [foldl_layers_free]
  rw [(List.filter_eq_self (l := List.flatMap _ _)).mpr (fun p hp => by
      obtain ⟨c, -, hc⟩ := List.mem_flatMap.mp hp
      rcases List.mem_cons.mp hc with rfl | hz
      · exact c_fors
      · obtain ⟨z, -, rfl⟩ := List.mem_map.mp hz; exact c_fors)]
  rw [(List.filter_eq_nil_iff (l := [_, _, _, _, _, _, _, _])).mpr ?h8,
    (List.filter_eq_nil_iff (l := [_])).mpr ?hr, List.filter_nil]
  case h8 =>
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact fun h => Bool.noConfusion (h.symm.trans c1)
    · exact fun h => Bool.noConfusion (h.symm.trans c2)
    · exact fun h => Bool.noConfusion (h.symm.trans c3)
    · exact fun h => Bool.noConfusion (h.symm.trans c4)
    · exact fun h => Bool.noConfusion (h.symm.trans c5)
    · exact fun h => Bool.noConfusion (h.symm.trans c6)
    · exact fun h => Bool.noConfusion (h.symm.trans c7)
    · exact fun h => Bool.noConfusion (h.symm.trans c_junk)
  case hr =>
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact fun h => Bool.noConfusion (h.symm.trans c_roots)
  rw [List.nil_append, List.append_nil, List.nil_append]
  rfl

end
end LeanVM.Guest.B1.Sig
