/-
  LeanVM.Guest.B1.Sig.SphincsHints

  A leanSPHINCS signature's hints, as `verify_lean_sphincs` and its layers' calls pop them.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsPops
public import Spec.Guest.Prover
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

/-!
# A leanSPHINCS signature's hints, in the guest's order

`Prover.sphincsHints` pushes a signature's hints stream by stream in the order `verify_lean_sphincs`
pops them: the claim's hint, the randomizer, the digest's unused bits, the streams' edges, the
index's pieces and windows, the FORS windows, the FORS key's grid, each FORS tree's secret, siblings
and `Q` cells, then per layer its path's siblings, then its call's entries (the counter's bytes, the
key's grid, the digits, every chain's start), then the top layer's `Q` cells. The check's expected
pops (`sphEx`), each call's entries (`spLayerPops`) spliced in, are in that order: `expPops_sphEx_names`
reads their streams off, for any names, the same ones as the hints' (`sphincsHints_names`). The names'
runs then spell the hints (`HonestPops`) exactly when the words the check pops are the signature's:
what the honest words prove.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

@[expose] public section

/-! ## The hints' layout -/

/-- Where the layers' entries begin among the hints: the eight single entries, three per FORS tree. -/
def spHintBase : ℕ := 8 + 3 * spTrees

/-- **`sp_layer`'s pops**, the streams of a call: the counter's bytes, the key's grid, the digits and
every chain's start. -/
def slNames : List String := ["sp_ctr", "sp_stream", "sp_digits", "wots_chain"]

/-- The hints' streams in order. -/
def sphHintNames : List String :=
  ["sp_claim", "sp_rand", "sp_junk", "sp_edges", "sp_index", "sp_index_windows", "sp_fors_windows", "sp_roots"] ++
    (List.range spTrees).flatMap (fun _ => ["sp_fors", "sp_fors_sibs", "sp_fors_q"]) ++
    (List.range 3).flatMap (fun _ => "sp_sibs" :: slNames) ++ ["sp_top_q"]

/-- **The signature's hints in the guest's pop order**: the check's pops, each layer's call's four
entries included. -/
abbrev sphSegPops (pk : Sphincs.PublicKey) (m : HashSig.Message) (σ : Sphincs.Signature) : List Pop :=
  Prover.sphincsHints pk m σ

/-- **Layer `l`'s call's entries** among the hints, after its path's siblings. -/
def spLayerPops (pk : Sphincs.PublicKey) (m : HashSig.Message) (σ : Sphincs.Signature) (l : ℕ) : List Pop :=
  ((Prover.sphincsHints pk m σ).drop (spHintBase + 5 * l + 1)).take 4

/-- **The names' runs spell the signature's hints**: the check's expected pops, the layers' calls'
entries spliced in, are the hints. -/
def HonestPops (ρ : SphName → E) (pk : Sphincs.PublicKey) (m : HashSig.Message) (σ : Sphincs.Signature) :
    Prop :=
  expPops ρ sphEx [spLayerPops pk m σ 0, spLayerPops pk m σ 1, spLayerPops pk m σ 2] = sphSegPops pk m σ

/-! ## Counting -/

theorem length_sigBytes (σ : Sphincs.Signature) : σ.bytes.toList.length = 6772 := by
  rw [Vector.length_toList]
  rfl

theorem length_messageDigest (R P root : HashSig.HashInput) (M : HashSig.Message) :
    (Sphincs.messageDigest R P root M).2.length = 17 := by
  simp [Sphincs.messageDigest, HashSig.base2b, Sphincs.forsTreeCount]

theorem length_openings (σ : Sphincs.Signature) : σ.forsOpenings.length = 17 := by
  simp [Sphincs.Signature.forsOpenings, HashSig.chunks, Sphincs.forsTreeCount]

/-- A fold that appends one entry per step grows by the list's length. -/
theorem length_foldl_fst {α β γ : Type} (f : List α × β → γ → List α × β)
    (hf : ∀ a x, (f a x).1.length = a.1.length + 1) (l : List γ) (init : List α × β) :
    (l.foldl f init).1.length = init.1.length + l.length := by
  induction l generalizing init with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons, ih, hf]; simp; omega

/-- A `flatMap` of a constant list `L` over `l` is `l.length` copies of `L`, flattened. -/
theorem flatMap_const_eq {α γ : Type} (L : List γ) (l : List α) :
    l.flatMap (fun _ => L) = (List.replicate l.length L).flatten := by
  induction l with
  | nil => rfl
  | cons _ l ih => simp [List.flatMap_cons, ih, List.replicate_succ]

/-! ## The order -/

/-- **The signature's hints are pushed stream by stream in `sphHintNames`' order.** -/
theorem sphincsHints_names (pk : Sphincs.PublicKey) (m : HashSig.Message) (σ : Sphincs.Signature) :
    (Prover.sphincsHints pk m σ).map (·.1) = sphHintNames := by
  simp only [Prover.sphincsHints]
  simp [sphHintNames, slNames, List.map_flatMap, flatMap_const_eq]
  rw [length_foldl_fst _ (fun a x => by simp), length_openings, length_messageDigest]
  simp [List.range_succ, Sphincs.layerHeights, List.replicate_succ, spTrees]

/-- **`verify_lean_sphincs` pops the hints' streams in the hints' order**, for any names, given the
streams of its calls' entries. -/
theorem expPops_sphEx_names {ρ : SphName → E} {k0 k1 k2 : List Pop} (h0 : k0.map (·.1) = slNames)
    (h1 : k1.map (·.1) = slNames) (h2 : k2.map (·.1) = slNames) :
    (expPops ρ sphEx [k0, k1, k2]).map (·.1) = sphHintNames := by
  have hf : ∀ ch, expCalls (sphForsEx ch) = 0 := fun _ => rfl
  rw [sphEx, expPops_append_nc _ _ _ (by rw [expCalls_append, expCalls_flatMap_nc _ hf]; rfl),
    expPops_append_nc _ _ _ rfl, expPops_flatMap_nc _ hf]
  simp only [runI, matN, expPops, expItem, List.map_append, List.headD_cons, List.tail_cons, List.map_cons,
    List.map_nil, h0, h1, h2, List.map_flatMap, sphForsEx, sphHintNames]
  simp [List.range_succ]

/-- A layer's call's entries are the four streams of a call. -/
theorem spLayerPops_names (pk : Sphincs.PublicKey) (m : HashSig.Message) (σ : Sphincs.Signature) {l : ℕ}
    (hl : l < 3) : (spLayerPops pk m σ l).map (·.1) = slNames := by
  rw [spLayerPops, List.map_take, List.map_drop, sphincsHints_names]
  interval_cases l <;> decide +kernel

end
end LeanVM.Guest.B1.Sig
