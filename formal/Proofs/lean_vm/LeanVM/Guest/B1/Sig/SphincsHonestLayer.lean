/-
  LeanVM.Guest.B1.Sig.SphincsHonestLayer

  A layer's call of `sp_layer` and the check's window-table pointers, run at the honest words.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsHonestCall
public import LeanVM.Guest.B1.Sig.SphincsHonestPops
public import LeanVM.Guest.B1.Sig.SphincsComplete
import Mathlib.Tactic.IntervalCases

/-!
# A layer's call, run; the table's pointers

`sp_layer_honest`: at the honest words of a verifying signature, layer `l`'s call of `sp_layer` has
a valuation of its body on the call's arguments' words, under which the body holds returning the
layer's key's slot, popping `spLayerPops`, calling nothing and loading only the window table's
first `256` words (`sp_layer_complete_loads`). `sphHonest_tab`: the check's own loads of the table
are there too.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref
open LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Protocol.Verifier

@[expose] public section

section Layer

variable {pk : Sphincs.PublicKey} {m : HashSig.Message} {σ : Sphincs.Signature} {rd : Reader} {bb p : E}

/-- **The window table's pointers at the honest words** are the table's words below `256`. -/
theorem sphHonest_tab :
    ∀ k ∈ sphTabPtrs, ∃ v < 256, sphMap.sig (sphHonest pk m σ rd bb p) (.n k) = bb * gen ^ v :=
  sph_tab_words fun j h1 h4 => ⟨shJunkN pk m σ j, shJunkN_lt h1 h4, by
    simp [sphHonest, shJunk, show j ≠ 0 by omega, Prover.count, gpow]⟩

/-- **`sp_layer`'s entries at the honest words** are its layer's. -/
theorem slPops_honest (hv : Sphincs.OverPermutation.verifyWithKeccak pk m σ = true) {l : ℕ} (hl : l < 3) :
    slPops (slHonest rd (shSlData pk m σ l) (shArgs pk m σ rd bb p l)) = spLayerPops pk m σ l := by
  have hsig : 804 ≤ (shSlData pk m σ l).sig.length := by
    show 804 ≤ (shPart σ l).length
    rw [length_shPart (σ := σ) hl]
    split_ifs <;> omega
  have hlenE := SlData.length_ends (D := shSlData pk m σ l) length_shP hsig
  rw [slPops_eq, spLayerPops_eq hv hl, shLayerPops4, ← shSlData_ctr, ← shSlData_digits]
  set D := shSlData pk m σ l with hD
  have hvl : D.values.length = 40 := by rw [SlData.values_eq hsig]; simp
  have hdl : D.digits.length = spV := by rw [SlData.digits_eq]; simp [spV]
  refine congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ rfl)))
  · refine Prod.ext rfl ?_
    show (List.range 4).map (fun j => Prover.count (D.ctr.getD j 0).toNat) = _
    rw [Prover.exponentBytes]
    conv_rhs => rw [← map_getD_range' D.ctr 0 (SlData.ctr_length hsig)]
    rw [List.map_map]
    rfl
  · refine Prod.ext rfl ?_
    rw [← shSlData_ends, slh_keyStream_cells hlenE]
    have e : spLast - gridStart - 1 = 47 := by decide
    simp only [runE, e, List.map_map]
    refine List.map_congr_left fun j _ => ?_
    show Prover.cellOfBytes ((slIn D.ends).drop (16 * (4 + (j + 1)))) = _
    rw [show 4 + (j + 1) = 5 + j by omega]
  · refine Prod.ext rfl ?_
    show (List.range spV).map (fun i => Prover.count (D.d i)) = _
    conv_rhs => rw [← map_getD_range' D.digits 0 hdl]
    rw [List.map_map]
    rfl
  · refine Prod.ext rfl ?_
    show (List.range (2 * spV)).map (fun j => slotCell (D.values.getD (j / 2) []) (j % 2)) = _
    rw [show 2 * spV = 2 * 40 from rfl, map_slots_flatMap (fun z => D.values.getD z [])]
    show _ = (HashSig.chunks Sphincs.chainCount HashSig.valueBytes ((shPart σ l).drop 4)).flatMap Prover.bytesCells
    rw [shValues_eq hl]
    show _ = D.values.flatMap Prover.bytesCells
    conv_rhs => rw [← map_getD_range' D.values [] hvl]
    rw [List.flatMap_map]

/-- **Layer `l`'s call of `sp_layer` at the honest words**: a valuation of its body on the call's
arguments' words, under which the body holds returning the layer's leaf's words, popping
`spLayerPops`, calling nothing, loading only the window table's first `256` words. -/
theorem sp_layer_honest {C : CallRel} (hm : ∀ i < 256, (rd (addressOfIndex i)).isSome)
    (hbb : ∀ v < 256, LoadHolds rd bb v (word v 0)) (hv : Sphincs.OverPermutation.verifyWithKeccak pk m σ = true) {l : ℕ}
    (hl : l < 3) :
    ∃ σl : Val, Fn.«sp_layer».core.params.map σl = (spLayerArgs l).map (Tm.eval (sphHonest pk m σ rd bb p)) ∧
      Stmt.HoldsList C rd σl Fn.«sp_layer».core.body False
        (· = [sphHonest pk m σ rd bb p (.leaf l 0), sphHonest pk m σ rd bb p (.leaf l 1)]) ∧
      ∃ es vs, walk σl Fn.«sp_layer».core.body = .ret es vs ∧ calls es = [] ∧
        evPops rd σl es = spLayerPops pk m σ l ∧
        ∀ A ∈ loadAddrs σl es, ∃ v < 256, A = bb.limb 0 * addressOfIndex v := by
  set ρ := sphHonest pk m σ rd bb p
  have hsig : 804 ≤ (shSlData pk m σ l).sig.length := by
    show 804 ≤ (shPart σ l).length
    rw [length_shPart (σ := σ) hl]
    split_ifs <;> omega
  have hsl := spLayer_sl (p := p) hm hbb hv hl
  obtain ⟨σl, h1, h2, es, vs, hw, hc, hp, hld⟩ := sp_layer_complete_loads (C := C) hsl
    (d := (shSlData pk m σ l).d) (fun i _ => ⟨SlData.d_lt i, rfl⟩)
    (fun j _ => ⟨((shSlData pk m σ l).ctr.getD j 0).toNat, ((shSlData pk m σ l).ctr.getD j 0).toNat_lt, rfl⟩)
  have hpar : spLayerRef.params.map (slHonest rd (shSlData pk m σ l) (shArgs pk m σ rd bb p l)) =
      (spLayerArgs l).map (Tm.eval ρ) := by
    simp only [spLayerRef, spLayerParams, spLayerArgs, List.map_cons, List.map_nil]
    rfl
  have hk : [ρ (.leaf l 0), ρ (.leaf l 1)] =
      spLayerRef.rets.map (Tm.eval (slHonest rd (shSlData pk m σ l) (shArgs pk m σ rd bb p l))) := by
    show [slotCell (shKey pk m σ l) 0, slotCell (shKey pk m σ l) 1] = [slotCell (shSlData pk m σ l).key 0,
      slotCell (shSlData pk m σ l).key 1]
    rw [shSlData_key hv hl]
  rw [← hk] at h2
  exact ⟨σl, h1.trans hpar, h2, es, vs, hw, hc, hp.trans (slPops_honest hv hl), hld⟩

end Layer

end
end LeanVM.Guest.B1.Sig
