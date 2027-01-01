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
layer's key's word, popping `spLayerPops`, calling nothing and loading nothing
(`sp_layer_complete_loads`). `sphHonest_tab`: the check's own loads of the window table are at its
first `256` words.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref
open LeanVM.Core.Value LeanVM.Core.Value.Keccak LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Protocol.Verifier
open Sphincs.OverPermutation (verifyWithKeccak)
open HashSig (Message valueBytes)

@[expose] public section

section Layer

variable {pk : Sphincs.PublicKey} {m : Message} {σ : Sphincs.Signature} {rd : Reader} {bb p : E}

/-- **The window table's pointers at the honest words** are the table's words below `256`. -/
theorem sphHonest_tab :
    ∀ k ∈ sphTabPtrs, ∃ v < 256, sphMap.sig (sphHonest pk m σ rd bb p) (.n k) = bb * gen ^ v :=
  sph_tab_words fun j h1 h4 => ⟨shJunkN pk m σ j, shJunkN_lt h1 h4, by
    simp [sphHonest, shJunk, show j ≠ 0 by omega, Prover.count, gpow]⟩

/-- **`sp_layer`'s entries at the honest words** are its layer's. -/
theorem slPops_honest (hv : verifyWithKeccak pk m σ = true) {l : ℕ} (hl : l < 3) :
    slPops (slHonest rd (shSlData pk m σ l) (shArgs pk m σ rd bb p l)) = spLayerPops pk m σ l := by
  have hsig := length_shSl_sig (pk := pk) (m := m) (σ := σ) hl
  rw [slPops_eq, spLayerPops_eq hv hl, shLayerPops3, ← shSlData_digits, ← shSlData_ends]
  set D := shSlData pk m σ l with hD
  have hvl : D.values.length = 40 := by rw [SlData.values_eq hsig]; simp
  have hdl : D.digits.length = spV := by rw [SlData.digits_eq]; simp [spV]
  refine congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ rfl))
  · refine Prod.ext rfl ?_
    simp only [runE, List.map_map]
    exact map_getD_range (Prover.keyStream D.ends) 0 (by
      rw [length_keyStream fun v hv => ?_, SlData.ends_eq hsig]
      on_goal 2 =>
        rw [SlData.ends_eq hsig] at hv
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
        exact D.endAt_length length_shP hsig (List.mem_range.mp hi)
      simp)
  · refine Prod.ext rfl ?_
    show (List.range spV).map (fun i => Prover.count (D.d i)) = _
    conv_rhs => rw [← map_getD_range D.digits 0 hdl]
    rw [List.map_map]
    rfl
  · refine Prod.ext rfl ?_
    show (List.range spV).map (fun i => valueWord (D.values.getD i [])) =
      (HashSig.chunks Sphincs.chainCount valueBytes ((shPart σ l).drop 4)).map valueWord
    rw [shValues_eq hl]
    show _ = D.values.map valueWord
    conv_rhs => rw [← map_getD_range D.values [] hvl]
    rw [List.map_map]
    rfl

/-- **Layer `l`'s call of `sp_layer` at the honest words**: a valuation of its body on the call's
arguments' words, under which the body holds returning the layer's leaf's words, popping
`spLayerPops`, calling and loading nothing. -/
theorem sp_layer_honest {C : CallRel} (hm : ∀ i < 256, (rd (addressOfIndex i)).isSome)
    (hv : verifyWithKeccak pk m σ = true) {l : ℕ} (hl : l < 3) :
    ∃ σl : Val, Fn.«sp_layer».core.params.map σl = (spLayerArgs l).map (Tm.eval (sphHonest pk m σ rd bb p)) ∧
      Stmt.HoldsList C rd σl Fn.«sp_layer».core.body False
        (· = [sphHonest pk m σ rd bb p (.leaf l)]) ∧
      ∃ es vs, walk σl Fn.«sp_layer».core.body = .ret es vs ∧ calls es = [] ∧
        evPops rd σl es = spLayerPops pk m σ l ∧ loadAddrs σl es = [] := by
  set ρ := sphHonest pk m σ rd bb p
  have hsl := spLayer_sl (bb := bb) (p := p) hm hv hl
  obtain ⟨σl, h1, h2, es, vs, hw, hc, hp, hld⟩ := sp_layer_complete_loads (C := C) hsl
    (d := (shSlData pk m σ l).d) fun i _ => ⟨SlData.d_lt i, rfl⟩
  have hpar : spLayerRef.params.map (slHonest rd (shSlData pk m σ l) (shArgs pk m σ rd bb p l)) =
      (spLayerArgs l).map (Tm.eval ρ) := by
    simp only [spLayerRef, spLayerParams, spLayerArgs, List.map_cons, List.map_nil]
    rfl
  have hk : [ρ (.leaf l)] =
      spLayerRef.rets.map (Tm.eval (slHonest rd (shSlData pk m σ l) (shArgs pk m σ rd bb p l))) := by
    show [valueWord (shKey pk m σ l)] = [valueWord (shSlData pk m σ l).key]
    rw [shSlData_key hv hl]
  rw [← hk] at h2
  exact ⟨σl, h1.trans hpar, h2, es, vs, hw, hc, hp.trans (slPops_honest hv hl), hld⟩

end Layer

end
end LeanVM.Guest.B1.Sig
