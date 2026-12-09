/-
  LeanVM.Guest.B1.Main.SphKNode

  `main_loop3`'s and `sp_layer`'s nodes at every re-choice of their token values and temporaries (`KNode`), their
  free `KECCAK`s with given entries.
-/

module

public import LeanVM.Guest.B1.Main.RawAtSK
public import LeanVM.Guest.B1.Main.XmssKNode
public import LeanVM.Guest.B1.Sig.SphincsKeccakF
public import LeanVM.Guest.B1.Sig.SpLayerKeccakF
public import LeanVM.Guest.B1.Sig.SpLayerTok
public import LeanVM.Guest.B1.Sig.SphincsTok
import LeanVM.Guest.FreeValue
import LeanVM.Guest.B1.Sig.SpLayerLinks4
import LeanVM.Guest.B1.Sig.SphincsLinks2

/-!
# `main_loop3` and `sp_layer`, `KNode`

At a node whose names' words carry the data `SphKD` (`SpLayerKD`), `main_loop3_knode` (`sp_layer_knode`) gives
`KNode` with entries whose hinted values are the data's (`sphFe`, `slFe`), given that on every reader naming the
path's token values by `sp` the token fields `SphKT` (`SpLayerKT`) hold for some incoming state. The data names'
owners are neither token values (`sphKOwners_tk`, `slKOwners_tk`) nor temporaries. A value's cells give its bytes
(`hintedValue_v18`), a counter's cells its four (`hintedValue_ctr`).
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Guest.Memory LeanVM.Guest.Ref LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.B1.Sig (SphName XName sphMap slMap sph_distinct sl_distinct SphKD SphKT SpLayerKD SpLayerKT
  sphKNames slKNames sphFe slFe xDigit slhCtr main_loop3_keccakExactF sp_layer_keccakExactF find_main_loop3_k
  find_sp_layer_k sphS sphKT_of_run main_loop3_run slS sp_layer_run spLayerKT_of_run sl_params spTrees spHeight)
open LeanVM.Guest.Fast (owns_rho)
open LeanVM.Prover.Exec (hintedValue)

@[expose] public section

/-! ## The counter's entry -/

/-- **A counter's cells give its four bytes** (`slhCtr`). -/
theorem hintedValue_ctr (sig : Sphincs.SignatureFields) (L : Sphincs.Layer) :
    hintedValue
      ((Prover.cellsOfBytes (HashSig.bigEndianBytes 4 (sig.layers L).counter ++ List.replicate 28 0)).getD 0 0)
      ((Prover.cellsOfBytes (HashSig.bigEndianBytes 4 (sig.layers L).counter ++ List.replicate 28 0)).getD 1 0) 4 =
      some (slhCtr sig L) := by
  have hlen : (HashSig.bigEndianBytes 4 (sig.layers L).counter ++ List.replicate 28 0).length = 32 := by
    simp [HashSig.bigEndianBytes]
  have hc : Prover.cellsOfBytes (HashSig.bigEndianBytes 4 (sig.layers L).counter ++ List.replicate 28 0) =
      [Prover.cellOfBytes (HashSig.bigEndianBytes 4 (sig.layers L).counter ++ List.replicate 28 0),
        Prover.cellOfBytes ((HashSig.bigEndianBytes 4 (sig.layers L).counter ++ List.replicate 28 0).drop 16)] := by
    simp only [Prover.cellsOfBytes, hlen]
    rfl
  have hz : ∀ x ∈ (HashSig.bigEndianBytes 4 (sig.layers L).counter ++ List.replicate 28 0).drop 4, x = 0 := by
    intro x hx
    rw [List.drop_append_of_le_length (by simp [HashSig.bigEndianBytes])] at hx
    simpa [HashSig.bigEndianBytes] using hx
  rw [hc, List.getD_cons_zero, List.getD_cons_succ, List.getD_cons_zero, ProverGuest.hintedValue_cells hlen hz]
  congr 1

/-! ## `main_loop3` -/

theorem sphKOwners_tkB : (sphKOwners.all fun p => !guestTk fn_idx% «main_loop3» (.n p.2)) = true := by
  decide +kernel

theorem sphKOwners_tk {x : SphName} {k : ℕ} (h : (x, k) ∈ sphKOwners) :
    guestTk fn_idx% «main_loop3» (.n k) = false := by
  simpa using List.all_eq_true.mp sphKOwners_tkB _ h

/-- **`main_loop3`'s decoration at a node whose names' words are `ρ`**: each value by its term's token state
(`sphS`), the layers' returned tokens `S0`, `S1`, `Sl`. -/
noncomputable def sphSp (P : Sphincs.PublicParameter) (idx : Sphincs.Index) (secs : ℕ → Vector UInt8 18)
    (fsib : ℕ → ℕ → Vector UInt8 18) (ρ : SphName → E) (S0 S1 Sl : KeccakState) (v0 : Vector UInt8 18) :
    V → KeccakState :=
  fun p => sphS P idx secs fsib ρ S0 S1 Sl v0 (sphMap.h p)

/-- **`main_loop3` is `KNode`** at a node whose names' words carry `SphKD`, decorated by `sphSp` with a last
layer's state `Sl` of value `lv`, with entries whose hinted values are its secrets, FORS siblings and top
siblings. -/
theorem main_loop3_knode {σ : Val} {P : Sphincs.PublicParameter} {idx : Sphincs.Index}
    {secs : ℕ → Vector UInt8 18} {fsib : ℕ → ℕ → Vector UInt8 18} {lv : List UInt8} {v0 v1 : Vector UInt8 18}
    {S0 S1 Sl : KeccakState} (hD : SphKD (sphMap.rho σ) P idx secs fsib lv v0 v1) (hSl : outputValue Sl = lv)
    {eSec : ℕ → List E} {eF : ℕ → ℕ → List E} {e0 e1 : List E}
    (hS : ∀ ch < spTrees, hintedValue ((eSec ch).getD 0 0) ((eSec ch).getD 1 0) 18 = some (secs ch))
    (hF : ∀ ch < spTrees, ∀ z < spHeight,
      hintedValue ((eF ch z).getD 0 0) ((eF ch z).getD 1 0) 18 = some (fsib ch z))
    (h0 : hintedValue (e0.getD 0 0) (e0.getD 1 0) 18 = some v0)
    (h1 : hintedValue (e1.getD 0 0) (e1.getD 1 0) 18 = some v1) :
    KNode coreProgram guestTk fn_idx% «main_loop3» σ (sphSp P idx secs fsib (sphMap.rho σ) S0 S1 Sl v0)
      (sphFe eSec eF e0 e1) := by
  intro σ' hσ rdm rd fn es vs hf hw hes ht
  have hfn : fn = fn% «main_loop3» := Option.some.inj (hf.symm.trans find_main_loop3_k)
  subst hfn
  have hk : ∀ x ∈ sphKNames, sphMap.rho σ' x = sphMap.rho σ x := by
    intro x hx
    obtain ⟨k, hk⟩ := sphKNames_owner hx
    obtain ⟨ho, -, -, htmp⟩ := sphKOwners_of hk
    rw [owns_rho sph_distinct σ' ho, owns_rho sph_distinct σ ho, hσ _ (sphKOwners_tk hk) htmp]
  have hKT := sphKT_of_run (main_loop3_run (S := sphS P idx secs fsib (sphMap.rho σ) S0 S1 Sl v0) hw hes
    fun p htk hu => ht p htk (Or.inr hu)) hk hSl
  exact main_loop3_keccakExactF hw hes (.of_parts (hD.congr hk) hKT) hS hF h0 h1

/-! ## `sp_layer` -/

theorem slKOwners_tkB : (slKOwners.all fun p => !guestTk fn_idx% «sp_layer» (.n p.2)) = true := by
  decide +kernel

theorem slKOwners_tk {x : XName} {k : ℕ} (h : (x, k) ∈ slKOwners) : guestTk fn_idx% «sp_layer» (.n k) = false := by
  simpa using List.all_eq_true.mp slKOwners_tkB _ h

/-- `slFe` reads the groups' words only. -/
theorem slFe_congr {ρ ρ' : XName → E} {eC : List E} {eV eS : ℕ → List E}
    (h : ∀ g < 18, ρ' (.grp g) = ρ (.grp g)) : slFe ρ' eC eV eS = slFe ρ eC eV eS := by
  unfold slFe
  congr 2
  refine Sig.flatMap_congr' fun i hi => ?_
  have hi := List.mem_range.mp hi
  rw [show xDigit ρ' i = xDigit ρ i by unfold xDigit Sig.xArm; rw [h (i / 4) (by omega)]]

/-- `sp_layer`'s incoming token parameter: a token value whose term is the name `dt 2`. -/
theorem sl_p4 : (Fn.«sp_layer».core.params.contains (Fn.«sp_layer».core.params.getD 4 default) &&
    guestTk fn_idx% «sp_layer» (Fn.«sp_layer».core.params.getD 4 default) &&
    (slMap.h (Fn.«sp_layer».core.params.getD 4 default)).eqb (.v (.dt 2))) = true := by
  decide +kernel

/-- **`sp_layer`'s decoration at a node whose names' words are `ρ`**: each value by its term's token state
(`slS`), the incoming token `Sin`. -/
noncomputable def slSp (P : Sphincs.PublicParameter) (L : Sphincs.Layer) (T : Sphincs.TreeIndex)
    (lf : Sphincs.TreeLeafIndex) (ρ : XName → E) (Sin : KeccakState) (vals sib : ℕ → Vector UInt8 18) :
    V → KeccakState :=
  fun p => slS P L T lf ρ Sin vals sib (slMap.h p)

/-- **`sp_layer` is `KNode`** at a node whose names' words carry `SpLayerKD`, decorated by `slSp` with an incoming
state `Sin` whose value is the incoming one, with entries whose hinted values are its counter, chain values and
siblings. -/
theorem sp_layer_knode {σ : Val} {P : Sphincs.PublicParameter} {L : Sphincs.Layer}
    {T : Sphincs.TreeIndex} {lf : Sphincs.TreeLeafIndex} {w : ℕ} {vin : List UInt8} {ctr : Vector UInt8 18}
    {vals sib : ℕ → Vector UInt8 18} {Sin : KeccakState} (hD : SpLayerKD (slMap.rho σ) P L T lf w vin ctr vals)
    (hin : outputValue Sin = vin)
    {eC : List E} {eV eS : ℕ → List E} (hC : hintedValue (eC.getD 0 0) (eC.getD 1 0) 4 = some ctr)
    (hV : ∀ i < 72, hintedValue ((eV i).getD 0 0) ((eV i).getD 1 0) 18 = some (vals i))
    (hS : ∀ r < 8, hintedValue ((eS r).getD 0 0) ((eS r).getD 1 0) 18 = some (sib r)) :
    KNode coreProgram guestTk fn_idx% «sp_layer» σ (slSp P L T lf (slMap.rho σ) Sin vals sib)
      (slFe (slMap.rho σ) eC eV eS) := by
  intro σ' hσ rdm rd fn es vs hf hw hes ht
  have hfn : fn = fn% «sp_layer» := Option.some.inj (hf.symm.trans find_sp_layer_k)
  subst hfn
  have hk : ∀ x ∈ slKNames, slMap.rho σ' x = slMap.rho σ x := by
    intro x hx
    obtain ⟨k, hk⟩ := slKNames_owner hx
    obtain ⟨ho, htmp⟩ := slKOwners_of hk
    rw [owns_rho sl_distinct σ' ho, owns_rho sl_distinct σ ho, hσ _ (slKOwners_tk hk) htmp]
  have hrun := sp_layer_run (S := slS P L T lf (slMap.rho σ) Sin vals sib) hw hes
    fun p htk hu => ht p htk (Or.inr hu)
  have htok : rd.TokenOf (slMap.rho σ' (.dt 2)) Sin := by
    have h4 := sl_p4
    simp only [Bool.and_eq_true, List.contains_iff_mem] at h4
    obtain ⟨⟨hm, htk4⟩, he⟩ := h4
    have hK0 : slMap.Known σ' 0 :=
      ⟨fun _ _ => Map.rho_owner (m := slMap) sl_distinct σ', fun k hk => by simp at hk⟩
    obtain ⟨-, e⟩ := Map.uses_fwd (m := slMap) (σ := σ') sl_params.1 hK0
    rw [List.map_map] at e
    have hσ4 := List.map_inj_left.mp e _ hm
    have hT := ht _ htk4 (Or.inl hm)
    have hsp : slSp P L T lf (slMap.rho σ) Sin vals sib (Fn.«sp_layer».core.params.getD 4 default) = Sin := by
      show slS P L T lf (slMap.rho σ) Sin vals sib (slMap.h _) = Sin
      rw [Tm.eqb_sound he]
      rfl
    rw [hsp, hσ4] at hT
    simpa only [Function.comp_apply, Tm.eqb_sound he, Tm.eval] using hT
  rw [← slFe_congr fun g hg => hk _ (by simp [slKNames]; omega)]
  exact sp_layer_keccakExactF hw hes (.of_parts (hD.congr hk) (spLayerKT_of_run hrun hk htok hin)) hC hV hS

end
end LeanVM.Guest.B1.Main
