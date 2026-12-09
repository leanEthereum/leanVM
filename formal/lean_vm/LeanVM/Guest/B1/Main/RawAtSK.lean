/-
  LeanVM.Guest.B1.Main.RawAtSK

  `main_loop3` complete by trees whose every node's names carry `SphK`'s or `SpLayerK`'s data, and
  `main`'s goal for it with that predicate.
-/

module

public import LeanVM.Guest.B1.Main.MainLoop3E
public import LeanVM.Guest.B1.Main.MainHonestB
public import LeanVM.Guest.B1.Sig.SphincsHonestKD
public import LeanVM.Guest.Fast.Owns
import LeanVM.Guest.B1.Sig.SphincsLinks2
import LeanVM.Guest.B1.Sig.SpLayerLinks4
import LeanVM.Guest.Data.ValNames.main_loop3
import LeanVM.Guest.Data.ValNames.sp_layer
import LeanVM.Guest.ValRef

/-!
# `main_loop3`, its `KECCAK`s' data carried

`SphHQ f σ`: at a node of `main_loop3`, the check's names' words `sphMap.rho σ` satisfy `SphKD` for
some key, message and verifying signature; at a node of `sp_layer`, its names' words `slMap.rho σ`
satisfy `SpLayerKD` for some such signature and layer. The honest valuations are `sphPatch` of the
check's honest names and `slMap.sig` of a layer's, whose names the owners `sphKOwners`, `slKOwners`
hold (`rho_sphPatch`, `rho_slSig`), so `sph_kd` and `sl_kdA` give the data (`sphHQ_main`,
`sphHQ_layer`); those owners are no temporaries (`sphKOwners_ok`, `slKOwners_ok`). `rawS_completeAtBK`,
`mainGoalL4BK`: `rawS_completeAtB`, `mainGoalL4B` by trees satisfying `SphHQ` at every node.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Guest.Memory LeanVM.Guest.Ref
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Node
open LeanVM.Guest.B1.Sig (SphName XName sphMap slMap sphPatch sphHonest shData SphKD SpLayerKD sphKNames
  slKNames sph_distinct sl_distinct sphLo sphHi sphvIdx sphvWin sphvR sphvFw sphvFh sphvRoot slvWin slvGrp
  slvSt shIdx shSecs shFsib shLv shV slhT slhLf slhVin slhCtr slhVals slhRho slArgs sph_kd sl_kdA spTrees spRoots)
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1 (LowDef CompleteAtDTB Returns)
open LeanVM.Guest.Fast (OwnsIn ownsB ownsB_spec owns_rho)

@[expose] public section

/-! ## The names' owners -/

/-- The owners of `sphKNames` in `sphMap`. -/
def sphKOwners : List (SphName × ℕ) :=
  (List.range 8).map (fun i => (.c i, sphLo + i)) ++
    [(.sk 0, val% «main_loop3» "s3.i2:verify_lean_sphincs.s2#0"),
      (.sk 1, val% «main_loop3» "s3.i2:verify_lean_sphincs.s2#0[1]"),
      (.d0 0, val% «main_loop3» "s3.i2:verify_lean_sphincs.s23#0"),
      (.d0 1, val% «main_loop3» "s3.i2:verify_lean_sphincs.s23#0[1]"),
      (.d1, val% «main_loop3» "s3.i2:verify_lean_sphincs.s25#0"), (.r0, sphvR),
      (.d1c, val% «main_loop3» "s3.i2:verify_lean_sphincs.s22#7")] ++
    (List.range 5).map (fun j => (.hx j, sphvIdx + j)) ++ [(.win 3, sphvWin + 3)] ++
    (List.range (2 * spTrees)).map (fun i => (.fw i, sphvFw + i)) ++
    (List.range spTrees).map (fun c => (.fh c, sphvFh + c)) ++
    (List.range spRoots).map (fun j => (.root j, sphvRoot + j))

theorem sphKOwners_names : sphKOwners.map Prod.fst = sphKNames := by decide +kernel

/-- **The check's owners**: each owns its name, lies in the check's values, and is no temporary of
`main_loop3`. -/
theorem sphKOwners_ok : (sphKOwners.all fun p => ownsB sphMap p.2 p.1 && decide (sphLo ≤ p.2) &&
    decide (p.2 < sphHi) && !((coreProgram.temps fn_idx% «main_loop3»).contains (.n p.2))) = true := by
  decide +kernel

theorem sphKOwners_of {x : SphName} {k : ℕ} (h : (x, k) ∈ sphKOwners) :
    OwnsIn sphMap k x ∧ sphLo ≤ k ∧ k < sphHi ∧ V.n k ∉ coreProgram.temps fn_idx% «main_loop3» := by
  have hc := List.all_eq_true.mp sphKOwners_ok _ h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨ho, h1⟩, h2⟩, ht⟩ := hc
  exact ⟨ownsB_spec ho, h1, h2, fun hm => by rw [List.contains_iff_mem.mpr hm] at ht; cases ht⟩

theorem sphKNames_owner {x : SphName} (hx : x ∈ sphKNames) : ∃ k, (x, k) ∈ sphKOwners := by
  rw [← sphKOwners_names, List.mem_map] at hx
  obtain ⟨⟨y, k⟩, hk, rfl⟩ := hx
  exact ⟨k, hk⟩

/-- **The check's names' words at a patched valuation** are the patch's. -/
theorem rho_sphPatch {σ : Val} {ρ : SphName → E} {x : SphName} (hx : x ∈ sphKNames) :
    sphMap.rho (sphPatch σ ρ) x = ρ x := by
  obtain ⟨k, hk⟩ := sphKNames_owner hx
  obtain ⟨ho, h1, h2, -⟩ := sphKOwners_of hk
  rw [owns_rho sph_distinct _ ho, sphPatch, ite_eq_left ⟨rfl, rfl, h1, h2⟩]
  show (sphMap.e k).1.eval ρ = ρ x
  rw [ho]
  rfl

/-- The owners of `slKNames` in `slMap`. -/
def slKOwners : List (XName × ℕ) :=
  [(.c 0, val% «sp_layer» "#0"), (.c 1, val% «sp_layer» "#0[1]"), (.his 0, val% «sp_layer» "#0[2]"),
    (.his 1, val% «sp_layer» "#0[3]"), (.win 0, slvWin), (.dig 0, val% «sp_layer» "s10#0"),
    (.dig 1, val% «sp_layer» "s10#0[1]")] ++
    (List.range 18).map (fun g => (.grp g, slvGrp + g)) ++ (List.range 81).map (fun k => (.st k, slvSt + k))

theorem slKOwners_names : slKOwners.map Prod.fst = slKNames := by decide +kernel

/-- **A layer's owners**: each owns its name and is no temporary of `sp_layer`. -/
theorem slKOwners_ok : (slKOwners.all fun p => ownsB slMap p.2 p.1 &&
    !((coreProgram.temps fn_idx% «sp_layer»).contains (.n p.2))) = true := by
  decide +kernel

theorem slKOwners_of {x : XName} {k : ℕ} (h : (x, k) ∈ slKOwners) :
    OwnsIn slMap k x ∧ V.n k ∉ coreProgram.temps fn_idx% «sp_layer» := by
  have hc := List.all_eq_true.mp slKOwners_ok _ h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨ho, ht⟩ := hc
  exact ⟨ownsB_spec ho, fun hm => by rw [List.contains_iff_mem.mpr hm] at ht; cases ht⟩

theorem slKNames_owner {x : XName} (hx : x ∈ slKNames) : ∃ k, (x, k) ∈ slKOwners := by
  rw [← slKOwners_names, List.mem_map] at hx
  obtain ⟨⟨y, k⟩, hk, rfl⟩ := hx
  exact ⟨k, hk⟩

/-- **A layer's names' words at the map's valuation** are the names'. -/
theorem rho_slSig {ρ : XName → E} {x : XName} (hx : x ∈ slKNames) : slMap.rho (slMap.sig ρ) x = ρ x := by
  obtain ⟨k, hk⟩ := slKNames_owner hx
  obtain ⟨ho, -⟩ := slKOwners_of hk
  rw [owns_rho sl_distinct _ ho]
  show (slMap.e k).1.eval ρ = ρ x
  rw [ho]
  rfl

/-! ## The predicate -/

/-- **`main_loop3`'s and `sp_layer`'s nodes carry their `KECCAK`s' data**: some key, message and
verifying signature (and layer) whose values `SphKD` (`SpLayerKD`) reads at the names' words. -/
def SphHQ (f : FnId) (σ : Val) : Prop :=
  (f = fn_idx% «main_loop3» → ∃ (pk : Sphincs.PublicKeyFields) (m : HashSig.Message)
    (sig : Sphincs.SignatureFields), Id.run (Sphincs.Verification.verifyFields (m := Id) keccakF1600 pk m sig) = true ∧
    SphKD (sphMap.rho σ) pk.publicSeed (shIdx pk m sig) (shSecs sig) (shFsib sig) (shLv pk m sig) (shV sig 8)
      (shV sig 9)) ∧
  (f = fn_idx% «sp_layer» → ∃ (pk : Sphincs.PublicKeyFields) (m : HashSig.Message)
    (sig : Sphincs.SignatureFields) (L : Sphincs.Layer),
    Id.run (Sphincs.Verification.verifyFields (m := Id) keccakF1600 pk m sig) = true ∧
    SpLayerKD (slMap.rho σ) pk.publicSeed L (slhT pk m sig L) (slhLf pk m sig L) ((slhLf pk m sig L).val / 256)
      (slhVin pk m sig L.val) (slhCtr sig L) (slhVals sig L))

/-- `SphHQ` reads no temporary. -/
theorem sphHQ_congr : ∀ f σ σ', (∀ v, v ∉ coreProgram.temps f → σ' v = σ v) → SphHQ f σ → SphHQ f σ' := by
  rintro f σ σ' he ⟨h1, h2⟩
  refine ⟨fun hf => ?_, fun hf => ?_⟩
  · subst hf
    obtain ⟨pk, m, sig, hv, hd⟩ := h1 rfl
    refine ⟨pk, m, sig, hv, hd.congr fun x hx => ?_⟩
    obtain ⟨k, hk⟩ := sphKNames_owner hx
    obtain ⟨ho, -, -, ht⟩ := sphKOwners_of hk
    rw [owns_rho sph_distinct σ' ho, owns_rho sph_distinct σ ho, he _ ht]
  · subst hf
    obtain ⟨pk, m, sig, L, hv, hd⟩ := h2 rfl
    refine ⟨pk, m, sig, L, hv, hd.congr fun x hx => ?_⟩
    obtain ⟨k, hk⟩ := slKNames_owner hx
    obtain ⟨ho, ht⟩ := slKOwners_of hk
    rw [owns_rho sl_distinct σ' ho, owns_rho sl_distinct σ ho, he _ ht]

/-- **`SphHQ` at `main_loop3`'s honest valuations.** -/
theorem sphHQ_main (rd : Reader) : SphHonestQ rd SphHQ := by
  intro σ0 pk m sig hv p bb σ hσ _ _ _ _
  refine ⟨fun _ => ⟨pk, m, sig, hv, (sph_kd hv).congr fun x hx => by rw [hσ]; exact rho_sphPatch hx⟩,
    fun h => absurd h (by decide)⟩

/-- **`SphHQ` at `sp_layer`'s honest valuations.** -/
theorem sphHQ_layer (rd : Reader) : SpLayerHonestQ rd SphHQ := by
  intro pk m sig hv p bb l hl σ _ _ hσ _ _
  refine ⟨fun h => absurd h (by decide), fun _ => ⟨pk, m, sig, ⟨l, hl⟩, hv,
    (sl_kdA (read := rd.read) (p := p) (bb := bb) hv ⟨l, hl⟩).congr fun x hx => ?_⟩⟩
  rw [hσ]
  exact rho_slSig hx

/-! ## The loop -/

variable (fs : FnId → ℕ) (cert : FnId → V → ℕ)

/-- **`main_loop3` within its static bound by an honest tree**, from every counter below the count. -/
theorem rawS_completeAtBK {nrs Y X nrx cv tb bb : ℕ} {Lin : Layout} (D : RawSData nrs Y X nrx cv tb bb Lin)
    (hY : Y ≤ 2 ^ 23) (hnrs : nrs < 2 ^ 34) {SK : FnId → ℕ}
    (hT : TotalLeOn coreProgram fs fn_idx% «main_loop3» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «main_loop3» + fs fn_idx% «main_loop3»)) :
    ∀ j < nrs, CompleteAtDTB fs cert 23 fn_idx% «main_loop3» Lin (l3ArgsAt j nrs Y cv X nrx tb bb) (Returns [])
      (fun t => t.Every SphHQ) (nrs * iterK fs SK fn_idx% «main_loop3» + fs fn_idx% «main_loop3») := fun j hj =>
  (B1.completeAtDTBR_of_relAtInT_on (T := fun rd t => t.pops coreProgram rd =
      (List.range' j (nrs - j)).flatMap (l3Pops D) ∧ t.Every SphHQ)
    (fun fp' => ⟨_, fun rd hlow hL => (rawS_loopPQ fs cert (Q := fun _ => SphHQ) D hY hnrs hlow hL
      (sphHQ_main rd) (sphHQ_layer rd) j hj fp'
      (fp' + ((nrs - j) * fs fn_idx% «main_loop3» + fs (tailKey fn_idx% «main_loop3»)))).relAtInPE⟩) hT
    (loopPre_pow hj (by omega) _) (by
      simp [l3ArgsAt, logG_gen_pow (show nrs < 2 ^ 64 - 1 by omega)])).toDTB fun _ _ h => h.2

variable (fp : ℕ) (iv : Digest256) (s : NodeStatement) (w : NodeWitness)

/-- **`MainGoalL4B` by an honest tree**: `main_loop3` complete at the words `main` passes it, every
node of its tree carrying its `KECCAK`s' data. -/
def MainGoalL4BK (SK : FnId → ℕ) : Prop :=
  (hm fs fp iv s w).nrs ≠ 0 →
    CompleteAtDTB fs cert 23 fn_idx% «main_loop3» (hLmain fs fp iv s w)
      [1, gen ^ (hm fs fp iv s w).nrs, gen ^ ((hm fs fp iv s w).nls + (hm fs fp iv s w).nsd),
        (hm fs fp iv s w).a117 * gen ^ ((hm fs fp iv s w).nlx + (hm fs fp iv s w).nxd),
        gen ^ (hm fs fp iv s w).nrx, (hm fs fp iv s w).a80, (hm fs fp iv s w).a119] (Returns [])
      (fun t => t.Every SphHQ) ((hm fs fp iv s w).nrs * iterK fs SK fn_idx% «main_loop3» + fs fn_idx% «main_loop3»)

variable {fs cert fp iv s w} {bytecode : List K}

/-- **`main_loop3` on an honest run, by an honest tree.** -/
theorem mainGoalL4BK (hn : NodeRelation bytecode iv s w) (hl : GuestLimits s w) {SK : FnId → ℕ}
    (hT : TotalLeOn coreProgram fs fn_idx% «main_loop3» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «main_loop3» + fs fn_idx% «main_loop3»)) :
    MainGoalL4BK fs cert fp iv s w SK := by
  intro h0
  have hpos : 0 < (hRawS s w).length := Nat.pos_of_ne_zero h0
  have hb := regions_lt hl
  have hnl : (hRawS s w).length ≤ rY s w := sRaw_le hl.signatureClaimsHeld hl.noOtherCells
  have hY : s.claims.sphincs.length ≤ rY s w := Nat.le_add_right _ _
  have h := rawS_completeAtBK fs cert (rawSD fs fp hn (hRawS s w)[0]) (by omega) (by omega) hT 0 hpos
  rw [l3ArgsAt, pow_zero, pow_add (a := gen) (hPos iv s w fs fp 2)] at h
  exact h

end
end LeanVM.Guest.B1.Main
