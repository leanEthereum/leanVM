/-
  LeanVM.Guest.B1.Main.MainGoalsClTB

  `main`'s two claim lists' digests on its honest run, by trees of honest shape, within bounds
  before the memory (`clB` of the lists' lengths), by `claim_list_digest_completeAtTB`.
-/

module

public import LeanVM.Guest.B1.Main.MainGoalsClT
public import LeanVM.Guest.B1.Digest.ClaimListAtTB
public import LeanVM.Guest.AcceptableChild
public import LeanVM.Guest.Data.NameStrings

open EthLib.Cryptography.Hash.Keccak (Lanes4)

/-!
# `main`'s claim lists, within bounds

`MainGoalClXTB … SB SK`, `MainGoalClSTB`: the leanXMSS and leanSPHINCS lists' digests complete by
trees of shape `clHonest` (`CompleteAtDTB`), within `clB fs SB SK` of the declared lists' lengths.
`mainGoalClXTB`, `mainGoalClSTB`.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Guest.B1.Digest
open LeanVM.Guest.B1 (CompleteAtDT CompleteAtDTB Returns)
open LeanVM.Guest.Hints (claimCells)
open LeanVM.Guest.Budget (NodeHonest)

@[expose] public section

variable (fs : FnId → ℕ) (cert : FnId → V → ℕ) (fp : ℕ) (seed : Lanes4) (s : NodeStatement)
  (w : NodeWitness)

/-- **The leanXMSS list's digest**, within `clB` of its declared length. -/
def MainGoalClXTB (SB SK : FnId → ℕ) : Prop :=
  CompleteAtDTB fs cert 23 fn_idx% «claim_list_digest» (hLmain fs fp seed s w)
    [(hm fs fp seed s w).a77, gen ^ (hm fs fp seed s w).nlx]
    (Returns (digestCells (hm fs fp seed s w).xd)) (clHonest (hm fs fp seed s w).nlx)
    (clB fs SB SK (hm fs fp seed s w).nlx)

/-- **The leanSPHINCS list's digest**, within `clB` of its declared length. -/
def MainGoalClSTB (SB SK : FnId → ℕ) : Prop :=
  CompleteAtDTB fs cert 23 fn_idx% «claim_list_digest» (hLmain fs fp seed s w)
    [(hm fs fp seed s w).a80, gen ^ (hm fs fp seed s w).nls]
    (Returns (digestCells (hm fs fp seed s w).sd)) (clHonest (hm fs fp seed s w).nls)
    (clB fs SB SK (hm fs fp seed s w).nls)

/-- **`claim_list_digest` on the leanXMSS table's declared claims, by a tree of honest shape, within
`clB`.** -/
theorem mainGoalClXTB (hL : GuestLimits s w) {SB SK : FnId → ℕ}
    (hLS : TotalLe coreProgram fs fn_idx% «list_split» (fun _ => SB fn_idx% «list_split»))
    (hL15 : TotalLeOn coreProgram fs fn_idx% «claim_list_chain_loop0» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «claim_list_chain_loop0» + fs
          fn_idx% «claim_list_chain_loop0»))
    (hL16 : TotalLeOn coreProgram fs fn_idx% «claim_list_chain_loop1» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «claim_list_chain_loop1» + fs
          fn_idx% «claim_list_chain_loop1»))
    (hCL : TotalLe coreProgram fs fn_idx% «claim_list_tail» (fun _ => SB fn_idx% «claim_list_tail»)) :
    MainGoalClXTB fs cert fp seed s w SB SK := by
  have hn : s.claims.xmss.length < 2 ^ 23 := by
    have := hL.planSlotsBelow2Pow23
    simp only [Coverage.planSlots] at this
    omega
  have e : (hOwn seed s w).getD 0 [] =
      s.claims.xmss.flatMap (fun c => claimCells (xmssRoot c) (xmssParam c) c.2) ++
        (xPlan s w).duplicates.flatMap (fun c => claimCells (xmssRoot c) (xmssParam c) c.2) := by
    rw [← List.flatMap_append]; rfl
  have hl := mf_length_flatMap (fun c : LeanXmssClaim => claimCells (xmssRoot c) (xmssParam c) c.2)
    (fun c => mf_claimCells_length (xmssRoot c) (xmssParam c) c.2) s.claims.xmss
  have key := claim_list_digest_completeAtTB fs cert (Lin := hLmain fs fp seed s w)
    (eP := mfB fs fp seed s w 0) hn hl
    (fun rd h => by
      have h1 := mf_reads fs fp seed s w h (i := 0) (by omega)
      rw [e] at h1
      exact (readsAt_append'.mp h1).1)
    hLS hL15 hL16 hCL
  have ha : (hm fs fp seed s w).a77 = gen ^ mfB fs fp seed s w 0 := rfl
  have hn' : (hm fs fp seed s w).nlx = s.claims.xmss.length := rfl
  have hd : (hm fs fp seed s w).xd = claimListDigest xmssPublicKeyBytes s.claims.xmss := rfl
  unfold MainGoalClXTB clHonest
  rw [ha, hn', hd, mf_xmss_digest]
  exact key.lowMono (by norm_num)

/-- **`claim_list_digest` on the leanSPHINCS table's declared claims, by a tree of honest shape,
within `clB`.** -/
theorem mainGoalClSTB (hL : GuestLimits s w) {SB SK : FnId → ℕ}
    (hLS : TotalLe coreProgram fs fn_idx% «list_split» (fun _ => SB fn_idx% «list_split»))
    (hL15 : TotalLeOn coreProgram fs fn_idx% «claim_list_chain_loop0» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «claim_list_chain_loop0» + fs
          fn_idx% «claim_list_chain_loop0»))
    (hL16 : TotalLeOn coreProgram fs fn_idx% «claim_list_chain_loop1» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «claim_list_chain_loop1» + fs
          fn_idx% «claim_list_chain_loop1»))
    (hCL : TotalLe coreProgram fs fn_idx% «claim_list_tail» (fun _ => SB fn_idx% «claim_list_tail»)) :
    MainGoalClSTB fs cert fp seed s w SB SK := by
  have hn : s.claims.sphincs.length < 2 ^ 23 := by
    have := hL.planSlotsBelow2Pow23
    simp only [Coverage.planSlots] at this
    omega
  have e : (hOwn seed s w).getD 1 [] =
      s.claims.sphincs.flatMap (fun c => claimCells (sphincsSeed c) (sphincsRoot c) c.2) ++
        (sPlan s w).duplicates.flatMap (fun c => claimCells (sphincsSeed c) (sphincsRoot c) c.2) := by
    rw [← List.flatMap_append]; rfl
  have hl := mf_length_flatMap (fun c : LeanSphincsClaim => claimCells (sphincsSeed c) (sphincsRoot c) c.2)
    (fun c => mf_claimCells_length (sphincsSeed c) (sphincsRoot c) c.2) s.claims.sphincs
  have key := claim_list_digest_completeAtTB fs cert (Lin := hLmain fs fp seed s w)
    (eP := mfB fs fp seed s w 1) hn hl
    (fun rd h => by
      have h1 := mf_reads fs fp seed s w h (i := 1) (by omega)
      rw [e] at h1
      exact (readsAt_append'.mp h1).1)
    hLS hL15 hL16 hCL
  have ha : (hm fs fp seed s w).a80 = gen ^ mfB fs fp seed s w 1 := rfl
  have hn' : (hm fs fp seed s w).nls = s.claims.sphincs.length := rfl
  have hd : (hm fs fp seed s w).sd = claimListDigest sphincsPublicKeyBytes s.claims.sphincs := rfl
  unfold MainGoalClSTB clHonest
  rw [ha, hn', hd, mf_sphincs_digest]
  exact key.lowMono (by norm_num)

end
end LeanVM.Guest.B1.Main
