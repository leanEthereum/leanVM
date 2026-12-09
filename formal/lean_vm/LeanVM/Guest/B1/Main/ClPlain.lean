/-
  LeanVM.Guest.B1.Main.ClPlain

  `main`'s claim lists read, but their token loads, only `main`'s claims buffers (`PlainOn`).
-/

module

public import LeanVM.Guest.B1.Main.PlainKids
public import LeanVM.Guest.B1.Main.MainGoalsK
import LeanVM.Guest.B1.Digest.ClaimPlain
import LeanVM.Guest.B1.Digest.ClaimOwnK
import LeanVM.Guest.B1.Main.MainGoalsF
import LeanVM.Guest.B1.Da.AtBase

/-!
# The claim lists' plain reads at `main`

`clPlainOn`: a claim list's trees of honest shape on `n` claims from `g^eP` read in `Lin` when its claims' cells are
in it. `clPlainX`, `clPlainS`: `main`'s leanXMSS and leanSPHINCS lists, their claims in `main`'s buffers.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {fp : ℕ} {iv : Digest256} {s : NodeStatement} {w : NodeWitness}

/-- **A claim list's trees of honest shape read in `Lin`**, its claims' cells there. -/
theorem clPlainOn {Lin : Layout} {eP n : ℕ} (hn : n < 2 ^ 23)
    (hRe : ∀ i < Digest.claimCells * n, RegionL Lin (eP + i)) {T : Reader → Tree → Prop}
    (hT : ∀ rd t, T rd t → clHonest n t) : PlainOn fs cert fn_idx% «claim_list_digest» Lin [gen ^ eP, gen ^ n] T :=
  fun rd t _ _ _ hv _ _ _ hTt => (Digest.cl_plain Digest.clKinds_guest hn hv (hT rd t hTt) hRe).plainIn

/-- **`main`'s leanXMSS claim list reads in `main`'s words.** -/
theorem clPlainX (hL : GuestLimits s w) {T : Reader → Tree → Prop}
    (hT : ∀ rd t, T rd t → clHonest s.claims.xmss.length t) :
    PlainOn fs cert fn_idx% «claim_list_digest» (hLmain fs fp iv s w)
      [(hm fs fp iv s w).a77, gen ^ (hm fs fp iv s w).nlx] T := by
  have hn : s.claims.xmss.length < 2 ^ 23 := by
    have := hL.planSlotsBelow2Pow23
    simp only [Coverage.planSlots] at this
    omega
  have e : (hOwn iv s w).getD 0 [] =
      s.claims.xmss.flatMap digestCells ++ (xPlan s w).duplicates.flatMap digestCells := by
    rw [← List.flatMap_append]; rfl
  have hl : (s.claims.xmss.flatMap digestCells).length = Digest.claimCells * s.claims.xmss.length :=
    mf_length_flatMap digestCells (fun _ => rfl) _
  exact clPlainOn (eP := mfB fs fp iv s w 0) hn (fun k hk => B1.Da.regionL_of_mem
    (List.mem_append_left _ (mf_mem fs fp iv s w (i := 0) (by omega))) (by rw [e, List.length_append]; omega)) hT

/-- **`main`'s leanSPHINCS claim list reads in `main`'s words.** -/
theorem clPlainS (hL : GuestLimits s w) {T : Reader → Tree → Prop}
    (hT : ∀ rd t, T rd t → clHonest s.claims.sphincs.length t) :
    PlainOn fs cert fn_idx% «claim_list_digest» (hLmain fs fp iv s w)
      [(hm fs fp iv s w).a80, gen ^ (hm fs fp iv s w).nls] T := by
  have hn : s.claims.sphincs.length < 2 ^ 23 := by
    have := hL.planSlotsBelow2Pow23
    simp only [Coverage.planSlots] at this
    omega
  have e : (hOwn iv s w).getD 1 [] =
      s.claims.sphincs.flatMap digestCells ++ (sPlan s w).duplicates.flatMap digestCells := by
    rw [← List.flatMap_append]; rfl
  have hl : (s.claims.sphincs.flatMap digestCells).length = Digest.claimCells * s.claims.sphincs.length :=
    mf_length_flatMap digestCells (fun _ => rfl) _
  exact clPlainOn (eP := mfB fs fp iv s w 1) hn (fun k hk => B1.Da.regionL_of_mem
    (List.mem_append_left _ (mf_mem fs fp iv s w (i := 1) (by omega))) (by rw [e, List.length_append]; omega)) hT

end
end LeanVM.Guest.B1.Main
