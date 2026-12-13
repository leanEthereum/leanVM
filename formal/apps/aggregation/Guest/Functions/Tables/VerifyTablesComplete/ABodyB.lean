/-
  Guest.Functions.Tables.VerifyTablesComplete.ABodyB

  `verify_tables`' body on its honest valuation, on a memory holding its words: every statement
  holds, its loads read its words, it returns the honest words, its calls take the honest data.
-/

module

public import Guest.Functions.Tables.VerifyTablesComplete.ABDefs
import Guest.Functions.Tables.VerifyTablesComplete.ABW
import Guest.Functions.Tables.VerifyTablesComplete.ABL
import Guest.Data.ValNames.verify_tables

/-!
# The body on a memory holding its words

`vt_bodyHon`: on a memory holding `verify_tables`' words (`VtMem`), every statement of the body holds at
the oracle's valuation (`vtAB_bus`, `vtAB_zsetup`, `vtAB_window`, `vtAB_tail`), its dispatches take an arm,
it returns `retsF`, its allocations have the honest sizes, its loads read the caller's buffers, the frame
runs, the own buffers or the returned runs (`vtAB_loads`), and its five last calls take the callees' honest
data. `vtPre_length`: the body's statements before its `ret`.
-/

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Guest.Functions.Main (MemL RegionL)
open LeanVM.Guest.Functions.VerifySub (ptr loopOut)
open Common.Parameters
open Common

@[expose] public section

/-- `verify_tables`' statements before its `ret`: `5742`. -/
theorem vtPre_length : vtPre.length = 5742 := by
  rw [← vtTab_flatten, List.length_flatten, List.map_map,
    show List.length ∘ List.flatten = fun g : List (List Stmt) ↦ g.flatten.length from rfl, vtTabLensG_eq]
  rfl

/-- **`verify_tables`' body on a memory holding its words.** -/
theorem vt_bodyHon {H : VtHonest} (h : H.Ok) (hs : VtShape H) (_hμ : H.μ < 32) (hn : H.n < 31) (B : VtBases)
    (cert : FnId → V → ℕ) (fs : FnId → ℕ) {S₀ : KeccakState} (hS₀ : capOf S₀ = capOf H.S) (fp : ℕ)
    (fps : List ℕ) (hfl : 124 ≤ fps.length) {rd : Reader} (M : VtMem H B cert fs S₀ fp fps rd) :
    (∀ s ∈ vtPre, VSH (coreProgram.Rel rd) rd (vtσ rd (vtWo H B cert fs fp fps) (H.args B)) s) ∧
      (∀ s ∈ vtPre, DispOk (vtσ rd (vtWo H B cert fs fp fps) (H.args B)) s) ∧
      vtRets.map (vtσ rd (vtWo H B cert fs fp fps) (H.args B)) = H.retsF B cert fp ∧
      (vtPre.filterMap Main.Stmt.allocSz).map
        (fun x => x.2.elim id fun s => logG (vtσ rd (vtWo H B cert fs fp fps) (H.args B) s)) = H.sizes ∧
      (∀ q ∈ vtPre.filterMap Stmt.loadS, ∃ i,
        (vtσ rd (vtWo H B cert fs fp fps) (H.args B) q.1).limb 0 * addressOfIndex q.2 = addressOfIndex i ∧
        (RegionL (H.linLAt B S₀) i ∨ RegionL (vtLret cert H.S' fp ++ vtLfr cert (H.bcR 1).1.state H.Sz fp) i ∨
          RegionL (bufL (fp + fs fn_idx% «verify_tables») H.sizes (H.ownF B cert fs fp fps)) i ∨
          RegionL (H.outsL B cert fs fps) i)) ∧
      VtTailArgs H B cert fs fp fps (vtσ rd (vtWo H B cert fs fp fps) (H.args B)) := by
  have hl : (H.args B).length = 18 := rfl
  obtain ⟨hZ, z0, -⟩ := vtAB_zsetup h hs hn hS₀ M
  obtain ⟨hF, -, -⟩ := vtAB_window h hs hn hS₀ M
  obtain ⟨hT, -, -, -⟩ := vtAB_tail h hs hn hS₀ M
  have hV : ∀ s ∈ vtPre, VSH (coreProgram.Rel rd) rd (vtσ rd (vtWo H B cert fs fp fps) (H.args B)) s := by
    have hall := forall_slice_join (a := 0) (l1 := 2312) (l2 := 74 + (3328 + 28)) (vtAB_bus h hs hS₀ M)
      (forall_slice_join (a := 2312) (l1 := 74) (l2 := 3328 + 28) hZ
        (forall_slice_join (a := 2386) (l1 := 3328) (l2 := 28) hF hT))
    intro s hs'
    apply hall
    rw [List.drop_zero, List.take_of_length_le (by rw [vtPre_length])]
    exact hs'
  obtain ⟨e53, e54, e59, e69⟩ := vtAB_zPtrs (H := H) (B := B) (cert := cert) (fs := fs) (fp := fp) (fps := fps)
    (rd := rd)
  have p12 : vtσ rd (vtWo H B cert fs fp fps) (H.args B) (.n 12) = ptr B.chi := vtAB_param (by norm_num)
  have p15 : vtσ rd (vtWo H B cert fs fp fps) (H.args B) (.n 15) = ptr B.sq * gen ^ winTabAt :=
    vtAB_param (by norm_num)
  have c2360 : vtσ rd (vtWo H B cert fs fp fps) (H.args B) (.n 2360) = 1 :=
    (vt_constAt hl 2374 (by decide +kernel)).trans word_one
  have c2362 : vtσ rd (vtWo H B cert fs fp fps) (H.args B) (.n 2362) = 1 :=
    (vt_constAt hl 2376 (by decide +kernel)).trans word_one
  refine ⟨hV, fun s hs' ↦ dispOk_of_vsh (hV s hs') (vtPre_dispSmall hs'), vtAB_rets h hs hn hS₀ M,
    vtAB_sizes hs M, vtAB_loads h hs hn hS₀ M, vtAB_tailArgs h hs hS₀ hfl M, ?_, ?_, ?_⟩
  · rw [vt_addAt hl 2375 (d := .n 2361) (x := .n 2360) (y := .n 2277) (by decide +kernel), c2360, z0]
  · rw [c2362, z0, e53, p15, e59, e54]
    rfl
  · rw [e69, p12, e59, vtAB_z1Ptr hs M, z0]
    rfl

end
end LeanVM.Guest.Functions.Tables
