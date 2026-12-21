/-
  LeanVM.Guest.B1.Tables.VtC.ABodyB

  `verify_tables`' body on its honest valuation, on a memory holding its words: every statement
  holds, its loads read its words, it returns the honest words, its calls take the honest data.
-/

module

public import LeanVM.Guest.B1.Tables.VtC.ABDefs
import LeanVM.Guest.B1.Tables.VtC.ABW
import LeanVM.Guest.B1.Tables.VtC.ABL
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_tables»

/-!
# The body on a memory holding its words

`vt_bodyHon`: on a memory holding `verify_tables`' words (`VtMem`), every statement of the body holds at
the oracle's valuation (`vtAB_bus`, `vtAB_zsetup`, `vtAB_window`, `vtAB_tail`), its dispatches take an arm,
it returns `retsF`, its allocations have the honest sizes, its loads read the caller's buffers, the frame
runs, the own buffers or the returned runs (`vtAB_loads`), and its five last calls take the callees' honest
data. `vtPre_length`: the body's statements before its `ret`.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr loopOut)

@[expose] public section

/-- `verify_tables`' statements before its `ret`. -/
theorem vtPre_length : vtPre.length = pos% «verify_tables» "ret" := by
  rw [← vtTab_flatten, List.length_flatten, List.map_map,
    show List.length ∘ List.flatten = fun g : List (List Stmt) ↦ g.flatten.length from rfl, vtTabLensG_eq]
  rfl

/-- **`verify_tables`' body on a memory holding its words.** -/
theorem vt_bodyHon {H : VtHonest} (h : H.Ok) (hs : VtShape H) (_hμ : H.μ < 32) (hn : H.n < 31) (B : VtBases)
    (cert : FnId → V → ℕ) (fs : FnId → ℕ) {S₀ : KeccakState} (hS₀ : capOf S₀ = capOf H.S) (fp : ℕ)
    (fps : List ℕ) (hfl : 125 ≤ fps.length) {rd : Reader} (M : VtMem H B cert fs S₀ fp fps rd) :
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
  have hl : (H.args B).length = 17 := rfl
  obtain ⟨hZ, z0, -⟩ := vtAB_zsetup h hs hn hS₀ M
  obtain ⟨hF, -, -⟩ := vtAB_window h hs hn hS₀ M
  obtain ⟨hT, -, -, -⟩ := vtAB_tail h hs hn hS₀ M
  have hV : ∀ s ∈ vtPre, VSH (coreProgram.Rel rd) rd (vtσ rd (vtWo H B cert fs fp fps) (H.args B)) s := by
    have hall := forall_slice_join (a := 0) (l1 := pos% «verify_tables» "g_zc_n") (l2 := span% «verify_tables» "g_zc_n" "ret") (vtAB_bus h hs hS₀ M)
      (forall_slice_join (a := pos% «verify_tables» "g_zc_n") (l1 := span% «verify_tables» "g_zc_n" "x@10") (l2 := span% «verify_tables» "x@10" "ret") hZ
        (forall_slice_join (a := pos% «verify_tables» "x@10") (l1 := span% «verify_tables» "x@10" "nxt[0]@54") (l2 := span% «verify_tables» "nxt[0]@54" "ret") hF hT))
    intro s hs'
    apply hall
    rw [List.drop_zero, List.take_of_length_le (by rw [vtPre_length])]
    exact hs'
  obtain ⟨e53, e54, e59, e69⟩ := vtAB_zPtrs (H := H) (B := B) (cert := cert) (fs := fs) (fp := fp) (fps := fps)
    (rd := rd)
  have p12 : vtσ rd (vtWo H B cert fs fp fps) (H.args B) (.n (val% «verify_tables» "chi")) = ptr B.chi := vtAB_param (by norm_num)
  have cOne0 : vtσ rd (vtWo H B cert fs fp fps) (H.args B) (.n (val% «verify_tables» "s66#0")) = 1 :=
    (vt_constAt hl (pos% «verify_tables» "s66#0") (by decide +kernel)).trans word_one
  have cOne2 : vtσ rd (vtWo H B cert fs fp fps) (H.args B) (.n (val% «verify_tables» "s66#2")) = 1 :=
    (vt_constAt hl (pos% «verify_tables» "s66#2") (by decide +kernel)).trans word_one
  refine ⟨hV, fun s hs' ↦ dispOk_of_vsh (hV s hs') (vtPre_dispSmall hs'), vtAB_rets h hs hn hS₀ M,
    vtAB_sizes hs M, vtAB_loads h hs hn hS₀ M, vtAB_tailArgs h hs hS₀ hfl M, ?_, ?_, ?_⟩
  · rw [vt_addAt hl (pos% «verify_tables» "s66#1") (d := .n (val% «verify_tables» "s66#1")) (x := .n (val% «verify_tables» "s66#0")) (y := .n (val% «verify_tables» "g_zc_n")) (by decide +kernel), cOne0, z0]
  · rw [cOne2, z0, e53, e59, e54]
    rfl
  · rw [e69, p12, e59, vtAB_z1Ptr hs M, z0]
    rfl

end
end LeanVM.Guest.B1.Tables
