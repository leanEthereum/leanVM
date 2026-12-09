/-
  LeanVM.Guest.B1.VerifySub.H.KidsB

  `verify_sub`'s plain callees and `verify_bus_gkr`, placed within their bounds, on an honest
  child's words.
-/

module

public import LeanVM.Guest.B1.VerifySub.H.Kids
public import LeanVM.Guest.B1.VerifySub.BoundsB
public import LeanVM.Guest.Budget.Bounded
import LeanVM.Guest.B1.Bits.GPower
import LeanVM.Guest.B1.Fwd.PureIn
public import LeanVM.Guest.B1.Gkr.VbgWords
public import LeanVM.Guest.B1.Gkr.VbgPlaced
public import LeanVM.Guest.Data.NameStrings

/-!
# The plain callees, bounded

`winTabs_vsExp`: the caller's exponent tables (`vsExpLin`) hold the window table.
`g_power_of_word` (`vs_gpw_completeAtB`); on an honest child's segments, `verify_bus_gkr`
(`vbg_kidB`, from `Tables.verify_bus_gkr_completeAtTB`, within `vbgMax`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Guest.Memory

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

theorem winTabs_vsExp {rd : Reader} {sqE : ℕ} (h : Main.MemL rd (vsExpLin sqE)) :
    WinTabs rd (ptr sqE * gen ^ winTabAt) := by
  have hr : ∀ o < 3052, LoadHolds rd (ptr sqE) o (expTabWord o) := by
    intro o ho
    have := h _ List.mem_cons_self o (by rw [length_expTabAllWords]; exact ho)
    simpa [expTabAllWords] using this
  have hw := ((expTabAll_iff rd _).2 hr).2.1
  exact fun n hn ↦ (loadHolds_mul_gen_pow rd _ _ _ _).2 (hw n hn)

theorem vs_gpw_pure : coreProgram.PureIn [fn_idx% «g_power_of_word»] :=
  Tables.pureIn_of_pureInB (by decide +kernel)

/-- **`g_power_of_word`, placed, within its words.** -/
theorem vs_gpw_completeAtB (κ : ℕ) (Lin : Main.Layout) {n : ℕ} (hn : n < 2 ^ 6) {Bg : ℕ}
    (hg : TotalLe coreProgram fs fn_idx% «g_power_of_word» fun _ ↦ Bg) :
    CompleteAtB fs cert κ fn_idx% «g_power_of_word» Lin [eOfNat n] (Returns [gen ^ n]) Bg :=
  completeAt_of_rel_pureB (B := fun _ ↦ Bg) vs_gpw_pure (List.mem_singleton_self _)
    (fun rd _ ↦ (g_power_of_word_holds rd [eOfNat n] [gen ^ n]).2
      (show ∃ m < 2 ^ 6, eOfNat n = eOfNat m ∧ [gen ^ n] = [gen ^ m] from ⟨n, hn, rfl, rfl⟩)) κ hg

theorem le_busGrindMax {d : ℕ} (hd : d < 14) : fs (busGrindName d) ≤ busGrindMax fs :=
  le_lmax (List.mem_map.2 ⟨d, List.mem_range.2 hd, rfl⟩)

namespace ChildSegs

variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)

/-- **`verify_bus_gkr` on an honest child, within `vbgMax`**: from the bus challenges' end, its
pending queue empty, at a depth `1 ≤ d ≤ 32`, any tokens. -/
theorem vbg_kidB {κ : ℕ} (hκ : 6 ≤ κ) (W : VsWordsOs fs) (bs : List ℕ) (sqE : ℕ) (tk : ℕ → E)
    (hs3 : S.s3.pend = []) (hd1 : 1 ≤ S.d) (hd : S.d ≤ 32) :
    CompleteAtDTB fs cert κ fn_idx% «verify_bus_gkr» [(cG bs, S.xsG), (vb bs 5, S.rG.2.1)]
      [tk 1, ptr (cG bs), gen ^ S.d, ptr (vb bs 5), ptr sqE * gen ^ winTabAt, ptr (vb bs 1)]
      (Tables.VbgOut (tk 2) (ptr (cG bs) * gen ^ S.xsG.length) S.rG.2.2) (Tables.vbgHonest S.d)
      (Tables.vbgMax fs W.vbg) := by
  have hrun : RunsTo (Tables.gkrPhase S.d) ⟨S.s3.state, []⟩ S.xsG S.rG S.s4 := by
    have e : S.s3 = ⟨S.s3.state, []⟩ := by cases h : S.s3; simp_all
    rw [← e]; exact S.runG
  exact (Tables.verify_bus_gkr_completeAtTB hd1 hd hκ hrun (tk 1) (ptr sqE * gen ^ winTabAt)
    (ptr (vb bs 1)) (cG bs) (vb bs 5) (fun _ ↦ tk 2) (fun _ ↦ 0) W.vbg.hL W.vbg.h8).mono
    (Tables.vbgBound_le_vbgMax W.vbg (by have : guest_const% COUNT_BITS = 33 := rfl; omega)) fun _ h ↦ h

end ChildSegs

end
end LeanVM.Guest.B1.VerifySub
