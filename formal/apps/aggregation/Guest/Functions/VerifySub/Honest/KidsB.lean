/-
  Guest.Functions.VerifySub.Honest.KidsB

  `verify_sub`'s callees but the tables, the Keccak reduction, the opening and the terminal,
  placed within their bounds, on an honest child's words.
-/

module

public import Guest.Functions.VerifySub.Honest.Runs
public import Guest.Functions.VerifySub.BoundsB
public import Guest.Functions.Bits.GrindPlaced
public import Guest.Functions.Bits.BusGrindPlaced
public import Guest.Functions.FiatShamir.SqueezePlaced
public import Guest.Functions.FiatShamir.MessagePlaced
public import Guest.Functions.FiatShamir.SqueezePoint
public import Guest.Functions.FiatShamir.MessageComplete
public import Guest.Functions.Bits.Log2PlacedAll
public import Guest.Functions.Gkr.VbgWordsC
public import Guest.Functions.Ring.CompleteB
public import Guest.CompletenessBounds.Bounded
public import Guest.Functions.Bits.GPower
public import Guest.Functions.ForwardEval.PureIn
public import Guest.Data.NameStrings

/-!
# The plain callees, bounded

`winTabs_vsExp`: the caller's exponent tables (`vsExpLin`) hold the window table. The callees,
each `CompleteAtB` within its `vsBsWith` entry: `g_power_of_word` (`vs_gpw_completeAtB`), a
`bus_grind_check` arm,
`squeeze_point_from` (`spf_kidB`), `opening_message__L1_L1` (`om_kidB`); on an honest child's
segments, `verify_bus_gkr` (`vbg_kidB`).
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Common Common.Parameters Common.Transcript
open LeanVM.Node LeanVM.Guest.Memory

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **The exponent tables hold the window table.** -/
theorem winTabs_vsExp {rd : Reader} {sqE : ℕ} (h : Main.MemL rd (vsExpLin sqE)) :
    WinTabs rd (ptr sqE * gen ^ winTabAt) := by
  have hr : ∀ o < 2284, LoadHolds rd (ptr sqE) o (expTabWord o) := by
    intro o ho
    have := h _ List.mem_cons_self o (by rw [length_expTabAllWords]; exact ho)
    simpa [expTabAllWords] using this
  have hw := ((expTabAll_iff rd _).2 hr).2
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

/-- **`squeeze_point_from__L{n}`** from a permutation's challenge and capacity. -/
theorem spf_kidB {n : ℕ} (hn : n ∈ spfDeployed) (κ : ℕ) {B : ℕ}
    (hT : TotalLe coreProgram fs (spfName n) fun _ ↦ B) (S0 : KeccakState) (b : ℕ) :
    CompleteAtB fs cert κ (spfName n)
      [(b, challengeOf S0 :: ((⟨capOf S0, []⟩ : Fs).squeezeN (n - 1)).1)]
      (capOf S0 ++ [challengeOf S0, ptr b])
      (Returns ((⟨capOf S0, []⟩ : Fs).squeezeN (n - 1)).2.cap) B :=
  squeeze_point_from_completeB_of hn κ hT _ _ _ fun _ _ hL ↦ ⟨hL (b, _) List.mem_cons_self, rfl⟩

/-- **`opening_message__L1_L1`**: one value, then the nonce, at the cursor `b + 11`; the value
stored at `o`. -/
theorem om_kidB (κ : ℕ) {B : ℕ} (hT : TotalLe coreProgram fs fn_idx% «opening_message__L1_L1» fun _ ↦ B)
    (cap : List E) (hcap : cap.length = 5) (v nn : E) (b o : ℕ) :
    CompleteAtB fs cert κ fn_idx% «opening_message__L1_L1» [(b + 11, [v, nn]), (o, [v])]
      (cap ++ [ptr b * gen ^ 11, ptr o])
      (Returns ([cellsOfState (omState cap [v] (some nn)) false 0,
        cellsOfState (omState cap [v] (some nn)) false 1] ++ capOf (omState cap [v] (some nn)) ++
        [ptr b * gen ^ 11 * gen ^ 2])) B := by
  match cap, hcap with
  | [f0, f1, f2, f3, f4], _ =>
  refine completeRelB_of_leaf (om_leafSpecOk (1, 1) (by simp [omDeployed]))
    (opening_message_holds (1, 1) (by simp [omDeployed])) (fun _ _ _ h ↦ h.2.2.2)
    (om_pin 1 1 [v, nn]) κ hT _ _ _ fun rd _ hL ↦ ?_
  have hc : ReadsAt rd (ptr b * gen ^ 11) [v, nn] := by
    rw [ofK_gpow_mul_gen]; exact hL (_, _) List.mem_cons_self
  have ho : ReadsAt rd (ptr o) [v] := hL (_, _) (List.mem_cons_of_mem _ List.mem_cons_self)
  have hc1 : ReadsAt rd (ptr b * gen ^ 11) [v] := fun k hk ↦ by
    obtain rfl : k = 0 := by simpa using hk
    exact hc 0 (by simp)
  exact ⟨rfl, hc, ho, [v], rfl, hc1, ho, nn, fun _ ↦ hc 1 (by simp), rfl⟩

namespace ChildSegs

variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)

/-- **`verify_bus_gkr` on an honest child, within `vbgMax`.** -/
theorem vbg_kidB (hbl : bytecode.length = 2 ^ 23) {κ : ℕ} (hκ : 6 ≤ κ) (W : VsWordsOs fs)
    (bs : List ℕ) (sqE : ℕ) :
    CompleteAtB fs cert κ fn_idx% «verify_bus_gkr» [(cG bs, S.xsG), (vb bs 5, S.rG.2.1)]
      (S.s3.cap ++ [ptr (cG bs), gen ^ S.d, ptr (vb bs 5), ptr sqE * gen ^ winTabAt,
        ptr (vb bs 1)])
      (Tables.VbgOut S.s4.cap (ptr (cG bs) * gen ^ S.xsG.length) S.rG.2.2)
      (Tables.vbgMax fs W.vbg) := by
  have hd := S.d_bounds hbl
  obtain ⟨h3, h4, -⟩ := S.gkr_inv hbl
  have hrun : RunsTo (Tables.gkrPhase S.d) ⟨S.s3.cap, []⟩ S.xsG S.rG ⟨S.s4.cap, []⟩ := by
    rw [← h3, ← h4]; exact S.runG
  have hc : ∃ sp, (⟨S.s3.cap, []⟩ : Fs).Carries sp := by rw [← h3]; exact S.c3
  exact Tables.verify_bus_gkr_completeAtW (by omega) (by omega) hκ hrun hc
    (ptr sqE * gen ^ winTabAt) (ptr (vb bs 1)) (cG bs) (vb bs 5) W.vbg

end ChildSegs

end
end LeanVM.Guest.Functions.VerifySub
