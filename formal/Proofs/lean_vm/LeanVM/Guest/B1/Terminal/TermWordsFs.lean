/-
  LeanVM.Guest.B1.Terminal.TermWordsFs

  The terminal's callees' words at the frame sizes `Deployed.fs`, from the words certificates (and
  `rs_eq_run`'s by hand).
-/

module

public import LeanVM.Guest.Memory.GuestWords
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.Eq.RsPlaced
public import LeanVM.Guest.B1.Selectors.InterfaceP
import LeanVM.Guest.LitRef

/-!
# The terminal's words at `Deployed.fs`

The hypotheses of `check_opening_terminal_completeAtBWE`, `rst_completeAtB` and `rsw_completeAtB` at
`Deployed.fs`:

* `eqc_totalLe_fs`: `eq_prefix_chain` within `eqcWords` (its certificate);
* `l15_totalLeOn_fs`, `l6_totalLeOn_fs`: `check_opening_terminal_loop0`, `rs_eq_run_loop0` within
  `19`, `rsLoopWords` words per iteration (their certificates) and their runs' one phantom frame
  (`fs_l15`, `fs_l6`);
* `rsRows_totalLe_fs`: each `rs_eq_rows__L{r}`, `r < 8`, within `1489` words (their certificates);
* `l14_totalLeOn_fs`: `ring_switch_target_loop0` from `1` (to its constant end `g^8`) within `3204`
  (`8 · 356 + 356`);
* `cs_fs_le`: each `column_selector__L{κ}`, `κ < 32`, within `157` words, its frame
  at most `157` (its certificate is its frame);
* `rs_bound_fs`: `rs_eq_run` on `c ≤ 34` coordinates within `rsWords`, as `RsBound`, what
  `rsw_completeAtB` takes.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Core LeanVM.Guest
open LeanVM.Guest.B1.Main (MemL RegionL)

@[expose] public section

/-! ## The frame sizes -/

/-- `Deployed.fs` by core index. -/
theorem fsB_idx {j : ℕ} {f : FnId} (h : (coreProgram[j]?).map Fn.id = some f) :
    Deployed.fs f = wfsJ j := by
  rcases hj : coreProgram[j]? with _ | fn
  · rw [hj] at h; cases h
  · rw [hj] at h
    obtain ⟨hlt, hfn⟩ := List.getElem?_eq_some_iff.mp hj
    simp only [Option.map_some, Option.some.injEq] at h
    rw [← h, ← hfn]
    exact wfs_eq hlt

theorem fs_rs : Deployed.fs fn_idx% «rs_eq_run» = 58 := by
  rw [fsB_idx (j := idx% «rs_eq_run») (by decide +kernel)]; decide +kernel

theorem fs_l6 : Deployed.fs fn_idx% «rs_eq_run_loop0» = 28 := by
  rw [fsB_idx (j := idx% «rs_eq_run_loop0») (by decide +kernel)]; decide +kernel

theorem fs_l15 : Deployed.fs fn_idx% «check_opening_terminal_loop0» = 19 := by
  rw [fsB_idx (j := idx% «check_opening_terminal_loop0») (by decide +kernel)]; decide +kernel

theorem fs_l14 : Deployed.fs fn_idx% «ring_switch_target_loop0» = 356 := by
  rw [fsB_idx (j := idx% «ring_switch_target_loop0») (by decide +kernel)]; decide +kernel

/-! ## The callees' words -/

/-- `eq_prefix_chain`'s words, its certificate's. -/
def eqcWords : ℕ := 186

/-- `rs_eq_run_loop0`'s words per iteration, its certificate's. -/
def rsLoopWords : ℕ := 1645

/-- `rs_eq_run`'s words on at most `34` coordinates (`RsBound`): its frame (`fs_rs`), its loop's
phantom frame (`fs_l6`) and four iterations, a remainder's rows (`rsRows_totalLe_fs`) and its chain
(`64 · 6`). -/
def rsWords : ℕ := 58 + (28 + 4 * rsLoopWords) + 1489 + 384

/-- `eq_prefix_chain` within `eqcWords` words. -/
theorem eqc_totalLe_fs : TotalLe coreProgram Deployed.fs fn_idx% «eq_prefix_chain» fun _ => lit% eqcWords :=
  fs_totalLe (by rw [wcertOf_of_idx (j := idx% «eq_prefix_chain») (by decide +kernel)]; rfl :
    wcertOf fn_idx% «eq_prefix_chain» = .stat [] ⟨lit% eqcWords, []⟩ [])

/-- A loop helper ending at its argument `1`, `K` words per iteration by its certificate: its run
from a start below its end within `K` per unit of its end's exponent and its one phantom frame,
`Deployed.fs f`. -/
theorem loopTotalLeOn_fs {f : FnId} {K : ℕ} {ks : List (V × ℕ)}
    (hcf : wcertOf f = .loop none [] ⟨K, []⟩ ks) :
    TotalLeOn coreProgram Deployed.fs f LoopPre fun a => logG (a.getD 1 0) * K + Deployed.fs f := by
  intro rd t args rets hn ⟨a, e, ha, he, hae, heo⟩ hv hb
  have := fs_total_le_of_loop hcf hn hv hb ha he hae heo (fun _ h => (List.not_mem_nil h).elim)
  show _ ≤ logG (args.getD 1 0) * K + Deployed.fs f
  rw [he, logG_spec heo]
  simp only [Aff.eval, List.map_nil, List.sum_nil, add_zero] at this
  have h2 : (e - a) * K ≤ e * K := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  omega

/-- `check_opening_terminal_loop0` within `19` words per iteration (its certificate) and its run's
phantom frame, `19`. -/
theorem l15_totalLeOn_fs :
    TotalLeOn coreProgram Deployed.fs fn_idx% «check_opening_terminal_loop0» LoopPre
      fun a => logG (a.getD 1 0) * 19 + Deployed.fs fn_idx% «check_opening_terminal_loop0» :=
  loopTotalLeOn_fs (by rw [wcertOf_of_idx (j := idx% «check_opening_terminal_loop0») (by decide +kernel)]; rfl :
    wcertOf fn_idx% «check_opening_terminal_loop0» = .loop none [] ⟨19, []⟩ [])

/-- `rs_eq_run_loop0` within `rsLoopWords` words per iteration and its run's phantom frame. -/
theorem l6_totalLeOn_fs :
    TotalLeOn coreProgram Deployed.fs fn_idx% «rs_eq_run_loop0» LoopPre
      fun a => logG (a.getD 1 0) * lit% rsLoopWords + Deployed.fs fn_idx% «rs_eq_run_loop0» :=
  loopTotalLeOn_fs (by rw [wcertOf_of_idx (j := idx% «rs_eq_run_loop0») (by decide +kernel)]; rfl :
    wcertOf fn_idx% «rs_eq_run_loop0» = .loop none [] ⟨lit% rsLoopWords, []⟩ [])

/-- `ring_switch_target_loop0` from `1` (to its constant end `g^8`) within `3204` words (`8 · 356`
and its run's phantom frame, `356`). -/
theorem l14_totalLeOn_fs :
    TotalLeOn coreProgram Deployed.fs fn_idx% «ring_switch_target_loop0» (fun a => a.getD 0 0 = 1) fun _
        => 3204 := by
  intro rd t args rets hn ha hv hb
  have := fs_total_le_of_loop (by rw [wcertOf_of_idx (j := idx% «ring_switch_target_loop0»)
                                    (by decide +kernel)]; rfl :
      wcertOf fn_idx% «ring_switch_target_loop0» = .loop (some 8) [] ⟨356,
          []⟩ []) hn hv hb (a := 0) (e := 8)
    (by rw [ha]; simp [Parameters.addressOfIndex]) rfl (by decide) (by decide)
    (fun _ h => (List.not_mem_nil h).elim)
  rw [fs_l14] at this
  show t.total Deployed.fs ≤ 3204
  simp only [Aff.eval, List.map_nil, List.sum_nil, add_zero] at this
  omega

/-- A constant words certificate within `B`. -/
def certLe (B : ℕ) : Cert → Bool
  | .stat [] ⟨b, []⟩ _ => decide (b ≤ B)
  | _ => false

theorem certLe_spec {B : ℕ} {c : Cert} (h : certLe B c = true) :
    ∃ b ks, c = .stat [] ⟨b, []⟩ ks ∧ b ≤ B := by
  unfold certLe at h
  split at h
  · exact ⟨_, _, rfl, of_decide_eq_true h⟩
  · cases h

/-- The column selectors: core functions `idx% «column_selector__L0» + κ`, constant words
certificates within `157`, frames within `157`. -/
theorem cs_ok : (List.range 32).all (fun κ =>
    decide ((coreProgram[idx% «column_selector__L0» + κ]?).map Fn.id = some (Tables.lName columnSelectorS κ)) &&
      certLe 157 (Data.wcertJ (idx% «column_selector__L0» + κ)) &&
      decide (wfsJ (idx% «column_selector__L0» + κ) ≤ 157)) = true := by
  decide +kernel

theorem cs_facts {κ : ℕ} (hκ : κ < 32) :
    (coreProgram[idx% «column_selector__L0» + κ]?).map Fn.id = some (Tables.lName columnSelectorS κ) ∧
      certLe 157 (Data.wcertJ (idx% «column_selector__L0» + κ)) = true ∧
      wfsJ (idx% «column_selector__L0» + κ) ≤ 157 := by
  have h := List.all_eq_true.mp cs_ok κ (List.mem_range.mpr hκ)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- **Each `column_selector__L{κ}`'s frame at most `157` words.** -/
theorem cs_fs_le : ∀ κ < 32, Deployed.fs (Tables.lName columnSelectorS κ) ≤ 157 := by
  intro κ hκ
  obtain ⟨hname, -, hF⟩ := cs_facts hκ
  rw [fsB_idx hname]
  exact hF

/-- The rows' specializations: core functions `idx% «rs_eq_rows__L0» + r`, constant words certificates within
`1489`. -/
theorem rsRows_ok : (List.range 8).all (fun r =>
    decide ((coreProgram[idx% «rs_eq_rows__L0» + r]?).map Fn.id = some (rsEqRowsNames.getD r 0)) &&
      certLe 1489 (Data.wcertJ (idx% «rs_eq_rows__L0» + r))) = true := by
  decide +kernel

/-- **Each `rs_eq_rows__L{r}`, `r < 8`, within `1489` words.** -/
theorem rsRows_totalLe_fs : ∀ r < 8,
    TotalLe coreProgram Deployed.fs (rsEqRowsNames.getD r 0) fun _ => 1489 := by
  intro r hr rd t args rets hn hv hb
  have h := List.all_eq_true.mp rsRows_ok r (List.mem_range.mpr hr)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨b, ks, hcb, hbB⟩ := certLe_spec h.2
  exact (fs_totalLe ((wcertOf_of_idx h.1).trans hcb) rd t args rets hn hv hb).trans hbB

/-- **`rs_eq_run`'s callees' words at `Deployed.fs`, its own on at most `34` coordinates within
`rsWords`** (`RsBound`). -/
theorem rs_bound_fs : RsBound Deployed.fs lit% rsWords :=
  ⟨Deployed.fs_tailKey_le, lit% rsLoopWords, 1489, l6_totalLeOn_fs, rsRows_totalLe_fs,
    by have := fs_rs; have := fs_l6; omega⟩

end
end LeanVM.Guest.B1.VerifySub
