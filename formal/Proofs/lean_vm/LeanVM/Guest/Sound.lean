/-
  LeanVM.Guest.Sound

  B2's soundness for the deployed bytecode: every compiled function's contract from its checks,
  and `main`'s relation from a halting run of it.
-/

module

import LeanVM.Guest.SoundFacts
import LeanVM.Guest.ValRef
import LeanVM.Guest.Emit.All
import LeanVM.Guest.Emit.SoundGlue
import LeanVM.Guest.Data.ValNames.verify_sub
import LeanVM.Guest.Data.ValNames.main
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.Checked.Static
public import LeanVM.Guest.SoundBase

/-!
# B2 soundness

The contracts are checker K's over `glob`: function `j`'s entry, `Check.Pre glob L j` and
`Check.Post coreProgram glob L certOf (Check.EnteredAt glob L) j`, on the run from `(g^0, 1)`
(`FunSpecLtReached`): each callee's body holds at its frame, its calls located at frames entered
on that run (`Check.EnteredAt`).

* `b2_step`: a function's contract for runs shorter than `n + 1`, given every contract for runs
  shorter than `n` (its `Emit.RunSound`, from the verified emitter's checks,
  `Emit.runSound_all`). Each window after the first takes its memory bounds and semantic tuples from the statements before it, the
  function's cut obligations (`CutsKnown`, `cutsKnown_of`): none for a `Plain` function; in
  `verify_sub`, whose second window starts at its call of `verify_tables`, the
  bound of entry `0` of `dims_g` from `VsDimsKnown`, and whose third starts at its call of
  `check_opening_terminal`, those and the bounds of the `9` entries of `kappa_base` from
  `VsKnown`, over the exponent table its precondition carries; in the windowed Merkle walks,
  `WalkKnown`.
* `b2_mainL`: `main`'s relation from a halting run from its entry at `fp = 1`, the jump table
  written. Its second window starts after `exponent_tables`, whose return it knows to be the
  table (`ExpTablesSound`); its third at its call of the raw leanPCS loop, which it hands the
  window table (`MainTabsKnown`).

`VsDimsKnown`, `VsKnown`, `ExpTablesSound` and `MainTabsKnown` are statements about the core IR
alone (`coreProgram.Rel`), B1's to prove (`verify_sub`'s callees `verify_tables` and
`certify_placement`, `exponent_tables`, and `main`'s product `tabs`);
`WalkKnown` is stated at the certificates' cuts, B1's core IR facts on the walks read through
the certificates' cells. The theorems here take them as hypotheses.

Names are unique in `coreProgram` (`coreProgram_find_getElem`), and the jump table the checks
read is the one `__jump_tables` writes (`JumpTable.jt_of_jumpTables`). The certificates' facts
are `SoundFacts.lean`'s.
-/

namespace LeanVM.Guest.End

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Check
open LeanVM.Guest.Exec

@[expose] public section

/-! ## B1's obligations -/

/-- **`verify_sub`'s obligation** (B1's): on every memory image, over the exponent table at
`verify_sub`'s argument `4` (`g_squares`), its first `vsKbAt` statements, up to its call of
`check_opening_terminal`, put entry `c < 8` of `kappa_base` (the value `vsKb`) among the powers
`g^e`, `e < vsKbBound c`, which `check_opening_terminal` dispatches on. -/
def VsKbKnown : Prop :=
  ∀ {κ : ℕ} (L : MemoryImage κ), minLogMem ≤ κ → κ ≤ maxLogMem → ∀ σ : Val,
    B1.ExpTables L.read (σ (.n (val% «verify_sub» "g_squares"))) →
    Stmt.HoldsList (coreProgram.Rel L.read) L.read σ ((coreOf (fn_idx% «verify_sub»)).body.take vsKbAt) True (fun _ ↦ True) →
      ∀ c < 8, ∃ e < vsKbBound c, LoadHolds L.read (σ (.n vsKb)) c (ofK (addressOfIndex e))

/-- **`verify_sub`'s obligation at its dispatch to `open_stacked`** (B1's): over the window section
of the exponent table at its argument `4`, its first `vsTabsAt` statements, up to the dispatch, put
the window table at `tabs` (the value `vsTabs`), which `open_stacked` assumes (`tagTabs`). -/
def VsTabsKnown : Prop :=
  ∀ {κ : ℕ} (L : MemoryImage κ), minLogMem ≤ κ → κ ≤ maxLogMem → ∀ σ : Val,
    B1.ExpWinTab L.read (σ (.n (val% «verify_sub» "g_squares"))) →
    Stmt.HoldsList (coreProgram.Rel L.read) L.read σ ((coreOf (fn_idx% «verify_sub»)).body.take vsTabsAt) True (fun _ ↦ True) →
      B1.WinTabs L.read (σ (.n vsTabs))

/-- **`verify_sub`'s obligations**: `kappa_base`'s bounds and the window table. -/
def VsKnown : Prop := VsKbKnown ∧ VsTabsKnown

/-- **`verify_sub`'s obligation at its call of `verify_tables`** (B1's; REC-GUEST-IFACE 'tool:
dims_g known', 'verifysub#7'): on every memory image, its first `vsDimsAt` statements, up to its call
of `verify_tables`, put entry `0` of `dims_g` (the value `vsDims`, `g^logMem`) among the powers
`g^e`, `e < 34`, which `verify_tables` dispatches on. -/
def VsDimsKnown : Prop :=
  ∀ {κ : ℕ} (L : MemoryImage κ), minLogMem ≤ κ → κ ≤ maxLogMem → ∀ σ : Val,
    Stmt.HoldsList (coreProgram.Rel L.read) L.read σ ((coreOf (fn_idx% «verify_sub»)).body.take vsDimsAt) True (fun _ ↦ True) →
      ∃ e < 34, LoadHolds L.read (σ (.n vsDims)) 0 (ofK (addressOfIndex e))

/-- **`exponent_tables`' relation** (B1's): its returned pointer holds the exponent table and its
window section. -/
def ExpTablesSound : Prop :=
  ∀ (rd : Reader) (q : E), coreProgram.Rel rd fn_idx% «exponent_tables» [] [q] →
    B1.ExpTables rd q ∧ B1.ExpWinTab rd q

/-- **`main`'s obligation at its call of the raw leanPCS loop** (B1's): over the window section of
the exponent table at `g_squares`, its first `mainTabsAt` statements, up to the call, put the
window table at `tabs` (the value `mainTabs`), which the loop assumes (`tagTabs`) and the leanPCS
opening's functions pass down to `level_positions`. -/
def MainTabsKnown : Prop :=
  ∀ {κ : ℕ} (L : MemoryImage κ) (σ : Val),
    B1.ExpWinTab L.read (σ (.n (val% «main» "g_squares"))) →
    Stmt.HoldsList (coreProgram.Rel L.read) L.read σ ((coreOf 1).body.take mainTabsAt) True (fun _ ↦ True) →
      B1.WinTabs L.read (σ (.n mainTabs))

/-- **B1's obligations at function `j`'s cuts**: on every memory image, from the semantic tuples
and memory bounds of `j`'s entry and the statements before each cut `i > 0` of `j`'s certificate,
under its frame's valuation, the cut's memory bounds, conditional memory bounds and semantic
tuples. They are `VsKnown` for `verify_sub`, the walks' (`WalkKnown`) for the windowed Merkle
walks, and nothing (`known_of_plain`) for a function whose cuts hand nothing on. -/
def CutsKnown (j : ℕ) : Prop :=
  ∀ {κ : ℕ} (L : MemoryImage κ), minLogMem ≤ κ → κ ≤ maxLogMem → ∀ fp : K,
    MemPre L fp (certOf j).mem → SemHolds glob L fp (certOf j).sem →
    ∀ i ≤ (certOf j).cuts.length, 0 < i →
      Stmt.HoldsList (coreProgram.Rel L.read) L.read (valG L fp (certOf j))
        ((coreOf j).body.take ((certOf j).cutAt i).start) True (fun _ ↦ True) →
      MemKnown L fp ((certOf j).cutAt i).known ∧ MemIf L fp ((certOf j).cutAt i).knownIf ∧
        SemHolds glob L fp ((certOf j).cutAt i).sems

/-! ## `verify_sub`'s obligation -/

/-- A body's first `m` statements hold under any longer prefix of it. -/
theorem holdsList_take {κ : ℕ} {L : MemoryImage κ} {σ : Val} {body : List Stmt} {m n : ℕ} (hn : m ≤ n)
    (hl : Stmt.HoldsList (coreProgram.Rel L.read) L.read σ (body.take n) True (fun _ ↦ True)) :
    Stmt.HoldsList (coreProgram.Rel L.read) L.read σ (body.take m) True (fun _ ↦ True) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [List.take_add, holdsList_append] at hl
  exact holdsList_mono (fun _ _ _ h ↦ h) _ (fun _ ↦ trivial) (fun _ h ↦ h) hl

/-- `verify_sub`'s first `m` statements hold under any longer prefix of its body. -/
theorem vs_take {κ : ℕ} {L : MemoryImage κ} {σ : Val} {m n : ℕ} (hn : m ≤ n)
    (hl : Stmt.HoldsList (coreProgram.Rel L.read) L.read σ ((coreOf (fn_idx% «verify_sub»)).body.take n) True
      (fun _ ↦ True)) :
    Stmt.HoldsList (coreProgram.Rel L.read) L.read σ ((coreOf (fn_idx% «verify_sub»)).body.take m) True
      (fun _ ↦ True) :=
  holdsList_take hn hl

theorem known_vs (hvd : VsDimsKnown) (hvs : VsKnown) {κ : ℕ} {L : MemoryImage κ}
    (h16 : minLogMem ≤ κ) (h32 : κ ≤ maxLogMem) {fp : K}
    (hsem : SemHolds glob L fp (certOf (fn_idx% «verify_sub»)).sem) {i : ℕ}
    (hi : i ≤ (certOf (fn_idx% «verify_sub»)).cuts.length) (h0 : 0 < i)
    (hl : Stmt.HoldsList (coreProgram.Rel L.read) L.read (valG L fp (certOf (fn_idx% «verify_sub»)))
      ((coreOf (fn_idx% «verify_sub»)).body.take ((certOf (fn_idx% «verify_sub»)).cutAt i).start) True (fun _ ↦ True)) :
    MemKnown L fp ((certOf (fn_idx% «verify_sub»)).cutAt i).known ∧ MemIf L fp ((certOf (fn_idx% «verify_sub»)).cutAt i).knownIf ∧
      SemHolds glob L fp ((certOf (fn_idx% «verify_sub»)).cutAt i).sems := by
  have ht : B1.ExpTables L.read (valG L fp (certOf (fn_idx% «verify_sub»)) (.n (val% «verify_sub» "g_squares"))) ∧
      B1.ExpWinTab L.read (valG L fp (certOf (fn_idx% «verify_sub»)) (.n (val% «verify_sub» "g_squares"))) := by
    have := (semRel_exp _ _).mp (hsem (0, [6]) (by rw [vs_sem]; exact List.mem_singleton_self _))
    simp only [valG, vs_cells]
    exact this
  have hdims (n : ℕ) (hn : vsDimsAt ≤ n)
      (hl : Stmt.HoldsList (coreProgram.Rel L.read) L.read (valG L fp (certOf (fn_idx% «verify_sub»)))
        ((coreOf (fn_idx% «verify_sub»)).body.take n) True (fun _ ↦ True)) :
      MemKnown L fp (vsDimsKnown ((certOf (fn_idx% «verify_sub»)).locs.getD vsDims 0)) := by
    intro m hm
    rw [vsDimsKnown, List.mem_singleton] at hm
    subst hm
    exact hvd L h16 h32 _ (vs_take hn hl)
  have htabs (n : ℕ) (hn : vsTabsAt ≤ n)
      (hl : Stmt.HoldsList (coreProgram.Rel L.read) L.read (valG L fp (certOf (fn_idx% «verify_sub»)))
        ((coreOf (fn_idx% «verify_sub»)).body.take n) True (fun _ ↦ True)) :
      SemHolds glob L fp [(tagTabs, [(certOf (fn_idx% «verify_sub»)).locs.getD vsTabs 0])] := by
    intro t ht'
    simp only [List.mem_singleton] at ht'
    subst ht'
    rw [semRel_tabs]
    exact hvs.2 L h16 h32 _ ht.2 (vs_take hn hl)
  rw [vs_cuts] at hi
  obtain rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 := by omega
  · obtain ⟨hst, hkn, hki, hsm⟩ := vs_cut1
    rw [hkn, hki, hsm]
    rw [hst] at hl
    exact ⟨hdims vsDimsAt le_rfl hl, fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩
  · obtain ⟨hst, hkn, hki, hsm⟩ := vs_cutT
    rw [hkn, hki, hsm]
    rw [hst] at hl
    exact ⟨hdims vsTabsAt (by decide) hl, fun _ h ↦ by simp at h, htabs vsTabsAt le_rfl hl⟩
  · obtain ⟨hst, hkn, hki, hsm⟩ := vs_cut
    rw [hkn, hki, hsm]
    rw [hst] at hl
    refine ⟨fun m hm ↦ ?_, fun _ h ↦ by simp at h, htabs vsKbAt (by decide) hl⟩
    rcases List.mem_append.mp hm with hm | hm
    · exact hdims vsKbAt (by decide) hl m hm
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
    exact hvs.1 L h16 h32 _ ht.1 hl c (by have := List.mem_range.mp hc; omega)

/-! ## The walks' obligations -/

/-- **The walks' obligations** (`opening_queries*`, their loops and `opening_first`,
`level_queries`, `open_stacked`, the leanPCS opening's functions): the cut obligations (`CutsKnown`) of every function the
certificates hand something on at its cuts (`Checked.oblFns`) but `main` and `verify_sub`. Checker
K hands on there the window bounds of the Merkle walks (`knownIf`: a path's dispatch selector
`L[w·g^i]` below `g^64`, `w` the window pointer of a query's record, the query a range-checked
slot names) and the tuples at the calls (`sems`: the records' windows, `QWins`, keyed by the path
depth, which `open_stacked` gets from `level_positions`' decodes); they are proved from decided
checks of the certificates against the core IR (`WalkKnown.lean`'s `qw_cutsKnown`, `WalkOs.lean`'s
`os_cutsKnown`; `walkKnown_proved`). The leanPCS opening's functions, which pass the window table
from `main`'s raw loop down to `level_positions`, hand on what they assume (`pass_cutsKnown`). -/
def WalkKnown : Prop :=
  ∀ j ∈ Checked.oblFns, j ≠ 1 → j ≠ fn_idx% «verify_sub» → CutsKnown j

/-- **Every callee's cut obligations**: `verify_sub`'s from `VsDimsKnown` and `VsKnown`, the
walks' from `WalkKnown`, and nothing for the others (`Plain`, `Checked.all_plain`). -/
theorem cutsKnown_of (hvd : VsDimsKnown) (hvs : VsKnown) (hwalk : WalkKnown) {j : ℕ} (h2 : 2 ≤ j)
    (hj : j < nFns) : CutsKnown j := by
  intro κ L h16 h32 fp hmem hsem i hi h0 hl
  by_cases h19 : j = fn_idx% «verify_sub»
  · subst h19
    exact known_vs hvd hvs h16 h32 hsem hi h0 hl
  · by_cases ho : j ∈ Checked.oblFns
    · exact hwalk j ho (by omega) h19 L h16 h32 fp hmem hsem i hi h0 hl
    · exact known_of_plain (Checked.all_plain j (by omega) hj ho) hi h0

/-! ## `main`'s obligation -/

/-- `main`'s cuts: the exponent table from its call of `exponent_tables` (`ExpTablesSound`), and
at its call of the raw leanPCS loop the window table at `tabs` (`MainTabsKnown`). -/
theorem known_main (hexp : ExpTablesSound) (htabs : MainTabsKnown) {κ : ℕ} {L : MemoryImage κ} {fp : K}
    {i : ℕ} (hi : i ≤ (certOf 1).cuts.length)
    (h0 : 0 < i)
    (hl : Stmt.HoldsList (coreProgram.Rel L.read) L.read (valG L fp (certOf 1))
      ((coreOf 1).body.take ((certOf 1).cutAt i).start) True (fun _ ↦ True)) :
    MemKnown L fp ((certOf 1).cutAt i).known ∧ MemIf L fp ((certOf 1).cutAt i).knownIf ∧
      SemHolds glob L fp ((certOf 1).cutAt i).sems := by
  obtain ⟨hlen, ⟨hkn1, hki1, hsm1⟩, hkn2, hki2, hsm2⟩ := main_cut
  -- the exponent table, from the call before either cut
  have hE {n : ℕ} (hn : pos% «main» "g_squares" < n)
      (hl : Stmt.HoldsList (coreProgram.Rel L.read) L.read (valG L fp (certOf 1)) ((coreOf 1).body.take n) True
        (fun _ ↦ True)) :
      B1.ExpTables L.read (valG L fp (certOf 1) (.n (val% «main» "g_squares"))) ∧
        B1.ExpWinTab L.read (valG L fp (certOf 1) (.n (val% «main» "g_squares"))) := by
    rw [main_call hn, holdsList_append] at hl
    have hcall := ((holdsList_noRet _ main_exp_noRet _ _).mp hl).2
    simp only [Stmt.HoldsList, Stmt.Holds, List.map_cons, List.map_nil] at hcall
    exact hexp L.read _ hcall.1
  rw [hlen] at hi
  obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
  · rw [hkn1, hki1, hsm1]
    refine ⟨fun _ h ↦ by simp at h, fun _ h ↦ by simp at h, fun p hp ↦ ?_⟩
    simp only [List.mem_singleton] at hp
    subst hp
    exact (semRel_exp _ _).mpr (hE main_exp_lt hl)
  · rw [hkn2, hki2, hsm2]
    have hT := hE (lt_of_lt_of_le main_tabs_le.1 main_tabs_le.2) hl
    refine ⟨fun _ h ↦ by simp at h, fun _ h ↦ by simp at h, fun p hp ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact (semRel_exp _ _).mpr hT
    · rw [semRel_tabs]
      exact htabs L (valG L fp (certOf 1)) hT.2 (holdsList_take main_tabs_le.2 hl)

/-! ## The contracts -/

/-- **B2's step**: each contract for runs shorter than `n + 1`, given all of them for runs
shorter than `n`. -/
theorem b2_step (hcuts : ∀ j, 2 ≤ j → j < nFns → CutsKnown j) :
    ∀ {κ : ℕ} (L : MemoryImage κ), minLogMem ≤ κ → κ ≤ maxLogMem →
      ∀ n, (∀ j, FunSpecLtReached guestProgram L n (glob.sig j).entry (Check.Pre glob L j)
        (Check.Post coreProgram glob L certOf (EnteredAt glob L) j)) →
      ∀ i, FunSpecLtReached guestProgram L (n + 1) (glob.sig i).entry (Check.Pre glob L i)
        (Check.Post coreProgram glob L certOf (EnteredAt glob L) i) := by
  intro κ L h16 h32 n hlt j fp k hk hpre hsafe
  have hpre' := hpre
  obtain ⟨hgood, hjt, henv, hbnd, hmem, hsem⟩ := hpre
  have hj : 2 ≤ j ∧ j < nFns := by simpa [glob, good] using hgood
  obtain ⟨hfp1, hrun⟩ := Emit.runSound_all Emit.emit_sound j (by omega) hj.2
  have hj1 : (j == 1) = false := by rw [beq_eq_false_iff_ne]; omega
  have hfp : (certOf j).facts.fpOne = false := by rw [hfp1, hj1]
  obtain ⟨hbody, hpost, hret, hin, -⟩ := hrun L fp k coreProgram certOf (EnteredAt glob L)
    (coreOf_find (by omega) hj.2) (certOf_pows_ok j) (h32.trans (by decide))
    (fun h ↦ by rw [hfp] at h; cases h)
    (by rw [coreOf_id (by omega) hj.2])
    (fun i ↦ (hlt i).mono (by omega)) hjt henv hbnd hmem hsem
    (fun i hi h0 hl ↦ hcuts j hj.1 hj.2 L h16 h32 fp hmem hsem i hi h0
      (holdsList_mono (relL_le_rel _) _ id (fun _ h ↦ h) hl))
    hsafe
  obtain ⟨k', hk', r, hr, hs⟩ := hret hj1
  rw [coreOf_id (by omega) hj.2] at hbody
  exact ⟨k', hk', r, hr, ⟨hbody, ⟨hin, j, rfl, hpre', hsafe.2, rfl, rfl⟩, hpost⟩, hs⟩

/-- **B2 at `main`, located**: a halting run from `main`'s entry at `fp = 1`, the jump table
written and every contract holding for runs shorter than it, gives `main`'s body under its frame's
valuation, its calls located. -/
theorem b2_mainL (hexp : ExpTablesSound) (htabs : MainTabsKnown) :
    ∀ {κ : ℕ} (L : MemoryImage κ), minLogMem ≤ κ → κ ≤ maxLogMem →
      JumpTables L → ∀ k,
      (∀ j, FunSpecLtReached guestProgram L k (glob.sig j).entry (Check.Pre glob L j)
        (Check.Post coreProgram glob L certOf (EnteredAt glob L) j)) →
      SafeReached guestProgram L k ⟨addressOfIndex mainEntry, 1⟩ →
        Stmt.HoldsList (RL coreProgram L certOf (EnteredAt glob L)) L.read (valG L 1 (certOf 1)) (coreOf 1).body
          False (fun rs ↦ rs = []) := by
  intro κ L _ h32 hjtab k hlt hsafe
  obtain ⟨-, hrun⟩ := Emit.runSound_all Emit.emit_sound 1 le_rfl (by decide)
  obtain ⟨henv, hpre, hmem, hsem, hnret, hparams, hname⟩ := main_facts
  obtain ⟨-, -, -, -, -, hbody⟩ := hrun L 1 k coreProgram certOf (EnteredAt glob L)
    (coreOf_find le_rfl (by decide)) (certOf_pows_ok 1)
    (h32.trans (by decide)) (fun _ ↦ rfl)
    (by rw [coreOf_id le_rfl (by decide)]) hlt
    (jtHolds_of hjtab) (by rw [Facts.entryEnv, henv]; exact EnvHolds.nil)
    (by rw [hpre]; intro _ h; simp at h) (by rw [hmem]; intro _ h; simp at h)
    (by rw [hsem]; intro _ h; simp at h)
    (fun i hi h0 hl ↦ known_main hexp htabs hi h0 (holdsList_mono (relL_le_rel _) _ id (fun _ h ↦ h) hl))
    (by rw [fnOf_1]; exact hsafe)
  rw [hnret] at hbody
  exact hbody

end
end LeanVM.Guest.End
