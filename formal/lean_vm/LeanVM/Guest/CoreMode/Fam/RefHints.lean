/-
  LeanVM.Guest.CoreMode.Fam.RefHints

  The guest's hints write their frame destinations off their function's frame kinds, on any advice with its hints
  (`hintFrames_guest`), the honest advice's included (`hintFrames_honest`).
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefExists
public import LeanVM.Guest.CoreMode.Fam.RefHintsK
import LeanVM.Guest.CoreMode.Fam.RefCode
import LeanVM.Guest.Mode.HintsData
import LeanVM.Guest.Mode.HintsCtx
import LeanVM.Guest.JumpTable
import all LeanVM.Guest.Data.Functions

/-!
# The hints' frame destinations

The executor's hints at a pc of function `j` are its advice's entries there (`Mode.ctx_hints`, `Mode.hintsAt_fns`),
the walk (`hints_walk`) placing function `j`'s advice at its entry and length with every hint off its kinds
(`hintOff_spec`). `__jump_tables` holds none, so the prologue's hints are none.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Guest LeanVM.Prover.Exec
open LeanVM.Prover.Exec (Hint BitsDest)

@[expose] public section

/-- **A run off the kinds**: each of its offsets. -/
theorem runOff_spec {T B a n : ℕ} (h : runOff T B a n = true) {k : ℕ} (hk : k < n) :
    kindsOf T B (a + k) = false := by
  simp only [runOff, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.add_eq] at h
  rcases h with h | ⟨h1, h2⟩
  · omega
  · have hb : Nat.testBit T (a + k) = false := by
      have e : Nat.testBit (Nat.land (Nat.shiftRight T a) (Nat.sub (Nat.pow 2 n) 1)) k = false := by
        rw [h2]; exact Nat.zero_testBit k
      have e2 : Nat.land (Nat.shiftRight T a) (Nat.sub (Nat.pow 2 n) 1) = (T >>> a) &&& (2 ^ n - 1) := rfl
      rw [e2, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one] at e
      simpa [hk] using e
    have hB : Nat.ble B (a + k) = false := by
      rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega
    rw [kindsOf, hB, bitK_eq, hb]
    rfl

theorem destOff_spec {T B off n : ℕ} {d : BitsDest} (h : destOff T B d off n = true) {x : ℕ}
    (hx : stackRun d off n x) : kindsOf T B x = false := by
  cases d with
  | stack base =>
    obtain ⟨k, hk, rfl⟩ := hx
    exact runOff_spec h hk
  | heap _ => exact hx.elim

/-- **A hint off the kinds writes no kinded frame offset.** -/
theorem hintOff_spec {T B : ℕ} {hh : Hint} (h : hintOff T B hh = true) {x : ℕ} (hx : FrameDest hh x) :
    kindsOf T B x = false := by
  cases hh with
  | alloc | allocDyn | allocArm | allocFrames | cellAddress | log2Ceil | inverse =>
    subst hx; simpa [hintOff] using h
  | witnessStack _ base len | fieldLimbs _ base len =>
    exact destOff_spec (d := .stack base) (off := 0) (by simpa [hintOff, destOff] using h) hx
  | bitDecompose _ bits nbits | bitDecomposeExp _ bits nbits => exact destOff_spec h hx
  | windowsExp _ dest pos _ _ count => exact destOff_spec h hx
  | digitDecomposeExp _ dst _ ndigits _ _ _ => exact destOff_spec h hx
  | _ => exact hx.elim

theorem entsOff_spec {T B : ℕ} : ∀ {l : List (ℕ × List Hint)}, entsOff T B l = true →
    ∀ e ∈ l, ∀ hh ∈ e.2, hintOff T B hh = true
  | [], _, _, he, _, _ => absurd he List.not_mem_nil
  | e :: l, h, e', he', hh, hm => by
    have h' : (ListK.allK e.2 (hintOff T B) && entsOff T B l) = true := h
    rw [Bool.and_eq_true, ListK.allK_eq, List.all_eq_true] at h'
    rcases List.mem_cons.mp he' with rfl | he'
    · exact h'.1 hh hm
    · exact entsOff_spec h'.2 e' he' hh hm

/-- **The walk, at each function.** -/
theorem hintsW_spec : ∀ (ds : List (ℕ × ℕ × List (ℕ × List Hint))) (fs : List CompiledFunction)
    (Ts Fs Xs : List ℕ), hintsW ds fs Ts Fs Xs = true → ∀ i (hi : i < ds.length), ∃ f, fs[i]? = some f ∧
      ds[i].1 = f.entryPc ∧ ds[i].2.1 = f.instructionCount ∧
      entsOff (Ts.getD i 0) (Fs.getD i 0 + Xs.getD i 0) ds[i].2.2 = true
  | [], _, _, _, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | d :: ds, fs, Ts, Fs, Xs, h, i, hi => by
    obtain ⟨f, fs, rfl, h⟩ := uncons_true h
    obtain ⟨T, Ts, rfl, h⟩ := uncons_true h
    obtain ⟨F, Fs, rfl, h⟩ := uncons_true h
    obtain ⟨X, Xs, rfl, h⟩ := uncons_true h
    have h' : (Nat.beq d.1 f.entryPc && Nat.beq d.2.1 f.instructionCount &&
        nseq (Nat.add F X) (fun B => entsOff T B d.2.2) && hintsW ds fs Ts Fs Xs) = true := h
    simp only [Bool.and_eq_true, Nat.beq_eq, nseq_eq, Nat.add_eq] at h'
    cases i with
    | zero => exact ⟨f, rfl, h'.1.1.1, h'.1.1.2, h'.1.2⟩
    | succ i =>
      simpa only [List.getElem?_cons_succ, List.getElem_cons_succ, List.getD_cons_succ] using
        hintsW_spec ds fs Ts Fs Xs h'.2 i (by simpa using hi)

/-- A hint at a pc is one of the entry's there. -/
theorem mem_hintsAt {l : List (ℕ × List Hint)} {x : ℕ} {hh : Hint} (h : hh ∈ Mode.hintsAt l x) :
    ∃ e ∈ l, hh ∈ e.2 := by
  unfold Mode.hintsAt at h
  split at h
  · rename_i p hp
    exact ⟨p, List.mem_of_find?_eq_some hp, h⟩
  · exact absurd h List.not_mem_nil

/-- **Each hint at a pc of function `j`** is off its kinds tables, and `j` is not `__jump_tables`. -/
theorem hints_fn {adv : Advice} {C : Ctx} (hC : Ctx.of guestProgram adv = .ok C) (ha : adv.hints = Data.adviceHints)
    {j : ℕ} (hj : j < nFns) {p : ℕ} (hp : p < (fnOf j).instructionCount) {hh : Hint}
    (hm : hh ∈ (C.hints[(fnOf j).entryPc + p]?).getD []) :
    hintOff (ckTj j) (ckFj j + ckXj j) hh = true ∧ j ≠ 0 := by
  have hl : j < Data.adviceFns.length := adviceFns_length ▸ hj
  obtain ⟨f, hf, he, hn, hok⟩ := hintsW_spec _ _ _ _ _ hints_walk j hl
  have hfj : f = fnOf j := by
    unfold fnOf
    rw [elem_getD, List.getD_eq_getElem?_getD, hf]
    rfl
  subst hfj
  by_cases hpc : (fnOf j).entryPc + p < 2 ^ guestProgram.logSize
  · rw [Mode.ctx_hints hC (ha ▸ Mode.adviceHints_incr) hpc, ha, Mode.adviceHints_eq,
      Mode.hintsAt_fns Mode.adviceFns_ok (List.getElem_mem hl) (by omega) (by omega)] at hm
    obtain ⟨e, hel, hhe⟩ := mem_hintsAt hm
    refine ⟨?_, ?_⟩
    · have := entsOff_spec hok e hel hh hhe
      unfold ckTj ckFj ckXj
      rwa [elem_getD, elem_getD, elem_getD]
    · rintro rfl
      have h0 := adviceFn0_nil
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hl] at h0
      simp only [Option.all_some, List.isEmpty_iff] at h0
      rw [h0] at hel
      exact absurd hel List.not_mem_nil
  · rw [Array.getElem?_eq_none (by rw [hints_size hC]; omega)] at hm
    exact absurd hm List.not_mem_nil

/-- **The guest's hints' frame destinations are off the frame kinds**, on any advice with the guest's hints. -/
theorem hintFrames_guest {adv : Advice} {C : Ctx} (hC : Ctx.of guestProgram adv = .ok C)
    (ha : adv.hints = Data.adviceHints) : HintFrames C := by
  have h0 : fnOf 0 = Data.f0 := rfl
  refine ⟨fun i hi hh hm _ _ => ?_, fun j _ hj p hp hh hm x hx => hintOff_spec (hints_fn hC ha hj hp hm).1 hx⟩
  have hm' : hh ∈ (C.hints[(fnOf 0).entryPc + i]?).getD [] := by rwa [h0, End.f0_entry, Nat.zero_add]
  exact absurd rfl (hints_fn hC ha (by decide) (by rwa [h0]) hm').2

/-- **`RefOpen.hintFrames`.** -/
theorem hintFrames_honest : ∀ iv s w C, Ctx.of guestProgram (honestAdvice iv s w) = .ok C → HintFrames C :=
  fun _ _ _ _ hC => hintFrames_guest hC rfl

end

end LeanVM.Guest.EndExec
