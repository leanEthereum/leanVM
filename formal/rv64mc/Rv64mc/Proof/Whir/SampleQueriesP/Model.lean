/-
  Rv64mc.Proof.Whir.SampleQueriesP.Model

  The Model's `sample_queries` (`Model.sampleQueriesRust`) unfolded the way the code runs it: the block length's
  check (`run_none`, `run_eq`), the outer loop's exit and step (`loop_stop`, `loop_step`), the inner loop's
  (`qc_stop`, `qc_step`), and the chunk's 128-bit shift as the code computes it on two 64-bit limbs (`shr128`,
  `shifts`, `chunk_lo`, `chunk_hi`).

  ## Main results

  * `run_none`, `run_eq`, `loop_stop`, `loop_step`, `qc_stop`, `qc_step`, `shr128`, `shifts`, `chunk_lo`, `chunk_hi`
-/

import Rv64mc.Model.Whir

namespace Rv64mc.Proof.Whir.SampleQueriesP

open LeanVM.Parameters

theorem run_none {bl : BitVec 64} {c : Nat} {t : Model.TState} (h : Model.log2StrictRust bl = none) :
    (Model.sampleQueriesRust bl c).run t = none := by
  simp [Model.sampleQueriesRust, StateT.run, bind, StateT.bind, Model.TM.ofOption, Model.TM.fail, h]

theorem run_eq {bl : BitVec 64} {c d : Nat} {t : Model.TState} (h : Model.log2StrictRust bl = some d) :
    (Model.sampleQueriesRust bl c).run t = (Model.sampleQueriesLoop bl d c c []).run t := by
  simp [Model.sampleQueriesRust, StateT.run, bind, StateT.bind, Model.TM.ofOption, h, pure, StateT.pure]

theorem loop_stop {bl : BitVec 64} {d c F : Nat} {r : List (BitVec 64)} {t : Model.TState} (h : c ≤ r.length) :
    (Model.sampleQueriesLoop bl d c F r).run t = some (r, t) := by
  cases F <;> simp [Model.sampleQueriesLoop, StateT.run, pure, StateT.pure, Nat.not_lt.2 h]

theorem loop_step {bl : BitVec 64} {d c F : Nat} {r : List (BitVec 64)} {t : Model.TState} (h : r.length < c) :
    (Model.sampleQueriesLoop bl d c (F + 1) r).run t =
      (Model.sampleQueriesLoop bl d c F (Model.queryChunks (Model.sampleWord t.sponge.sample.1) bl d c c 0 r)).run
        { t with sponge := t.sponge.sample.2 } := by
  simp [Model.sampleQueriesLoop, StateT.run, bind, StateT.bind, Model.TM.sample, h]

theorem qc_stop {w : BitVec 128} {bl : BitVec 64} {d c G sh : Nat} {r : List (BitVec 64)}
    (h : ¬ (sh + d ≤ 128 ∧ r.length < c)) : Model.queryChunks w bl d c G sh r = r := by
  cases G <;> simp [Model.queryChunks, h]

theorem qc_step {w : BitVec 128} {bl : BitVec 64} {d c G sh : Nat} {r : List (BitVec 64)}
    (h : sh + d ≤ 128 ∧ r.length < c) :
    Model.queryChunks w bl d c (G + 1) sh r =
      Model.queryChunks w bl d c G (sh + d) (r ++ [(w >>> (sh % 128)).setWidth 64 &&& (bl - 1#64)]) := by
  simp [Model.queryChunks, h]

/-- **A 128-bit word's 64 bits from `s`**, from its two limbs: below `64`, the low limb's high bits and the high
    limb's low bits (shifted by `1` then `63 - s`, so that `s = 0` shifts it out); from `64`, the high limb's. -/
theorem shr128 (c0 c1 : BitVec 64) (s : Nat) (hs : s < 128) :
    ((c0.setWidth 128 ||| c1.setWidth 128 <<< 64) >>> s).setWidth 64 =
      if s < 64 then (c0 >>> s) ||| ((c1 <<< 1) <<< (63 - s)) else c1 >>> (s - 64) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  split
  all_goals
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  · by_cases h : s + i < 64
    · by_cases h2 : i < 63 - s
      · simp [h, h2, hi, show s + i < 128 by omega]
      · simp [h, h2, hi, show s + i < 128 by omega, show i - (63 - s) < 1 by omega]
    · rw [BitVec.getLsbD_of_ge c0 (s + i) (by omega), show i - (63 - s) - 1 = s + i - 64 by omega]
      simp [h, hi, show s + i < 128 by omega, show ¬ i < 63 - s by omega, show ¬ i - (63 - s) < 1 by omega,
        show i - (63 - s) < 64 by omega, show s + i - 64 < 128 by omega]
  · rw [BitVec.getLsbD_of_ge c0 (s + i) (by omega), show s - 64 + i = s + i - 64 by omega]
    by_cases h : s + i < 128
    · simp [h, hi, show ¬ s + i < 64 by omega, show s + i - 64 < 128 by omega]
    · rw [BitVec.getLsbD_of_ge c1 (s + i - 64) (by omega)]
      simp [h]

/-- The code's shift amounts and its test for the low limb, for every shift up to `128`. -/
theorem shifts : ∀ s : Fin 129,
    ((((BitVec.ofNat 64 s.val &&& 127#64) + 18446744073709551552#64).slt 0#64 = true) ↔ s.val % 128 < 64) ∧
      (s.val % 128 < 64 → (BitVec.ofNat 64 s.val &&& 63#64).toNat = s.val % 128 ∧
        ((BitVec.ofNat 64 s.val &&& 127#64 ^^^ 18446744073709551615#64) &&& 63#64).toNat = 63 - s.val % 128) ∧
      (64 ≤ s.val % 128 → (BitVec.ofNat 64 s.val &&& 127#64 &&& 63#64).toNat = s.val % 128 - 64) := by
  decide

/-- **The chunk the code pushes from the low limb** (shift below `64` modulo `128`) is the Model's. -/
theorem chunk_lo {c0 c1 bl : BitVec 64} {sh : Nat} (hs : sh ≤ 128)
    (h : ((BitVec.ofNat 64 sh &&& 127#64) + 18446744073709551552#64).slt 0#64 = true) :
    bl + 18446744073709551615#64 &&& (c0 >>> (BitVec.ofNat 64 sh &&& 63#64).toNat |||
      c1 <<< 1 <<< ((BitVec.ofNat 64 sh &&& 127#64 ^^^ 18446744073709551615#64) &&& 63#64).toNat) =
    ((c0.setWidth 128 ||| c1.setWidth 128 <<< 64) >>> (sh % 128)).setWidth 64 &&& (bl - 1#64) := by
  obtain ⟨h1, h2, -⟩ := shifts ⟨sh, by omega⟩
  have hl := h1.1 h
  obtain ⟨e1, e2⟩ := h2 hl
  rw [shr128 c0 c1 (sh % 128) (by omega), ite_eq_left_of_eq_true _ _ (eq_true hl), e1, e2, BitVec.and_comm,
    show bl + 18446744073709551615#64 = bl - 1#64 by bv_omega]

/-- **The chunk the code pushes from the high limb** (shift `64` or more modulo `128`) is the Model's. -/
theorem chunk_hi {c0 c1 bl : BitVec 64} {sh : Nat} (hs : sh ≤ 128)
    (h : ((BitVec.ofNat 64 sh &&& 127#64) + 18446744073709551552#64).slt 0#64 = false) :
    bl + 18446744073709551615#64 &&& c1 >>> (BitVec.ofNat 64 sh &&& 127#64 &&& 63#64).toNat =
    ((c0.setWidth 128 ||| c1.setWidth 128 <<< 64) >>> (sh % 128)).setWidth 64 &&& (bl - 1#64) := by
  obtain ⟨h1, -, h3⟩ := shifts ⟨sh, by omega⟩
  have hl : ¬ sh % 128 < 64 := fun h' => Bool.false_ne_true (h.symm.trans (h1.2 h'))
  rw [shr128 c0 c1 (sh % 128) (by omega), ite_eq_right_of_eq_false _ _ (eq_false hl), h3 (show 64 ≤ sh % 128 by omega),
    BitVec.and_comm,
    show bl + 18446744073709551615#64 = bl - 1#64 by bv_omega]

end Rv64mc.Proof.Whir.SampleQueriesP
