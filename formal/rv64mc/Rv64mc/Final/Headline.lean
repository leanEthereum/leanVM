/-
  Rv64mc.Final.Headline

  **The end theorems for the image**, in one place. `image` is `Rv64mc/Gen/Image.lean`'s, read by
  `Rv64mc/ImageOfElf.lean` from `out/gen.elf` when that module is built; `scripts/regen.sh --check` checks that ELF
  against the sha256 `image.sha256` records, and no Lean fact ties them. `headline`: every code word of the image is an
  instruction the machine runs (`AllDecode`), and `SafeVerdict`, `BoolVerdict` and `CompleteVerdict`
  (`EndStatement.lean`) hold of it, with no hypothesis. Each also holds for every input bound up to `2^24` words, the
  bound a parameter (`safeVerdictW_image`, `boolVerdictW_image`, `completeVerdictW_image`).

  What the verdicts give on a run of the statement's machine: `step` is a function and stops at every `ECALL`, so a
  halting run is the only run (`Halts.unique`); on an input under the bound every run that stops, stops at the halting
  `ECALL` (`SafeVerdict.stops_at_halt`, the open `TrapFree` for those inputs); on a well-formed input the exit code is
  `0` or `1` (`BoolVerdict.bool`).

  ## Main results

  * `Halts.unique`, `SafeVerdict.stops_at_halt`, `SafeVerdict.haltsSafely`, `SafeVerdict.sound_below`,
    `BoolVerdict.safeVerdict`, `BoolVerdict.bool`
  * `headline`: `AllDecode`, `SafeVerdict`, `BoolVerdict`, `CompleteVerdict` and `HaltsSafely` of `image`, and
    `Sound image` for every input of fewer than `maxInputWords` words
-/

import Rv64mc.Final.Image
import Rv64mc.Final.Bool
import Rv64mc.Final.Complete

namespace Rv64mc

open RiscvZkvm.Rv64

theorem steps_add (a b : Nat) (s : MachineState) : steps (a + b) s = (steps a s).bind (steps b) := by
  induction a generalizing s with
  | zero => simp [steps]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [steps]
    cases step s with
    | none => rfl
    | some s' => exact ih s'

/-- A stopped machine takes no step. -/
theorem steps_stuck {t : MachineState} (h : step t = none) (k : Nat) : steps (k + 1) t = none := by
  simp [steps, h]

/-- The machine stops at every `ECALL`. -/
theorem step_ecall {t : MachineState} (h : t.code t.pc = some .ECALL) : step t = none := by
  simp [step, h]

/-- A run that stops at `n` steps has no run of more. -/
theorem steps_after_stop {s t : MachineState} {n k : Nat} (h : steps n s = some t) (hs : step t = none)
    (hk : n < k) : steps k s = none := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hk
  rw [Nat.add_assoc, steps_add, h, Option.bind_some, steps_stuck hs]

/-- Two runs from `s` that stop are the same run. -/
theorem steps_stop_unique {s t t' : MachineState} {n n' : Nat} (h : steps n s = some t) (hs : step t = none)
    (h' : steps n' s = some t') (hs' : step t' = none) : n = n' ∧ t = t' := by
  rcases Nat.lt_trichotomy n n' with hlt | rfl | hgt
  · rw [steps_after_stop h hs hlt] at h'
    cases h'
  · exact ⟨rfl, Option.some.inj (h.symm.trans h')⟩
  · rw [steps_after_stop h' hs' hgt] at h
    cases h

/-- **`Halts` is deterministic**: the number of steps and the verdict. -/
theorem Halts.unique {s : MachineState} {n n' : Nat} {v v' : Word} (h : Halts s n v) (h' : Halts s n' v') :
    n = n' ∧ v = v' := by
  obtain ⟨t, ht, hc, -, hv⟩ := h
  obtain ⟨t', ht', hc', -, hv'⟩ := h'
  obtain ⟨rfl, rfl⟩ := steps_stop_unique ht (step_ecall hc) ht' (step_ecall hc')
  exact ⟨rfl, hv.symm.trans hv'⟩

/-- **`TrapFree`, for the inputs `SafeVerdict` covers**: every run of the loaded image that stops, stops at the
    halting `ECALL`. -/
theorem SafeVerdict.stops_at_halt {img : Image} (h : SafeVerdict img) {words : List Word} {s t : MachineState}
    {n : Nat} (hw : words.length < maxInputWords) (hl : Loaded img words s) (hn : steps n s = some t)
    (hs : step t = none) : t.code t.pc = some .ECALL ∧ t.getReg .x5 = 0 := by
  obtain ⟨n₀, v, ⟨t₀, h₀, hc, h5, -⟩, -⟩ := h words s hw hl
  obtain ⟨-, rfl⟩ := steps_stop_unique hn hs h₀ (step_ecall hc)
  exact ⟨hc, h5⟩

theorem BoolVerdict.safeVerdict {img : Image} (h : BoolVerdict img) : SafeVerdict img := by
  intro words s hlen hl
  obtain ⟨n, v, hh, hv, hacc⟩ := h words s hlen hl
  exact ⟨n, v, hh, by rcases hv with hv | hv | ⟨hv, -⟩ <;> simp [hv], hacc⟩

/-- `SafeVerdict` gives `HaltsSafely`: its first half. -/
theorem SafeVerdict.haltsSafely {img : Image} (h : SafeVerdict img) : HaltsSafely img := fun words s hw hl =>
  let ⟨n, v, hh, hv, _⟩ := h words s hw hl
  ⟨n, v, hh, hv⟩

/-- `SafeVerdict` gives `Sound` for every input of fewer than `maxInputWords` words: the halting run is the only one
    (`Halts.unique`), so a run that halts with `a0 = 0` is the one whose verdict `SafeVerdict` reads. -/
theorem SafeVerdict.sound_below {img : Image} (h : SafeVerdict img) {words : List Word} {s : MachineState}
    {n : Nat} (hw : words.length < maxInputWords) (hl : Loaded img words s) (h0 : Halts s n 0) :
    ∃ bytecode publicInput proof, decodeInput words = some (bytecode, publicInput, proof) ∧
      verify bytecode publicInput proof = true := by
  obtain ⟨n', v, hh, -, hacc⟩ := h words s hw hl
  obtain ⟨-, rfl⟩ := Halts.unique h0 hh
  exact hacc rfl

/-- On a well-formed input of fewer than `maxInputWords` words, the run ends with `a0` equal to `0` or `1`, and it
    is the only run that ends at the halting `ECALL`. -/
theorem BoolVerdict.bool {img : Image} (h : BoolVerdict img) {words : List Word} {s : MachineState}
    (hlen : words.length < maxInputWords) (hl : Loaded img words s) (hdec : decodeInput words ≠ none) :
    ∃ n v, Halts s n v ∧ (v = 0 ∨ v = 1) ∧ ∀ n' v', Halts s n' v' → n' = n ∧ v' = v := by
  obtain ⟨n, v, hh, hv, -⟩ := h words s hlen hl
  refine ⟨n, v, hh, ?_, fun n' v' h' => ?_⟩
  · rcases hv with hv | hv | ⟨-, hd⟩
    exacts [.inl hv, .inr hv, absurd hd hdec]
  · obtain ⟨rfl, rfl⟩ := Halts.unique hh h'
    exact ⟨rfl, rfl⟩

/-- **The headline**: every code word of the image decodes to an instruction the machine runs, and the image's
    verdicts are safe, boolean on well-formed inputs, and complete on programs' bytecodes, for every input of fewer
    than `maxInputWords` words; every such run ends at a verdict (`HaltsSafely`), and accepting is sound (`Sound`'s
    body, at those inputs). No hypothesis. -/
theorem headline : AllDecode image ∧ SafeVerdict image ∧ BoolVerdict image ∧ CompleteVerdict image ∧
    HaltsSafely image ∧ ∀ words s n, words.length < maxInputWords → Loaded image words s → Halts s n 0 →
      ∃ bytecode publicInput proof, decodeInput words = some (bytecode, publicInput, proof) ∧
        verify bytecode publicInput proof = true :=
  ⟨Gen.allDecode, Final.safeVerdict_image, Final.boolVerdict_image, Final.completeVerdict_image,
    Final.safeVerdict_image.haltsSafely, fun _ _ _ hw hl h0 => Final.safeVerdict_image.sound_below hw hl h0⟩

end Rv64mc

/-- info: 'Rv64mc.headline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.headline
