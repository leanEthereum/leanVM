/-
  Rv64mc.Final.HeadlineW

  The end theorems of the hybrid route (`campaign/scope-mainspec.md` 2.4), over `main`'s windowed contract
  `MainSpecW` in place of `MainSpec`, beside `Final/End.lean` and `Final/Headline.lean`, concluding the same
  statements. `rv64_sound_w`: `AllDecode image ∧ Sound image`, its other hypotheses discharged as `rv64_sound`'s and,
  for `Windows` at `stackTop`, as `rv64_halts_with`'s (`Final/EndT.lean`). `rv64_safeVerdict_w`: `SafeVerdict image`
  from `MainSpecW` alone, since `HaltsSafely image` holds with no hypothesis (`rv64_haltsSafely_image`).
  `rv64_boolVerdict_w`: `BoolVerdict image` from `MainSpecW` and `MainSpecB`. `MainSpec` implies `MainSpecW`
  (`MainSpec.mainSpecW`), so these are no weaker than `rv64_sound`, `rv64_safeVerdict`, `rv64_boolVerdict`.

  ## Main results

  * `rv64_sound_w`, `rv64_safeVerdict_w`, `rv64_boolVerdict_w`
-/

import Rv64mc.Final.StartW
import Rv64mc.Final.Headline
import Rv64mc.Final.HaltsSafelyImage

namespace Rv64mc

open RiscvZkvm.Rv64 MachineChecked.RiscV.Lift Tools.ToLean

/-- **The image is sound, and every code word is an instruction the machine runs**, if `main` keeps its windowed
    contract. -/
theorem rv64_sound_w (hmain : MainSpecW env (liftProg Gen.fns) Gen.Start.link.main.idx need) :
    AllDecode image ∧ Sound image := by
  refine ⟨allDecode_of_all all_decode_check, ?_⟩
  have hw := wordsIn_of_check words_in_check
  obtain ⟨fn, hg⟩ : ∃ fn, Gen.fns[0]? = some fn := by
    have := Gen.Start.tmpl_eq
    simp only [liftProg, List.getElem?_map, Option.map_eq_some_iff] at this
    obtain ⟨fn, h, -⟩ := this
    exact ⟨fn, h⟩
  have hl := layout_facts
  exact sound_of_main_w (fns := Gen.fns) (env := env) (need := need) (by rw [fns_eq]; exact progOk_of_wordsIn hw)
    (by rw [fns_eq]; exact fnsIn_of_wordsIn hw) hg Gen.Start.tmpl_eq (by simpa using entry_check) Gen.Start.wf
    (fun _ h p hp _ => h p hp) (by simpa [env] using next_check) hl.2.2.2
    (by simp only [env, need]; omega) env_windows (fun _ h => code_between h) hmain

/-- **The headline** from `main`'s windowed contract alone. -/
theorem rv64_safeVerdict_w (hmain : MainSpecW env (liftProg Gen.fns) Gen.Start.link.main.idx need) :
    SafeVerdict image :=
  safeVerdict_of (rv64_sound_w hmain).2 rv64_haltsSafely_image

/-- **The targeted headline** from `main`'s windowed contract and its total contract with abort only on malformed
    input. -/
theorem rv64_boolVerdict_w (hmain : MainSpecW env (liftProg Gen.fns) Gen.Start.link.main.idx need)
    (hmainB : MainSpecB env (liftProg Gen.fns) Gen.Start.link.main.idx need) : BoolVerdict image := by
  intro words s hlen hl
  obtain ⟨n, v, hh, hv⟩ := rv64_halts_with (Stop := MainStopB)
    (V := fun words v => v = 0 ∨ v = 1 ∨ (v = 2 ∧ decodeInput words = none))
    (fun _ => ⟨.inl rfl, .inr (.inl rfl)⟩) (fun _ _ _ _ _ h => .inr (.inr h)) hmainB hlen hl
  exact ⟨n, v, hh, hv, fun h => (rv64_sound_w hmain).2 words s n hl (h ▸ hh)⟩

end Rv64mc

/-- info: 'Rv64mc.rv64_sound_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.rv64_sound_w

/-- info: 'Rv64mc.rv64_safeVerdict_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.rv64_safeVerdict_w

/-- info: 'Rv64mc.rv64_boolVerdict_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.rv64_boolVerdict_w
