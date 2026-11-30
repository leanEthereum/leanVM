module

public import X86.Pilot.NC35TurnKit2
public import X86.Pilot.EndRun

/-!
# `Terms::project`'s pool task (`New_call_35`): `end_run`'s runs as the model's

`EndRun.RunDone` for every run is the model's `PSt.endRuns` in memory (`ps_endRun`): sum word `i = 32 k + o` is
`EndRun`'s `1056 + 256 k + offE e c q` with `e = 2 (o / 8) + o / 2 % 2`, `c = o / 4 % 2`, `q = o % 2`; fold word
`16 k + 2 e + h` at `32 + 128 k + 16 e + 8 h`.
-/

namespace X86.Pilot.NC35TurnPfx3

open X86.Sym X86.Pilot.NC35Model X86.Pilot.NC35Body X86.Pilot.NC35TurnDefs

@[expose] public section

/-- **`end_run`'s runs are the model's.** -/
theorem ps_endRun {m : MachineData} {t : Nat} {d d' : DataMem} {A : Alc} {s : PSt} (hs : PsMem m t d A s)
    {mE : MachineData} (hd : mE.dmem = d) (hP : EndRun.Pof mE = A.rp)
    (hdone : ∀ r < rgN m, EndRun.RunDone mE d' r)
    (hq : ∀ i < 2 * nq m t, word d' (A.qp + BitVec.ofNat 64 (8 * i)) = word d (A.qp + BitVec.ofNat 64 (8 * i))) :
    PsMem m t d' A (s.endRuns m) := by
  have hR : ∀ r, EndRun.R mE r = runA A r := fun r => by unfold EndRun.R runA; rw [hP]
  refine ⟨fun i hi => (hq i hi).trans (hs.q i hi), fun r hr => ?_, fun r hr ht => ?_, fun r hr i hi => ?_,
    fun r hr i hi => ?_⟩
  · simp only [PSt.endRuns, hr, ↓reduceIte, Run.endRun, Bool.false_eq_true]
    rw [← hR]
    exact (hdone r hr).2.1
  · simp only [PSt.endRuns, hr, ↓reduceIte, Run.endRun, Bool.false_eq_true] at ht
  · simp only [PSt.endRuns, hr, ↓reduceIte, Run.endRun]
    obtain ⟨-, -, h0, h1⟩ := hdone r hr
    rw [hR] at h0 h1
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact h0
    · exact h1
  · simp only [PSt.endRuns, hr, ↓reduceIte, Run.endRun]
    obtain ⟨hsig, -, -, -⟩ := hdone r hr
    have h := hsig (i / 32) (by omega) (2 * (i % 32 / 8) + i % 32 / 2 % 2) (by omega) (i % 32 / 4 % 2) (by omega)
      (i % 32 % 2) (by omega)
    have ho : 1056 + 256 * (i / 32) + EndRun.offE (2 * (i % 32 / 8) + i % 32 / 2 % 2) (i % 32 / 4 % 2) (i % 32 % 2) =
        1056 + 8 * i := by
      unfold EndRun.offE; omega
    unfold EndRun.sigW EndRun.byteAt at h
    rw [ho, hR, hd, hs.tag r hr] at h
    rw [h, hs.sig r hr i hi]
    cases ht : (s.run r).tag
    · simp
    · simp only [↓reduceIte, Option.getD_some]
      congr 1
      have hf : ∀ j < 128, word d (runA A r + BitVec.ofNat 64 (32 + 8 * j)) = (s.run r).fold j :=
        hs.fold r hr ht
      unfold EndRun.prodW EndRun.foldW EndRun.massW prodJ
      rw [hd, hR,
        show 32 + 128 * (i / 32) + 16 * (2 * (i % 32 / 8) + i % 32 / 2 % 2) + 8 * 0 =
          32 + 8 * (16 * (i / 32) + 2 * (2 * (i % 32 / 8) + i % 32 / 2 % 2)) by omega,
        show 32 + 128 * (i / 32) + 16 * (2 * (i % 32 / 8) + i % 32 / 2 % 2) + 8 * 1 =
          32 + 8 * (16 * (i / 32) + 2 * (2 * (i % 32 / 8) + i % 32 / 2 % 2) + 1) by omega,
        hf _ (by omega), hf _ (by omega), hs.mass r hr 0 (by decide), hs.mass r hr 1 (by decide)]
      rfl

end

end X86.Pilot.NC35TurnPfx3
