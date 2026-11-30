module

public import X86.Pilot.NC35FinDefs
public import X86.Pilot.EndRun

/-!
# `Terms::project`'s pool task (`New_call_35`): `end_run`'s result as the model's

`end_run` on the runs of a `PsMem` state (`EndRun.RunDone` for each run, `q`'s words kept) leaves the state's
`endRuns` in memory (`ps_end`): a sum word `i` is `EndRun`'s word of sum `i / 32` at offset `8 (i % 32)`.
-/

namespace X86.Pilot.NC35FinEnd

open X86.Sym X86.Pilot.NC35Model X86.Pilot.NC35Body

@[expose] public section

/-- Sum word `i`'s place in `EndRun`'s layout. -/
theorem offE_eq (i : Nat) : 1056 + 256 * (i / 32) + EndRun.offE (2 * (i % 32 / 8) + i % 32 / 2 % 2) (i % 32 / 4 % 2)
    (i % 32 % 2) = 1056 + 8 * i := by
  unfold EndRun.offE
  omega

theorem runA_eq {M : MachineData} {A : Alc} (h : EndRun.Pof M = A.rp) (r : Nat) : EndRun.R M r = runA A r := by
  unfold EndRun.R runA; rw [h]

/-- **`end_run`'s runs as the model's**. -/
theorem ps_end {m : MachineData} {t : Nat} {d d' : DataMem} {A : Alc} {s : PSt} {M : MachineData}
    (hM : EndRun.Pof M = A.rp) (hd : M.dmem = d) (hps : PsMem m t d A s)
    (hrd : ∀ r < rgN m, EndRun.RunDone M d' r)
    (hq : ∀ i < 2 * nq m t, word d' (A.qp + BitVec.ofNat 64 (8 * i)) = word d (A.qp + BitVec.ofNat 64 (8 * i))) :
    PsMem m t d' A (s.endRuns m) := by
  subst hd
  have hrun : ∀ r < rgN m, (s.endRuns m).run r = (s.run r).endRun := fun r hr => by
    simp only [PSt.endRuns, hr, ↓reduceIte]
  refine ⟨fun i hi => (hq i hi).trans (hps.q i hi), fun r hr => ?_, fun r hr ht i hi => ?_, fun r hr i hi => ?_,
    fun r hr i hi => ?_⟩
  · rw [hrun r hr, ← runA_eq hM]
    exact (hrd r hr).2.1
  · rw [hrun r hr] at ht
    exact absurd ht (by simp [Run.endRun])
  · rw [hrun r hr, ← runA_eq hM]
    obtain ⟨-, -, h0, h1⟩ := hrd r hr
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact h0
    · exact h1
  · rw [hrun r hr, ← runA_eq hM]
    have hw := (hrd r hr).1 (i / 32) (by omega) (2 * (i % 32 / 8) + i % 32 / 2 % 2) (by omega) (i % 32 / 4 % 2)
      (by omega) (i % 32 % 2) (by omega)
    rw [offE_eq] at hw
    rw [hw]
    unfold EndRun.sigW
    rw [offE_eq, runA_eq hM, hps.sig r hr i hi]
    simp only [Run.endRun]
    congr 1
    have htag := hps.tag r hr
    unfold EndRun.byteAt
    rw [htag]
    cases hT : (s.run r).tag
    · rfl
    · simp only [↓reduceIte, Option.getD_some]
      unfold EndRun.prodW EndRun.foldW EndRun.massW prodJ
      simp only []
      have hf : ∀ h < 2, word M.dmem (EndRun.R M r + BitVec.ofNat 64 (32 + 128 * (i / 32) +
          16 * (2 * (i % 32 / 8) + i % 32 / 2 % 2) + 8 * h)) =
          (s.run r).fold (16 * (i / 32) + 2 * (2 * (i % 32 / 8) + i % 32 / 2 % 2) + h) := fun h hh => by
        rw [runA_eq hM, show 32 + 128 * (i / 32) + 16 * (2 * (i % 32 / 8) + i % 32 / 2 % 2) + 8 * h =
          32 + 8 * (16 * (i / 32) + 2 * (2 * (i % 32 / 8) + i % 32 / 2 % 2) + h) by omega]
        exact hps.fold r hr hT _ (by omega)
      have hm : ∀ h < 2, word M.dmem (EndRun.R M r + BitVec.ofNat 64 (3104 + 8 * h)) = (s.run r).mass h :=
        fun h hh => by rw [runA_eq hM]; exact hps.mass r hr h hh
      rw [hf 0 (by decide), hf 1 (by decide), hm 0 (by decide), hm 1 (by decide)]
      rfl

end

end X86.Pilot.NC35FinEnd
