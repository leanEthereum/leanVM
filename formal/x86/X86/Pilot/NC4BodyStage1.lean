module

public import X86.Pilot.NC4BodySteps5

/-!
# `skip::sums`' fold body (`New_call_4`), stage 1 joined

From the task's head (48) to the head of `block_sums`' loops (117): the `block` array zeroed, `layer.task(j)`,
`extended` zeroed.
-/

namespace X86.Pilot.NC4BodyStage1

open X86.Sym X86.Code.F.New_call_abe710e4 X86.Pilot.NC4Walks X86.Pilot.NC4Model X86.Pilot.NC4BodyModel
open X86.Pilot.NC4BodyWalks1 X86.Pilot.NC4BodySteps1 X86.Pilot.NC4BodySteps4 X86.Pilot.NC4BodySteps5

@[expose] public section

section
variable [XHostV]

/-- **Stage 1**: from task `j`'s head to 117. -/
theorem toM117 {k : Nat} (hp : Placed code k) (hls : Spec (Labels.label lsL) LayerState.Pre LayerState.Post)
    (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post) {c : Cf} {m : MachineData} (hpre : Pre m)
    (hb : BP1 m) {i j : Nat} (ht : TP m j) (st : MachineState) (hT : T48 k c m i j st) :
    Eventually (stepX) (M117 k c m i j) st :=
  Eventually.bind (zstep0 hp hpre st hT) fun st1 h1 =>
    Eventually.bind (Sym.loop (Q := V81 k c m i j) (fun n st => ∃ t, Z61 k c m i j t st ∧ n = 130 - t)
      (fun _ st ⟨t, hZ, hn⟩ => Eventually.mono (zturn hp hpre st hZ) fun _ h => h.elim
        (fun hZ' => .inr ⟨130 - (t + 1), by have := hZ.lt; have := hZ'.lt; omega, t + 1, hZ', rfl⟩) .inl)
      ⟨0, h1, rfl⟩) fun st2 h2 =>
      Eventually.bind (vstep hp hls hpre hb ht st2 h2) fun st3 h3 => lstep hp hms hpre hb st3 h3

end

end

end X86.Pilot.NC4BodyStage1
