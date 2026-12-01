module

public import X86.Pilot.RVKcStepT

/-!
# Pilot: `verifier::keccak::replay_keccak`

`replay_keccak(transcript, shape, log_steps)` (`crates/verifier/src/keccak.rs`), the Keccak reduction's transcript
replayed with no value computed. The contract (`RVKcDefs`): the result word and, on `Ok`, the sponge and the stream
offset are those of the Rust replay on the transcript's model (`RVKcModel.replayKeccak`), the callees' contracts as
the model's steps. `spec`: the entry and the first grind (`entry`), `skip_samples` and the segments' scalar (`s43`,
`s48`, `s54`), the layers by `Sym.loop` on the layers left (`turn`), the tail (`tailA`, `tailB`).
-/

namespace X86.Pilot.RVKc

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Code.F.Keccak_replay_keccak_72c08093

@[expose] public section

variable [AllocModel] [XHostV]

/-- **The tail** from its start. -/
theorem tailA {k : Nat} (hp : Placed code k) (hss : Spec (Labels.label sscL) SkipScalars.Pre SkipScalars.Post)
    (hrs : Spec (Labels.label rsL) ReplaySc.Pre ReplaySc.Post) {m : MachineData} (hpre : Pre m) {x : TS}
    {st : MachineState} (hA : At k m 132 x (tl2 (pOf m)) (RT m) st) : Eventually stepX (Ret m) st :=
  Eventually.bind (s132 hp hrs hpre hA) fun _ h1 =>
    Eventually.bind (s138 hp hrs hpre h1) fun _ h2 => h2.elim (.done _) fun ⟨_, _, h2⟩ =>
      Eventually.bind (s152 hp hss hpre h2) fun _ h3 => h3.elim (.done _) fun ⟨_, _, h3⟩ => s157 hp hpre h3

/-- **The tail** with more than one segment. -/
theorem tailB {k : Nat} (hp : Placed code k) (hns : Spec (Labels.label nsL) NextScalar.Pre NextScalar.Post)
    (hss : Spec (Labels.label sscL) SkipScalars.Pre SkipScalars.Post)
    (hrs : Spec (Labels.label rsL) ReplaySc.Pre ReplaySc.Post) {m : MachineData} (hpre : Pre m) {r : Res}
    {st : MachineState} (hB : Back k m 124 r (tl1 (pOf m)) (RT m) true st) : Eventually stepX (Ret m) st :=
  Eventually.bind (s124 hp hns hpre hB) fun _ h1 => h1.elim (.done _) fun ⟨_, _, h1⟩ =>
    Eventually.bind (s130 hp hpre h1) fun _ h2 => h2.elim (.done _) fun ⟨_, _, h2⟩ => tailA hp hss hrs hpre h2

/-- **A layer** from the loop's head: the head again, or the tail to the return. -/
theorem turn {k : Nat} (hp : Placed code k) (hgr : Spec (Labels.label grL) GrindCheck.Pre RVGrind.Post2)
    (hns : Spec (Labels.label nsL) NextScalar.Pre NextScalar.Post)
    (hss : Spec (Labels.label sscL) SkipScalars.Pre SkipScalars.Post)
    (hsm : Spec (Labels.label smL) SpongeSample.Pre SpongeSample.Post)
    (hrs : Spec (Labels.label rsL) ReplaySc.Pre ReplaySc.Post) {m : MachineData} (hpre : Pre m) {n : Nat}
    {st : MachineState} (hH : Hd k m (n + 1) st) : Eventually stepX (fun st' => Ret m st' ∨ Hd k m n st') st := by
  obtain ⟨-, hn, x, hA⟩ := hH
  refine Eventually.bind (s76 hp hss hpre hA) fun _ h1 => ?_
  refine Eventually.bind (s80 hp hgr hpre h1) fun _ h2 => h2.elim (fun r => .done _ (.inl r)) fun ⟨_, _, h2⟩ => ?_
  refine Eventually.bind (s85 hp hsm hpre h2) fun _ h3 => h3.elim (fun r => .done _ (.inl r)) fun ⟨_, _, h3⟩ => ?_
  refine Eventually.bind (s89 hp hrs hpre h3) fun _ h4 => ?_
  refine Eventually.bind (s94 hp hrs hpre h4) fun _ h5 => h5.elim (fun r => .done _ (.inl r)) fun ⟨_, _, h5⟩ => ?_
  refine Eventually.bind (s101 hp hss hpre h5) fun _ h6 => h6.elim (fun r => .done _ (.inl r)) fun ⟨_, _, h6⟩ => ?_
  refine Eventually.bind (s106 hp hsm hpre h6) fun _ h7 => h7.elim (fun r => .done _ (.inl r)) fun ⟨_, _, h7⟩ => ?_
  refine Eventually.bind (s110 hp hrs hpre hn h7) fun _ h8 => ?_
  rcases h8 with hH' | ⟨-, hT | hT⟩
  · exact .done _ (.inr hH')
  · exact Eventually.mono (tailA hp hss hrs hpre hT) fun _ h => .inl h
  · exact Eventually.mono (tailB hp hns hss hrs hpre hT) fun _ h => .inl h

/-- **The contract of `keccak::replay_keccak`**: placed anywhere, given `grind_check`'s (`RVGrind.Post2`),
`skip_samples`' (`RVSkipS.Post2`), `next_scalar`'s, `skip_scalars`', `Sponge::sample`'s and `replay_sumcheck`'s
contracts, the replay as the model's. -/
theorem spec {k : Nat} (hp : Placed code k) (hgr : Spec (Labels.label grL) GrindCheck.Pre RVGrind.Post2)
    (hsk : Spec (Labels.label sksL) SkipSamples.Pre RVSkipS.Post2)
    (hns : Spec (Labels.label nsL) NextScalar.Pre NextScalar.Post)
    (hss : Spec (Labels.label sscL) SkipScalars.Pre SkipScalars.Post)
    (hsm : Spec (Labels.label smL) SpongeSample.Pre SpongeSample.Post)
    (hrs : Spec (Labels.label rsL) ReplaySc.Pre ReplaySc.Post) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have hloop : ∀ {st}, Hd k m (depOf m) st → Eventually stepX (Ret m) st := fun hH =>
    Sym.loop (Q := Ret m) (fun n st => Hd k m n st) (fun n st hH => by
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := hH.1; omega⟩
      exact Eventually.mono (turn hp hgr hns hss hsm hrs hpre hH) fun _ h =>
        h.elim .inl fun h' => .inr ⟨n', by omega, h'⟩) hH
  refine Eventually.bind (entry hp hgr hpre) fun _ h => h.elim (.done _) fun ⟨hsh, hB⟩ => ?_
  refine Eventually.bind (s43 hp hsk hpre hB) fun _ h1 => h1.elim (.done _) fun ⟨_, hA⟩ => ?_
  refine Eventually.bind (s48 hp hns hpre hsh hA) fun _ h2 => ?_
  rcases h2 with hH | hN
  · exact hloop hH
  · exact Eventually.bind (s54 hp hpre hsh hN) fun _ h3 => h3.elim (.done _) hloop

end

end X86.Pilot.RVKc
