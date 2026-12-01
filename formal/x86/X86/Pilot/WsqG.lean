module

public import X86.Pilot.Wsq
public import X86.Pilot.WsqGEntry
public import X86.Pilot.WsqGSetup
public import X86.Pilot.WsqGSample
public import X86.Pilot.WsqGTurn

/-!
# Pilot: `verifier::whir::sample_queries`, the sponge's ground word after sampling

`Wsq.spec` also stating that when `block_length` is a power of two and `count` is nonzero, the word at the sponge's
base is 0 at the return: at least one `Sponge::sample` ran, which clears it, and nothing after writes the sponge. The
error return leaves the sponge as it was, so the power of two is a hypothesis. The run is `Wsq.spec`'s, through the
strengthened steps `entryG` (the error return's test), `stepBG` (the empty return's), `stepDG` (the ground word
cleared) and `stepEG` (kept).
-/

namespace X86.Pilot.WsqG

open X86.Sym X86.Model.Sponge X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Whir_sample_queries_4a2092a6
open X86.Pilot.WsqModel X86.Pilot.WsqEntry X86.Pilot.WsqSetup X86.Pilot.WsqAlloc X86.Pilot.WsqSample
open X86.Pilot.WsqTurn X86.Pilot.WsqGEntry X86.Pilot.WsqGSetup X86.Pilot.WsqGSample X86.Pilot.WsqGTurn

@[expose] public section

variable [AllocModel] [XHostV]

/-- The loops' invariant at measure `n`, the ground word 0 at an inner head. -/
def LoopAtG (k : Nat) (m : MachineData) (d : Nat) (q : BitVec 64) (n : Nat) (st : MachineState) : Prop :=
  (∃ acc, n = 2 * (cntOf m - acc.length) + 1 ∧ Outer k m d q acc st) ∨
    ∃ acc v j, n = 2 * (cntOf m - (acc.length + j)) ∧ Inner k m d q acc v j st ∧ word st.data.dmem (selfOf m) = 0

/-- **The contract**, the ground word 0 after sampling. -/
theorem specG {k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post))
    (hsm : Spec (Labels.label smpL) SpongeSample.Pre SpongeSample.Post) :
    Spec (Host.addrOf k) Pre (fun m m' => Post m m' ∧
      (cntOf m ≠ 0 → (∃ d, blOf m = 2 ^ d) → word m'.dmem (selfOf m) = 0)) := by
  intro m hpre
  refine Eventually.bind (entryG hp hpre) fun st h => ?_
  rcases h with ⟨hR, hnp⟩ | ⟨d, hA⟩
  · exact .done _ ⟨hR.1, hR.2.1, hR.2.2, fun _ ⟨d, hd⟩ => absurd hd (hnp d)⟩
  refine Eventually.bind (stepBG hp hpre hA) fun st1 h => ?_
  rcases h with ⟨hR, hc0⟩ | hAl
  · exact .done _ ⟨hR.1, hR.2.1, hR.2.2, fun h => absurd hc0 h⟩
  refine Eventually.bind (stepC hp hra hpre hAl) fun st2 ⟨q, hO⟩ => ?_
  refine Sym.loop (LoopAtG k m d q) (fun n st h => ?_) (.inl ⟨[], rfl, hO⟩)
  rcases h with ⟨acc, rfl, hO⟩ | ⟨acc, v, j, rfl, hI, hg⟩
  · exact Eventually.mono (stepDG hp hsm hpre hA.d1 hA.d64 hO) fun st' ⟨hI, hg⟩ =>
      .inr ⟨_, by have := hO.fix.lt; omega, .inr ⟨acc, _, 0, rfl, hI, hg⟩⟩
  · have hlt := hI.fix.lt
    simp only [List.length_append, List.length_map, List.length_range] at hlt
    refine Eventually.mono (stepEG hp hpre hA.hd hA.d1 hA.d64 hI hg) fun st' ⟨h, hg'⟩ => ?_
    rcases h with hR | hI' | hO'
    · exact .inl ⟨hR.1, hR.2.1, hR.2.2, fun _ _ => hg'⟩
    · exact .inr ⟨_, by omega, .inr ⟨acc, v, j + 1, rfl, hI', hg'⟩⟩
    · refine .inr ⟨_, ?_, .inl ⟨_, rfl, hO'⟩⟩
      have hn := hI.hj
      simp only [List.length_append, round, List.length_map, List.length_range]
      omega

end

end X86.Pilot.WsqG
