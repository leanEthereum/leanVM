module

public import X86.Pilot.WsqTurn

/-!
# Pilot: `verifier::whir::sample_queries`

The contract (`WsqModel.Pre`, `WsqModel.Post`): `Err(NotPowerOfTwo)` unless `block_length` is a power of two, else
`Ok` of `queries`, the Rust's loop over `Sponge::sample` (`X86/Model/Sponge.lean`), with the sponge moved on. The run:
the entry and `divb` (`WsqEntry`), `with_capacity` (`WsqSetup`, `WsqAlloc`), then the two loops as one measure, an
outer turn (`WsqSample.stepD`, a sample) at `2 (count - len) + 1` and an inner turn (`WsqTurn.stepE`, a chunk) at
`2 (count - len - j)`.
-/

namespace X86.Pilot.Wsq

open X86.Sym X86.Model.Sponge X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Whir_sample_queries_4a2092a6
open X86.Pilot.WsqModel X86.Pilot.WsqEntry X86.Pilot.WsqSetup X86.Pilot.WsqAlloc X86.Pilot.WsqSample
open X86.Pilot.WsqTurn

@[expose] public section

variable [AllocModel] [XHostV]

/-- The loops' invariant at measure `n`. -/
def LoopAt (k : Nat) (m : MachineData) (d : Nat) (q : BitVec 64) (n : Nat) (st : MachineState) : Prop :=
  (∃ acc, n = 2 * (cntOf m - acc.length) + 1 ∧ Outer k m d q acc st) ∨
    ∃ acc v j, n = 2 * (cntOf m - (acc.length + j)) ∧ Inner k m d q acc v j st

/-- **The contract**: placed anywhere, `sample_queries` returns its Rust result. -/
theorem spec {k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post))
    (hsm : Spec (Labels.label smpL) SpongeSample.Pre SpongeSample.Post) :
    Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine Eventually.bind (entry hp hpre) fun st h => ?_
  rcases h with hR | ⟨d, hA⟩
  · exact .done _ hR
  refine Eventually.bind (stepB hp hpre hA) fun st1 h => ?_
  rcases h with hR | hAl
  · exact .done _ hR
  refine Eventually.bind (stepC hp hra hpre hAl) fun st2 ⟨q, hO⟩ => ?_
  refine Sym.loop (Q := Ret m) (LoopAt k m d q) (fun n st h => ?_) (.inl ⟨[], rfl, hO⟩)
  rcases h with ⟨acc, rfl, hO⟩ | ⟨acc, v, j, rfl, hI⟩
  · exact Eventually.mono (stepD hp hsm hpre hA.d1 hA.d64 hO) fun st' hI =>
      .inr ⟨_, by have := hO.fix.lt; omega, .inr ⟨acc, _, 0, rfl, hI⟩⟩
  · have hlt := hI.fix.lt
    simp only [List.length_append, List.length_map, List.length_range] at hlt
    refine Eventually.mono (stepE hp hpre hA.hd hA.d1 hA.d64 hI) fun st' h => ?_
    rcases h with hR | hI' | hO'
    · exact .inl hR
    · exact .inr ⟨_, by omega, .inr ⟨acc, v, j + 1, rfl, hI'⟩⟩
    · refine .inr ⟨_, ?_, .inl ⟨_, rfl, hO'⟩⟩
      have hn := hI.hj
      simp only [List.length_append, round, List.length_map, List.length_range]
      omega

end

end X86.Pilot.Wsq
