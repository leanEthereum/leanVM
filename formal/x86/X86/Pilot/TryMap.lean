module

public import X86.Pilot.TmHead
public import X86.Pilot.TmRet
public import X86.Pilot.TmEntry

/-!
# `[&[Block]; 3]::map(layout)` (`Try_map`): the contract

`blocks.map(layout)` (`crates/stable_prover/lean_vm_core/src/leaf.rs`): `out` the three `Layout`s, each `offsets`
`stack_offsets` of its slice's kappas (a new block, or the dangling 8 for an empty slice) and `mu` its
`log2_ceil(total)` (`Post`). Each turn: the head (`headStep`), `__rust_alloc` and the copy loop (`allocStep`,
`loopStep`), `stack_offsets` (`msoStep`), `free` (`msStep`), the stores (`store0`, `store1`, `storeRet`).
-/

namespace X86.Pilot.TryMap

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Code.F.Try_map

@[expose] public section

variable [AllocModel] [Host]

/-- **The contract**, `__rust_alloc` (nonnull), `stack_offsets` and `free` taken as their contracts. -/
theorem spec {k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (MallocKit.NonNull RustAlloc.Post))
    (hmso : Spec (Labels.label msoL) Mso.Pre Mso.Post)
    (hfree : Spec (Labels.label freeL) Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have turn : ∀ i st, H k m i st → Eventually (step1 Host.exe) (ST k m i) st := by
    intro i st hH
    refine Eventually.bind (headStep hp hra hpre st hH) fun st1 h1 => ?_
    have toMS : Eventually (step1 Host.exe) (MS k m i) st1 := by
      rcases h1 with hA | hM
      · refine Eventually.bind (allocStep hp hpre st1 hA) fun st2 hC => ?_
        refine Eventually.bind (Sym.loop (tr := step1 Host.exe) (Q := MP k m i)
          (fun n s => ∃ j, n = nT m i - j ∧ CL k m i j s) (fun n s ⟨j, hn, hC⟩ =>
            Eventually.bind (loopStep hp hpre s hC) fun s' h => .done _ (h.elim
              (fun hC' => .inr ⟨nT m i - (j + 1), by have := hC.jl; omega, j + 1, rfl, hC'⟩) .inl))
          ⟨0, rfl, hC⟩) fun st3 hM => msoStep hp hmso hpre st3 hM
      · exact msoStep hp hmso hpre st1 hM
    exact Eventually.bind toMS fun st2 hS => msStep hp hfree hpre st2 hS
  refine Eventually.bind (entry hp hpre) fun st0 h0 => ?_
  refine Eventually.bind (turn 0 st0 h0) fun st1 h1 => ?_
  refine Eventually.bind (store0 hp hpre st1 h1) fun st2 h2 => ?_
  refine Eventually.bind (turn 1 st2 h2) fun st3 h3 => ?_
  refine Eventually.bind (store1 hp hpre st3 h3) fun st4 h4 => ?_
  refine Eventually.bind (turn 2 st4 h4) fun st5 h5 => ?_
  exact storeRet hp hpre st5 h5

end

end X86.Pilot.TryMap
