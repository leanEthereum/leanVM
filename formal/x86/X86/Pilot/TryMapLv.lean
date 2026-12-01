module

public import X86.Pilot.TryMapLvA
public import X86.Pilot.TryMapLvB
public import X86.Pilot.TryMapLvC
public import X86.Pilot.TryMapLvD

/-!
# `[&[Block]; 3]::map(layout)` with the registry kept: the contract

`TryMap.spec`'s composition over the steps carrying `Lv` (`TryMapLvA`..`D`), `stack_offsets` taken with
`Mso.PostLv`: `Post`, every registry entry at a data byte of the entry kept, the three layouts' blocks live and
pairwise apart (`PostLv`).
-/

namespace X86.Pilot.TryMapLv

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Code.F.Try_map_cffc5a46 X86.Pilot.TryMap

@[expose] public section

variable [AllocModel] [XHostV]

/-- A turn from its head to the stores, the registry carried. -/
theorem turnLv {k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (MallocKit.NonNull RustAlloc.Post))
    (hmso : Spec (Labels.label msoL) Mso.Pre Mso.PostLv)
    (hfree : Spec (Labels.label freeL) Alloc.FreePre Alloc.FreePost) {m : MachineData} (hpre : Pre m) {i : Nat}
    {st : MachineState} (hH : H k m i st) (hl : Lv m i st.data.dmem) :
    Eventually (stepX) (fun st' => ST k m i st' ∧ Lv m i st'.data.dmem ∧
      LvL m st'.data.dmem (B m + BitVec.ofNat 64 32) i ∧ OA m st'.data.dmem i) st := by
  refine Eventually.bind (headStepLv hp hra hpre st hH hl) fun st1 ⟨h1, l1⟩ => ?_
  have toMS : Eventually (stepX) (fun st' => MS k m i st' ∧ Lv m i st'.data.dmem ∧
      LvL m st'.data.dmem (B m + BitVec.ofNat 64 32) i ∧ OA m st'.data.dmem i) st1 := by
    rcases h1 with hA | hM
    · refine Eventually.bind (allocStepLv hp hpre st1 hA l1) fun st2 ⟨hC, l2⟩ => ?_
      refine Eventually.bind (Sym.loop (tr := stepX) (Q := fun s => MP k m i s ∧ Lv m i s.data.dmem)
        (fun n s => ∃ j, n = nT m i - j ∧ CL k m i j s ∧ Lv m i s.data.dmem) (fun n s ⟨j, hn, hC, hl⟩ =>
          Eventually.bind (loopStepLv hp hpre s hC hl) fun s' ⟨h, hl'⟩ => .done _ (h.elim
            (fun hC' => .inr ⟨nT m i - (j + 1), by have := hC.jl; omega, j + 1, rfl, hC', hl'⟩)
            fun hM => .inl ⟨hM, hl'⟩))
        ⟨0, rfl, hC, l2⟩) fun st3 ⟨hM, l3⟩ => msoStepLv hp hmso hpre st3 hM l3
    · exact msoStepLv hp hmso hpre st1 hM l1
  exact Eventually.bind toMS fun st2 ⟨hS, l, o, a⟩ => msStepLv hp hfree hpre st2 hS l o a

/-- **The contract with the registry kept**: `TryMap.spec`'s, every registry entry at a data byte of the entry as it
was, and the three layouts' offsets blocks live with their sizes. -/
theorem specLv {k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (MallocKit.NonNull RustAlloc.Post))
    (hmso : Spec (Labels.label msoL) Mso.Pre Mso.PostLv)
    (hfree : Spec (Labels.label freeL) Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf k) Pre PostLv := by
  intro m hpre
  refine Eventually.bind (entryLv hp hpre) fun st0 ⟨h0, l0⟩ => ?_
  refine Eventually.bind (turnLv hp hra hmso hfree hpre h0 l0) fun st1 ⟨h1, l1, o1, a1⟩ => ?_
  refine Eventually.bind (store0Lv hp hpre st1 h1 l1 o1 a1) fun st2 ⟨h2, l2⟩ => ?_
  refine Eventually.bind (turnLv hp hra hmso hfree hpre h2 l2) fun st3 ⟨h3, l3, o3, a3⟩ => ?_
  refine Eventually.bind (store1Lv hp hpre st3 h3 l3 o3 a3) fun st4 ⟨h4, l4⟩ => ?_
  refine Eventually.bind (turnLv hp hra hmso hfree hpre h4 l4) fun st5 ⟨h5, l5, o5, a5⟩ => ?_
  exact storeRetLv hp hpre st5 h5 l5 o5 a5

end

end X86.Pilot.TryMapLv
