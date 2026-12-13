/-
  Guest.Bridge.FrameMap

  The frame-to-instance map along the reference run: every frame of every state of the tree track is an honest instance, a node of its function, whose frame holds what the completeness check reads.
-/

module

public import Guest.Bridge.RefTrace
public import Guest.BytecodeLevel.CompleteDeployed
public import Guest.Data.NameStrings
public import Guest.Memory.HonestX
public import Guest.BytecodeLevel.CplSpec
import Guest.BytecodeLevel.FrameAll

/-!
# The frame-to-instance map

`RefOk.frames`: on the deployed guest's honest tree `T` and any memory `L` covering its writes (the honest memory, or its extension `honestX`), every frame `e` of a state of the track against the run is an honest instance, a node of the function of index `j` (`idxOf`, `coreOf j` its function), on its whole path `e.pre ++ e.es` (its valuation's walk of the body), and its frame holds on `L` what the bytecode level's completeness check reads (`FrameHolds`: its header, the values its path names at their cells, its fixed cells, its call sites, its callee frames' headers and arguments), by `BytecodeLevel.bytecodeHyps.frame`.
-/

namespace LeanVM.Guest.Bridge

open LeanVM.Guest.BytecodeLevel LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
  LeanVM.Guest.BytecodeLevel Common.Parameters

public section

variable {hdr : E × E} {rd rd0 : Reader} {T : Tree} {κ : ℕ} {L : MemoryImage κ}

/-- **The frame-to-instance map**: every frame of a state of the track is an honest instance, a node of
the function of index `j`, whose frame holds what the completeness check reads on its path. -/
theorem RefOk.frames (hT : T.name = fn_idx% «main») (hH : HonestAt coreProgram BytecodeLevel.fs BytecodeLevel.H BytecodeLevel.C hdr T BytecodeLevel.cert rd [] [])
    (hL : Covers coreProgram BytecodeLevel.fs BytecodeLevel.H BytecodeLevel.C hdr T L) {M : ℕ → E} {ent : FnId → ℕ}
    {al : FnId → ℕ → Option (List Stmt)} {pc fp : ℕ} {s : List Pop × List Ent}
    (h : RefOk coreProgram rd0 (honestInsts coreProgram BytecodeLevel.fs BytecodeLevel.H hdr T) T M ent al pc fp s) :
    ∀ e ∈ s.2, e.I ∈ honestInsts coreProgram BytecodeLevel.fs BytecodeLevel.H hdr T ∧ ∃ j bufs kids vs, idxOf e.I.t.name = some j ∧
      e.I.t = .node e.I.t.name e.σ bufs kids ∧ coreOf j = e.fn ∧ walk e.σ e.fn.body = .ret (e.pre ++ e.es) vs ∧
      FrameHolds L j e.I.fp e.σ (e.pre ++ e.es) vs e.I.kidFps e.I.hdr := by
  intro e he
  have hE := h.track.ents e he
  obtain ⟨f, bufs, kids, ht⟩ := hE.node
  obtain ⟨vs, hw, -⟩ := hE.path
  have hn : e.I.t.name = f := by rw [ht]; rfl
  obtain ⟨j, hj⟩ := idxOf_of_find hE.find
  obtain ⟨i, rfl, hi, -, hfi, hc, -⟩ := fn_of_idx hj
  have hfn : coreOf (i + 1) = e.fn := by rw [hc]; exact Option.some.inj (hfi.symm.trans hE.find)
  refine ⟨hE.mem, i + 1, bufs, kids, vs, hj, by rw [hn]; exact ht, hfn, hw, ?_⟩
  exact bytecodeHyps.frame hdr rd T hT hH L hL e.I hE.mem f e.σ bufs kids ht (i + 1) (hn ▸ hj) (e.pre ++ e.es) vs
    (by rw [hfn]; exact hw)

end

end LeanVM.Guest.Bridge
