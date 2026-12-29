module

public import ProverX64V3Clmul.Pool.FinishCall.CallSite
public import ProverX64V3Clmul.Pool.FinishCall.PassCtx

/-!
# `finish`'s passes as dispatch sites (x86-64)

`FinPre.ctx`: `PassCtx` at `finish`'s first block, from `FinPre`. `FinG.move`: `finish` at a later memory, whose site is `SiteG.move`'s.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Trace.Append (Tbl)

namespace FinG

/-- **`finish` at a later memory** `d1`, with the runtime at `σ1` and the scratches' lines `l1`: all else as at `L567`. -/
public abbrev move (F : FinG) (σ1 : RtState) (l1 : Nat → BitVec 64 × Nat) (d1 : DataMem) : FinG :=
  { F with toSiteG := F.toSiteG.move σ1 l1 d1 }

public section

/-- **`PassCtx` at `L567`.** -/
theorem FinPre.ctx [Kraken.Labels] {F : FinG} {rt : Runtime} (h : F.FinPre rt) : F.PassCtx rt := by
  have E := h.pool.entry .xor
  refine ⟨⟨h.stack.frame, h.stack.align, by have := h.stack.sd; have := h.stack.sap; omega, h.stack.low⟩, E.rt,
    ⟨E.ready.1.2.2.2.1, E.scr⟩, fun _ ↦ ⟨Tbl.vt .xor, E.rt, E.ready,
    SharedApart.of_sub E.shared (rs' := []) (fun _ hr ↦ absurd hr List.not_mem_nil) (fun _ hr ↦ absurd hr List.not_mem_nil), E.scr,
    fun _ ⟨_, hr, _⟩ ↦ absurd hr List.not_mem_nil, fun _ _ _ ⟨_, hr, _⟩ ↦ absurd hr List.not_mem_nil, fun q hq ↦ ?_⟩, h.pool.pub.topo, h.pool.pub.cellW,
    h.pool.pub.topoNw, h.pool.pub.poolNw, h.pool.pub.panicNw, h.pool.tlt, h.pool.itM, h.pool.itOff, h.it_stk, fun hq ↦ (h.stat hq).1.toStill, fun hT q hq ↦ ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := E.vt q hq
    refine ⟨h1, h2, h3, fun ⟨r, hr, hin⟩ ↦ h4 ⟨r, ?_, hin⟩⟩
    rw [List.append_nil] at hr
    exact List.mem_append_left _ hr
  · obtain ⟨h1, h2, h3, h4, h5⟩ := E.shared.2.2.2.2.1 hT q hq
    have hm := (E.shared.2.2.2.2.2 hT).1 q (.inr hq)
    obtain ⟨-, -, c3, c4⟩ := h.clean hm h1 h2 h4 fun ⟨r, hr, hin⟩ ↦ absurd (h5 r hr hin) List.not_mem_nil
    exact ⟨hm, ⟨h2, h3, fun i hi hin ↦ h4 (inScratch_regions (sc := F.sc) hi hin)⟩, c3, c4, fun hT ↦ (E.ready.2.2.2 hT).2.2 q hq⟩

end

end FinG

end ProverX64V3Clmul.Pool.FinishCall
