module

public import ProverX64V3Clmul.Mle.MleEval.Kit
public import ProverX64V3Clmul.Mle.MleEval.Pre
public import ProverX64V3Clmul.Mle.FillTab.Bridge

/-!
# `mle_eval`'s return without a dispatch

On the paths that do not reach `packed_eq` (at most two coordinates), the run writes only its stack
and the result, and leaves the live blocks as they were (`malloc`'s buffer is freed by
`fold_ladder`). `post_plain` gives the contract's return (`MleEvalParPost`) from that effect,
through the bridge (`FillTab.DispParts.post`): the dispatch's state of the entry (`DispParts.dispAt`)
holds again, since none of its bytes is written, and no block is newly live.

`areaOf`: a region of the precondition's (`Regions`), mapped, is a `FoldLadder.Area` of the entry.
-/

namespace ProverX64V3Clmul.Mle.MleEval

open NativeRustcX64 LeanVM.Parameters LeanVM.Prover ProverAsm.Runtime ProverAsm.Statement
  ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.MleEvalPar (MleEvalPre MleEvalParPost mleRegions mleValue)
open ProverX64V3Clmul.KeccakGkr (Frame)
open ProverX64V3Clmul.Mle.FillTab (DispParts mleDisp inTaskTlsIndex inTaskDtpoff)

public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {table : List K} {point : List E} {m0 m' : MachineData}

/-- **A region of the precondition is an area of the entry.** -/
theorem areaOf {rs : List (BitVec 64 × Nat)} (hrg : Regions σ m0 S rs) {r : BitVec 64 × Nat} (hr : r ∈ rs)
    (hm : Mapped m0.dmem r.1 r.2) : FoldLadder.Area S σ m0 r.1 r.2 := by
  obtain ⟨⟨hnw, hap⟩, ho, hg⟩ := hrg.1 r hr
  exact ⟨hm, hnw, by unfold Apart at hap ⊢; omega, hg, ho⟩

/-- **The return without a dispatch**: from the entry `m0`, a run that writes the stack and the
result, gives the runtime nothing and leaves the live blocks, with the value at the result, meets
`MleEvalParPost`. -/
theorem post_plain
    (h : MleEvalPre rt S σ T pool wp cell (addrOf inTaskTlsIndex) (addrOf inTaskDtpoff) sc table point m0)
    (hf : Frame rt σ σ' (fun q ↦ scratch m0 S q ∨ InRange (reg m0 .rdi) 24 q) (fun _ ↦ False) m0 m')
    (hlive : σ'.live = σ.live) (hsv : Saved m0 m') (hdf : m'.df = false)
    (hval : BytesAt m'.dmem (reg m0 .rdi) (mleValue table point).toBytes) :
    MleEvalParPost rt S σ T pool wp cell (addrOf inTaskDtpoff) sc table point m0 m' := by
  have hP := h.parts
  obtain ⟨w0, hw0, hlt⟩ := h.worker
  have hD0 := hP.dispAt hw0 hlt
  have hrdi : (reg m0 .rdi, 24) ∈ mleRegions m0 table.length point.length ++
      [(sc.tbs 0 + addrOf inTaskDtpoff, 1)] ++ tlsIndexRegions [addrOf inTaskTlsIndex] ++
      (tableRegions oodTables ++ vtableRegions (dispatchVtables fillEqVtables)) := by
    simp [mleRegions]
  have n1 : (reg m0 .rdi, 24) ≠ (sc.tbs 0 + addrOf inTaskDtpoff, 1) := fun e ↦ by
    cases congrArg Prod.snd e
  have n2 : (reg m0 .rdi, 24) ≠ (addrOf inTaskTlsIndex, 16) := fun e ↦ by cases congrArg Prod.snd e
  have n3 : (reg m0 .rdi, 24) ≠ (addrOf FillTab.vtLabel, vtableCall + 8) := fun e ↦ by
    have := congrArg Prod.snd e
    simp [vtableCall] at this
  have n4 : (reg m0 .rdi, 24) ≠ (addrOf ProverAsm.Runtime.fillConst, 32) := fun e ↦ by
    cases congrArg Prod.snd e
  have hmo : Mapped m0.dmem (reg m0 .rdi) 24 := h.2.2.2.2.2.2.2.2.2.1
  have hA := hP.area (w0 := w0) hrdi n1 n2 n3 n4 le_rfl hmo
  -- The result's bytes and the stack hold none of the dispatch's shared bytes.
  have hnotW : ∀ q, (mleDisp T pool wp cell w0 sc).Shared sc.lines m0.dmem q →
      ¬ (scratch m0 S q ∨ InRange (reg m0 .rdi) 24 q) := fun q hq hc ↦ by
    rcases hc with hc | hc
    · exact hP.stack q (FillTab.scratchRet_of_scratch hc) hq
    · obtain ⟨i, hi, rfl⟩ := EqTabSer.eq_add_of_inRange hc
      exact (hA.2.2.2.2 i hi).2 hq
  have hag : ∀ q, (mleDisp T pool wp cell w0 sc).Shared sc.lines m0.dmem q →
      m'.dmem.get? q = m0.dmem.get? q := fun q hq ↦
    ProverX64V3Clmul.KeccakGkr.Frame.get_eq hf (hD0.own q hq).1 (hnotW q hq) id (hD0.mapped q hq)
  have hD : FillTab.DispAt (mleDisp T pool wp cell w0 sc) σ' sc.lines m'.dmem :=
    FillTab.DispAt.of_agree hD0 hf.1 hag
      (fun q hq ↦ FillTab.Frame.not_own hf (hD0.mapped q hq) (hD0.own q hq).1 id)
      fun i hi hpos ↦ by rw [hlive]; exact (hD0.tls i hi).2.1 hpos
  -- `IN_TASK`'s byte: a region apart from the result, off the stack.
  have hitM : (sc.tbs 0 + addrOf inTaskDtpoff, 1) ∈ mleRegions m0 table.length point.length ++
      [(sc.tbs 0 + addrOf inTaskDtpoff, 1)] ++ tlsIndexRegions [addrOf inTaskTlsIndex] ++
      (tableRegions oodTables ++ vtableRegions (dispatchVtables fillEqVtables)) := hP.itMem
  have hin : WordAt m'.dmem (sc.tbs 0 + addrOf inTaskDtpoff) 1 0 :=
    hP.inTask.of_agree fun i hi ↦ ProverX64V3Clmul.KeccakGkr.Frame.get_eq hf
      (hP.region_own hitM (FillTab.inRange_add_of_lt hi)).1 (fun hc ↦ by
        rcases hc with hc | hc
        · exact Fragment.not_scratchRet_of_offStack hP.rt.1 (hP.regions.1 _ hitM).1
            (FillTab.inRange_add_of_lt hi) (FillTab.scratchRet_of_scratch hc)
        · exact hP.region_apart hrdi hitM n1 hc (FillTab.inRange_add_of_lt hi)) id
      (hP.inTask.1 i hi)
  refine hP.post hrdi hf (fun q hq ↦ hq.elim .inl fun h' ↦ .inr (.inl h')) (fun _ h ↦ h.elim) hsv hdf
    (fun b hb _ ↦ by rw [hlive]; exact hb) hD (fun hT q hq ↦ hag q (FillTab.Disp.shared_of_array hT hq))
    (fun i hi q hq ↦ .inr (.inr ⟨i, hi, hq⟩)) ?_ hin hval
  rintro b hb (hn | ⟨i, hi, rfl⟩)
  · rw [hlive] at hb; exact absurd hb hn
  · exact ⟨i, hi, rfl⟩

end

end ProverX64V3Clmul.Mle.MleEval
