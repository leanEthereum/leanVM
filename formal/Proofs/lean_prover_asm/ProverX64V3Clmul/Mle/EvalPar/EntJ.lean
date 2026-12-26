module

public import ProverX64V3Clmul.Mle.EvalPar.Layout
public import ProverX64V3Clmul.Mle.PackedEq.Call

/-!
# What the job reads of `mle_eval_par`'s entry (x86-64)

`MleEvalParPre.entJ`: from the precondition, `EntJ`: the trampoline's constant `.LCPI756_0` (a table
of `oodTables`), the job's vtable's `call` slot and `WORKER_ID`'s `tls_index`, read-only regions of the
precondition's, so each an `AreaRo` (the linker may merge it with another), all apart from the result; the
dispatcher's `WORKER_ID` at its block
plus `WORKER_ID`'s `@DTPOFF`, its word not wrapping around (`PoolReady`), off the runtime's state.

`DispParts.areaRo_at`: an `AreaRo` of `n` bytes at offset `o` of a region of `ts`.
-/

namespace ProverX64V3Clmul.Mle.EvalPar

open NativeRustcX64 LeanVM.Parameters ProverX64V3Clmul.Runtime
open ProverAsm.Runtime hiding Disp
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.MleEvalPar
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt AreaRo mleDisp DispParts)

public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {rs ts ro : List (BitVec 64 × Nat)} {m : MachineData}

/-- **A region of `ts` is an `AreaRo`** at any offset `o`, from its `n` mapped bytes there. -/
theorem _root_.ProverX64V3Clmul.Mle.FillTab.DispParts.areaRo_at
    (h : DispParts rt S σ T pool wp cell sc rs ts ro m) {t : BitVec 64 × Nat} (ht : t ∈ ts) {o n : Nat}
    (hn : o + n ≤ t.2) (hm : Mapped m.dmem t.1 t.2) (hpos : 0 < n) :
    AreaRo S σ (mleDisp T pool wp cell sc σ.thr) sc.lines m (t.1 + BitVec.ofNat 64 o) n := by
  obtain ⟨-, hnw, hst, hg, how⟩ := h.areaRo ht le_rfl hm
  have hnw' := hnw
  unfold NoWrap at hnw'
  have hoN : (t.1 + BitVec.ofNat 64 o).toNat = t.1.toNat + o := EqTabSer.toNat_add (by omega)
  refine ⟨fun i hi ↦ ?_, by unfold NoWrap; rw [hoN]; omega, fun i hi ↦ ?_, GotApart.mono hg fun p hp ↦ ?_,
    fun i hi ↦ ?_⟩
  · rw [FillDbl.addr_ofNat_add]
    exact hm (o + i) (by omega)
  · rw [FillDbl.addr_ofNat_add]
    exact hst (o + i) (by omega)
  · rw [Runtime.inRange_iff (by rw [hoN]; omega), hoN] at hp
    rw [Runtime.inRange_iff hnw]
    omega
  · rw [FillDbl.addr_ofNat_add]
    exact how (o + i) (by omega)

end

public section

variable [Kraken.Labels] {rt : Runtime} {S Sc : Nat} {σ : RtState} {T : Nat}
  {pool wp cell : BitVec 64} {sc : Scratches} {table : List K} {point : List E} {m : MachineData}

/-- **What the job reads of the entry**, from the precondition, for the dispatch `mleDisp` of the
worker `0`, with `WORKER_ID`'s word not wrapping around. -/
theorem _root_.ProverAsm.Contract.Commit.MleEvalPar.MleEvalParPre.entJ
    (hpre : MleEvalParPre rt S σ T pool wp cell sc table point m) :
    EntJ S σ (mleDisp T pool wp cell sc σ.thr) sc.lines m := by
  have hp := hpre.parts
  obtain ⟨-, -, -, hpr, -, -, -, -, -, -, htab, hvt, hro, -, -, -, -, -, -, -, -, hwm, -, hwo⟩ := id hpre
  -- The three read-only regions the job reads.
  have hcT : (addrOf mleConst, 16) ∈ tableRegions oodTables ++
      vtableRegions (dispatchVtables (mleEvalVtables ++ fillEqVtables)) ++
      tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel] :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨(".LCPI756_0", reduceShuffleBytes),
      by simp [oodTables], by simp [mleConst, reduceShuffleBytes, addrOf]⟩))
  have hvT : (addrOf mleEvalVtableLabel, vtableCall + 8) ∈ tableRegions oodTables ++
      vtableRegions (dispatchVtables (mleEvalVtables ++ fillEqVtables)) ++
      tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel] :=
    List.mem_append_left _ (List.mem_append_right _ (by simp [vtableRegions, dispatchVtables, mleEvalVtables]))
  have hwT : (addrOf workerIdTlsIndexLabel, 16) ∈ tableRegions oodTables ++
      vtableRegions (dispatchVtables (mleEvalVtables ++ fillEqVtables)) ++
      tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel] :=
    List.mem_append_right _ (by simp [tlsIndexRegions])
  have hout : ∀ {r : BitVec 64 × Nat}, r ∈ [(addrOf workerIdTlsIndexLabel, 16), (addrOf mleConst, 16),
      (addrOf mleEvalVtableLabel, vtableCall + 8)] → ∀ {i : Nat}, i < r.2 →
      ¬ InRange (reg m .rdi) 24 (r.1 + BitVec.ofNat 64 i) := fun {r} hr {i} hi ↦ by
    refine hpre.out_apart ?_ hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;>
      simp [tlsIndexRegions, tableRegions, vtableRegions, dispatchVtables, oodTables,
        mleEvalVtables, fillEqVtables, mleConst, reduceShuffleBytes, addrOf]
  -- `.LCPI756_0`.
  have hT756 : (".LCPI756_0", reduceShuffleBytes) ∈ oodTables := by simp [oodTables]
  have hw756 := MleEval.tableWord htab hT756
  have hl16 : reduceShuffleBytes.length = 16 := by decide
  rw [MleEval.bytesVal_spill16, hl16] at hw756
  have hcw : EqEval.spillWord = mleConstWord := by decide +kernel
  rw [hcw] at hw756
  have hal : tableAlign ".LCPI756_0" = 16 := by decide
  rw [hal] at hw756
  -- The vtable's `call` slot.
  have hvs : VtableSlotAt m.dmem (addrOf mleEvalVtableLabel) vtableCall (Kraken.label! mleTrampoline) :=
    hvt (mleEvalVtableLabel, mleTrampoline) (by simp [mleEvalVtables, mleTrampoline])
  have hwt := hpr.1.2.2.2.2.1.symm
  refine {
    c16 := hw756.1
    cAl := hw756.2.1
    cA := hp.areaRo hcT le_rfl hw756.1.1
    cCell := fun j hj i hi hc ↦
      hp.sc_not_ts (FillTab.cell_mem sc hi) hcT hc (FillTab.inRange_add_of_lt hj)
    outC := fun i hi ↦ hout (r := (addrOf mleConst, 16)) (by simp) hi
    vtA := hp.areaRo_at hvT (o := vtableCall) le_rfl (hro _ (List.mem_append_left _ hvT)).1 (by decide)
    vt := hvs
    outVt := fun i hi ↦ by
      have := hout (r := (addrOf mleEvalVtableLabel, vtableCall + 8)) (by simp) (i := vtableCall + i)
        (by simp only; omega)
      rwa [← FillDbl.addr_ofNat_add] at this
    wtA := hp.areaRo hwT le_rfl hwm
    wtCell := fun j hj i hi hc ↦
      hp.sc_not_ts (FillTab.cell_mem sc hi) hwT hc (FillTab.inRange_add_of_lt hj)
    wtOff := hwo
    outWt := fun i hi ↦ hout (r := (addrOf workerIdTlsIndexLabel, 16)) (by simp) hi
    cellE := hwt
    cellNW := hpr.1.2.2.2.2.2.1
    cellOff := fun j hj ↦ by
      have hq : DispatchReads pool wp T cell m.dmem (cell + BitVec.ofNat 64 j) :=
        .inr (.inr (.inr (.inl (FillTab.inRange_add_of_lt hj))))
      exact ⟨(hp.reads hq).2.2.1, fun i hi ↦ ⟨fun hc ↦ hp.reads_not_sc hq (FillTab.cell_mem sc hi) hc,
        fun hl ↦ hp.reads_not_sc hq (FillTab.line_mem sc hi) hl⟩⟩ }

end

end ProverX64V3Clmul.Mle.EvalPar
