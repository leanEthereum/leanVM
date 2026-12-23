module

public import ProverX64V3Clmul.Mle.EvalPar.Layout
public import ProverX64V3Clmul.Mle.PackedEq.Call

/-!
# What the job reads of `mle_eval_par`'s entry (x86-64)

`MleEvalParPre.entJ`: from the precondition, `EntJ`: the trampoline's constant `.LCPI756_0` (a table
of `oodTables`), the job's vtable's `call` slot, `WORKER_ID`'s `tls_index` (a region of the
precondition's), each an `Area` apart from the result; the dispatcher's `WORKER_ID` at its block
plus `WORKER_ID`'s `@DTPOFF` (`PoolReady`), off the runtime's state. `WORKER_ID`'s word not wrapping
around is an input until `PoolReady` states it.

`DispParts.area_at`: an `Area` of `n` bytes at offset `o` of a region of `rs`.
-/

namespace ProverX64V3Clmul.Mle.EvalPar

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.MleEvalPar
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt Area mleDisp DispParts mleDisp_it)
open ProverX64V3Clmul.Mle.PackedEq (ne_of_apart)

public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {rs ro : List (BitVec 64 × Nat)} {m : MachineData}

/-- **A region of `rs` other than the four shared ones is an `Area`** at any offset `o`, from its
`n` mapped bytes there. -/
theorem _root_.ProverX64V3Clmul.Mle.FillTab.DispParts.area_at
    (h : DispParts rt S σ T pool wp cell sc rs ro m) {w0 : Nat} {r : BitVec 64 × Nat} (hr : r ∈ rs)
    (hit : r ≠ (sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)) (htl : r ≠ (addrOf inTaskTlsIndexLabel, 16))
    (hvt : r ≠ (addrOf FillTab.vtLabel, vtableCall + 8)) (hc : r ≠ (addrOf fillConst, 32)) {o n : Nat}
    (hpos : 0 < n) (hn : o + n ≤ r.2) (hm : Mapped m.dmem (r.1 + BitVec.ofNat 64 o) n) :
    Area S σ (mleDisp T pool wp cell w0 sc) sc.lines m (r.1 + BitVec.ofNat 64 o) n := by
  have hX := mleDisp_it T pool wp cell w0 sc
  obtain ⟨⟨hnw, hap⟩, ho, hg⟩ := h.regions.1 r hr
  have hnw' := hnw
  unfold NoWrap at hnw'
  have hoN : (r.1 + BitVec.ofNat 64 o).toNat = r.1.toNat + o := EqTabSer.toNat_add (by omega)
  have hin : ∀ i < n, InRange r.1 r.2 (r.1 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [FillDbl.addr_ofNat_add]; exact FillTab.inRange_add_of_lt (by omega)
  refine ⟨hm, by unfold NoWrap; rw [hoN]; omega, fun i hi ↦
    Fragment.not_scratchRet_of_offStack h.rt.1 ⟨hnw, hap⟩ (hin i hi), GotApart.mono hg fun p hp ↦ ?_,
    fun i hi ↦ ⟨by rw [FillDbl.addr_ofNat_add]; exact ho (o + i) (by omega), fun hq ↦ ?_⟩⟩
  · rw [Runtime.inRange_iff (by rw [hoN]; omega), hoN] at hp
    rw [Runtime.inRange_iff hnw]
    omega
  · have hq' := hin i hi
    set q := r.1 + BitVec.ofNat 64 o + BitVec.ofNat 64 i
    unfold Disp.Shared Disp.W PubBytes at hq
    rw [hX] at hq
    rcases hq with (⟨-, hpm⟩ | hq | ⟨j, hj, hl⟩) | (hs | hq | hcl) | hq | ⟨j, hj, hcl⟩ | hq | hq
    · exact h.reads_not_rs (.inl hpm) hr hq'
    · exact h.region_apart hr h.itMem hit hq' hq
    · exact h.sc_not_rs (FillTab.line_mem sc hj) hr hl hq'
    · exact h.reads_not_rs (DispParts.statics_reads hs) hr hq'
    · exact h.region_apart hr h.itMem hit hq' hq
    · exact h.reads_not_rs (.inr (.inr (.inr (.inl hcl)))) hr hq'
    · exact h.region_apart hr h.tlsMem.1 htl hq' hq
    · exact h.sc_not_rs (FillTab.cell_mem sc hj) hr hcl hq'
    · exact h.region_apart hr h.vtMem.1 hvt hq' (h.vtSlot_sub hq)
    · exact h.region_apart hr h.constMem.1 hc hq' hq

end

public section

variable [Kraken.Labels] {rt : Runtime} {S Sc : Nat} {σ : RtState} {T : Nat}
  {pool wp cell : BitVec 64} {sc : Scratches} {table : List K} {point : List E} {m : MachineData}

/-- **What the job reads of the entry**, from the precondition, for the dispatch `mleDisp` of the
worker `w0`, with `WORKER_ID`'s word not wrapping around. -/
theorem _root_.ProverAsm.Contract.Commit.MleEvalPar.MleEvalParPre.entJ
    (hpre : MleEvalParPre rt S σ T pool wp cell sc table point m) {w0 : Nat}
    (hcellNW : cell.toNat + 8 ≤ 2 ^ 64) :
    EntJ S σ (mleDisp T pool wp cell w0 sc) sc.lines m := by
  have hp := hpre.parts
  obtain ⟨-, -, -, hpr, -, -, -, -, -, -, htab, hvt, -, hrg, -, -, -, -, -, -, -, hwm, -, hwo⟩ := id hpre
  set rsL := mleRegions m table.length point.length ++ [(sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)] ++
    tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel] ++
    (tableRegions oodTables ++ vtableRegions (dispatchVtables (mleEvalVtables ++ fillEqVtables))) with hrsL
  have hpw : rsL.Pairwise fun r r' : BitVec 64 × Nat ↦ Apart r.1 r.2 r'.1 r'.2 := hrg.2
  have hlen : rsL.length = 15 := by
    simp [hrsL, mleRegions, tlsIndexRegions, tableRegions, vtableRegions, dispatchVtables, oodTables,
      mleEvalVtables, fillEqVtables]
  -- The regions' order: the result, the table, the point, `IN_TASK`, the two `tls_index`es, the
  -- tables (`.LCPI756_0` the 8th), the two vtables (`mle_eval_par`'s the 14th, `fill_eq_table`'s the
  -- 15th).
  have hap : ∀ i j (hi : i < rsL.length) (hj : j < rsL.length), i < j →
      Apart rsL[i].1 rsL[i].2 rsL[j].1 rsL[j].2 :=
    fun i j hi hj hij ↦ List.pairwise_iff_getElem.mp hpw i j hi hj hij
  have hmemR : ∀ {r : BitVec 64 × Nat}, r ∈ [(addrOf workerIdTlsIndexLabel, 16), (addrOf mleConst, 16),
      (addrOf mleEvalVtableLabel, vtableCall + 8)] →
      r ∈ rsL := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;>
      simp [hrsL, mleRegions, tlsIndexRegions, tableRegions, vtableRegions, dispatchVtables, oodTables,
        mleEvalVtables, fillEqVtables, mleConst, reduceShuffleBytes, addrOf]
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
  have hwt := (hpr.2.2.2.2).symm
  refine {
    c16 := hw756.1
    cAl := hw756.2.1
    cA := hp.area (r := (addrOf mleConst, 16)) (hmemR (by simp))
      (fun e ↦ by cases congrArg Prod.snd e)
      (fun e ↦ ne_of_apart (hap 4 7 (by rw [hlen]; decide) (by rw [hlen]; decide) (by decide)) (Nat.succ_pos _) e.symm)
      (fun e ↦ by have := congrArg Prod.snd e; simp [vtableCall] at this)
      (fun e ↦ by cases congrArg Prod.snd e) le_rfl hw756.1.1
    outC := fun i hi ↦ hout (r := (addrOf mleConst, 16)) (by simp) hi
    vtA := hp.area_at (r := (addrOf mleEvalVtableLabel, vtableCall + 8)) (hmemR (by simp))
      (fun e ↦ by have := congrArg Prod.snd e; simp [vtableCall] at this)
      (fun e ↦ by have := congrArg Prod.snd e; simp [vtableCall] at this)
      (fun e ↦ ne_of_apart (hap 13 14 (by rw [hlen]; decide) (by rw [hlen]; decide) (by decide)) (Nat.succ_pos _) e)
      (fun e ↦ by have := congrArg Prod.snd e; simp [vtableCall] at this) (o := vtableCall) (by decide) le_rfl
      hvs.1.1
    vt := hvs
    outVt := fun i hi ↦ by
      have := hout (r := (addrOf mleEvalVtableLabel, vtableCall + 8)) (by simp) (i := vtableCall + i)
        (by simp only; omega)
      rwa [← FillDbl.addr_ofNat_add] at this
    wtA := hp.area (r := (addrOf workerIdTlsIndexLabel, 16)) (hmemR (by simp))
      (fun e ↦ by cases congrArg Prod.snd e)
      (fun e ↦ ne_of_apart (hap 4 5 (by rw [hlen]; decide) (by rw [hlen]; decide) (by decide)) (Nat.succ_pos _) e.symm)
      (fun e ↦ by have := congrArg Prod.snd e; simp [vtableCall] at this)
      (fun e ↦ by cases congrArg Prod.snd e) le_rfl hwm
    wtOff := hwo
    outWt := fun i hi ↦ hout (r := (addrOf workerIdTlsIndexLabel, 16)) (by simp) hi
    cellE := hwt
    cellNW := hcellNW
    cellOff := fun j hj ↦ by
      have hq : DispatchReads pool wp T cell m.dmem (cell + BitVec.ofNat 64 j) :=
        .inr (.inr (.inr (.inl (FillTab.inRange_add_of_lt hj))))
      exact ⟨(hp.reads hq).2.2.1, fun i hi ↦ ⟨fun hc ↦ hp.reads_not_sc hq (FillTab.cell_mem sc hi) hc,
        fun hl ↦ hp.reads_not_sc hq (FillTab.line_mem sc hi) hl⟩⟩ }

end

end ProverX64V3Clmul.Mle.EvalPar
