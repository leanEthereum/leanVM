module

public import ProverX64V3Clmul.Mle.EvalPar.Start

/-!
# What `mle_eval_par`'s run reads of its entry (x86-64)

`Ent`: the entry's `Base`, the point and the table as areas (`Area`) holding their values, the
constants `fill_eq_table` reads (`fill_eq_doubling`'s), all apart from the result; the facts the
entry's asserts established. `MleEvalParPre.ent` gives it at the call of `packed_eq`.

`Mid.area_keep`: an area of the entry apart from the result keeps its bytes through the run.
`Mid.area_call`: an area of the entry, as a callee from the frame's base sees it.
-/

namespace ProverX64V3Clmul.Mle.EvalPar

open NativeRustcX64 LeanVM.Parameters LeanVM.Prover ProverX64V3Clmul.Runtime
open ProverAsm.Runtime hiding Disp
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.MleEvalPar
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt Area AreaRo Born Gf mleDisp DispParts)
open ProverX64V3Clmul.Mle.FillDbl (oneConst spill32 spill16 spill32Word)
open ProverX64V3Clmul.Mle.EqEval (EsAt spillWord)
open ProverX64V3Clmul.KeccakGkr (Frame scratch_iff)
open ProverX64V3Clmul.Mle.EqTabSer (toNat_add toNat_sub_of eq_add_of_inRange)

@[expose] public section

/-- **What the run reads of its entry.** -/
structure Ent [Kraken.Labels] (rt : Runtime) (S Sc : Nat) (σ : RtState) (X : Disp)
    (lines : Nat → BitVec 64 × Nat) (m0 : MachineData) (table : List K) (point : List E) : Prop where
  base : Base rt S Sc σ X lines m0
  hSc : 160 ≤ Sc
  rsp16 : (rspOf m0).toNat % 16 = 8
  len : (reg m0 .rdx).toNat = table.length
  n : (reg m0 .r8).toNat = point.length
  n63 : point.length ≤ 63
  n3 : 3 ≤ point.length
  len_ne : table.length ≠ 0
  len_le : table.length ≤ 2 ^ point.length
  dvd : table.length % 2 ^ min point.length 10 = 0
  ptA : Area S σ X lines m0 (reg m0 .rcx) (24 * point.length)
  ptAt : EsAt m0.dmem (reg m0 .rcx) point
  tbA : Area S σ X lines m0 (reg m0 .rsi) (8 * table.length)
  tbAt : KsAt m0.dmem (reg m0 .rsi) table
  one : WordAt m0.dmem (addrOf oneConst) 16 1
  oneA : AreaRo S σ X lines m0 (addrOf oneConst) 16
  s32 : WordAt m0.dmem (addrOf spill32) 32 spill32Word
  s32Al : (addrOf spill32).toNat % 32 = 0
  s32A : AreaRo S σ X lines m0 (addrOf spill32) 32
  s16 : WordAt m0.dmem (addrOf spill16) 16 spillWord
  s16Al : (addrOf spill16).toNat % 16 = 0
  s16A : AreaRo S σ X lines m0 (addrOf spill16) 16
  /-- The statics a dispatch reads are apart from the runtime's GOT slots. -/
  staticsGot : ∀ q, Statics q → GotApart q 1
  /-- The areas are apart from the result. -/
  outPt : ∀ i < 24 * point.length, ¬ InRange (reg m0 .rdi) 24 (reg m0 .rcx + BitVec.ofNat 64 i)
  outTb : ∀ i < 8 * table.length, ¬ InRange (reg m0 .rdi) 24 (reg m0 .rsi + BitVec.ofNat 64 i)
  outOne : ∀ i < 16, ¬ InRange (reg m0 .rdi) 24 (addrOf oneConst + BitVec.ofNat 64 i)
  outS32 : ∀ i < 32, ¬ InRange (reg m0 .rdi) 24 (addrOf spill32 + BitVec.ofNat 64 i)
  outS16 : ∀ i < 16, ¬ InRange (reg m0 .rdi) 24 (addrOf spill16 + BitVec.ofNat 64 i)
  /-- Not a whole table below `PAR_THRESHOLD` (that one goes to `mle_eval`). -/
  big : ¬ (table.length = 2 ^ point.length ∧ table.length < ProverAsm.Mle.parThreshold)

end

/-! ## From the precondition -/

public section

variable [Kraken.Labels] {rt : Runtime} {S Sc : Nat} {σ : RtState} {T : Nat}
  {pool wp cell : BitVec 64} {sc : Scratches} {table : List K} {point : List E} {m : MachineData}

/-- A region after the result's in `rs ++ ro` is apart from it. -/
theorem _root_.ProverAsm.Contract.Commit.MleEvalPar.MleEvalParPre.out_apart
    (hpre : MleEvalParPre rt S σ T pool wp cell sc table point m)
    {r : BitVec 64 × Nat} (hr : r ∈ [(reg m .rsi, 8 * table.length), (reg m .rcx, 24 * point.length),
      (sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)] ++
      (tableRegions oodTables ++ vtableRegions (dispatchVtables (mleEvalVtables ++ fillEqVtables)) ++
        tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel]))
    {i : Nat} (hi : i < r.2) : ¬ InRange (reg m .rdi) 24 (r.1 + BitVec.ofNat 64 i) := by
  have hrg : RegionsRo σ m S ((reg m .rdi, 24) :: [(reg m .rsi, 8 * table.length), (reg m .rcx, 24 * point.length),
        (sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)])
      (tableRegions oodTables ++ vtableRegions (dispatchVtables (mleEvalVtables ++ fillEqVtables)) ++
        tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel]) :=
    hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  -- A writable region is apart from the result by `Regions`, a read-only one by `RegionsRo`.
  obtain ⟨hap, h1⟩ : Apart (reg m .rdi) 24 r.1 r.2 ∧ NoWrap r.1 r.2 := by
    rcases List.mem_append.mp hr with hr' | hr'
    · exact ⟨(List.pairwise_cons.mp hrg.1.2).1 r hr', (hrg.1.1 r (List.mem_cons_of_mem _ hr')).1.1⟩
    · have : Apart r.1 r.2 (reg m .rdi) 24 := hrg.2.2 r hr' _ List.mem_cons_self
      exact ⟨by unfold Apart at this ⊢; omega, (hrg.2.1 r hr').1.1⟩
  have h0 := (hrg.1.1 _ List.mem_cons_self).1.1
  exact fun hq ↦ not_both_of_apart hap h0 h1 hq (FillTab.inRange_add_of_lt hi)

/-- **The entry's facts** at the call of `packed_eq`, for the dispatch `mleDisp`. -/
theorem _root_.ProverAsm.Contract.Commit.MleEvalPar.MleEvalParPre.ent (hpre : MleEvalParPre rt S σ T pool wp cell sc table point m)
    (hS : stackNeed Sc ≤ S) (hSc : 160 ≤ Sc)
    (hne : (reg m .rdx).toNat ≠ 0) (hle : (reg m .rdx).toNat ≤ 2 ^ (reg m .r8).toNat)
    (hn3 : 3 ≤ (reg m .r8).toNat) (hdvd : (reg m .rdx).toNat % 2 ^ min (reg m .r8).toNat 10 = 0)
    (hbig : ¬ ((reg m .rdx).toNat < 4096 ∧ (reg m .rdx).toNat = 2 ^ (reg m .r8).toNat)) :
    Ent rt S Sc σ (mleDisp T pool wp cell sc σ.thr) sc.lines m table point := by
  have hp := hpre.parts
  obtain ⟨-, hal16, -, -, htb, hlen, hpt, hpl, hle63, -, htab, -, -, hrg, -, -, -, -, -, -, -⟩ := id hpre
  have hptR := hrg.1.1 (reg m .rcx, 24 * point.length) (by simp [mleRegions])
  have htbR := hrg.1.1 (reg m .rsi, 8 * table.length) (by simp [mleRegions])
  have hlen' : (reg m .rdx).toNat = table.length := hlen
  have hn' : (reg m .r8).toNat = point.length := hpl
  have hptMap : Mapped m.dmem (reg m .rcx) (24 * point.length) := fun i hi ↦ by
    have hi' : i < (point.flatMap E.toBytes).length := by rw [length_flatMap_E]; omega
    rw [hpt i hi']
    rfl
  have htbMap : Mapped m.dmem (reg m .rsi) (8 * table.length) := fun i hi ↦ by
    have hi' : i < (table.flatMap K.toBytes).length := by rw [length_flatMap_K]; omega
    rw [htb.2 i hi']
    rfl
  obtain ⟨hone, honeA, hs32, hs32Al, hs32A, hs16, hs16Al, hs16A⟩ :=
    PackedEq.consts_of_parts hp (fun _ h ↦ List.mem_append_left _ (List.mem_append_left _ h)) htab
  have hcm : ∀ {l : Label} {bs : List UInt8}, (l, bs) ∈ oodTables →
      ((Kraken.label! l).toBitVec, bs.length) ∈ [(reg m .rsi, 8 * table.length), (reg m .rcx, 24 * point.length),
        (sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)] ++
        (tableRegions oodTables ++ vtableRegions (dispatchVtables (mleEvalVtables ++ fillEqVtables)) ++
          tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel]) :=
    fun h ↦ List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, h, rfl⟩)))
  refine ⟨hpre.base hS, hSc, hal16, hlen, hpl, hle63, by omega, by omega, by rw [← hn', ← hlen']; exact hle, by rw [← hn', ← hlen']; exact hdvd,
    PackedEq.area_of_arg hp (r := (reg m .rcx, 24 * point.length)) (by simp [mleRegions])
      (by show 0 < 24 * point.length; omega) le_rfl hptMap,
    MleEval.esAt_of_flatMap hptR.1.1 hpt,
    PackedEq.area_of_arg hp (r := (reg m .rsi, 8 * table.length)) (by simp [mleRegions])
      (by show 0 < 8 * table.length; omega) le_rfl htbMap,
    htb, hone, honeA, hs32, hs32Al, hs32A, hs16, hs16Al, hs16A,
    fun q hq ↦ (hp.reads (FillTab.DispParts.statics_reads hq)).2.2.1,
    fun i hi ↦ hpre.out_apart (r := (reg m .rcx, 24 * point.length)) (by simp) hi,
    fun i hi ↦ hpre.out_apart (r := (reg m .rsi, 8 * table.length)) (by simp) hi,
    fun i hi ↦ hpre.out_apart (hcm (l := oneConst)
      (bs := LeanVM.Protocol.KeccakHash.wordBytes 1 ++ List.replicate 16 0) (by simp [oodTables, oneConst]))
      (Nat.lt_of_lt_of_le hi (by simp only; decide)),
    fun i hi ↦ hpre.out_apart (hcm (l := spill32) (bs := layersShuffleBytes) (by simp [oodTables, spill32]))
      (Nat.lt_of_lt_of_le hi (by simp only; decide)),
    fun i hi ↦ hpre.out_apart (hcm (l := spill16) (bs := reduceShuffleBytes) (by simp [oodTables, spill16]))
      (Nat.lt_of_lt_of_le hi (by simp only; decide)),
    fun ⟨h1, h2⟩ ↦ hbig ⟨by rw [hlen']; exact h2, by rw [hlen', hn']; exact h1⟩⟩

end

/-! ## The entry's areas through the run -/

public section

variable [Kraken.Labels] {rt : Runtime} {S Sc : Nat} {σ : RtState} {X : Disp}
  {lines : Nat → BitVec 64 × Nat} {m0 : MachineData} {σc : RtState}
  {linesc : Nat → BitVec 64 × Nat} {m : MachineData}

/-- **An area apart from the result keeps its bytes**: the run writes none of them. -/
theorem Mid.area_keep (h : Mid rt S σ X lines m0 σc linesc m) {a : BitVec 64} {n : Nat}
    (ha : Area S σ X lines m0 a n) (hap : ∀ i < n, ¬ InRange (reg m0 .rdi) 24 (a + BitVec.ofNat 64 i)) :
    ∀ i < n, m.dmem.get? (a + BitVec.ofNat 64 i) = m0.dmem.get? (a + BitVec.ofNat 64 i) := by
  intro i hi
  obtain ⟨h1, h2, h3⟩ := ha.off hi
  refine h.keep h1 h2 fun hw ↦ ?_
  rcases hw with hw | hw | hw | hw
  · exact ha.2.2.1 i hi (FillTab.scratchRet_of_scratch hw)
  · exact hap i hi hw
  · exact h3 (.inl hw)
  · exact hw.elim h2 (KeccakGkr.not_isNone_of_isSome h1)

theorem Mid.area_word (h : Mid rt S σ X lines m0 σc linesc m) {a : BitVec 64} {n v : Nat}
    (ha : Area S σ X lines m0 a n) (hap : ∀ i < n, ¬ InRange (reg m0 .rdi) 24 (a + BitVec.ofNat 64 i))
    (hw : WordAt m0.dmem a n v) : WordAt m.dmem a n v :=
  hw.of_agree (h.area_keep ha hap)

/-- **A read-only area apart from the result keeps its bytes**: the run writes none of them (only `¬ X.W` is
needed: `Wf` is the stack, the result, what the dispatch writes and `Born` bytes). -/
theorem Mid.areaRo_keep (h : Mid rt S σ X lines m0 σc linesc m) {a : BitVec 64} {n : Nat}
    (ha : AreaRo S σ X lines m0 a n) (hap : ∀ i < n, ¬ InRange (reg m0 .rdi) 24 (a + BitVec.ofNat 64 i)) :
    ∀ i < n, m.dmem.get? (a + BitVec.ofNat 64 i) = m0.dmem.get? (a + BitVec.ofNat 64 i) := by
  intro i hi
  obtain ⟨h1, h2, h3⟩ := ha.off hi
  refine h.keep h1 h2 fun hw ↦ ?_
  rcases hw with hw | hw | hw | hw
  · exact ha.2.2.1 i hi (FillTab.scratchRet_of_scratch hw)
  · exact hap i hi hw
  · exact h3 hw
  · exact hw.elim h2 (KeccakGkr.not_isNone_of_isSome h1)

theorem Mid.areaRo_word (h : Mid rt S σ X lines m0 σc linesc m) {a : BitVec 64} {n v : Nat}
    (ha : AreaRo S σ X lines m0 a n) (hap : ∀ i < n, ¬ InRange (reg m0 .rdi) 24 (a + BitVec.ofNat 64 i))
    (hw : WordAt m0.dmem a n v) : WordAt m.dmem a n v :=
  hw.of_agree (h.areaRo_keep ha hap)

/-- **An area, as a callee from the frame's base sees it**: `n'` of its bytes from `o`, with
`S - 304` bytes of stack. -/
theorem Mid.area_call (h : Mid rt S σ X lines m0 σc linesc m) (hb0 : Base rt S Sc σ X lines m0)
    (hrsp : rspOf m = fb m0) {a : BitVec 64} {n : Nat}
    (ha : Area S σ X lines m0 a n) {o n' : Nat} (hon : o + n' ≤ n) (hn' : 0 < n') :
    Area (S - 304) σc X linesc m (a + BitVec.ofNat 64 o) n' := by
  obtain ⟨hS, h1, h2, h5, h6⟩ := hb0.geo
  unfold stackNeed at hS
  obtain ⟨-, hnw, hst, hgot, -⟩ := id ha
  unfold NoWrap at hnw
  refine ⟨fun i hi ↦ by rw [FillDbl.addr_ofNat_add]; exact h.area_mapped ha _ (by omega),
    by unfold NoWrap; rw [toNat_add (by omega)]; omega, fun i hi hs ↦ ?_,
    fun l hl i hi hin ↦ hgot l hl i hi ?_, fun i hi ↦ ?_⟩
  · rw [FillDbl.addr_ofNat_add] at hs
    exact hst (o + i) (by omega) (hb0.callee_scratchRet hrsp (by omega) hs).1
  · exact FillTab.inRange_of_sub ha.2.1 hn' hon hin
  · rw [FillDbl.addr_ofNat_add]
    obtain ⟨h1, h2, h3⟩ := Area.off ha (i := o + i) (by omega)
    exact ⟨h.not_own h1 h2 h3, h.not_shared h1 h2 h3⟩

/-- **A read-only area, as a callee from the frame's base sees it**: `n'` of its bytes from `o`, with `S - 304`
bytes of stack. Only `¬ X.W` carries over (`Mid.not_W`, `Mid.not_ownW`). -/
theorem Mid.areaRo_call (h : Mid rt S σ X lines m0 σc linesc m) (hb0 : Base rt S Sc σ X lines m0)
    (hrsp : rspOf m = fb m0) {a : BitVec 64} {n : Nat}
    (ha : AreaRo S σ X lines m0 a n) {o n' : Nat} (hon : o + n' ≤ n) (hn' : 0 < n') :
    AreaRo (S - 304) σc X linesc m (a + BitVec.ofNat 64 o) n' := by
  obtain ⟨hS, h1, h2, h5, h6⟩ := hb0.geo
  unfold stackNeed at hS
  obtain ⟨-, hnw, hst, hgot, -⟩ := id ha
  unfold NoWrap at hnw
  refine ⟨fun i hi ↦ by rw [FillDbl.addr_ofNat_add]; exact h.areaRo_mapped ha _ (by omega),
    by unfold NoWrap; rw [toNat_add (by omega)]; omega, fun i hi hs ↦ ?_,
    fun l hl i hi hin ↦ hgot l hl i hi ?_, fun i hi ↦ ?_⟩
  · rw [FillDbl.addr_ofNat_add] at hs
    exact hst (o + i) (by omega) (hb0.callee_scratchRet hrsp (by omega) hs).1
  · exact FillTab.inRange_of_sub ha.2.1 hn' hon hin
  · rw [FillDbl.addr_ofNat_add]
    obtain ⟨h1, h2, h3⟩ := FillTab.AreaRo.off ha (i := o + i) (by omega)
    exact ⟨h.not_ownW h1 h2 h3, h.not_W h1 h2 h3⟩

end

end ProverX64V3Clmul.Mle.EvalPar
