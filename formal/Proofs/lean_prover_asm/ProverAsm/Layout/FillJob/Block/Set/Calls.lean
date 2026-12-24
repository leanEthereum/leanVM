module

public import ProverAsm.Layout.FillJob.Block.Set.Kit
public import ProverAsm.Layout.FillJob.Block.InitLeaf
public import ProverAsm.Layout.FillJob.Block.ClmulCall

/-!
# `SET`'s block closure: `OnceLock::initialize`'s calls

`clmul_set`: a leaf at `clmul`'s call likewise (`Block.clmulCall_step`), `TABLES` built: the facts after it get
every cut's, `TABLES` still built, the buffer and the bytes the claims read as at the cut.

`init_set`: a leaf at `OnceLock::initialize`'s call from a cut of `SET`'s shape (`SetCut`) to the cut after it
(`iC s`, adding no region, its dirty ranges `dirtyAll`), with `TABLES` unbuilt (`Block.init_leaf`): the run is at
the cut after it or at a stop. The facts there get every cut's (`Com`), `TABLES` built, the buffer and the bytes
the claims read as at the cut.
-/

namespace ProverAsm.Layout.FillJob.Block.Set

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowBlocks gPowTablesLabel TablesBuilt)
open ProverAsm.Contract.Layout.GPowInit (GPowInitSpec gPowInitializeLabel)
open ProverAsm.Bus.X64.LayoutTables (ClmulPost ClmulSpec clmulLabel)

@[expose] public section

section
variable [Host] {k : Nat} {B : Blk} {A Bc : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState} {Sc : Nat}

/-- **`TABLES`' 56 bytes at a leaf** from a cut past the start, its writes in the frame region: the cut's. -/
theorem t56_leaf (hpre : B.Pre) (hS8 : 8 ≤ B.S) (hc : SetCut A = true)
    (hA : At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) A P g st)
    {Sy : SState} {d : MachineData} (hm : Match (A.envAt k g st.data) Sy d) {buf : Bool}
    (hf : frameOk buf Sy = true) {p : BitVec 64} (hp : T56 p) : d.dmem.get? p = st.data.dmem.get? p := by
  have hww : writesWithin Sy [(0, 0, 2336)] = true := by
    simp only [frameOk, Bool.and_eq_true] at hf
    exact hf.1.1
  exact hm.sameOutside_within hA.wf hww p fun h => (frame_byte hpre hS8 (inLim_frame hc hA h)).2.2.1 hp

/-- **A byte the claims read but `TABLES`' 56, at a leaf** from a cut of `SET`'s shape, its writes in the frame
region: the start's. -/
theorem fillReads_leaf (hpre : B.Pre) (hS8 : 8 ≤ B.S) (hc : SetCut A = true)
    (hA : At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) A P g st)
    {Sy : SState} {d : MachineData} (hm : Match (A.envAt k g st.data) Sy d) {buf : Bool}
    (hf : frameOk buf Sy = true) {q : BitVec 64} (hq : FillReads .set B.y B.a q) (hT : ¬ T56 q) :
    d.dmem.get? q = B.m0.dmem.get? q := by
  have hww : writesWithin Sy [(0, 0, 2336)] = true := by
    simp only [frameOk, Bool.and_eq_true] at hf
    exact hf.1.1
  refine (hm.sameOutside_within hA.wf hww q fun h => ?_).trans (reads_same hpre hS8 hc hA hq hT)
  exact not_fillJ_of_frame hpre hS8 (inLim_frame hc hA h) (fillJ_of_reads hq)

omit [Host] in
/-- **A frame byte** (`o` from RSP at the start, below the frame's size). -/
theorem inFrame_off {o : Nat} (ho : o < FillJobSet.frameSize) :
    Block.InFrameB B.m0 FillJobSet.frameSize (rspOf B.m0 + BitVec.ofNat 64 o) := by
  rw [show o = o + 8 - 8 by omega, ← Fragment.fragBase_add B.m0 (by omega)]
  exact inRange_off _ (by omega)

omit [Host] in
/-- **The frame's live slots after a call** that leaves the frame region alone. -/
theorem keep_after {d1 d2 : MachineData}
    (hfr : ∀ q, Block.InFrameB B.m0 FillJobSet.frameSize q → d2.dmem.get? q = d1.dmem.get? q)
    (hkeep : ∀ o ∈ FillJobSet.keep, ∀ i < o.2, d1.dmem.get? (rspOf B.m0 + BitVec.ofNat 64 (o.1 + i)) =
      B.m0.dmem.get? (rspOf B.m0 + BitVec.ofNat 64 (o.1 + i))) :
    ∀ o ∈ FillJobSet.keep, ∀ i < o.2, d2.dmem.get? (rspOf B.m0 + BitVec.ofNat 64 (o.1 + i)) =
      B.m0.dmem.get? (rspOf B.m0 + BitVec.ofNat 64 (o.1 + i)) := fun o ho i hi => by
  have ho' : o.1 + o.2 ≤ FillJobSet.frameSize := by
    simp only [FillJobSet.keep, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide
  exact (hfr _ (inFrame_off (by omega))).trans (hkeep o ho i hi)

omit [Host] in
/-- **The buffer after a call** that leaves the frame region alone. -/
theorem buf_after {d1 d2 : MachineData}
    (hfr : ∀ q, Block.InFrameB B.m0 FillJobSet.frameSize q → d2.dmem.get? q = d1.dmem.get? q)
    {buf : ProverAsm.Model.Witness.Tables.Buf 8}
    (hbuf : BufAt d1.dmem (rspOf B.m0 + BitVec.ofNat 64 FillJobSet.bufOff) buf) :
    BufAt d2.dmem (rspOf B.m0 + BitVec.ofNat 64 FillJobSet.bufOff) buf := fun c hc => by
  refine ksAt_agree (hbuf c hc) fun j hj => ?_
  rw [Vector.length_toList] at hj
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  exact hfr _ (inFrame_off (by simp only [FillJobSet.bufOff, FillJobSet.frameSize,
    ProverAsm.Model.Witness.Tables.runRows] at hj ⊢; omega))

/-- **`OnceLock::initialize`'s call** from a cut `A` of `SET`'s shape to the cut `Bc` after it. -/
theorem init_set (hgi : GPowInitSpec B.rt Sc) (hSc : Sc + 8 ≤ B.S) (hpre : B.Pre) (hS8 : 8 ≤ B.S)
    (hc : SetCut A = true) (hc' : SetCut Bc = true) (hborn : A.born = [])
    (hA : At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) A P g st)
    (hcom : Com B st.data) {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    {i : Nat} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call gPowInitializeLabel i)) (hf : frameOk true Sy = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hi : Bc.i = i) {σ : List (Nat × Sym)} {p : Nat}
    (hok : callOk2 σ [] [] A Bc p Sy dirtyAll [(5, 0, 56)] [] = true) (hp : Bc.rs.length ≤ p)
    (h17 : ∀ d, Cfg.gC σ [] [] (A.envAt k g st.data) d 17 = g 17) (h22 : ∀ d, Cfg.gC σ [] [] (A.envAt k g st.data) d 22 = g 22)
    (hun : ¬ TablesBuilt st1.data.dmem) {buf : ProverAsm.Model.Witness.Tables.Buf 8}
    (hbuf : BufAt st.data.dmem (rspOf B.m0 + BitVec.ofNat 64 FillJobSet.bufOff) buf)
    (hal : ∀ st2 : MachineState, ∀ q ∈ Bc.aliases,
      q.1.eval (Bc.envAt k (Cfg.gC σ [] [] (A.envAt k g st.data) st2.data) st2.data) =
        (Bc.envAt k (Cfg.gC σ [] [] (A.envAt k g st.data) st2.data) st2.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ st2 : MachineState, ∀ q ∈ Bc.bounds,
      (q.1.eval (Bc.envAt k (Cfg.gC σ [] [] (A.envAt k g st.data) st2.data) st2.data)).toNat < q.2)
    (hP : ∀ st2 : MachineState, Com B st2.data → Built st2.data.dmem →
      BufAt st2.data.dmem (rspOf B.m0 + BitVec.ofNat 64 FillJobSet.bufOff) buf →
      (∀ q, B.a.reads q → st2.data.dmem.get? q = st.data.dmem.get? q) →
      P' (Cfg.gC σ [] [] (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 =>
      At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) Bc P'
        (Cfg.gC σ [] [] (A.envAt k g st.data) st2.data) st2 ∨ AtStop st2) st1 := by
  have hcom1 : Com B st1.data := com_leaf hpre hS8 hc hA hcom hm hf
  obtain ⟨hdf1, ⟨σr, hrt⟩, hkeep1⟩ := hcom1
  have hbuf1 := buf_leaf hpre hc hA hbuf hm hf
  have hd : A.dirty = dirtyAll := by
    simp only [SetCut, Bool.and_eq_true, beq_iff_eq] at hc
    exact hc.1.2
  have hd' : Bc.dirty = dirtyAll := by
    simp only [SetCut, Bool.and_eq_true, beq_iff_eq] at hc'
    exact hc'.1.2
  have hl5 : (A.envAt k g st.data).regions[5]? = some (addrOf gPowTablesLabel, 56) := by
    have h := hA.m.labels tLabel 5 (by
      simp only [SetCut, Bool.and_eq_true, beq_iff_eq] at hc
      show A.labels.lookup tLabel = some 5
      rw [hc.2]
      rfl)
    show (A.regions g)[5]? = _
    rw [Cut.regions_get, setCut_rs hc (by decide)]
    simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
    have hb5 : (A.envAt k g st.data).base 5 = g 22 := by
      show ((A.regions g)[5]?.map (·.1)).getD 0 = g 22
      rw [Cut.regions_get, setCut_rs hc (by decide)]
      rfl
    rw [← hb5, h]
    rfl
  have hT56 : ∀ q, T56 q ↔ InLim (A.envAt k g st.data) [(5, 0, 56)] q := by
    intro q
    have hnw : (addrOf gPowTablesLabel).toNat + 56 ≤ 2 ^ 64 := hA.wf.noWrap 5 _ _ hl5
    constructor
    · intro hq
      rw [show T56 q = InRange (addrOf gPowTablesLabel) 56 q from rfl, inRange_iff hnw] at hq
      exact ⟨(5, 0, 56), List.mem_singleton_self _, _, _, hl5, by simp; omega, hq.2⟩
    · rintro ⟨r, hr, b, sz, hb, h1, h2⟩
      simp only [List.mem_singleton] at hr
      subst hr
      rw [hl5, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      show InRange (addrOf gPowTablesLabel) 56 q
      rw [inRange_iff hnw]
      exact ⟨by simpa using h1, h2⟩
  have hrd : ∀ q, FillReads .set B.y B.a q → ¬ T56 q → st1.data.dmem.get? q = B.m0.dmem.get? q :=
    fun q hq hT => fillReads_leaf hpre hS8 hc hA hm hf hq hT
  have h0 : A.rs[0]? = some (17, FillJobSet.frameSize + 8) := setCut_rs hc (by decide)
  refine Block.init_leaf hgi hSc hS8 hpre hA h0 hborn hm hpc hrsp hi hok (fun q h => (hT56 q).mp h)
    (fun q h => (hT56 q).mpr h) hp hrt hun hdf1 hrd hal hbd (fun d q h => ?_) fun st2 σ' hrt' hdf2 hw hso => ?_
  · -- the dirty ranges
    refine (dirty_cov (H := fun _ _ => False) (g := g) (d := st.data) (d' := d) (l := dirtyAll ++ [(5, 0, 56)]) hc hc' (h17 d)
      (h22 d) (fun q hq => ?_) q ?_
      fun _ h => h).imp_right False.elim
    · simp only [List.mem_append, List.mem_singleton] at hq
      rcases hq with hq | rfl
      · exact hq
      · simp [dirtyAll]
    · rcases h with h | h
      · exact .inl (by rw [List.append_assoc] at h; exact h)
      · exact .inr h
  · -- the facts after the call
    have hfr : ∀ q, Block.InFrameB B.m0 FillJobSet.frameSize q → st2.data.dmem.get? q = st1.data.dmem.get? q :=
      fun q hq => (hso q fun h => by
        obtain ⟨-, hsome, hT, -⟩ := frame_byte hpre hS8 hq
        rcases h with h | h | h
        · exact hT h
        · exact outB_frame hq h
        · unfold Unm at h
          rw [Option.isNone_iff_eq_none.mp h] at hsome
          cases hsome)
    have hreads : ∀ q, B.a.reads q → st2.data.dmem.get? q = st.data.dmem.get? q := fun q hq => by
      have hT : ¬ T56 q := hpre.2.1.2.2.2.2.2.2.2.2.2.2.2.1 q (.inr hq)
      refine (hso q fun h => ?_).trans (reads_move hpre hS8 hc hA hm hf hq)
      rcases h with h | h | h
      · exact hT h
      · exact not_outB_of_fillReads hpre (fillReads_of_reads hq) h
      · have := FillInv.isSome hpre.2.1 (fillReads_of_reads hq)
        unfold Unm at h
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this
    exact hP st2 ⟨hdf2, ⟨σ', hrt'⟩, keep_after hfr hkeep1⟩ hw (buf_after hfr hbuf1) hreads

/-- **`clmul`'s call** from a cut `A` of `SET`'s shape to the cut `Bc` after it (adding no region), `TABLES` built;
`A`'s born regions off the stack below the frame. -/
theorem clmul_set (hcl : ClmulSpec Sc) (hSc : Sc + 8 ≤ B.S) (hpre : B.Pre) (hS8 : 8 ≤ B.S)
    (hc : SetCut A = true) (hc' : SetCut Bc = true)
    (hA : At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) A P g st)
    (hcom : Com B st.data) (hb : Built st.data.dmem)
    (hbornA : ∀ r ∈ A.born, ∀ b n, (A.regions g)[r]? = some (b, n) → ∀ j < n,
      ¬ scratch B.m0 B.S (b + BitVec.ofNat 64 j))
    {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    {i : Nat} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call clmulLabel i)) (hf : frameOk true Sy = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hi : Bc.i = i) {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)}
    {p : Nat} (hok : callOk2 σ res [] A Bc p Sy dirtyAll [] [] = true) (hp : Bc.rs.length ≤ p)
    (h17 : ∀ d, Cfg.gC σ res [] (A.envAt k g st.data) d 17 = g 17)
    (h22 : ∀ d, Cfg.gC σ res [] (A.envAt k g st.data) d 22 = g 22)
    (hal : ∀ st2 : MachineState, ∀ q ∈ Bc.aliases,
      q.1.eval (Bc.envAt k (Cfg.gC σ res [] (A.envAt k g st.data) st2.data) st2.data) =
        (Bc.envAt k (Cfg.gC σ res [] (A.envAt k g st.data) st2.data) st2.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ st2 : MachineState, ∀ q ∈ Bc.bounds,
      (q.1.eval (Bc.envAt k (Cfg.gC σ res [] (A.envAt k g st.data) st2.data) st2.data)).toNat < q.2)
    (hP : ∀ st2 : MachineState, ClmulPost Sc st1.data st2.data → Com B st2.data → Built st2.data.dmem →
      (∀ {bf : ProverAsm.Model.Witness.Tables.Buf 8},
        BufAt st.data.dmem (rspOf B.m0 + BitVec.ofNat 64 FillJobSet.bufOff) bf →
        BufAt st2.data.dmem (rspOf B.m0 + BitVec.ofNat 64 FillJobSet.bufOff) bf) →
      (∀ q, B.a.reads q → st2.data.dmem.get? q = st.data.dmem.get? q) →
      P' (Cfg.gC σ res [] (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 =>
      At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) Bc P'
        (Cfg.gC σ res [] (A.envAt k g st.data) st2.data) st2) st1 := by
  have hcom1 : Com B st1.data := com_leaf hpre hS8 hc hA hcom hm hf
  obtain ⟨hdf1, ⟨σr, hrt⟩, hkeep1⟩ := hcom1
  have hb1 : Built st1.data.dmem := built_agree hb fun q hq => t56_leaf hpre hS8 hc hA hm hf hq
  have hinv := hpre.2.1
  have hstk : StackOk B.m0 B.S := hpre.2.2.2.2.1
  have hnw : NoWrap (rspOf B.m0) FillJobSet.frameSize := hpre.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h0 : A.rs[0]? = some (17, FillJobSet.frameSize + 8) := setCut_rs hc (by decide)
  have hrsp1 : rspOf st1.data = Fragment.fragBase B.m0 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) hrsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (Fragment.region0 hA h0 st.data)]
    exact BitVec.add_zero _
  have hsc : ∀ q, scratch st1.data Sc q → scratch B.m0 B.S q ∧ ¬ Block.InFrameB B.m0 FillJobSet.frameSize q :=
    fun q h => Block.scratch_below hrsp1 hSc hstk.1 hnw h
  have hnT : ∀ q, InRegions (fillEnvRegions .set B.y ++ fillRodata) q → ¬ T56 q := fun q h =>
    hinv.2.2.2.2.2.2.2.2.2.2.2.1 q (.inl h)
  have hcR : ∀ c ∈ ProverAsm.Statement.Bus.clmulRodata, ∀ j < c.2.length,
      InRegions (fillEnvRegions .set B.y ++ fillRodata) ((Kraken.label! c.1).toBitVec + BitVec.ofNat 64 j) :=
    fun t ht j hj => Block.clmul_rodata ⟨_, List.mem_map.mpr ⟨t, ht, rfl⟩, inRange_off _ hj⟩
  refine Block.clmulCall_step hcl hSc hstk hnw (tablesAt_of_pre hpre Block.clmulRodata_sub (by decide)) hA h0 hm
    hpc hrsp hi hok (fun t ht j hj => fillReads_leaf hpre hS8 hc hA hm hf (.inl (hcR t ht j hj))
      (hnT _ (hcR t ht j hj))) (fun r b n hr j hj hs => ?_) (fun st2 _ => fresh2_none hp) (fun st2 _ => hal st2) ?_ ?_ ?_
  · -- `A`'s regions are off `clmul`'s stack
    by_cases hbr : r ∈ A.born
    · exact hbornA r hbr b n hr j hj (hsc _ hs).1
    · exact hA.outer r b n hr hbr j hj (Block.scratch_outB hrsp1 hSc hstk.1 hnw hs)
  · exact fun st2 _ => hbd st2
  · -- the dirty ranges
    intro d q h
    refine (dirty_cov (H := fun _ _ => False) (g := g) (d := st.data) (d' := d) (l := dirtyAll) hc hc' (h17 d)
      (h22 d) (fun q hq => hq) q ?_ fun _ h => h).imp_right False.elim
    rcases h with h | h
    · exact .inl (by simpa only [List.append_nil] using h)
    · exact .inr h
  · -- the facts after the call
    intro st2 hq
    have hq' := hq
    obtain ⟨⟨-, hk12⟩, -, -, hso, hdf2⟩ := hq'
    have hst : ∀ q, ¬ scratch B.m0 B.S q → st2.data.dmem.get? q = st1.data.dmem.get? q := fun q hq =>
      hso q fun h => hq (hsc q h).1
    have hfr : ∀ q, Block.InFrameB B.m0 FillJobSet.frameSize q → st2.data.dmem.get? q = st1.data.dmem.get? q :=
      fun q hq => hso q fun h => (hsc q h).2 hq
    have hreads : ∀ q, B.a.reads q → st2.data.dmem.get? q = st.data.dmem.get? q := fun q hq =>
      (hst q fun h => hpre.2.2.2.2.2.2.2.2.2.2.1 q (.inl (Block.scratchRet_of_scratch h))
        (fillJ_of_reads (fillReads_of_reads hq))).trans (reads_move hpre hS8 hc hA hm hf hq)
    refine hP st2 hq ⟨hdf2.trans hdf1, ⟨σr, hrt.frame hk12 hso fun q h => ?_⟩, keep_after hfr hkeep1⟩
      (built_agree hb1 fun q hT => hst q fun h => (Block.stack_byte hpre hS8 h).2.2.1 hT)
      (fun h => buf_after hfr (buf_leaf hpre hc hA h hm hf)) hreads
    obtain ⟨hoff, hsome, hT, hbl⟩ := Block.stack_byte hpre hS8 (hsc q h).1
    exact ⟨hrt.offRt hoff hsome, hT, hrt.not_blocks hoff hsome hbl, hsome⟩

end

end

end ProverAsm.Layout.FillJob.Block.Set
