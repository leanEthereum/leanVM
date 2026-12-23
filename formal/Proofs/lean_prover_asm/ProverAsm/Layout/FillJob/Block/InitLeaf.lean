module

public import ProverAsm.Layout.FillJob.Block.InitCall
public import ProverAsm.Layout.FillJob.Block.Ends
public import ProverAsm.Bus.X64.LayoutTables.Kit

/-!
# The fills' block closures: a leaf at `OnceLock::initialize`'s call

`init_leaf`: a walk's leaf from cut `A` of a block closure (region 0 the frame region, no born region) at the call
of `TABLES`' initializer (`GPowInitSpec`, entered at the frame's base with `Sc + 8 ≤ S` bytes of stack, `TABLES`
unbuilt), to the cut `B` after it that adds no region: the run is at `B` or at a stop. `B`'s facts get the runtime
after the call (`BlockRtAt`), the direction flag clear, `TABLES`' `Once` word `0` and memory changed only in
`TABLES`' 56 bytes, the outer memory and the bytes unmapped at the start.

What the initializer's precondition reads at the call, the vtable's slot and `clmul`'s tables, are bytes the
claims read (`FillReads`), so the caller gives that those are the start's at the call (`hrd`).
-/

namespace ProverAsm.Layout.FillJob.Block

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowBlocks gPowTablesLabel TablesBuilt gPowInitVtableLabel GPowInitVtableAt)
open ProverAsm.Contract.Layout.GPowInit (GPowInitSpec gPowInitializeLabel)
open ProverAsm.Model.Witness.Tables (TableKind)

@[expose] public section

/-- `clmul`'s constants, as the bus's and the fills' statements list them. -/
theorem clmulRodata_eq : ProverAsm.Statement.Bus.clmulRodata = ProverAsm.Statement.Build.X64.clmulTables := by
  decide +kernel

/-- `clmul`'s tables are among the fills' tables. -/
theorem clmulRodata_sub : ∀ t ∈ ProverAsm.Statement.Bus.clmulRodata,
    t ∈ ProverAsm.Statement.Build.X64.tableFillTables ++ ProverAsm.Statement.Build.X64.unwrittenCellTables ++
      ProverAsm.Statement.Keccak.keccakFTables := fun t ht => by
  rw [clmulRodata_eq] at ht
  exact List.mem_append_left _ (List.mem_append_left _ (by
    unfold ProverAsm.Statement.Build.X64.tableFillTables
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ht)))))

section
variable [Kraken.Labels] {kind : TableKind} {y : FillEnv}

/-- A byte of `clmul`'s tables is one of the fills' read-only data. -/
theorem clmul_rodata {p : BitVec 64} (h : InRegions (ProverAsm.Statement.tableRegions ProverAsm.Statement.Bus.clmulRodata) p) :
    InRegions (fillEnvRegions kind y ++ fillRodata) p := by
  obtain ⟨r, hr, hin⟩ := h
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
  exact ⟨_, List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨t, clmulRodata_sub t ht, rfl⟩)),
    hin⟩

/-- A byte of the initializer's vtable is one of the fills' read-only data. -/
theorem vtable_rodata {p : BitVec 64} (h : InRange (addrOf gPowInitVtableLabel) 40 p) :
    InRegions (fillEnvRegions kind y ++ fillRodata) p :=
  ⟨(addrOf gPowInitVtableLabel, 40), List.mem_append_right _ (List.mem_append_right _ (by simp)), h⟩

end

section
variable [Host] {rt : Runtime} {S frameSize bufOff Sc : Nat} {kind : TableKind}
  {FrameAt : FillEnv → FillArgs → Nat → MachineData → Prop} {T : Nat} {tbs : Nat → BitVec 64} {off : Nat}
  {y : FillEnv} {a : FillArgs} {Fresh : BitVec 64 → Prop} {d0 : DataMem} {σ0 : RtState} {lines0 : Nat → BitVec 64 × Nat} {t : Nat}
  {m0 : MachineData} {k : Nat}
  {H H' : (Nat → BitVec 64) → BitVec 64 → Prop} {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **A leaf at `OnceLock::initialize`'s call** from cut `A` to the cut `B` after it (adding no region): the run is
at `B` or at a stop. -/
theorem init_leaf (hgi : GPowInitSpec rt Sc) (hSc : Sc + 8 ≤ S) (hS8 : 8 ≤ S)
    (hpre : FillBlockPre rt S frameSize bufOff kind FrameAt T tbs off y a Fresh d0 σ0 lines0 t m0)
    (hA : At2 k m0 8 (OutB S frameSize σ0 T lines0 m0) H A P g st)
    (h0 : A.rs[0]? = some (17, frameSize + 8)) (hborn : A.born = []) {Sy : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call gPowInitializeLabel i))
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hi : B.i = i) {σ : List (Nat × Sym)} {p : Nat}
    {lim clim : List (Nat × Nat × Nat)} (hok : callOk2 σ [] [] A B p Sy lim clim [] = true)
    (hT : ∀ q, T56 q → InLim (A.envAt k g st.data) clim q)
    (hT' : ∀ q, InLim (A.envAt k g st.data) clim q → T56 q) (hp : B.rs.length ≤ p) {σr : RtState}
    (hrt : BlockRtAt rt T tbs off σ0 lines0 m0.dmem σr st1.data.dmem) (hun : ¬ TablesBuilt st1.data.dmem)
    (hdf : st1.data.df = false)
    (hrd : ∀ q, FillReads kind y a q → ¬ T56 q → st1.data.dmem.get? q = m0.dmem.get? q)
    (hal : ∀ st2 : MachineState, ∀ q ∈ B.aliases,
      q.1.eval (B.envAt k (gC σ [] [] (A.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gC σ [] [] (A.envAt k g st.data) st2.data) st2.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ st2 : MachineState, ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt k (gC σ [] [] (A.envAt k g st.data) st2.data) st2.data)).toNat < q.2)
    (hcov : ∀ (d : MachineData) q, InLim (A.envAt k g st.data) (A.dirty ++ lim ++ clim) q ∨ H g q →
      InLim (B.envAt k (gC σ [] [] (A.envAt k g st.data) d) d) B.dirty q ∨
        H' (gC σ [] [] (A.envAt k g st.data) d) q ∨ OutB S frameSize σ0 T lines0 m0 q ∨ Unm m0 q)
    (hP : ∀ (st2 : MachineState) (σ' : RtState), BlockRtAt rt T tbs off σ0 lines0 m0.dmem σ' st2.data.dmem →
      st2.data.df = false → WordAt st2.data.dmem (addrOf gPowTablesLabel + 48#64) 4 0 →
      SameOutside st1.data.dmem st2.data.dmem (fun q => T56 q ∨ OutB S frameSize σ0 T lines0 m0 q ∨ Unm m0 q) →
      P' (gC σ [] [] (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 =>
      At2 k m0 8 (OutB S frameSize σ0 T lines0 m0) H' B P' (gC σ [] [] (A.envAt k g st.data) st2.data) st2 ∨
        AtStop st2) st1 := by
  have hinv : FillInv kind y a Fresh d0 m0.dmem := hpre.2.1
  have hstk : StackOk m0 S := hpre.2.2.2.2.1
  have hnw : NoWrap (rspOf m0) frameSize := hpre.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hal16 : (rspOf m0).toNat % 16 = 0 := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnf : ∀ q, scratchRet m0 S q ∨ InRange (rspOf m0) frameSize q → ¬ FillJ kind y a q :=
    hpre.2.2.2.2.2.2.2.2.2.2.1
  have hoff : ∀ q, FillJ kind y a q ∨ scratchRet m0 S q ∨ InRange (rspOf m0) frameSize q →
      OffRt σ0 T tbs off lines0 q := hpre.2.2.2.2.2.2.2.2.2.1
  have hnT : ∀ q, InRegions (fillEnvRegions kind y ++ fillRodata) q → ¬ T56 q := fun q h =>
    hinv.2.2.2.2.2.2.2.2.2.2.2.1 q (.inl h)
  have hr0 := Fragment.region0 hA h0 st.data
  have hrsp1 : rspOf st1.data = Fragment.fragBase m0 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) hrsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hr0]
    exact BitVec.add_zero _
  have hk1 : Kept m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  obtain ⟨hstkOff, hTOff, hfrOff⟩ := offs_of_pre hpre hS8
  -- the initializer's vtable at the call
  have hvt0 : GPowInitVtableAt m0.dmem := hinv.2.2.2.2.2.2.2.1
  have hvnw40 : NoWrap (addrOf gPowInitVtableLabel) 40 := hvt0.2
  have hvt : GPowInitVtableAt st1.data.dmem := by
    refine ⟨wordAt_agree hvt0.1 fun j hj => ?_, hvt0.2⟩
    have hin : InRange (addrOf gPowInitVtableLabel) 40
        (addrOf gPowInitVtableLabel + BitVec.ofNat 64 32 + BitVec.ofNat 64 j) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_off _ (by omega)
    exact hrd _ (.inl (vtable_rodata hin)) (hnT _ (vtable_rodata hin))
  have hvnw : NoWrap (addrOf gPowInitVtableLabel + 32#64) 8 := hvnw40.shift (o := 32) (by omega) (by omega)
  have hvstk : ∀ q, InRange (addrOf gPowInitVtableLabel + 32#64) 8 q → ¬ scratchRet m0 S q := fun q hq hs => by
    obtain ⟨j, hj, rfl⟩ := Fragment.off_of_inRange hvnw hq
    have hin : InRange (addrOf gPowInitVtableLabel) 40 (addrOf gPowInitVtableLabel + 32#64 + BitVec.ofNat 64 j) := by
      rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_off _ (by omega)
    exact hnf _ (.inl hs) (fillJ_of_reads (.inl (vtable_rodata hin)))
  -- `clmul`'s tables at the call
  have hcR : ∀ c ∈ ProverAsm.Statement.Bus.clmulRodata, ∀ j < c.2.length,
      InRegions (fillEnvRegions kind y ++ fillRodata) ((Kraken.label! c.1).toBitVec + BitVec.ofNat 64 j) :=
    fun c hc j hj => clmul_rodata ⟨_, List.mem_map.mpr ⟨c, hc, rfl⟩, inRange_off _ hj⟩
  have htab0 := tablesAt_of_pre hpre clmulRodata_sub (by decide)
  have htabs : ProverAsm.Statement.TablesAt st1.data Sc ProverAsm.Statement.Bus.clmulRodata :=
    ProverAsm.Bus.X64.LayoutTables.tablesAt_below htab0 hstk.1 hSc hrsp1 fun c hc j hj =>
      hrd _ (.inl (hcR c hc j hj)) (hnT _ (hcR c hc j hj))
  have hcOff : ∀ c ∈ ProverAsm.Statement.Bus.clmulRodata, ∀ j < c.2.length,
      OffRt σ0 T tbs off lines0 (ProverAsm.Statement.Commit.off (Kraken.label! c.1).toBitVec j) ∧
        (m0.dmem.get? (ProverAsm.Statement.Commit.off (Kraken.label! c.1).toBitVec j)).isSome := fun c hc j hj =>
    ⟨hoff _ (.inl (fillJ_of_reads (.inl (hcR c hc j hj)))), FillInv.isSome hinv (.inl (hcR c hc j hj))⟩
  have htap : RegionsApart [(addrOf gPowTablesLabel, 56)]
      (ProverAsm.Statement.tableRegions ProverAsm.Statement.Bus.clmulRodata) := by
    rintro q ⟨r, hr, hin⟩ hc
    simp only [List.mem_singleton] at hr
    subst hr
    exact hnT q (clmul_rodata hc) hin
  have hTstk : ∀ q, T56 q → ¬ scratchRet m0 S q := fun q hq hs =>
    hnf q (.inl hs) (fillJ_of_reads (.inr (.inr hq)))
  have hPc := initPre_of hrt hk1 hstk hstkOff hTOff hTstk hrsp1 hSc hal16 hdf hvt hvnw hvstk htabs hcOff htap
  refine At2.callS hA hm hpc (hgi σr) hPc hi hok
    (Rc := fun q => σr.own q ∨ scratch st1.data Sc q ∨ (st1.data.dmem.get? q).isNone) fun st2 hq => ?_
  obtain ⟨σ', hce, hrt', hdf', hw⟩ := initCall_eff hA (hm.kept_ro hA.wf) hborn hrt hstkOff hTOff hfrOff hrsp1 hSc
    hstk.1 hnw hT hun hq
  refine ⟨hce, fun c hc => absurd hc List.not_mem_nil, fresh2_none hp, hal st2, hbd st2, hcov st2.data,
    hP st2 σ' hrt' hdf' hw (hce.frame.mono fun q h => ?_)⟩
  rcases h with h | h | ⟨r, b, n, hr, hb, -⟩
  · exact .inl (hT' q h)
  · exact .inr (hce.rc q h)
  · exact absurd (regions_lt (B := B.toCut) hb) (by omega)

end

end

end ProverAsm.Layout.FillJob.Block
