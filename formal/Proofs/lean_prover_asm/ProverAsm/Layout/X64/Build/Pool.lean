module

public import ProverAsm.Layout.X64.Build.Call
public import ProverAsm.Runtime.FirstDispatch
public import ProverX64V3Clmul.Runtime.Publish
public import ProverAsm.Layout.FillJob.Inv

/-!
# The pool along the build fragment

The fragment's first dispatch (D1) needs the pool ready (`PoolReady`) after S1's calls of `malloc` and
`__tls_get_addr`. What `PoolReady` reads (`PoolReads`: the bytes a dispatch reads, `DispatchReads`, and the workers'
scratch cells) the fragment's cuts carry as kept since the start (`ReadyKept`); with the start's live blocks still
live the pool is ready again (`poolReady_at`).

- `PoolReady.transfer`: `PoolReady` across memory that agrees on `PoolReads`, the lines kept live, each new live
  block of the runtime's memory or unmapped bytes, and the runtime owning nothing new of the old data memory but
  bytes off the pool and the cells;
- `tables_off`: `TABLES` and its buffers at the start are none of the runtime's, off the callees' stack, the frame
  and `IN_TASK`;
- `ready_off`: a byte of `KeptBytes` (`PoolReads`, the `tls_index`, the tables and constants, `TABLES` and its
  buffers) that was data memory at the start is none of the runtime's, not on the callees' stack and not the frame's;
- `readyKept_step`: a step whose writes are the runtime's, unmapped, the callees' stack or the frame keeps them;
- `RunB`: the runtime along the fragment (`RtK`), the start's live blocks live, `KeptBytes` kept; `RunB.walk` across
  a walk that writes the frame, `RunB.call` across a call into the runtime that gives it nothing.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.TranscriptTier (panicCountAddr)
open ProverAsm.Statement (vtableRegions tlsIndexRegions)
open ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64.Keep (RtK)

@[expose] public section

section
variable [Kraken.Labels]

/-- `PoolReads` as the bytes a dispatch reads (`DispatchReads`) and the workers' `SCRATCH` cells. -/
def ReadsB (pool wp : BitVec 64) (T : Nat) (cell : BitVec 64) (sc : Scratches) (d : DataMem) (q : BitVec 64) :
    Prop :=
  DispatchReads pool wp T cell d q ∨ ∃ i < T, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q

theorem readsB_of {pool wp : BitVec 64} {T : Nat} {cell : BitVec 64} {sc : Scratches} {d : DataMem}
    {q : BitVec 64} (h : PoolReads pool wp T cell sc.tbs sc.off d q) : ReadsB pool wp T cell sc d q := by
  rcases h with h | h | h | h | h | h
  · exact .inl (.inl h)
  · exact .inl (.inr (.inl h))
  · exact .inl (.inr (.inr (.inl h)))
  · exact .inl (.inr (.inr (.inr (.inl h))))
  · exact .inl (.inr (.inr (.inr (.inr h))))
  · exact .inr h

/-- The bytes the fragment reads of what its start set up: `PoolReads` (`ReadsB`), the `tls_index` at
`addrOf inTaskTlsIndexLabel` that `__tls_get_addr` reads, the vtables of the jobs and the tables (`buildVtables`,
`drain` reads a job's) and the tables and constants (`buildRod`) that the fragment and its callees read
(`.LCPI325_0` in `g_powers`' dispatch, `block_lanes_into`'s tables, the fills'), and `g_pow`'s `TABLES` and its
buffers (`gPowBlocks`), which the fills read. -/
def KeptBytes (pool wp : BitVec 64) (T : Nat) (cell : BitVec 64) (sc : Scratches)
    (d : DataMem) (q : BitVec 64) : Prop :=
  ReadsB pool wp T cell sc d q ∨ InRange (addrOf inTaskTlsIndexLabel) 16 q ∨
    InRegions (vtableRegions buildVtables ++ buildRod) q ∨
    InRange (addrOf gPowTablesLabel) 56 q ∨ InRegions (gPowBlocks d) q

/-- `.LCPI325_0`'s bytes are among `buildRod`'s. -/
theorem lcpi_rod {q : BitVec 64} (h : InRange (addrOf ".LCPI325_0") 16 q) :
    InRegions (vtableRegions buildVtables ++ buildRod) q := by
  have hts : (".LCPI325_0", nibbleReduceBytes) ∈ buildTables ++ blockLanesTables ++ runRodata ++
      ProverAsm.Statement.Keccak.linearTables ++ tableFillTables ++ keccakPaddingTables :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)))))
  exact ⟨_, List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem (f := fun t : Label × List UInt8 =>
    ((Kraken.label! t.1).toBitVec, t.2.length)) hts)), h⟩

/-- The vtables' and `buildRod`'s regions are among `BuildPre`'s read-only ones (`RodataSafe`'s). -/
theorem rod_ro {r : BitVec 64 × Nat} (hr : r ∈ vtableRegions buildVtables ++ buildRod) :
    r ∈ ProverAsm.Statement.tableRegions (buildTables ++ blockLanesTables ++ runRodata ++
      ProverAsm.Statement.Keccak.linearTables ++ tableFillTables ++ keccakPaddingTables) ++
      (ProverAsm.Statement.vtableRegions buildVtables ++ ProverAsm.Statement.tlsIndexRegions [addrOf inTaskTlsIndexLabel]) ++
      [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize),
      (addrOf gPowersConst, 16), (ProverAsm.Statement.TranscriptTier.panicCountAddr, 8),
      (addrOf gPowTablesLabel, 56)] := by
  simp only [buildRod, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
  tauto

/-- **The bytes of `KeptBytes` kept since the start `m0`**: each that was data memory then holds its byte in
`d`. -/
def ReadyKept (pool wp : BitVec 64) (T : Nat) (cell : BitVec 64) (sc : Scratches)
    (m0 d : MachineData) : Prop :=
  ∀ q, KeptBytes pool wp T cell sc m0.dmem q → (m0.dmem.get? q).isSome → d.dmem.get? q = m0.dmem.get? q

end

/-! ## Offsets -/

theorem inR2 (a : BitVec 64) {k j n : Nat} (h : k + j < n) :
    InRange a n (a + BitVec.ofNat 64 k + BitVec.ofNat 64 j) := by
  rw [add_ofNat_add]
  exact inR a h

/-! ## `PoolReady` across memory -/

section
variable [Kraken.Labels] {σ σ' : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {d d' : DataMem}

/-- **`PoolReady` across memory that agrees on its bytes**, data memory kept, the scratches' lines kept live, each new
live block of the runtime's memory or of unmapped bytes (so none holds the pool's memory, `PoolOffLive`), and the
runtime owning nothing new of the old data memory but `X`, none of the pool's memory and of the cells. -/
theorem PoolReady.transfer (h : PoolReady σ T pool wp cell sc d) (hk : Kept d d')
    (hs : ∀ q, ReadsB pool wp T cell sc d q → (d.get? q).isSome → d'.get? q = d.get? q)
    (hkl : ∀ i < T, lineBlock (sc.lines i) ∈ σ.live → lineBlock (sc.lines i) ∈ σ'.live) {X : BitVec 64 → Prop}
    (hown : ∀ q, σ'.own q → σ.own q ∨ (d.get? q).isNone ∨ X q)
    (hX : ∀ q, X q → ¬ PoolMem pool wp T d q ∧ ∀ i < T, ¬ InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q)
    (hnew : ∀ b ∈ σ'.live, b ∉ σ.live → ∀ q, InRange b.1 b.2 q → σ.own q ∨ (d.get? q).isNone ∨ X q) :
    PoolReady σ' T pool wp cell sc d' := by
  obtain ⟨⟨perf, eff, ht0, ht8, ht16, hT, hT1⟩, hpp, ⟨w0, hcell, hw0⟩, hts, hoff⟩ := h
  obtain ⟨hp0, hp8, hmp, hnwp, hl1, hl2, hpay, hwk, hwl, hmw, hnww, hiso, hnp⟩ := hpp.pool
  have w : ∀ {a : BitVec 64} {n v : Nat}, WordAt d a n v →
      (∀ i < n, ReadsB pool wp T cell sc d (a + BitVec.ofNat 64 i)) → WordAt d' a n v :=
    fun hw hr => hw.of_agree fun i hi => hs _ (hr i hi) (hw.1 i hi)
  have topo : ∀ k n, k + n ≤ topoBytes → ∀ i < n,
      ReadsB pool wp T cell sc d (addrOf topologyLabel + BitVec.ofNat 64 k + BitVec.ofNat 64 i) :=
    fun k n hkn i hi => .inl (.inr (.inl (inR2 _ (by unfold topoBytes at *; omega))))
  have pl : ∀ k n, k + n ≤ poolStaticBytes → ∀ i < n,
      ReadsB pool wp T cell sc d (addrOf poolLabel + BitVec.ofNat 64 k + BitVec.ofNat 64 i) :=
    fun k n hkn i hi => .inl (.inr (.inr (.inl (inR2 _ (by unfold poolStaticBytes at *; omega)))))
  have pm : ∀ k n, k + n ≤ poolBytes → ∀ i < n,
      ReadsB pool wp T cell sc d (pool + BitVec.ofNat 64 k + BitVec.ofNat 64 i) :=
    fun k n hkn i hi => .inl (.inl (.inl (inR2 _ (by omega))))
  -- a worker's word, its bytes in the workers' array
  have wkb : ∀ i < T, ∀ k n, k + n ≤ workerBytes → ∀ j < n,
      ReadsB pool wp T cell sc d (wp + BitVec.ofNat 64 (workerBytes * i + k) + BitVec.ofNat 64 j) :=
    fun i hi k n hkn j hj => .inl (.inl (.inr (.inl (inR2 _ (by
      have : workerBytes * i + workerBytes ≤ workerBytes * T := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
      omega)))))
  have wkd : ∀ i < T, ∀ k n, k + n ≤ workerBytes → Mapped d (wp + BitVec.ofNat 64 (workerBytes * i + k)) n :=
    fun i hi k n hkn j hj => by
      rw [add_ofNat_add]
      exact hmw _ (by
        have : workerBytes * i + workerBytes ≤ workerBytes * T := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
        omega)
  -- the same words in `d'` as in `d`
  have back : ∀ i < T, ∀ k n, k + n ≤ workerBytes → ∀ v,
      WordAt d' (wp + BitVec.ofNat 64 (workerBytes * i + k)) n v →
        WordAt d (wp + BitVec.ofNat 64 (workerBytes * i + k)) n v :=
    fun i hi k n hkn v hw => hw.of_agree fun j hj => (hs _ (wkb i hi k n hkn j hj) (wkd i hi k n hkn j hj)).symm
  have hpm : ∀ q, PoolMem pool wp T d' q → PoolMem pool wp T d q := by
    rintro q (hq | hq | ⟨i, hi, hw, hq⟩)
    · exact .inl hq
    · exact .inr (.inl hq)
    · refine .inr (.inr ⟨i, hi, back i hi workerOnce 4 (by decide) 0 hw, ?_⟩)
      have h0 : WordAt d (wp + BitVec.ofNat 64 (workerBytes * i + 0)) 8
          (wordOf d (wp + BitVec.ofNat 64 (workerBytes * i + 0)) 8) :=
        ⟨wkd i hi 0 8 (by decide), rfl⟩
      have h0' := (w h0 (wkb i hi 0 8 (by decide))).2
      rw [Nat.add_zero] at h0'
      rwa [h0'] at hq
  have hpool' : PoolAt pool wp T d' :=
    ⟨w hp0 fun i hi => .inl (.inr (.inr (.inl (inR _ (by unfold poolStaticBytes; omega))))),
      w hp8 (pl 8 4 (by decide)), fun i hi => hk _ (hmp i hi), hnwp,
      w hl1 (pm _ 5 (by decide)), w hl2 (pm _ 5 (by decide)), w hpay (pm _ 8 (by decide)),
      w hwk (pm _ 8 (by decide)), w hwl (pm _ 8 (by decide)), fun i hi => hk _ (hmw i hi), hnww,
      fun q hq => hk _ (hiso q (hpm q hq)), w hnp fun i hi => .inl (.inr (.inr (.inr (.inr (inR _ hi)))))⟩
  have harr : ∀ q, InRange wp (workerBytes * T) q → d'.get? q = d.get? q := fun q hq =>
    hs q (.inl (.inl (.inr (.inl hq)))) (by
      obtain ⟨j, hj, rfl⟩ := inRange_eq hq
      exact hmw j hj)
  have hown' : ∀ q, PoolMem pool wp T d q → ¬ σ'.own q := fun q hq ho => by
    rcases hown q ho with ho | hn | hx
    · exact hpp.own q hq ho
    · have := hiso q hq
      rw [Option.isNone_iff_eq_none.mp hn] at this
      cases this
    · exact (hX q hx).1 hq
  refine ⟨⟨perf, eff, w ht0 fun i hi => ?_, w ht8 (topo 8 8 (by decide)), w ht16 (topo 16 4 (by decide)), hT, hT1⟩,
    hpp.of_pool hpool' harr hown',
    ⟨w0, w hcell fun i hi => .inl (.inr (.inr (.inr (.inl (inR _ hi))))), hw0⟩, fun i hi => ?_,
    fun q hq b hb hin => ?_⟩
  · exact .inl (.inr (.inl (inR _ (by unfold topoBytes; omega))))
  · obtain ⟨hsa, hlive, hdisj, hnown⟩ := hts i hi
    refine ⟨hsa.of_sameOutside hk (R := fun q => d'.get? q ≠ d.get? q) (fun q hq => not_not.mp hq)
        fun j hj hm hR => hR (hs _ (.inr ⟨i, hi, inR _ hj⟩) hm),
      fun h => hkl i hi (hlive h), hdisj, fun q hq => ⟨fun ho => ?_, (hnown q hq).2⟩⟩
    rcases hown q ho with ho | hn | hx
    · exact (hnown q hq).1 ho
    · obtain ⟨j, hj, rfl⟩ := inRange_eq hq
      have := hsa.2.2.2.2.2.2.2.2.1 j hj
      rw [Option.isNone_iff_eq_none.mp hn] at this
      cases this
    · exact (hX q hx).2 i hi hq
  · have hq := hpm q hq
    by_cases hbo : b ∈ σ.live
    · exact hoff q hq b hbo hin
    rcases hnew b hb hbo q hin with ho | hn | hx
    · exact hpp.own q hq ho
    · have := hiso q hq
      rw [Option.isNone_iff_eq_none.mp hn] at this
      cases this
    · exact (hX q hx).1 hq

end

/-! ## Along the fragment -/

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}

/-- **`TABLES` and its buffers at the start** are none of the runtime's then, not on the callees' stack, not the
frame's and not `IN_TASK`: `BuildPre` puts them off the stack and apart from the frame and its regions, and the
buffers are live blocks. -/
theorem tables_off (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S) {q : BitVec 64}
    (hq : InRange (addrOf gPowTablesLabel) 56 q ∨ InRegions (gPowBlocks m0.dmem) q) :
    ¬ σs.own q ∧ ¬ scratchRet m0 S q ∧ ¬ Fragment.InFrag m0 2888 q ∧ ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 q := by
  have hstk := h.rtPre.1
  obtain ⟨r, hr, hoff, hno, hfr0, hit⟩ : ∃ r : BitVec 64 × Nat, InRange r.1 r.2 q ∧ OffStack m0 S r.1 r.2 ∧
      ¬ σs.own q ∧ ¬ InRange (rspOf m0) 2888 q ∧ ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 q := by
    rcases hq with hq | ⟨b, hb, hin⟩
    · have hap := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q ⟨_, List.mem_singleton_self _, hq⟩
      obtain ⟨j, hj, rfl⟩ := inRange_eq hq
      exact ⟨(addrOf gPowTablesLabel, 56), hq, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.gpow.1 j hj,
        fun hin => hap ⟨_, List.mem_cons_self, hin⟩, fun hin => hap ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)))), hin⟩⟩
    · have hap := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q ⟨b, hb, hin⟩
      obtain ⟨j, hj, rfl⟩ := inRange_eq hin
      exact ⟨b, hin, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b hb,
        h.rtPre.2.2.1.1 b (gPowBlocks_live h.gpow.2 b hb) j hj,
        fun hin => hap ⟨_, List.mem_cons_self, hin⟩, fun hin => hap ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
            List.mem_cons_self))))), hin⟩⟩
  refine ⟨hno, Fragment.not_scratchRet_of_offStack hstk hoff hr, fun hfr => ?_, hit⟩
  rw [h.frame.inFrag_iff] at hfr
  have hnwS : NoWrap (rspOf m0 - BitVec.ofNat 64 S) (S + 8) := by
    unfold NoWrap
    rw [Fragment.sub_toNat hstk.1]
    have := hstk.1
    have := hstk.2.1
    omega
  by_cases hlt : q.toNat < (rspOf m0).toNat
  · refine Fragment.not_scratchRet_of_offStack hstk hoff hr ?_
    unfold scratchRet
    rw [inRange_iff hnwS, Fragment.sub_toNat hstk.1]
    have := hS
    omega
  · exact hfr0 (by rw [inRange_iff h.frame.2.1]; omega)

/-- **A byte `PoolReady` reads that was data memory at the start** is none of the runtime's then, not on the
callees' stack, not the frame's and not `IN_TASK`. -/
theorem ready_off (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S)
    {q : BitVec 64}
    (hq : KeptBytes pool wp T cell sc m0.dmem q) :
    ¬ σs.own q ∧ ¬ scratchRet m0 S q ∧ ¬ Fragment.InFrag m0 2888 q ∧ ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 q := by
  have hF := h.frame
  have hIt : (tb + addrOf inTaskDtpoffLabel, 1) ∈ buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ a.taken ++
      traceBlocks m0.dmem (off (proveBuildLoc.exec m0) 56) :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
  have hstk := h.rtPre.1
  have hS0 := hstk.1
  have hsub := Fragment.sub_toNat hS0
  have hnwF : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := hF.2.1
  rcases hq with (hq | ⟨i, hi, hq⟩) | hq | hq | hq
  · obtain ⟨hret, hown, -, hreg⟩ := hF.sharedApart.2.2.2 q hq
    exact ⟨hown, hret, fun hfr => hreg ⟨_, List.mem_append_right _ List.mem_cons_self, hfr⟩,
      fun hin => hreg ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))))), hin⟩⟩
  · have hreg : InRegions (sc.regions T) q :=
      ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hq⟩
    exact ⟨((h.2.2.2.2.1).2.2.2.1 i hi).2.2.2 q hq |>.1, fun hs => hF.stackScratch hstk hs hreg,
      fun hfr => (hF.byte hfr).2 hreg, fun hin => h.scratchPre q hreg
        ⟨_, List.mem_append_left _ hIt, hin⟩⟩
  · -- the `tls_index`, one of `BuildPre`'s regions
    have hr : (addrOf inTaskTlsIndexLabel, 16) ∈ buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ a.taken ++
        traceBlocks m0.dmem (off (proveBuildLoc.exec m0) 56) ++
        ((ProverAsm.Statement.vtableRegions buildVtables ++ ProverAsm.Statement.tlsIndexRegions [addrOf inTaskTlsIndexLabel]) ++
        buildRod) :=
      List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
    obtain ⟨⟨hnw, hap⟩, hno, -⟩ := h.regions.1 _ hr
    have hnwS : NoWrap (rspOf m0 - BitVec.ofNat 64 S) (S + 8) := by unfold NoWrap; rw [hsub]; omega
    obtain ⟨j, hj, rfl⟩ := inRange_eq hq
    have hIN : Apart (tb + addrOf inTaskDtpoffLabel) 1 (addrOf inTaskTlsIndexLabel) 16 := (List.pairwise_append.mp h.regions.2).2.2 _ hIt _
      (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
    have hnwI : NoWrap (tb + addrOf inTaskDtpoffLabel) 1 := (h.regions.1 _ (List.mem_append_left _ hIt)).1.1
    refine ⟨hno j hj, fun hs => Fragment.not_apart hnw hnwS hq hs hap, fun hfr => ?_,
      fun hin => Fragment.not_apart hnwI hnw hin hq hIN⟩
    rw [hF.inFrag_iff] at hfr
    by_cases hlt : (rspOf m0).toNat ≤ (addrOf inTaskTlsIndexLabel + BitVec.ofNat 64 j).toNat
    · exact h.apartFrame _ ⟨_, List.mem_singleton_self _, (inRange_iff hnwF).mpr ⟨hlt, hfr.2⟩⟩ ⟨_, hr, hq⟩
    · refine Fragment.not_apart hnw hnwS hq ?_ hap
      rw [inRange_iff hnwS, hsub]
      omega
  · -- a vtable, a table or a constant, one of `BuildPre`'s read-only regions
    obtain ⟨r, hr, hq⟩ := hq
    have hr' : r ∈ vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ buildRod := by
      rcases List.mem_append.mp hr with hr | hr
      · exact List.mem_append_left _ (List.mem_append_left _ hr)
      · exact List.mem_append_right _ hr
    obtain ⟨-, -, hap, hby⟩ := lab_rod h hS hr'
      (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r (rod_ro hr)).1
    obtain ⟨j, hj, rfl⟩ := inRange_eq hq
    exact ⟨(hby j hj).1, (hby j hj).2, fun hfr => hap _ ⟨_, List.mem_cons_self, hfr⟩
      ⟨_, List.mem_singleton_self _, hq⟩, fun hin => hap _ ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hin⟩
      ⟨_, List.mem_singleton_self _, hq⟩⟩
  · exact tables_off h hS hq

/-- **A step keeps `PoolReady`'s bytes** when it writes only the runtime's memory (at a state owning only what the
start's owned or what was not data memory then), unmapped bytes, the callees' stack, the frame or `IN_TASK`. -/
theorem readyKept_step (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S)
    {σ : RtState}
    (hσ : ∀ q, σ.own q → σs.own q ∨ Unm m0 q) {d1 d2 : MachineData}
    (hK : ReadyKept pool wp T cell sc m0 d1) (hk : Kept m0.dmem d1.dmem) {W : BitVec 64 → Prop}
    (hs : SameOutside d1.dmem d2.dmem W)
    (hW : ∀ q, W q → σ.own q ∨ (d1.dmem.get? q).isNone ∨ scratchRet m0 S q ∨ Fragment.InFrag m0 2888 q ∨
      InRange (tb + addrOf inTaskDtpoffLabel) 1 q) :
    ReadyKept pool wp T cell sc m0 d2 := by
  intro q hq hsm
  rw [hs q fun hw => ?_, hK q hq hsm]
  obtain ⟨hno, hret, hfr, hit⟩ := ready_off h hS hq
  rcases hW q hw with ho | hn | hr | hf | hi
  · rcases hσ q ho with ho | hu
    · exact hno ho
    · unfold Unm at hu
      rw [Option.isNone_iff_eq_none.mp hu] at hsm
      cases hsm
  · have := hk q hsm
    rw [Option.isNone_iff_eq_none.mp hn] at this
    cases this
  · exact hret hr
  · exact hfr hf
  · exact hit hi

/-- **The pool ready along the fragment**: at a state whose runtime keeps the start's live blocks, made its new ones
of what the start's owned or what was not data memory then, owns only such bytes, and keeps `PoolReady`'s
bytes. -/
theorem poolReady_at (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {σ : RtState}
    {d : MachineData} (hk : Kept m0.dmem d.dmem) (hK : ReadyKept pool wp T cell sc m0 d)
    (hkl : KeepsLive σs σ) (hσ : ∀ q, σ.own q → σs.own q ∨ Unm m0 q)
    (hnew : ∀ b ∈ σ.live, b ∉ σs.live → ∀ q, InRange b.1 b.2 q → σs.own q ∨ Unm m0 q) :
    PoolReady σ T pool wp cell sc d.dmem :=
  PoolReady.transfer h.2.2.2.2.1 hk (fun q hq => hK q (.inl hq)) (fun _ _ hb => hkl _ hb)
    (X := fun _ => False) (fun q hq => (hσ q hq).imp_right .inl) (fun _ h => h.elim)
    fun b hb hn q hq => (hnew b hb hn q hq).imp_right .inl

/-- **The live blocks along the fragment**: the start's still live, each new one of bytes the start's runtime owned
or that were not data memory then. -/
def LiveB (σs : RtState) (m0 : MachineData) (σ : RtState) : Prop :=
  KeepsLive σs σ ∧ ∀ b ∈ σ.live, b ∉ σs.live → ∀ q, InRange b.1 b.2 q → σs.own q ∨ Unm m0 q

/-- **The runtime along the fragment and what it set up**: `RtK` at `σ`, the start's live blocks live and the new ones
of the runtime's memory then (`LiveB`), `KeptBytes` kept. -/
def RunB (rt : Runtime) (σs : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (m0 : MachineData) (σ : RtState) (d : MachineData) : Prop :=
  RtK rt σs T sc m0 σ d ∧ LiveB σs m0 σ ∧ ReadyKept pool wp T cell sc m0 d

/-- **The start's `RunB`.** -/
theorem runB_start (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) :
    RunB rt σs T pool wp cell sc m0 σs m0 :=
  ⟨rtK_start h, ⟨fun _ hb => hb, fun _ hb hn => absurd hb hn⟩, fun _ _ _ => rfl⟩

omit [Kraken.Labels] in
theorem scratchRet_of_scratch {d : MachineData} {Sr : Nat} {q : BitVec 64} (hs : scratch d Sr q) :
    scratchRet d Sr q :=
  Nat.lt_of_lt_of_le hs (Nat.le_add_right _ _)

/-- **`RunB` across a call into the runtime** from the frame's base (`Sr + 8 ≤ S` bytes) that gives it nothing,
keeps the live blocks and makes its new ones of its memory or of unmapped bytes. -/
theorem RunB.call (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    {Sr : Nat} (hSr : Sr + 8 ≤ S)
    {σ σ' : RtState} {d1 d2 : MachineData} (hr : RunB rt σs T pool wp cell sc m0 σ d1)
    (hk : Kept m0.dmem d1.dmem) (hrsp : rspOf d1 = Fragment.fragBase m0)
    (hpost : RtPost rt Sr σ σ' (fun _ => False) d1 d2) (hkl : KeepsLive σ σ')
    (hnew : ∀ b ∈ σ'.live, b ∉ σ.live → ∀ q, InRange b.1 b.2 q → σ.own q ∨ (d1.dmem.get? q).isNone) :
    RunB rt σs T pool wp cell sc m0 σ' d2 :=
  ⟨hr.1.post hk hpost (fun q hq => (hpost.2.2.2.2.1 q hq).elim .inl fun h => h.elim .inr False.elim) hkl,
    ⟨fun b hb => hkl b (hr.2.1.1 b hb), fun b hb hn q hq => by
      by_cases hb1 : b ∈ σ.live
      · exact hr.2.1.2 b hb1 hn q hq
      · exact (hnew b hb hb1 q hq).elim (hr.1.2.2.2.1 q) fun hu =>
          .inr (ProverAsm.Commit.X64.Keep.unm_of_kept hk hu)⟩,
    readyKept_step h (by omega) hr.1.2.2.2.1 hr.2.2 hk hpost.2.2.2.1 fun _ hw => hw.elim .inl fun hw => hw.elim
      (fun hs => .inr (.inr (.inl (Fragment.callee_scratchRet h.rtPre.1 hSr hrsp (scratchRet_of_scratch hs)))))
      fun hw => hw.elim False.elim fun hn => .inr (.inl hn)⟩

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState} {S' : SState}

/-- **`RunB` across a walk that writes only frame bytes.** -/
theorem RunB.walk (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S)
    (hA : At2 k m0 8 Out H A P g st) (hrs : A.rs[0]? = some (17, 2888 + 8)) {σ : RtState}
    (hr : RunB rt σs T pool wp cell sc m0 σ st.data) (hm : Match (A.envAt k g st.data) S' st1.data)
    {lim : List (Nat × Nat × Nat)} (hlim : lim.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 2888 + 8)) = true)
    (hw : writesWithin S' lim = true) : RunB rt σs T pool wp cell sc m0 σ st1.data :=
  ⟨RtK.walkB h hS hA hrs hr.1 hm hlim hw, hr.2.1,
    readyKept_step h hS hr.1.2.2.2.1 hr.2.2 hA.kept (hm.sameOutside_within hA.wf hw) fun _ hq =>
      .inr (.inr (.inr (.inl (Fragment.inFrag_of_inLim (Fragment.region0 hA hrs st.data) h.frame.noWrap hlim hq))))⟩

/-- **`RunB` across a walk that writes only frame bytes and `IN_TASK`.** -/
theorem RunB.walkT (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S)
    (hA : At2 k m0 8 Out H A P g st) {σ : RtState}
    (hr : RunB rt σs T pool wp cell sc m0 σ st.data) (hm : Match (A.envAt k g st.data) S' st1.data)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S' lim = true)
    (hW : ∀ q, InLim (A.envAt k g st.data) lim q → Fragment.InFrag m0 2888 q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q) :
    RunB rt σs T pool wp cell sc m0 σ st1.data := by
  have hF := h.frame
  have hs := hm.sameOutside_within hA.wf hw
  have hIt : (tb + addrOf inTaskDtpoffLabel, 1) ∈ buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)] :=
    List.mem_append_right _ List.mem_cons_self
  obtain ⟨-, hno, hga, -⟩ := h.read hIt
  refine ⟨hr.1.frame (hm.kept_ro hA.wf) hs fun p hp => ?_, hr.2.1,
    readyKept_step h hS hr.1.2.2.2.1 hr.2.2 hA.kept hs fun q hq => .inr (.inr (.inr (hW q hq)))⟩
  rcases hW p hp with hf | hi
  · exact ⟨hF.not_own h.rtPre.1 hS (X := fun _ => False) (fun _ h => h.elim)
      (fun p h => (hr.1.2.2.2.1 p h).elim .inl fun u => .inr (.inl u)) hf,
      fun l hl i hi he => hF.gotApart l hl i hi (he ▸ hf)⟩
  · obtain ⟨j, hj, rfl⟩ := inRange_eq hi
    refine ⟨fun ho => (hr.1.2.2.2.1 _ ho).elim (hno j hj) fun hu => ?_,
      fun l hl i hi' he => hga l hl i hi' (he ▸ hi)⟩
    have := h.read_mapped hIt j hj
    unfold Unm at hu
    rw [Option.isNone_iff_eq_none.mp hu] at this
    cases this

end

end

end ProverAsm.Layout.X64.Build
