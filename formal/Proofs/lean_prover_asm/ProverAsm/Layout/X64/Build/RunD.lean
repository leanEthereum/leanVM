module

public import ProverAsm.Layout.X64.Build.S3Step
public import ProverAsm.Layout.X64.Build.S4Walks
public import NativeRustcProverX64.Transcript.Proof.Common
public import ProverAsm.Runtime.DispatchRt

/-!
# The runtime along the fragment after a dispatch (`RunD`)

From `split_stack`'s dispatch on, the runtime along the fragment is any that a chain of dispatches and runtime calls
reaches from the start: the pool ready again with some scratch lines, every block live then live but the scratches'
lines and the blocks `tk` the fragment gives back, the new live blocks and the runtime's memory of what the runtime
owned, the unmapped bytes, the start's scratch lines and `tk` (`DispatchRt` from the start), the vtables, the
`tls_index` and the tables and constants (`buildRod`) kept (`RodKept`), and `g_pow`'s `TABLES` in place
(`GPowTablesAt`), each of its buffers the start's or of the sources below (`GPowSrc`).

A byte of those sources (`Src`) is none of the start's fixed bytes (`Fixed`): data memory at the start, none of the
runtime's then, of no scratch and of no block of `a.taken`. The frame, S1's regions, the pool's memory, the statics a
dispatch reads, `TABLES`, the read-only data, the scratches' cells and the stack are fixed (`fixed_*`).

- `tables_keep`: a step that writes the runtime's memory, the callees' stack, unmapped bytes, the frame, `IN_TASK`
  and live blocks of the sources that are none of `TABLES`' buffers keeps `TABLES` and its buffers;
- `runD_ok`: `RunOk` for `RunD` with any `tk` of `a.taken`;
- `freesTo_runD`: `free` of the `Blocks`' buffer takes `RunD []` to `RunD (tkB a)`; `RunD.mono`: `RunD []` is
  `RunD (tkB a)`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement (vtableRegions tlsIndexRegions)
open ProverAsm.Statement.Build.X64
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels]

/-- A byte the runtime may have made its own or handed out since the start: the start's runtime's, unmapped then,
a scratch's line then, or one of `tk`. -/
def Src (σs : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (tk : List (BitVec 64 × Nat))
    (q : BitVec 64) : Prop :=
  σs.own q ∨ Unm m0 q ∨ InRegions (tk ++ sc.blocks T) q

/-- **`TABLES`' buffers along the fragment** in `d`: each a buffer of the start's, or of the sources (built along
the fragment). -/
def GPowSrc (σs : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (tk : List (BitVec 64 × Nat))
    (d : MachineData) : Prop :=
  ∀ b ∈ gPowBlocks d.dmem, b ∈ gPowBlocks m0.dmem ∨ ∀ q, InRange b.1 b.2 q → Src σs T sc m0 tk q

/-- **The runtime along the fragment after a dispatch**, the fragment free to give back `tk`. -/
def RunD (rt : Runtime) (σs : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (m0 : MachineData)
    (tk : List (BitVec 64 × Nat)) (σ : RtState) (d : MachineData) : Prop :=
  (∃ lines, DispatchRt rt σs σ pool wp cell T sc tk lines m0 d) ∧ RodKept m0 d ∧ GPowTablesAt σ d.dmem ∧
    GPowSrc σs T sc m0 tk d

omit [Kraken.Labels] in
/-- A source with fewer blocks given back is one with more. -/
theorem Src.mono {σs : RtState} {T : Nat} {sc : Scratches} {m0 : MachineData} {tk tk' : List (BitVec 64 × Nat)}
    (ht : ∀ x ∈ tk, x ∈ tk') {q : BitVec 64} (h : Src σs T sc m0 tk q) : Src σs T sc m0 tk' q :=
  h.imp_right (Or.imp_right fun ⟨x, hx, hin⟩ =>
    ⟨x, (List.mem_append.mp hx).elim (fun hx => List.mem_append_left _ (ht x hx)) (List.mem_append_right _), hin⟩)

/-- A byte fixed since the start: data memory then, none of the runtime's, in no scratch's line and in no block of
`taken`. -/
def Fixed (σs : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (taken : List (BitVec 64 × Nat))
    (q : BitVec 64) : Prop :=
  (m0.dmem.get? q).isSome ∧ ¬ σs.own q ∧ ¬ InRegions (sc.blocks T) q ∧ ¬ InRegions taken q

omit [Kraken.Labels] in
theorem Fixed.not_src {σs : RtState} {T : Nat} {sc : Scratches} {m0 : MachineData} {taken tk : List (BitVec 64 × Nat)}
    (htk : ∀ x ∈ tk, x ∈ taken) {q : BitVec 64} (hf : Fixed σs T sc m0 taken q) (hs : Src σs T sc m0 tk q) :
    False := by
  rcases hs with ho | hu | ⟨x, hx, hin⟩
  · exact hf.2.1 ho
  · unfold Unm at hu
    have := hf.1
    rw [Option.isNone_iff_eq_none.mp hu] at this
    cases this
  · rcases List.mem_append.mp hx with hx | hx
    · exact hf.2.2.2 ⟨x, htk x hx, hin⟩
    · exact hf.2.2.1 ⟨x, hx, hin⟩

omit [Kraken.Labels] in
theorem inRegions_blocks {T : Nat} {sc : Scratches} {q : BitVec 64} (h : InRegions (sc.blocks T) q) :
    InRegions (sc.regions T) q :=
  let ⟨x, hx, hin⟩ := h
  ⟨x, line_reg hx, hin⟩

variable {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat} {pool wp cell tb : BitVec 64} {sc : Scratches}
  {a : BuildArgs} {m0 : MachineData}

/-- **S1's regions are fixed.** -/
theorem fixed_s1 (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S) {q : BitVec 64}
    (hq : InRegions (buildRegions (tb + addrOf inTaskDtpoffLabel) m0) q) : Fixed σs T sc m0 a.taken q := by
  obtain ⟨hno, hs, -⟩ := b_off h hS hq
  refine ⟨hs, hno, fun ⟨x, hx, hin⟩ => ?_, fun ⟨x, hx, hin⟩ => taken_s1 h hS hx hq hin⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  exact line_notB h (List.mem_range.mp hi) hin hq

/-- **The frame is fixed.** -/
theorem fixed_frag (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S) {q : BitVec 64}
    (hq : Fragment.InFrag m0 2888 q) : Fixed σs T sc m0 a.taken q :=
  fixed_s1 h hS (frag_mem hq)

/-- **The bytes a dispatch reads at the start are fixed.** -/
theorem fixed_reads (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {q : BitVec 64}
    (hq : DispatchReads pool wp T cell m0.dmem q) : Fixed σs T sc m0 a.taken q := by
  obtain ⟨-, hown, -, hreg⟩ := h.frame.sharedApart.2.2.2 q hq
  have hready := h.2.2.2.2.1
  have hpool := hready.2.1.pool
  have hmap : (m0.dmem.get? q).isSome := by
    rcases hq with hq | hq | hq | hq | hq
    · exact hpool.2.2.2.2.2.2.2.2.2.2.2.1 q hq
    · obtain ⟨j, hj, rfl⟩ := inRange_eq hq
      exact ProverAsm.Commit.X64.Keep.TopologyAt.mapped hready.1 j hj
    · obtain ⟨j, hj, rfl⟩ := inRange_eq hq
      by_cases h8 : j < 8
      · exact hpool.1.1 j h8
      · have := hpool.2.1.1 (j - 8) (by unfold poolStaticBytes at hj; omega)
        rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + (j - 8) = j by omega] at this
    · obtain ⟨j, hj, rfl⟩ := inRange_eq hq
      obtain ⟨w0, hw0, -⟩ := hready.2.2.1
      exact hw0.1 j hj
    · obtain ⟨j, hj, rfl⟩ := inRange_eq hq
      exact hpool.2.2.2.2.2.2.2.2.2.2.2.2.1 j hj
  exact ⟨hmap, hown, fun ⟨x, hx, hin⟩ => hreg ⟨x, List.mem_append_left _ (line_reg hx), hin⟩,
    fun ⟨x, hx, hin⟩ => taken_shared h hx hq hin⟩

/-- `BuildPre`'s read-only regions (`RodataSafe`'s). -/
def buildRo : List (BitVec 64 × Nat) :=
  ProverAsm.Statement.tableRegions (buildTables ++ blockLanesTables ++ runRodata ++
      ProverAsm.Statement.Keccak.linearTables ++ tableFillTables ++ keccakPaddingTables) ++
      (vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel]) ++
      [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize),
      (addrOf gPowersConst, 16), (ProverAsm.Statement.TranscriptTier.panicCountAddr, 8),
      (addrOf gPowTablesLabel, 56)]

/-- `rodD`'s regions are among `BuildPre`'s read-only ones. -/
theorem rodD_ro {r : BitVec 64 × Nat} (hr : r ∈ rodD) : r ∈ buildRo := by
  simp only [rodD, buildRo, buildRod, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
  tauto

/-- **The read-only data are fixed.** -/
theorem fixed_rod (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {q : BitVec 64}
    (hq : InRegions rodD q) : Fixed σs T sc m0 a.taken q := by
  obtain ⟨r, hr, hin⟩ := hq
  obtain ⟨hmap, hro⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r (rodD_ro hr)
  obtain ⟨j, hj, rfl⟩ := inRange_eq hin
  exact ⟨hmap j hj, (hro j hj).1,
    fun hreg => h.scratchPre _ (inRegions_blocks hreg) ⟨r, List.mem_append_right _ hr, inR _ hj⟩,
    fun ⟨x, hx, hx'⟩ => taken_rod h hx hr hx' (inR _ hj)⟩

/-- **`TABLES` is fixed.** -/
theorem fixed_tables (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {q : BitVec 64}
    (hq : InRange (addrOf gPowTablesLabel) 56 q) : Fixed σs T sc m0 a.taken q := by
  obtain ⟨hmap, hro⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (addrOf gPowTablesLabel, 56)
    (by simp)
  obtain ⟨j, hj, rfl⟩ := inRange_eq hq
  refine ⟨hmap j hj, (hro j hj).1, fun hreg => h.scratchTables (inRegions_blocks hreg) hq, fun ⟨x, hx, hin⟩ => ?_⟩
  exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ ⟨_, List.mem_singleton_self _, hq⟩
    ⟨x, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))), hin⟩

/-- **The stack below the frame and the return address are fixed.** -/
theorem fixed_stack (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {q : BitVec 64}
    (hq : scratchRet m0 S q) : Fixed σs T sc m0 a.taken q := by
  have hstk := h.rtPre.1
  obtain ⟨j, hj, rfl⟩ := inRange_eq hq
  refine ⟨hstk.2.2 j hj, h.rtPre.2.2.2.1 _ hq, fun hr => h.frame.stackScratch hq (inRegions_blocks hr),
    fun ⟨x, hx, hin⟩ => ?_⟩
  obtain ⟨⟨hnw, hap⟩, -, -⟩ := h.regions.1 x
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx)))
  exact Fragment.not_scratchRet_of_offStack hstk ⟨hnw, hap⟩ hin hq

/-- **`IN_TASK` is fixed.** -/
theorem fixed_it (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S) {q : BitVec 64}
    (hq : InRange (tb + addrOf inTaskDtpoffLabel) 1 q) : Fixed σs T sc m0 a.taken q :=
  fixed_s1 h hS ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))), hq⟩

/-- **The workers' scratch cells are fixed.** -/
theorem fixed_cell (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {i : Nat} (hi : i < T)
    {q : BitVec 64} (hq : InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q) :
    Fixed σs T sc m0 a.taken q := by
  have hts := h.2.2.2.2.1.2.2.2.1
  obtain ⟨hsa, -, hdj, hno⟩ := hts i hi
  obtain ⟨j, hj, rfl⟩ := inRange_eq hq
  refine ⟨hsa.2.2.2.2.2.2.2.2.1 j hj, (hno _ hq).1, fun ⟨x, hx, hin⟩ => ?_, fun ⟨x, hx, hin⟩ => ?_⟩
  · obtain ⟨i', hi', rfl⟩ := List.mem_map.mp hx
    have hi' := List.mem_range.mp hi'
    by_cases e : i = i'
    · subst e
      exact (hno _ hq).2.2 hin
    · exact hdj i' hi' e _ (.inl hq) (.inr hin)
  · exact h.scratchPre _ ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hq⟩
      ⟨x, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx)), hin⟩

/-! ## What `RunD` gives -/

variable {tk : List (BitVec 64 × Nat)} {σ : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData}

/-- **The runtime's memory after the start's is of its sources.** -/
theorem src_own (hD : DispatchRt rt σs σ pool wp cell T sc tk lines m0 d) {q : BitVec 64} (ho : σ.own q) :
    Src σs T sc m0 tk q :=
  hD.2.2.2.2.2.2 q ho

omit [Kraken.Labels] in
/-- The start's runtime memory (`RtMem`) is of the sources. -/
theorem src_rtMem {q : BitVec 64} (h : RtMem σs T sc.lines m0.dmem q ∨ InRegions tk q) : Src σs T sc m0 tk q := by
  rcases h with (ho | hn | ⟨i, hi, hin⟩) | ⟨x, hx, hin⟩
  · exact .inl ho
  · exact .inr (.inl hn)
  · exact .inr (.inr ⟨_, List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.mpr hi)), hin⟩)
  · exact .inr (.inr ⟨x, List.mem_append_left _ hx, hin⟩)

/-- **A block live since the start's is of the sources.** -/
theorem src_new (hD : DispatchRt rt σs σ pool wp cell T sc tk lines m0 d) {b : BitVec 64 × Nat} (hb : b ∈ σ.live)
    (hn : b ∉ σs.live) {q : BitVec 64} (hq : InRange b.1 b.2 q) : Src σs T sc m0 tk q :=
  src_rtMem (hD.2.2.2.2.2.1 b hb hn q hq)

/-- **A scratch's line now is of the sources.** -/
theorem src_line (hD : DispatchRt rt σs σ pool wp cell T sc tk lines m0 d) {i : Nat} (hi : i < T) {q : BitVec 64}
    (hq : InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q) : Src σs T sc m0 tk q :=
  src_rtMem (hD.2.2.2.2.1 i hi q hq)

omit [Kraken.Labels] in
/-- **A block handed out along the fragment is of the sources.** -/
theorem src_fresh {b : BitVec 64 × Nat} (hf : FreshB σs T sc tk σ m0 b d) {q : BitVec 64} (hq : InRange b.1 b.2 q) :
    Src σs T sc m0 tk q := by
  obtain ⟨j, hj, rfl⟩ := inRange_eq hq
  rcases hf.1.2.2.2.2 j hj with ho | hu | ⟨x, hx, hin⟩
  · exact .inl ho
  · exact .inr (.inl hu)
  · rcases List.mem_append.mp hx with hx | hx
    · exact .inr (.inr ⟨x, List.mem_append_right _ hx, hin⟩)
    · exact .inr (.inr ⟨x, List.mem_append_left _ hx, hin⟩)

/-- **`TABLES` and its buffers along the fragment** are off the frame, `IN_TASK` and the callees' stack, none of the
runtime's, data memory, and in no block handed out along the fragment that is none of `TABLES`' buffers. -/
theorem gpow_off (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S)
    (htk : ∀ x ∈ tk, x ∈ a.taken) (hr : RunD rt σs T pool wp cell sc m0 tk σ d) {p : BitVec 64}
    (hp : T56 p ∨ InRegions (gPowBlocks d.dmem) p) :
    ¬ Fragment.InFrag m0 2888 p ∧ ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 p ∧ ¬ scratchRet m0 S p ∧
      ¬ σ.own p ∧ (d.dmem.get? p).isSome ∧
      ∀ b, FreshB σs T sc tk σ m0 b d → b ∉ gPowBlocks d.dmem → ¬ InRange b.1 b.2 p := by
  obtain ⟨⟨lines, hD⟩, -, hgp, hsrc⟩ := hr
  have hla := hD.1.2.1
  rcases hp with hp | ⟨x, hx, hin⟩
  · obtain ⟨-, hst, hfr, hit⟩ := tables_off h hS (.inl hp)
    have hfx := fixed_tables h hp
    obtain ⟨j, hj, rfl⟩ := inRange_eq hp
    exact ⟨hfr, hit, hst, hgp.1 j hj, hgp.2.1 j hj, fun b hf _ hb => hfx.not_src htk (src_fresh hf hb)⟩
  · have hxl := gPowBlocks_live hgp.2 x hx
    obtain ⟨j, hj, rfl⟩ := inRange_eq hin
    refine ⟨?_, ?_, ?_, hla.1 x hxl j hj, (hla.2.2 x hxl).1 j hj,
      fun b hf hb hb' => live_apart hla hf.1.1 hxl (fun e => hb (e ▸ hx)) hb' hin⟩ <;>
    rcases hsrc x hx with hx0 | hs
    · exact (tables_off h hS (.inr ⟨x, hx0, hin⟩)).2.2.1
    · exact fun hw => (fixed_frag h hS hw).not_src htk (hs _ hin)
    · exact (tables_off h hS (.inr ⟨x, hx0, hin⟩)).2.2.2
    · exact fun hw => (fixed_it h hS hw).not_src htk (hs _ hin)
    · exact (tables_off h hS (.inr ⟨x, hx0, hin⟩)).2.1
    · exact fun hw => (fixed_stack h hw).not_src htk (hs _ hin)

/-- **`RunD`'s `TABLES` across a step** that keeps `TABLES` and its buffers, the runtime then owning no byte of
`TABLES` and its buffers live. -/
theorem RunD.gpowKeep (hr : RunD rt σs T pool wp cell sc m0 tk σ d) {σ' : RtState} {d' : MachineData}
    (hag : ∀ p, T56 p ∨ InRegions (gPowBlocks d.dmem) p → d'.dmem.get? p = d.dmem.get? p)
    (hown : ∀ i < 56, ¬ σ'.own (addrOf gPowTablesLabel + BitVec.ofNat 64 i))
    (hl : ∀ b ∈ gPowBlocks d.dmem, b ∈ σ'.live) :
    GPowTablesAt σ' d'.dmem ∧ GPowSrc σs T sc m0 tk d' := by
  refine ⟨hr.2.2.1.transfer hown hl hag, ?_⟩
  unfold GPowSrc
  rw [gPowBlocks_agree fun p hp => hag p (.inl hp)]
  exact hr.2.2.2

/-- **`TABLES`' buffers along the run hold no byte of the pool's memory**: the start's by `BuildPre`, the others of the
sources, none of which a dispatch reads. -/
theorem gpow_notPool (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (htk : ∀ x ∈ tk, x ∈ a.taken)
    (hr : RunD rt σs T pool wp cell sc m0 tk σ d)
    (hpm : ∀ q, PoolMem pool wp T d.dmem q → PoolMem pool wp T m0.dmem q) :
    ∀ b ∈ gPowBlocks d.dmem, ∀ q, InRange b.1 b.2 q → ¬ PoolMem pool wp T d.dmem q := fun x hx q hin hq => by
  rcases hr.2.2.2 x hx with hx0 | hs
  · exact h.gbPool x hx0 q hin (hpm q hq)
  · exact src_reads h htk (hs _ hin) (.inl (hpm q hq))

/-- **A source byte is none of the bytes a dispatch reads at the start.** -/
theorem src_reads (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (htk : ∀ x ∈ tk, x ∈ a.taken)
    {q : BitVec 64} (hs : Src σs T sc m0 tk q) (hq : DispatchReads pool wp T cell m0.dmem q) : False :=
  (fixed_reads h hq).not_src htk hs

/-- The frame and `IN_TASK` are none of the bytes a dispatch reads at the start. -/
theorem fragIt_reads (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {q : BitVec 64}
    (hw : Fragment.InFrag m0 2888 q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q)
    (hq : DispatchReads pool wp T cell m0.dmem q) : False := by
  obtain ⟨-, -, -, hreg⟩ := h.frame.sharedApart.2.2.2 q hq
  rcases hw with hw | hw
  · exact hreg ⟨_, List.mem_append_right _ List.mem_cons_self, hw⟩
  · exact hreg ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))))), hw⟩

/-- The frame and `IN_TASK` are in no worker's scratch cell. -/
theorem fragIt_cell (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {q : BitVec 64}
    (hw : Fragment.InFrag m0 2888 q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q) {i : Nat} (hi : i < T)
    (hq : InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q) : False := by
  have hreg : InRegions (sc.regions T) q := ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hq⟩
  rcases hw with hw | hw
  · exact (h.frame.byte hw).2 hreg
  · exact h.scratchPre _ hreg ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ List.mem_cons_self))), hw⟩

/-- The frame and `IN_TASK` are apart from the read-only data. -/
theorem fragIt_rod (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S) {q : BitVec 64}
    (hw : Fragment.InFrag m0 2888 q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q) (hq : InRegions rodD q) : False := by
  obtain ⟨r, hr, hin⟩ := hq
  obtain ⟨hmap, -⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r (rodD_ro hr)
  obtain ⟨-, -, hap, -⟩ := lab_rod h hS hr hmap
  rcases hw with hw | hw
  · exact hap q ⟨_, List.mem_cons_self, hw⟩ ⟨_, List.mem_singleton_self _, hin⟩
  · exact hap q ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hw⟩ ⟨_, List.mem_singleton_self _, hin⟩

/-- The frame and `IN_TASK` hold none of the runtime's GOT slots. -/
theorem fragIt_got (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {q : BitVec 64}
    (hw : Fragment.InFrag m0 2888 q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q) :
    ∀ l ∈ runtimeSyms, ∀ i < 8, q ≠ gotAddr l + BitVec.ofNat 64 i := by
  intro l hl i hi he
  rcases hw with hw | hw
  · exact h.frame.gotApart l hl i hi (he ▸ hw)
  · exact (h.read (List.mem_append_right _ List.mem_cons_self)).2.2.1 l hl i hi (he ▸ hw)

/-- What a write the fragment makes between dispatches may hit, with the runtime at `σ`: the frame, `IN_TASK`, or a
source byte in a live block. -/
def WriteD (σs : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (tk : List (BitVec 64 × Nat)) (it : BitVec 64)
    (σ : RtState) (q : BitVec 64) : Prop :=
  Fragment.InFrag m0 2888 q ∨ InRange it 1 q ∨ (Src σs T sc m0 tk q ∧ ∃ b ∈ σ.live, InRange b.1 b.2 q)

/-- **`RunD` and the blocks handed out across writes of `WriteD`.** -/
theorem runD_keep (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S)
    (htk : ∀ x ∈ tk, x ∈ a.taken) (hr : RunD rt σs T pool wp cell sc m0 tk σ d) {d' : MachineData}
    (hk : Kept d.dmem d'.dmem) {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ q, W q → WriteD σs T sc m0 tk (tb + addrOf inTaskDtpoffLabel) σ q)
    (hgW : ∀ q, W q → T56 q ∨ InRegions (gPowBlocks d.dmem) q → False) :
    RunD rt σs T pool wp cell sc m0 tk σ d' ∧ KeepsB σs T sc m0 σ σ d d' := by
  have hgk := hr.gpowKeep (fun p hp => hs p fun hw => hgW p hw hp) hr.2.2.1.1
    fun b hb => gPowBlocks_live hr.2.2.1.2 b hb
  obtain ⟨⟨lines, hD⟩, hrod, -⟩ := hr
  have hla := hD.1.2.1
  have hcell : ∀ i < T, ∀ q, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q →
      d'.dmem.get? q = d.dmem.get? q := fun i hi q hq => hs q fun hw => by
    rcases hW q hw with hw | hw | ⟨hsrc, -⟩
    · exact fragIt_cell h (.inl hw) hi hq
    · exact fragIt_cell h (.inr hw) hi hq
    · exact (fixed_cell h hi hq).not_src htk hsrc
  have hreads : ∀ q, W q → ¬ PoolReads pool wp T cell sc.tbs sc.off d.dmem q := fun q hw hq => by
    have hd : DispatchReads pool wp T cell m0.dmem q ∨ ∃ i < T, InRange (scratchCell (sc.tbs i) sc.off)
        scratchCellBytes q := by
      rcases hq with (hq | hq | hq | hq | hq) | hq
      · exact .inl (.inl (hD.2.2.2.1 q hq))
      · exact .inl (.inr (.inl hq))
      · exact .inl (.inr (.inr (.inl hq)))
      · exact .inl (.inr (.inr (.inr (.inl hq))))
      · exact .inl (.inr (.inr (.inr (.inr hq))))
      · exact .inr hq
    rcases hd with hd | ⟨i, hi, hc⟩
    · rcases hW q hw with hw | hw | ⟨hsrc, -⟩
      · exact fragIt_reads h (.inl hw) hd
      · exact fragIt_reads h (.inr hw) hd
      · exact src_reads h htk hsrc hd
    · rcases hW q hw with hw | hw | ⟨hsrc, -⟩
      · exact fragIt_cell h (.inl hw) hi hc
      · exact fragIt_cell h (.inr hw) hi hc
      · exact (fixed_cell h hi hc).not_src htk hsrc
  have hown : ∀ q, W q → ¬ σ.own q := fun q hw ho => by
    rcases hW q hw with hw | hw | ⟨-, b, hb, hin⟩
    · exact (fixed_frag h hS hw).not_src htk (src_own hD ho)
    · exact (fixed_it h hS hw).not_src htk (src_own hD ho)
    · obtain ⟨j, hj, rfl⟩ := inRange_eq hin
      exact hla.1 b hb j hj ho
  have hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ W (gotAddr l + BitVec.ofNat 64 i) := fun l hl i hi hw => by
    rcases hW _ hw with hw | hw | ⟨-, b, hb, hin⟩
    · exact fragIt_got h (.inl hw) l hl i hi rfl
    · exact fragIt_got h (.inr hw) l hl i hi rfl
    · exact hD.1.2.2.2.1 b hb l hl i hi hin
  refine ⟨⟨⟨lines, ProverAsm.Statement.Commit.X64.DispatchRt.keep hD hk hs (fun q hw => ⟨hown q hw, hreads q hw⟩) hgot⟩,
    fun q hq hm => ?_, hgk⟩, fun tk' b hf hl => hf.keep hl hk hcell⟩
  rw [hs q fun hw => ?_, hrod q hq hm]
  rcases hW q hw with hw | hw | ⟨hsrc, -⟩
  · exact fragIt_rod h hS (.inl hw) hq
  · exact fragIt_rod h hS (.inr hw) hq
  · exact (fixed_rod h hq).not_src htk hsrc

omit [Kraken.Labels] in
/-- A source byte is the start's runtime memory or one of `tk`. -/
theorem rtMem_of_src {q : BitVec 64} (hs : Src σs T sc m0 tk q) : RtMem σs T sc.lines m0.dmem q ∨ InRegions tk q := by
  rcases hs with ho | hu | ⟨x, hx, hin⟩
  · exact .inl (.inl ho)
  · exact .inl (.inr (.inl hu))
  · rcases List.mem_append.mp hx with hx | hx
    · exact .inr ⟨x, hx, hin⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      exact .inl (.inr (.inr ⟨i, List.mem_range.mp hi, hin⟩))

/-- **What a call into the runtime may change is none of `ReadsB` or `rodD`**, from the frame's base, with
`Sr + 8 ≤ S` bytes, its gift in `WriteD`. -/
theorem call_off (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S)
    (htk : ∀ x ∈ tk, x ∈ a.taken) (hD : DispatchRt rt σs σ pool wp cell T sc tk lines m0 d)
    {Sr : Nat} (hSr : Sr + 8 ≤ S) (hrsp : rspOf d = Fragment.fragBase m0)
    {G : BitVec 64 → Prop} (hG : ∀ q, G q → WriteD σs T sc m0 tk (tb + addrOf inTaskDtpoffLabel) σ q) {q : BitVec 64}
    (hq : ReadsB pool wp T cell sc d.dmem q ∨ InRegions rodD q)
    (hw : σ.own q ∨ scratch d Sr q ∨ G q ∨ (d.dmem.get? q).isNone) (hm : (d.dmem.get? q).isSome) : False := by
  have hstk := h.rtPre.1
  have hready := hD.2.2.1
  have hst : scratch d Sr q → scratchRet m0 S q := fun hs =>
    Fragment.callee_scratchRet hstk hSr hrsp (scratchRet_of_scratch hs)
  rcases hq with (hq | ⟨i, hi, hc⟩) | hq
  · have hq0 : DispatchReads pool wp T cell m0.dmem q := by
      rcases hq with hq | hq
      · exact .inl (hD.2.2.2.1 q hq)
      · exact .inr hq
    obtain ⟨hret, -, -, -⟩ := h.frame.sharedApart.2.2.2 q hq0
    rcases hw with ho | hs | hg | hn
    · exact src_reads h htk (src_own hD ho) hq0
    · exact hret (hst hs)
    · rcases hG q hg with hg | hg | ⟨hsrc, -⟩
      · exact fragIt_reads h (.inl hg) hq0
      · exact fragIt_reads h (.inr hg) hq0
      · exact src_reads h htk hsrc hq0
    · rw [Option.isNone_iff_eq_none.mp hn] at hm; cases hm
  · rcases hw with ho | hs | hg | hn
    · exact (hready.2.2.2.1 i hi |>.2.2.2 q hc).1 ho
    · exact h.frame.stackScratch (hst hs)
        ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hc⟩
    · rcases hG q hg with hg | hg | ⟨hsrc, -⟩
      · exact fragIt_cell h (.inl hg) hi hc
      · exact fragIt_cell h (.inr hg) hi hc
      · exact (fixed_cell h hi hc).not_src htk hsrc
    · rw [Option.isNone_iff_eq_none.mp hn] at hm; cases hm
  · rcases hw with ho | hs | hg | hn
    · exact (fixed_rod h hq).not_src htk (src_own hD ho)
    · obtain ⟨r, hr, hin⟩ := hq
      obtain ⟨hmap, -⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r (rodD_ro hr)
      obtain ⟨j, hj, rfl⟩ := inRange_eq hin
      exact ((lab_rod h hS hr hmap).2.2.2 j hj).2 (hst hs)
    · rcases hG q hg with hg | hg | ⟨hsrc, -⟩
      · exact fragIt_rod h hS (.inl hg) hq
      · exact fragIt_rod h hS (.inr hg) hq
      · exact (fixed_rod h hq).not_src htk hsrc
    · rw [Option.isNone_iff_eq_none.mp hn] at hm; cases hm

/-- A call's gift in the frame or in a block handed out along the fragment is a write of `WriteD`. -/
theorem writeD_of_gift {G : BitVec 64 → Prop}
    (hG : ∀ q, G q → Fragment.InFrag m0 2888 q ∨
      ∃ b, FreshB σs T sc tk σ m0 b d ∧ b ∉ gPowBlocks d.dmem ∧ InRange b.1 b.2 q) :
    ∀ q, G q → WriteD σs T sc m0 tk (tb + addrOf inTaskDtpoffLabel) σ q := fun q hq =>
  (hG q hq).elim .inl fun ⟨b, hf, _, hb⟩ => .inr (.inr ⟨src_fresh hf hb, b, hf.1.1, hb⟩)

/-- **`RunD` across a call into the runtime** from the frame's base that gives it nothing, keeps the live blocks
and hands out new ones, its writes `G` in the frame. -/
theorem runD_call (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S)
    (htk : ∀ x ∈ tk, x ∈ a.taken) (hr : RunD rt σs T pool wp cell sc m0 tk σ d) (hk0 : Kept m0.dmem d.dmem)
    {Sr : Nat} (hSr : Sr + 8 ≤ S) (hrsp : rspOf d = Fragment.fragBase m0) {σ' : RtState} {d' : MachineData}
    {G : BitVec 64 → Prop} (hpost : RtPost rt Sr σ σ' G d d') (hng : NoGift σ σ' d) (hkl : KeepsLive σ σ')
    (hnew : ∀ b ∈ σ'.live, b ∉ σ.live → Handed Sr σ σ' (fun _ => False) d d' b.1 b.2)
    (hG : ∀ q, G q → Fragment.InFrag m0 2888 q ∨
      ∃ b, FreshB σs T sc tk σ m0 b d ∧ b ∉ gPowBlocks d.dmem ∧ InRange b.1 b.2 q) :
    RunD rt σs T pool wp cell sc m0 tk σ' d' ∧ KeepsB σs T sc m0 σ σ' d d' := by
  have hgk := hr.gpowKeep (fun p hp => hpost.2.2.2.1 p fun hw => by
      obtain ⟨hfr, -, hst, hno, hm, hfb⟩ := gpow_off h hS htk hr hp
      rcases hw with ho | hs | hg | hn
      · exact hno ho
      · exact hst (Fragment.callee_scratchRet h.rtPre.1 hSr hrsp (scratchRet_of_scratch hs))
      · rcases hG p hg with hg | ⟨b, hf, hbg, hb⟩
        · exact hfr hg
        · exact hfb b hf hbg hb
      · rw [Option.isNone_iff_eq_none.mp hn] at hm
        cases hm)
    (fun i hi ho => (hng _ ho).elim (hr.2.2.1.1 i hi) fun hn => by
      have := hr.2.2.1.2.1 i hi
      rw [Option.isNone_iff_eq_none.mp hn] at this
      cases this)
    fun b hb => hkl b (gPowBlocks_live hr.2.2.1.2 b hb)
  obtain ⟨⟨lines, hD⟩, hrod, -⟩ := hr
  have hk : Kept d.dmem d'.dmem := hpost.1.2
  have hag : ∀ q, (ReadsB pool wp T cell sc d.dmem q ∨ InRegions rodD q) → (d.dmem.get? q).isSome →
      d'.dmem.get? q = d.dmem.get? q := fun q hq hm =>
    hpost.2.2.2.1 q fun hw => call_off h hS htk hD hSr hrsp (writeD_of_gift hG) hq hw hm
  have hcell : ∀ i < T, ∀ q, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q →
      d'.dmem.get? q = d.dmem.get? q := fun i hi q hq =>
    hag q (.inl (.inr ⟨i, hi, hq⟩)) (by
      obtain ⟨j, hj, rfl⟩ := inRange_eq hq
      exact (hD.2.2.1.2.2.2.1 i hi).1.2.2.2.2.2.2.2.2.1 j hj)
  have hnewB : ∀ b ∈ σ'.live, b ∉ σ.live → ∀ q, InRange b.1 b.2 q → σ.own q ∨ (d.dmem.get? q).isNone :=
    fun b hb hn q hq => by
      obtain ⟨j, hj, rfl⟩ := inRange_eq hq
      rcases ((hnew b hb hn).2.2 j hj).1 with h1 | h1 | h1
      · exact .inl h1
      · exact .inr h1
      · exact h1.elim
  have hready : PoolReady σ' T pool wp cell { sc with lines } d'.dmem :=
    PoolReady.transfer hD.2.2.1 hk (fun q hq hm => hag q (.inl hq) hm) (fun _ _ hb => hkl _ hb)
      (X := fun _ => False) (fun q ho => (hng q ho).imp_right .inl) (fun _ h => h.elim) fun b hb _ => hkl b hb
  have harr : ∀ q, InRange wp (workerBytes * T) q → d'.dmem.get? q = d.dmem.get? q := fun q hq =>
    hag q (.inl (.inl (.inl (.inr (.inl hq))))) (by
      obtain ⟨j, hj, rfl⟩ := inRange_eq hq
      exact hD.2.2.1.2.1.pool.2.2.2.2.2.2.2.2.2.1 j hj)
  have bk : ∀ {q}, σ.own q ∨ (d.dmem.get? q).isNone → RtMem σs T sc.lines m0.dmem q ∨ InRegions tk q :=
    fun {q} h' => h'.elim (fun ho => rtMem_of_src (src_own hD ho))
      fun hn => .inl (.inr (.inl (none_of_kept' hk0 hn)))
  refine ⟨⟨⟨lines, ⟨hpost.2.1, hpost.2.2.1, hpost.2.2.2.2.2⟩, fun b hb hb1 hb2 => hkl b (hD.2.1 b hb hb1 hb2),
    hready, fun q hq => hD.2.2.2.1 q ((ProverX64V3Clmul.Runtime.poolMem_congr harr q).mp hq), hD.2.2.2.2.1,
    fun b hb hn q hq => ?_, fun q ho => ?_⟩, fun q hq hm => (hag q (.inr hq) (hk0 _ hm)).trans (hrod q hq hm), hgk⟩,
    fun tk' b hf hl => hf.keep hl hk hcell⟩
  · by_cases hbo : b ∈ σ.live
    · exact hD.2.2.2.2.2.1 b hbo hn q hq
    · exact bk (hnewB b hb hbo q hq)
  · exact (hng q ho).elim (src_own hD) fun hn => .inr (.inl (none_of_kept' hk0 hn))

/-- **The line a worker's `SCRATCH` cell records** at a ready pool is its scratch's. -/
theorem cell_line {σ : RtState} {d : DataMem} {lines : Nat → BitVec 64 × Nat}
    (hts : TlsScratch σ T sc.tbs sc.off lines d) {i : Nat} (hi : i < T) {n : Nat} {p : BitVec 64}
    (h8 : WordAt d (scratchCell (sc.tbs i) sc.off + 8#64) 8 n)
    (h16 : WordAt d (scratchCell (sc.tbs i) sc.off + 16#64) 8 p.toNat) : n = (lines i).2 ∧ p = (lines i).1 := by
  obtain ⟨-, hc8, hc16, -⟩ := (hts i hi).1
  exact ⟨h8.2.symm.trans hc8.2, BitVec.eq_of_toNat_eq (h16.2.symm.trans hc16.2)⟩

/-- **A block of bytes the runtime owned or that were unmapped is apart from the scratches' lines** a ready pool
records, the cells unchanged since. -/
theorem lines_apart {σ : RtState} {d d' : DataMem} {lines : Nat → BitVec 64 × Nat}
    (hts : TlsScratch σ T sc.tbs sc.off lines d) (hla : LiveApart σ d)
    (hc : ∀ i < T, ∀ q, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q → d'.get? q = d.get? q)
    {b : BitVec 64 × Nat} (hb : ∀ q, InRange b.1 b.2 q → σ.own q ∨ (d.get? q).isNone) :
    ∀ i < T, ∀ (n : Nat) (p : BitVec 64),
      WordAt d' (scratchCell (sc.tbs i) sc.off + 8#64) 8 n →
      WordAt d' (scratchCell (sc.tbs i) sc.off + 16#64) 8 p.toNat →
      ∀ q, InRange b.1 b.2 q → ¬ InRange p (lineBytes * n) q := by
  intro i hi n p h8 h16 q hq hl
  have back : ∀ k, k + 8 ≤ scratchCellBytes → ∀ {v}, WordAt d' (scratchCell (sc.tbs i) sc.off + BitVec.ofNat 64 k) 8 v →
      WordAt d (scratchCell (sc.tbs i) sc.off + BitVec.ofNat 64 k) 8 v := fun k hk v hw =>
    hw.of_agree fun j hj => (hc i hi _ (inR2 _ (by omega))).symm
  obtain ⟨rfl, rfl⟩ := cell_line hts hi (back 8 (by unfold scratchCellBytes; omega) h8)
    (back 16 (by unfold scratchCellBytes; omega) h16)
  have hpos : 0 < (lines i).2 := by
    obtain ⟨j, hj, -⟩ := inRange_eq hl
    exact Nat.pos_of_ne_zero fun h0 => by rw [h0] at hj; omega
  have hlive := (hts i hi).2.1 hpos
  obtain ⟨j, hj, rfl⟩ := inRange_eq hl
  have hm : (d.get? ((lines i).1 + BitVec.ofNat 64 j)).isSome := (hla.2.2 _ hlive).1 j hj
  rcases hb _ hq with ho | hn
  · exact hla.1 _ hlive j hj ho
  · rw [Option.isNone_iff_eq_none.mp hn] at hm
    cases hm

/-- **A block a call into the runtime hands out is one handed out along the fragment** (`FreshB`). -/
theorem runD_handed (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S)
    (htk : ∀ x ∈ tk, x ∈ a.taken) (hr : RunD rt σs T pool wp cell sc m0 tk σ d) (hk0 : Kept m0.dmem d.dmem)
    {Sr : Nat} (hSr : Sr + 8 ≤ S) (hrsp : rspOf d = Fragment.fragBase m0) {σ' : RtState} {d' : MachineData}
    {G : BitVec 64 → Prop} (hpost : RtPost rt Sr σ σ' G d d') {b : BitVec 64 × Nat}
    (hH : Handed Sr σ σ' (fun _ => False) d d' b.1 b.2) (hb : b ∈ σ'.live) (hpos : 0 < b.2)
    (hG : ∀ q, G q → Fragment.InFrag m0 2888 q ∨
      ∃ b, FreshB σs T sc tk σ m0 b d ∧ b ∉ gPowBlocks d.dmem ∧ InRange b.1 b.2 q) :
    FreshB σs T sc tk σ' m0 b d' := by
  obtain ⟨⟨lines, hD⟩, -⟩ := hr
  have hla := hD.1.2.1
  have hby : ∀ q, InRange b.1 b.2 q → σ.own q ∨ (d.dmem.get? q).isNone := fun q hq => by
    obtain ⟨j, hj, rfl⟩ := inRange_eq hq
    rcases (hH.2.2 j hj).1 with h1 | h1 | h1
    · exact .inl h1
    · exact .inr h1
    · exact h1.elim
  have hcell : ∀ i < T, ∀ q, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q →
      d'.dmem.get? q = d.dmem.get? q := fun i hi q hq =>
    hpost.2.2.2.1 q fun hw => call_off h hS htk hD hSr hrsp (writeD_of_gift hG) (.inl (.inr ⟨i, hi, hq⟩)) hw (by
      obtain ⟨j, hj, rfl⟩ := inRange_eq hq
      exact (hD.2.2.1.2.2.2.1 i hi).1.2.2.2.2.2.2.2.2.1 j hj)
  refine ⟨⟨hb, fun hs => ?_, hH.1, hH.2.1, fun i hi => ?_⟩, hpos,
    lines_apart hD.2.2.1.2.2.2.1 hla hcell hby⟩
  · by_contra hn
    have hl := hD.2.1 b hs (fun h' => hn (List.mem_append_left _ h')) (fun h' => hn (List.mem_append_right _ h'))
    rcases hby _ (inR _ hpos) with ho | hu
    · exact hla.1 b hl 0 hpos ho
    · have := (hla.2.2 b hl).1 0 hpos
      rw [Option.isNone_iff_eq_none.mp hu] at this
      cases this
  · rcases hby _ (inR _ hi) with ho | hu
    · rcases src_own hD ho with ho | hu | ⟨x, hx, hin⟩
      · exact .inl ho
      · exact .inr (.inl hu)
      · rcases List.mem_append.mp hx with hx | hx
        · exact .inr (.inr ⟨x, List.mem_append_right _ hx, hin⟩)
        · exact .inr (.inr ⟨x, List.mem_append_left _ hx, hin⟩)
    · exact .inr (.inl (none_of_kept' hk0 hu))

/-- **`RunD` across `free` of a block handed out along the fragment.** -/
theorem runD_free (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S)
    (htk : ∀ x ∈ tk, x ∈ a.taken) (hr : RunD rt σs T pool wp cell sc m0 tk σ d) (hk0 : Kept m0.dmem d.dmem)
    {Sr : Nat} (hSr : Sr + 8 ≤ S) (hrsp : rspOf d = Fragment.fragBase m0) {σ' : RtState} {d' : MachineData}
    {b : BitVec 64 × Nat} (hf : FreshB σs T sc tk σ m0 b d) (hbg : b ∉ gPowBlocks d.dmem)
    (hpost : RtPost rt Sr σ σ' (InRange b.1 b.2) d d') (hlive : σ'.live = σ.live.erase b) :
    RunD rt σs T pool wp cell sc m0 tk σ' d' ∧ KeepsB σs T sc m0 σ σ' d d' := by
  have hgk := hr.gpowKeep (fun p hp => hpost.2.2.2.1 p fun hw => by
      obtain ⟨-, -, hst, hno, hm, hfb⟩ := gpow_off h hS htk hr hp
      rcases hw with ho | hs | hg | hn
      · exact hno ho
      · exact hst (Fragment.callee_scratchRet h.rtPre.1 hSr hrsp (scratchRet_of_scratch hs))
      · exact hfb b hf hbg hg
      · rw [Option.isNone_iff_eq_none.mp hn] at hm
        cases hm)
    (fun i hi ho => by
      rcases hpost.2.2.2.2.1 _ ho with ho | hn | hq
      · exact hr.2.2.1.1 i hi ho
      · have := hr.2.2.1.2.1 i hi
        rw [Option.isNone_iff_eq_none.mp hn] at this
        cases this
      · exact (fixed_tables h (inR _ hi)).not_src htk (src_fresh hf hq))
    fun x hx => by
      rw [hlive]
      exact (List.mem_erase_of_ne fun e => hbg (by rw [← e]; exact hx)).mpr (gPowBlocks_live hr.2.2.1.2 x hx)
  obtain ⟨⟨lines, hD⟩, hrod, -⟩ := hr
  have hk : Kept d.dmem d'.dmem := hpost.1.2
  have hG : ∀ q, InRange b.1 b.2 q → WriteD σs T sc m0 tk (tb + addrOf inTaskDtpoffLabel) σ q := fun q hq =>
    .inr (.inr ⟨src_fresh hf hq, b, hf.1.1, hq⟩)
  have hag : ∀ q, (ReadsB pool wp T cell sc d.dmem q ∨ InRegions rodD q) → (d.dmem.get? q).isSome →
      d'.dmem.get? q = d.dmem.get? q := fun q hq hm =>
    hpost.2.2.2.1 q fun hw => call_off h hS htk hD hSr hrsp hG hq hw hm
  have hcell : ∀ i < T, ∀ q, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q →
      d'.dmem.get? q = d.dmem.get? q := fun i hi q hq =>
    hag q (.inl (.inr ⟨i, hi, hq⟩)) (by
      obtain ⟨j, hj, rfl⟩ := inRange_eq hq
      exact (hD.2.2.1.2.2.2.1 i hi).1.2.2.2.2.2.2.2.2.1 j hj)
  have hsub : ∀ x ∈ σ'.live, x ∈ σ.live := fun x hx => by
    rw [hlive] at hx
    exact List.mem_of_mem_erase hx
  have hts := hD.2.2.1.2.2.2.1
  have hne : ∀ i < T, lineBlock (lines i) ≠ b := fun i hi he => by
    subst he
    obtain ⟨-, hc8, hc16, -⟩ := (hts i hi).1
    have hq : InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 (lineBlock (lines i)).1 := by
      have := inR (lineBlock (lines i)).1 hf.2.1
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    exact hf.2.2 i hi _ _ hc8 hc16 _ hq hq
  have hready : PoolReady σ' T pool wp cell { sc with lines } d'.dmem :=
    PoolReady.transfer hD.2.2.1 hk (fun q hq hm => hag q (.inl hq) hm)
      (fun i hi hb => by rw [hlive]; exact (List.mem_erase_of_ne (hne i hi)).mpr hb)
      (fun q ho => hpost.2.2.2.2.1 q ho)
      (fun q hq => ⟨fun hp => src_reads h htk (src_fresh hf hq) (.inl (hD.2.2.2.1 q hp)), fun i hi hc =>
        (fixed_cell h hi hc).not_src htk (src_fresh hf hq)⟩)
      fun x hx ⟨q, hq, hpm⟩ => by
        rw [hlive]
        refine (List.mem_erase_of_ne fun e => ?_).mpr hx
        subst e
        exact src_reads h htk (src_fresh hf hq) (.inl (hD.2.2.2.1 q hpm))
  have harr : ∀ q, InRange wp (workerBytes * T) q → d'.dmem.get? q = d.dmem.get? q := fun q hq =>
    hag q (.inl (.inl (.inl (.inr (.inl hq))))) (by
      obtain ⟨j, hj, rfl⟩ := inRange_eq hq
      exact hD.2.2.1.2.1.pool.2.2.2.2.2.2.2.2.2.1 j hj)
  refine ⟨⟨⟨lines, ⟨hpost.2.1, hpost.2.2.1, hpost.2.2.2.2.2⟩, fun x hx hx1 hx2 => ?_,
    hready, fun q hq => hD.2.2.2.1 q ((ProverX64V3Clmul.Runtime.poolMem_congr harr q).mp hq), hD.2.2.2.2.1,
    fun x hx hn => hD.2.2.2.2.2.1 x (hsub x hx) hn, fun q ho => ?_⟩,
    fun q hq hm => (hag q (.inr hq) (hk0 _ hm)).trans (hrod q hq hm), hgk⟩,
    fun tk' x hx hl => hx.keep hl hk hcell⟩
  · rw [hlive]
    refine (List.mem_erase_of_ne fun e => ?_).mpr (hD.2.1 x hx hx1 hx2)
    subst e
    rcases List.mem_append.mp (hf.1.2.1 hx) with h' | h'
    · exact hx1 h'
    · exact hx2 h'
  · rcases hpost.2.2.2.2.1 q ho with ho | hn | hq
    · exact src_own hD ho
    · exact .inr (.inl (none_of_kept' hk0 hn))
    · exact src_fresh hf hq

/-- **`RunD` across a call that moves blocks handed out along the fragment** (`do_reserve_and_handle`): it takes
back `old`, none of `TABLES`' buffers, writes them and the frame, keeps the other live blocks and hands out new ones
of what the runtime owned, was unmapped or was `old`, each then one of the fragment's and none of `TABLES`'
buffers. -/
theorem runD_realloc (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S)
    (htk : ∀ x ∈ tk, x ∈ a.taken) (hr : RunD rt σs T pool wp cell sc m0 tk σ d) (hk0 : Kept m0.dmem d.dmem)
    {Sr : Nat} (hSr : Sr + 8 ≤ S) (hrsp : rspOf d = Fragment.fragBase m0) {σ' : RtState} {d' : MachineData}
    {G : BitVec 64 → Prop} {old : List (BitVec 64 × Nat)}
    (hold : ∀ b ∈ old, FreshB σs T sc tk σ m0 b d ∧ b ∉ gPowBlocks d.dmem) (hpost : RtPost rt Sr σ σ' G d d')
    (hown : ∀ q, σ'.own q → σ.own q ∨ (d.dmem.get? q).isNone ∨ InRegions old q)
    (hG : ∀ q, G q → Fragment.InFrag m0 2888 q ∨ InRegions old q) (hlive : ∀ b ∈ σ.live, b ∉ old → b ∈ σ'.live)
    (hnew : ∀ b ∈ σ'.live, b ∉ σ.live → Handed Sr σ σ' (InRegions old) d d' b.1 b.2) :
    RunD rt σs T pool wp cell sc m0 tk σ' d' ∧ KeepsB σs T sc m0 σ σ' d d' ∧
      ∀ b ∈ σ'.live, b ∉ σ.live → 0 < b.2 → FreshB σs T sc tk σ' m0 b d' ∧ b ∉ gPowBlocks d'.dmem := by
  have hG' : ∀ q, G q → Fragment.InFrag m0 2888 q ∨
      ∃ b, FreshB σs T sc tk σ m0 b d ∧ b ∉ gPowBlocks d.dmem ∧ InRange b.1 b.2 q := fun q hq =>
    (hG q hq).imp_right fun ⟨b, hb, hin⟩ => ⟨b, (hold b hb).1, (hold b hb).2, hin⟩
  have hagT : ∀ p, T56 p ∨ InRegions (gPowBlocks d.dmem) p → d'.dmem.get? p = d.dmem.get? p := fun p hp =>
    hpost.2.2.2.1 p fun hw => by
      obtain ⟨hfr, -, hst, hno, hm, hfb⟩ := gpow_off h hS htk hr hp
      rcases hw with ho | hs | hg | hn
      · exact hno ho
      · exact hst (Fragment.callee_scratchRet h.rtPre.1 hSr hrsp (scratchRet_of_scratch hs))
      · rcases hG' p hg with hg | ⟨b, hf, hbg, hb⟩
        · exact hfr hg
        · exact hfb b hf hbg hb
      · rw [Option.isNone_iff_eq_none.mp hn] at hm
        cases hm
  have hnotOld : ∀ x ∈ σ.live, x ∈ gPowBlocks d.dmem → x ∉ old := fun x _ hx ho => (hold x ho).2 hx
  have hgk := hr.gpowKeep hagT
    (fun i hi ho => by
      rcases hown _ ho with ho | hn | ⟨x, hx, hq⟩
      · exact hr.2.2.1.1 i hi ho
      · have := hr.2.2.1.2.1 i hi
        rw [Option.isNone_iff_eq_none.mp hn] at this
        cases this
      · exact (fixed_tables h (inR _ hi)).not_src htk (src_fresh (hold x hx).1 hq))
    fun x hx => hlive x (gPowBlocks_live hr.2.2.1.2 x hx)
      (hnotOld x (gPowBlocks_live hr.2.2.1.2 x hx) hx)
  have hgp : gPowBlocks d'.dmem = gPowBlocks d.dmem := gPowBlocks_agree fun p hp => hagT p (.inl hp)
  have hgpT := hr.2.2.1
  obtain ⟨⟨lines, hD⟩, hrod, -⟩ := hr
  have hla := hD.1.2.1
  have hk : Kept d.dmem d'.dmem := hpost.1.2
  have hag : ∀ q, (ReadsB pool wp T cell sc d.dmem q ∨ InRegions rodD q) → (d.dmem.get? q).isSome →
      d'.dmem.get? q = d.dmem.get? q := fun q hq hm =>
    hpost.2.2.2.1 q fun hw => call_off h hS htk hD hSr hrsp (writeD_of_gift hG') hq hw hm
  have hcell : ∀ i < T, ∀ q, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q →
      d'.dmem.get? q = d.dmem.get? q := fun i hi q hq =>
    hag q (.inl (.inr ⟨i, hi, hq⟩)) (by
      obtain ⟨j, hj, rfl⟩ := inRange_eq hq
      exact (hD.2.2.1.2.2.2.1 i hi).1.2.2.2.2.2.2.2.2.1 j hj)
  have hts := hD.2.2.1.2.2.2.1
  have hnewB : ∀ b ∈ σ'.live, b ∉ σ.live → ∀ q, InRange b.1 b.2 q →
      σ.own q ∨ (d.dmem.get? q).isNone ∨ InRegions old q := fun b hb hn q hq => by
    obtain ⟨j, hj, rfl⟩ := inRange_eq hq
    exact ((hnew b hb hn).2.2 j hj).1
  have hneL : ∀ i < T, lineBlock (lines i) ∉ old := fun i hi ho => by
    obtain ⟨-, hc8, hc16, -⟩ := (hts i hi).1
    have hf := (hold _ ho).1
    have hq : InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 (lineBlock (lines i)).1 := by
      have := inR (lineBlock (lines i)).1 hf.2.1
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    exact hf.2.2 i hi _ _ hc8 hc16 _ hq hq
  have hready : PoolReady σ' T pool wp cell { sc with lines } d'.dmem :=
    PoolReady.transfer hD.2.2.1 hk (fun q hq hm => hag q (.inl hq) hm)
      (fun i hi hb => hlive _ hb (hneL i hi)) (X := InRegions old) hown
      (fun q ⟨x, hx, hq⟩ => ⟨fun hp => src_reads h htk (src_fresh (hold x hx).1 hq) (.inl (hD.2.2.2.1 q hp)), fun i hi hc =>
        (fixed_cell h hi hc).not_src htk (src_fresh (hold x hx).1 hq)⟩)
      fun x hx ⟨q, hq, hpm⟩ => hlive x hx fun ho =>
        src_reads h htk (src_fresh (hold x ho).1 hq) (.inl (hD.2.2.2.1 q hpm))
  have harr : ∀ q, InRange wp (workerBytes * T) q → d'.dmem.get? q = d.dmem.get? q := fun q hq =>
    hag q (.inl (.inl (.inl (.inr (.inl hq))))) (by
      obtain ⟨j, hj, rfl⟩ := inRange_eq hq
      exact hD.2.2.1.2.1.pool.2.2.2.2.2.2.2.2.2.1 j hj)
  have bk : ∀ {q}, σ.own q ∨ (d.dmem.get? q).isNone ∨ InRegions old q →
      RtMem σs T sc.lines m0.dmem q ∨ InRegions tk q := fun {q} h' => by
    rcases h' with ho | hn | ⟨x, hx, hq⟩
    · exact rtMem_of_src (src_own hD ho)
    · exact .inl (.inr (.inl (none_of_kept' hk0 hn)))
    · exact rtMem_of_src (src_fresh (hold x hx).1 hq)
  have hsrc : ∀ {q}, σ.own q ∨ (d.dmem.get? q).isNone ∨ InRegions old q → Src σs T sc m0 tk q := fun {q} h' => by
    rcases h' with ho | hn | ⟨x, hx, hq⟩
    · exact src_own hD ho
    · exact .inr (.inl (none_of_kept' hk0 hn))
    · exact src_fresh (hold x hx).1 hq
  refine ⟨⟨⟨lines, ⟨hpost.2.1, hpost.2.2.1, hpost.2.2.2.2.2⟩, fun x hx hx1 hx2 => ?_,
    hready, fun q hq => hD.2.2.2.1 q ((ProverX64V3Clmul.Runtime.poolMem_congr harr q).mp hq), hD.2.2.2.2.1,
    fun b hb hn q hq => ?_, fun q ho => hsrc (hown q ho)⟩,
    fun q hq hm => (hag q (.inr hq) (hk0 _ hm)).trans (hrod q hq hm), hgk⟩,
    fun tk' x hx hl => hx.keep hl hk hcell, fun b hb hn hpos => ⟨?_, ?_⟩⟩
  · refine hlive x (hD.2.1 x hx hx1 hx2) fun ho => ?_
    rcases List.mem_append.mp ((hold x ho).1.1.2.1 hx) with h' | h'
    · exact hx1 h'
    · exact hx2 h'
  · by_cases hbo : b ∈ σ.live
    · exact hD.2.2.2.2.2.1 b hbo hn q hq
    · exact bk (hnewB b hb hbo q hq)
  · have hH := hnew b hb hn
    refine ⟨⟨hb, fun hs => ?_, hH.1, hH.2.1, fun i hi => ?_⟩, hpos, fun i hi n p h8 h16 q hq hl => ?_⟩
    · refine Classical.byContradiction fun hn' => ?_
      have hl := hD.2.1 b hs (fun h' => hn' (List.mem_append_left _ h'))
        (fun h' => hn' (List.mem_append_right _ h'))
      exact hn hl
    · rcases hsrc (hnewB b hb hn _ (inR _ hi)) with ho | hu | ⟨x, hx, hin⟩
      · exact .inl ho
      · exact .inr (.inl hu)
      · rcases List.mem_append.mp hx with hx | hx
        · exact .inr (.inr ⟨x, List.mem_append_right _ hx, hin⟩)
        · exact .inr (.inr ⟨x, List.mem_append_left _ hx, hin⟩)
    · have back : ∀ k, k + 8 ≤ scratchCellBytes → ∀ {v},
          WordAt d'.dmem (scratchCell (sc.tbs i) sc.off + BitVec.ofNat 64 k) 8 v →
          WordAt d.dmem (scratchCell (sc.tbs i) sc.off + BitVec.ofNat 64 k) 8 v := fun k hk' v hw =>
        hw.of_agree fun j hj => (hcell i hi _ (inR2 _ (by omega))).symm
      have h8d := back 8 (by unfold scratchCellBytes; omega) h8
      have h16d := back 16 (by unfold scratchCellBytes; omega) h16
      rcases hnewB b hb hn q hq with ho | hu | ⟨x, hx, hin⟩
      · exact lines_apart hts hla (fun _ _ _ _ => rfl) (b := (q, 1)) (fun q' hq' => by
          obtain ⟨j, hj, rfl⟩ := inRange_eq hq'
          rw [show j = 0 by omega, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
          exact .inl ho) i hi n p h8d h16d q (by
            have := inR q (show 0 < 1 by decide)
            rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this) hl
      · exact lines_apart hts hla (fun _ _ _ _ => rfl) (b := (q, 1)) (fun q' hq' => by
          obtain ⟨j, hj, rfl⟩ := inRange_eq hq'
          rw [show j = 0 by omega, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
          exact .inr hu) i hi n p h8d h16d q (by
            have := inR q (show 0 < 1 by decide)
            rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this) hl
      · exact (hold x hx).1.2.2 i hi n p h8d h16d q hin hl
  · rw [hgp]
    exact fun hg => hn (gPowBlocks_live hgpT.2 b hg)

/-- **A byte off S1's regions**: off the frame, `buildReads`, `IN_TASK`, the runtime's GOT slots, the statics of
`labR` and the vtables and tables. -/
theorem not_s1 {q : BitVec 64} (hfr : ¬ Fragment.InFrag m0 2888 q)
    (hrd : ∀ r ∈ buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)], ¬ InRange r.1 r.2 q)
    (hgot : ∀ l ∈ runtimeSyms, ¬ InRange (gotAddr l) 8 q)
    (hst : ¬ (InRange (addrOf topologyLabel) topoBytes q ∨ InRange (addrOf poolLabel) poolStaticBytes q ∨
      InRange (addrOf globalPanicCountLabel) 8 q))
    (hrod : ¬ InRegions (vtableRegions buildVtables ++ buildRod) q) :
    ¬ InRegions (buildRegions (tb + addrOf inTaskDtpoffLabel) m0) q := by
  rintro ⟨r, hr, hin⟩
  simp only [buildRegions, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hr
  rcases hr with (((((rfl | rfl | rfl) | (rfl | rfl)) | ⟨l, hl, rfl⟩) | ⟨x, hx, rfl⟩) | rfl)
  · exact hfr hin
  · exact hrd _ (by simp [buildReads]) hin
  · exact hrd _ (by simp [buildReads]) hin
  · exact hgot "malloc" (by simp [runtimeSyms]) hin
  · exact hrd _ (List.mem_append_right _ List.mem_cons_self) hin
  · exact hgot l ((by decide : ∀ l ∈ gotS1, l ∈ runtimeSyms) l hl) hin
  · rcases lab_in hx hin with hs | hs
    · exact hst hs
    · exact hrod hs
  · exact hrd _ (by simp [buildReads]) hin

/-- **The pool's memory at the start is none of S1's regions.** -/
theorem poolMem_s1 (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {q : BitVec 64}
    (hq : PoolMem pool wp T m0.dmem q) : ¬ InRegions (buildRegions (tb + addrOf inTaskDtpoffLabel) m0) q := by
  obtain ⟨-, -, -, hreg⟩ := h.frame.sharedApart.2.2.2 q (.inl hq)
  have hpp := h.2.2.2.2.1.2.1
  refine not_s1 (fun hfr => hreg ⟨_, List.mem_append_right _ List.mem_cons_self, hfr⟩)
    (fun r hr hin => hreg ⟨r, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_append_left _ ?_))), hin⟩) (fun l hl hin => ?_)
    (fun hs => (h.frame.sharedApart.1 q hq) (hs.imp_right fun hs => hs.imp_right .inr))
    (fun ⟨r, hr, hin⟩ => ?_)
  · rcases List.mem_append.mp hr with hr | hr
    · exact List.mem_append_right _ hr
    · exact List.mem_append_left _ (List.mem_append_right _ hr)
  · obtain ⟨j, hj, rfl⟩ := inRange_eq hin
    exact hpp.got l hl j hj hq
  · obtain ⟨j, hj, rfl⟩ := inRange_eq hin
    have hr' : r ∈ rodD := by
      rcases List.mem_append.mp hr with hr | hr
      · exact List.mem_append_left _ (List.mem_append_left _ hr)
      · exact List.mem_append_right _ hr
    exact ((h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r (rodD_ro hr')).2 j hj).2 hq

/-- `vtFill`'s vtables are among `buildVtables`'. -/
theorem vtFill_sub {r : BitVec 64 × Nat} (hr : r ∈ vtFill) : r ∈ vtableRegions buildVtables := by
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
  refine List.mem_map_of_mem ?_
  simp only [buildVtables, ProverAsm.Statement.dispatchVtables, List.map_append, List.mem_append] at hv ⊢
  tauto

/-- A byte of `vtFill` is one of `rodD`. -/
theorem vtFill_rodD {q : BitVec 64} (hq : InRegions vtFill q) : InRegions rodD q :=
  let ⟨r, hr, hin⟩ := hq
  ⟨r, List.mem_append_left _ (List.mem_append_left _ (vtFill_sub hr)), hin⟩

/-- A region of `rodD` is one of `BuildPre`'s regions. -/
theorem rodD_rs {r : BitVec 64 × Nat} (hr : r ∈ rodD) :
    r ∈ buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ a.taken ++
      traceBlocks m0.dmem (off (proveBuildLoc.exec m0) 56) ++
      (vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ buildRod) :=
  List.mem_append_right _ hr

omit [Kraken.Labels] in
/-- A byte of the scratches' regions is a worker's cell or line. -/
theorem regions_cases {lines : Nat → BitVec 64 × Nat} {q : BitVec 64}
    (hq : InRegions (({ sc with lines } : Scratches).regions T) q) :
    ∃ i < T, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q ∨
      InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q := by
  obtain ⟨r, hr, hin⟩ := hq
  obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact ⟨i, List.mem_range.mp hi, .inl hin⟩
  · exact ⟨i, List.mem_range.mp hi, .inr hin⟩

/-- **A worker's cell is none of S1's regions**, given it holds no byte of the runtime's GOT slots. -/
theorem cell_s1 (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hcg : ∀ i < T, GotApart (scratchCell (sc.tbs i) sc.off) scratchCellBytes) {i : Nat} (hi : i < T) {q : BitVec 64}
    (hq : InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q) :
    ¬ InRegions (buildRegions (tb + addrOf inTaskDtpoffLabel) m0) q := by
  have hreg : InRegions (sc.regions T) q := ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hq⟩
  refine not_s1 (fun hfr => fragIt_cell h (.inl hfr) hi hq)
    (fun r hr hin => h.scratchPre q hreg
      ⟨r, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr)), hin⟩)
    (fun l hl hin => ?_) (fun hs => ?_) (fun ⟨r, hr, hin⟩ => ?_)
  · obtain ⟨j, hj, he⟩ := inRange_eq hin
    obtain ⟨k, hk, rfl⟩ := inRange_eq hq
    exact hcg i hi l hl j hj (he ▸ inR _ hk)
  · obtain ⟨-, -, -, hr⟩ := h.frame.sharedApart.2.2.2 q (.inr (hs.imp_right fun hs => hs.imp_right .inr))
    exact hr ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩), hq⟩
  · refine h.scratchPre q hreg ⟨r, rodD_rs ?_, hin⟩
    rcases List.mem_append.mp hr with hr | hr
    · exact List.mem_append_left _ (List.mem_append_left _ hr)
    · exact List.mem_append_right _ hr

/-- **A dispatch from the frame's base finds the pool ready**, what the call names apart from what the dispatch
reads and from the scratches, and what code that dispatches may write none of the frame, S1's regions, the tables
and the blocks handed out. -/
theorem runD_ready (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S)
    (htk : ∀ x ∈ tk, x ∈ a.taken) (hcg : ∀ i < T, GotApart (scratchCell (sc.tbs i) sc.off) scratchCellBytes)
    (hr : RunD rt σs T pool wp cell sc m0 tk σ d) (hk0 : Kept m0.dmem d.dmem) (hrsp : rspOf d = Fragment.fragBase m0)
    {Sr : Nat} (hSr : Sr + 8 ≤ S) :
    ∃ lines, PoolReady σ T pool wp cell { sc with lines } d.dmem ∧
      (∀ rs, (∀ q, InRegions rs q → CallReg σs T sc tk m0 (tb + addrOf inTaskDtpoffLabel) σ d q) →
        SharedApart σ Sr pool wp T cell { sc with lines } rs d ∧ ScratchPre T { sc with lines } rs) ∧
      ∀ q, DispatchMem Sr σ pool wp T { sc with lines } d q → ¬ Fragment.InFrag m0 2888 q ∧
        ¬ InRegions (buildRegions (tb + addrOf inTaskDtpoffLabel) m0) q ∧ ¬ InRegions buildRod q ∧
        ∀ b, FreshB σs T sc tk σ m0 b d → ¬ InRange b.1 b.2 q := by
  obtain ⟨⟨lines, hD⟩, -⟩ := hr
  have hready := hD.2.2.1
  have hts := hready.2.2.2.1
  have hla := hD.1.2.1
  have hstk := h.rtPre.1
  have hSA := h.frame.sharedApart
  -- a block handed out is apart from the scratches' lines now
  have fl : ∀ {b}, FreshB σs T sc tk σ m0 b d → ∀ i < T, ∀ q, InRange b.1 b.2 q →
      ¬ InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q := fun hf i hi q hq => by
    obtain ⟨-, hc8, hc16, -⟩ := (hts i hi).1
    exact hf.2.2 i hi _ _ hc8 hc16 q hq
  have rsTB : (addrOf gPowTablesLabel, 56) ∈ (Fragment.fragBase m0, 2888 + 8) :: (proveBuildLoc.frame m0 ++ a.taken ++
      [(tb + addrOf inTaskDtpoffLabel, 1)] ++ buildReads proveBuildLoc m0 ++
      (vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel]) ++ [(addrOf gPowTablesLabel, 56)]) :=
    List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
  have rsVT : ∀ r ∈ vtFill, r ∈ (Fragment.fragBase m0, 2888 + 8) :: (proveBuildLoc.frame m0 ++ a.taken ++
      [(tb + addrOf inTaskDtpoffLabel, 1)] ++ buildReads proveBuildLoc m0 ++
      (vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel]) ++ [(addrOf gPowTablesLabel, 56)]) :=
    fun r hr => List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_append_left _ (vtFill_sub hr))))
  refine ⟨lines, hready, fun rs hrs => ⟨⟨fun q hq => hSA.1 q (hD.2.2.2.1 q hq), hSA.2.1, hSA.2.2.1,
    fun q hq => ?_⟩, fun q hq hq' => ?_⟩, fun q hq => ?_⟩
  · -- what a dispatch reads
    have hq0 : DispatchReads pool wp T cell m0.dmem q := by
      rcases hq with hq | hq
      · exact .inl (hD.2.2.2.1 q hq)
      · exact .inr hq
    obtain ⟨hret, -, hgot, hreg⟩ := hSA.2.2.2 q hq0
    refine ⟨fun hs => hret (Fragment.callee_scratchRet hstk hSr hrsp hs),
      fun ho => src_reads h htk (src_own hD ho) hq0, hgot, fun hin => ?_⟩
    obtain ⟨r, hr, hin⟩ := hin
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨i, hi, hc | hl⟩ := regions_cases (sc := sc) ⟨r, hr, hin⟩
      · exact hreg ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩), hc⟩
      · exact src_reads h htk (src_line hD hi hl) hq0
    · rcases hrs q ⟨r, hr, hin⟩ with hc | ⟨b, hf, hb⟩ | hc | ⟨r', hr', hc⟩ | hc
      · exact fragIt_reads h (.inl hc) hq0
      · exact src_reads h htk (src_fresh hf hb) hq0
      · exact hreg ⟨_, List.mem_append_right _ rsTB, hc⟩
      · exact hreg ⟨r', List.mem_append_right _ (rsVT r' hr'), hc⟩
      · exact fragIt_reads h (.inr hc) hq0
  · -- the scratches against what the call names
    obtain ⟨i, hi, hc | hl⟩ := regions_cases (sc := sc) hq
    · have hreg : InRegions (sc.regions T) q :=
        ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hc⟩
      rcases hrs q hq' with hw | ⟨b, hf, hb⟩ | hw | ⟨r', hr', hw⟩ | hw
      · exact fragIt_cell h (.inl hw) hi hc
      · exact (fixed_cell h hi hc).not_src htk (src_fresh hf hb)
      · exact h.scratchTables hreg hw
      · exact h.scratchPre q hreg ⟨r', rodD_rs (List.mem_append_left _ (List.mem_append_left _ (vtFill_sub hr'))), hw⟩
      · exact fragIt_cell h (.inr hw) hi hc
    · have hsrc := src_line hD hi hl
      rcases hrs q hq' with hw | ⟨b, hf, hb⟩ | hw | hw | hw
      · exact (fixed_frag h hS hw).not_src htk hsrc
      · exact fl hf i hi q hb hl
      · exact (fixed_tables h hw).not_src htk hsrc
      · exact (fixed_rod h (vtFill_rodD hw)).not_src htk hsrc
      · exact (fixed_it h hS hw).not_src htk hsrc
  · -- what code that dispatches may write
    have rodOf : InRegions buildRod q → InRegions rodD q := fun ⟨r, hr, hin⟩ => ⟨r, List.mem_append_right _ hr, hin⟩
    have none : (d.dmem.get? q).isNone → Src σs T sc m0 tk q := fun hn => .inr (.inl (none_of_kept' hk0 hn))
    have srcAll : Src σs T sc m0 tk q → ¬ Fragment.InFrag m0 2888 q ∧
        ¬ InRegions (buildRegions (tb + addrOf inTaskDtpoffLabel) m0) q ∧ ¬ InRegions buildRod q := fun hs =>
      ⟨fun hw => (fixed_frag h hS hw).not_src htk hs, fun hw => (fixed_s1 h hS hw).not_src htk hs,
        fun hw => (fixed_rod h (rodOf hw)).not_src htk hs⟩
    have ownB : σ.own q → ∀ b, FreshB σs T sc tk σ m0 b d → ¬ InRange b.1 b.2 q := fun ho b hf hb => by
      obtain ⟨j, hj, rfl⟩ := inRange_eq hb
      exact hla.1 b hf.1.1 j hj ho
    have noneB : (d.dmem.get? q).isNone → ∀ b, FreshB σs T sc tk σ m0 b d → ¬ InRange b.1 b.2 q :=
      fun hn b hf hb => by
        obtain ⟨j, hj, rfl⟩ := inRange_eq hb
        have := hf.1.2.2.1 j hj
        rw [Option.isNone_iff_eq_none.mp hn] at this
        cases this
    rcases hq with hs | ho | hn | hp | (⟨i, hi, hc | hl⟩ | ho | hn)
    · obtain ⟨hb, hs0⟩ := Fragment.callee_scratch hstk hSr hrsp hs
      have hsr := Fragment.callee_scratchRet hstk hSr hrsp (scratchRet_of_scratch hs)
      refine ⟨fun hw => h.frame.not_below hstk hw hb, fun hw => (b_off h hS hw).2.2 hb, fun ⟨r, hr, hin⟩ => ?_,
        fun b hf hin => (fresh_off h hS htk hf hin).1 hb⟩
      obtain ⟨hmap, -⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r
        (rodD_ro (List.mem_append_right _ hr))
      obtain ⟨j, hj, rfl⟩ := inRange_eq hin
      exact ((lab_rod h hS (List.mem_append_right _ hr) hmap).2.2.2 j hj).2 hsr
    · exact ⟨(srcAll (src_own hD ho)).1, (srcAll (src_own hD ho)).2.1, (srcAll (src_own hD ho)).2.2, ownB ho⟩
    · exact ⟨(srcAll (none hn)).1, (srcAll (none hn)).2.1, (srcAll (none hn)).2.2, noneB hn⟩
    · have hp0 := hD.2.2.2.1 q hp
      refine ⟨fun hw => fragIt_reads h (.inl hw) (.inl hp0), poolMem_s1 h hp0, fun ⟨r, hr, hin⟩ => ?_,
        fun b hf hb => src_reads h htk (src_fresh hf hb) (.inl hp0)⟩
      obtain ⟨j, hj, rfl⟩ := inRange_eq hin
      exact ((h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r
        (rodD_ro (List.mem_append_right _ hr))).2 j hj).2 hp0
    · have hreg : InRegions (sc.regions T) q :=
        ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hc⟩
      exact ⟨fun hw => fragIt_cell h (.inl hw) hi hc, cell_s1 h hcg hi hc,
        fun ⟨r, hr, hin⟩ => h.scratchPre q hreg ⟨r, rodD_rs (List.mem_append_right _ hr), hin⟩,
        fun b hf hb => (fixed_cell h hi hc).not_src htk (src_fresh hf hb)⟩
    · have hsrc := src_line hD hi hl
      exact ⟨(srcAll hsrc).1, (srcAll hsrc).2.1, (srcAll hsrc).2.2, fun b hf hb => fl hf i hi q hb hl⟩
    · exact ⟨(srcAll (src_own hD ho)).1, (srcAll (src_own hD ho)).2.1, (srcAll (src_own hD ho)).2.2, ownB ho⟩
    · exact ⟨(srcAll (none hn)).1, (srcAll (none hn)).2.1, (srcAll (none hn)).2.2, noneB hn⟩

/-- The scratches' lines a ready pool records are the same lines. -/
theorem lines_eq {σ : RtState} {dd : DataMem} {l1 l2 : Nat → BitVec 64 × Nat}
    (h1 : TlsScratch σ T sc.tbs sc.off l1 dd) (h2 : TlsScratch σ T sc.tbs sc.off l2 dd) : ∀ i < T, l1 i = l2 i :=
  fun i hi => by
    obtain ⟨-, hc8, hc16, -⟩ := (h1 i hi).1
    obtain ⟨e1, e2⟩ := cell_line h2 hi hc8 hc16
    exact Prod.ext e2 e1

omit [Kraken.Labels] in
theorem blocks_congr {l1 l2 : Nat → BitVec 64 × Nat} (he : ∀ i < T, l1 i = l2 i) :
    ({ sc with lines := l1 } : Scratches).blocks T = ({ sc with lines := l2 } : Scratches).blocks T :=
  List.map_congr_left fun i hi => by
    show lineBlock (l1 i) = lineBlock (l2 i)
    rw [he i (List.mem_range.mp hi)]

/-- **`DispatchRt` reads the start's lines below `T` only.** -/
theorem dispatchRt_congr {σ σ' : RtState} {f : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat}
    {m m' : MachineData} {l1 l2 : Nat → BitVec 64 × Nat} (he : ∀ i < T, l1 i = l2 i)
    (hD : DispatchRt rt σ σ' pool wp cell T { sc with lines := l1 } f lines' m m') :
    DispatchRt rt σ σ' pool wp cell T { sc with lines := l2 } f lines' m m' := by
  have hb := blocks_congr (sc := sc) he
  have hm : ∀ p, RtMem σ T l1 m.dmem p → RtMem σ T l2 m.dmem p := fun p h => by
    rcases h with h | h | ⟨i, hi, h⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨i, hi, he i hi ▸ h⟩)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hD
  refine ⟨h1, fun b hb' hn hf => h2 b hb' (fun h' => hn (hb ▸ h')) hf, h3, h4, fun i hi p hp => (h5 i hi p hp).imp_left (hm p),
    fun b hb' hn p hp => (h6 b hb' hn p hp).imp_left (hm p), fun p hp => ?_⟩
  have := h7 p hp
  rwa [hb] at this

/-- **What code that dispatches may write is none of `rodD`.** -/
theorem dispatchMem_rod (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S)
    (htk : ∀ x ∈ tk, x ∈ a.taken) (hD : DispatchRt rt σs σ pool wp cell T sc tk lines m0 d) (hk0 : Kept m0.dmem d.dmem)
    (hrsp : rspOf d = Fragment.fragBase m0) {Sr : Nat} (hSr : Sr + 8 ≤ S) {q : BitVec 64}
    (hq : DispatchMem Sr σ pool wp T { sc with lines } d q) (hr : InRegions rodD q) : False := by
  have hstk := h.rtPre.1
  have hfx := fixed_rod h hr
  obtain ⟨r, hrr, hin⟩ := hr
  obtain ⟨hmap, hro⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r (rodD_ro hrr)
  obtain ⟨j, hj, rfl⟩ := inRange_eq hin
  rcases hq with hs | ho | hn | hp | (⟨i, hi, hc | hl⟩ | ho | hn)
  · exact ((lab_rod h hS hrr hmap).2.2.2 j hj).2
      (Fragment.callee_scratchRet hstk hSr hrsp (scratchRet_of_scratch hs))
  · exact hfx.not_src htk (src_own hD ho)
  · exact hfx.not_src htk (.inr (.inl (none_of_kept' hk0 hn)))
  · exact (hro j hj).2 (hD.2.2.2.1 _ hp)
  · exact h.scratchPre _ ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hc⟩
      ⟨r, rodD_rs hrr, inR _ hj⟩
  · exact hfx.not_src htk (src_line hD hi hl)
  · exact hfx.not_src htk (src_own hD ho)
  · exact hfx.not_src htk (.inr (.inl (none_of_kept' hk0 hn)))

/-- **A source byte is the fragment's outer memory, unmapped at the start or one of `tk`.** -/
theorem outB_of_src (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S) {q : BitVec 64}
    (hs : Src σs T sc m0 tk q) :
    OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 q ∨ Unm m0 q ∨ InRegions tk q := by
  rcases hs with ho | hu | ⟨x, hx, hin⟩
  · exact .inl (outB_own h hS ho)
  · exact .inr (.inl hu)
  · rcases List.mem_append.mp hx with hx | hx
    · exact .inr (.inr ⟨x, hx, hin⟩)
    · exact .inl (line_outB h ⟨x, List.mem_append_left _ hx, hin⟩)

/-- **What code that dispatches may write is none of `TABLES`'s bytes.** -/
theorem dispatchMem_tables (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S)
    (htk : ∀ x ∈ tk, x ∈ a.taken) (hD : DispatchRt rt σs σ pool wp cell T sc tk lines m0 d)
    (hgp : GPowTablesAt σ d.dmem) (hrsp : rspOf d = Fragment.fragBase m0) {Sr : Nat} (hSr : Sr + 8 ≤ S) {l : Nat → BitVec 64 × Nat}
    (he : ∀ i < T, l i = lines i) {q : BitVec 64}
    (hq : DispatchMem Sr σ pool wp T { sc with lines := l } d q) (ht : T56 q) : False := by
  obtain ⟨-, hst, -, -⟩ := tables_off h hS (.inl ht)
  have hfx := fixed_tables h ht
  have hm : (d.dmem.get? q).isSome := by
    obtain ⟨j, hj, rfl⟩ := inRange_eq ht
    exact hgp.2.1 j hj
  rcases hq with hs | ho | hn | hp | (⟨i, hi, hc | hl⟩ | ho | hn)
  · exact hst (Fragment.callee_scratchRet h.rtPre.1 hSr hrsp (scratchRet_of_scratch hs))
  · exact hfx.not_src htk (src_own hD ho)
  · rw [Option.isNone_iff_eq_none.mp hn] at hm; cases hm
  · exact (h.frame.sharedApart.2.2.2 q (.inl (hD.2.2.2.1 q hp))).2.2.2 ⟨_, List.mem_append_right _
      (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)), ht⟩
  · exact h.scratchTables (cell_reg hi hc) ht
  · change InRange (lineBlock (l i)).1 (lineBlock (l i)).2 q at hl
    rw [he i hi] at hl
    exact hfx.not_src htk (src_line hD hi hl)
  · exact hfx.not_src htk (src_own hD ho)
  · rw [Option.isNone_iff_eq_none.mp hn] at hm; cases hm

/-- **What code that dispatches may write** from the frame's base is the fragment's outer memory, unmapped at the
start or one of `tk`. -/
theorem runD_out (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S)
    (hcg : ∀ i < T, GotApart (scratchCell (sc.tbs i) sc.off) scratchCellBytes)
    (hr : RunD rt σs T pool wp cell sc m0 tk σ d) (hk0 : Kept m0.dmem d.dmem) (hrsp : rspOf d = Fragment.fragBase m0)
    {Sr : Nat} (hSr : Sr + 8 ≤ S) {l : Nat → BitVec 64 × Nat}
    (hready : PoolReady σ T pool wp cell { sc with lines := l } d.dmem) {q : BitVec 64}
    (hq : DispatchMem Sr σ pool wp T { sc with lines := l } d q) :
    OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 q ∨ Unm m0 q ∨ InRegions tk q := by
  obtain ⟨⟨lines, hD⟩, -⟩ := hr
  have he := lines_eq hready.2.2.2.1 hD.2.2.1.2.2.2.1
  have ofSrc := outB_of_src (tk := tk) (q := q) h hS
  rcases hq with hs | ho | hn | hp | (⟨i, hi, hc | hl⟩ | ho | hn)
  · exact .inl (outB_below h hS (Fragment.callee_scratch h.rtPre.1 hSr hrsp hs).1)
  · exact ofSrc (src_own hD ho)
  · exact .inr (.inl (none_of_kept' hk0 hn))
  · have hp0 := hD.2.2.2.1 q hp
    exact .inl ⟨.inr (.inr (.inr (.inl hp0))), poolMem_s1 h hp0⟩
  · exact .inl ⟨.inr (.inr (.inr (.inr (.inl ⟨i, hi, .inl hc⟩)))), cell_s1 h hcg hi hc⟩
  · have he' : l i = lines i := he i hi
    change InRange (lineBlock (l i)).1 (lineBlock (l i)).2 q at hl
    rw [he'] at hl
    exact ofSrc (src_line hD hi hl)
  · exact ofSrc (src_own hD ho)
  · exact .inr (.inl (none_of_kept' hk0 hn))

/-- **`RunD` across a call that dispatches** from the frame's base, its writes the frame, blocks handed out and,
`TABLES` not built before it, `TABLES` and its buffers after it, `TABLES` in place after it, its buffers new or old
scratch lines if it built them: the blocks handed out stay so, each block it hands out is of the sources, and a block
live before it that is none of `TABLES`' buffers and no scratch line is none after it. -/
theorem runD_dispatch (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S)
    (htk : ∀ x ∈ tk, x ∈ a.taken)
    (hr : RunD rt σs T pool wp cell sc m0 tk σ d) (hk0 : Kept m0.dmem d.dmem) (hrsp : rspOf d = Fragment.fragBase m0)
    {Sr : Nat} (hSr : Sr + 8 ≤ S) {σ' : RtState} {d' : MachineData} {l : Nat → BitVec 64 × Nat}
    {W : BitVec 64 → Prop} (hready : PoolReady σ T pool wp cell { sc with lines := l } d.dmem)
    (hpost : DispatchPost rt Sr σ σ' pool wp cell T { sc with lines := l } W d.dmem d d')
    (hW : ∀ q, W q → Fragment.InFrag m0 2888 q ∨ (∃ b, FreshB σs T sc tk σ m0 b d ∧ InRange b.1 b.2 q) ∨
      (¬ TablesBuilt d.dmem ∧ (InRange (addrOf gPowTablesLabel) 56 q ∨ InRegions (gPowBlocks d'.dmem) q)))
    (hgt : GPowTablesAt σ' d'.dmem) (hfr : GPowBuiltFresh σ T l d.dmem d'.dmem) :
    RunD rt σs T pool wp cell sc m0 tk σ' d' ∧
      (∀ tk' b, FreshB σs T sc tk' σ m0 b d → FreshB σs T sc tk' σ' m0 b d') ∧
      (∀ b ∈ σ'.live, b ∉ σ.live → ∀ q, InRange b.1 b.2 q →
        OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 q ∨ Unm m0 q ∨ InRegions tk q) ∧
      ∀ b ∈ σ.live, b ∉ gPowBlocks d.dmem → (∀ i < T, b ≠ lineBlock (l i)) → b ∉ gPowBlocks d'.dmem := by
  obtain ⟨⟨lines, hD⟩, hrod, hgp0, hsrc⟩ := hr
  obtain ⟨lines', h2, hsv, -, hso⟩ := hpost
  have he := lines_eq hready.2.2.2.1 hD.2.2.1.2.2.2.1
  have h2' := dispatchRt_congr he h2
  have hk : Kept d.dmem d'.dmem := hsv.2
  have hT : DispatchRt rt σs σ' pool wp cell T sc tk lines' m0 d' := by
    have := ProverAsm.Statement.Commit.X64.DispatchRt.trans hD h2' hk0 ⟨h.rtPre.2.1, h.rtPre.2.2.1, h.rtPre.2.2.2.2.1⟩ h.2.2.2.2.1 ?_
    · rwa [List.append_nil] at this
    · exact fun b hb => h.2.2.2.2.2.2.2.2.2.2.2.2.1 b (List.mem_append_left _ (htk b hb))
  have hla := hD.1.2.1
  -- a block handed out is apart from the lines before and after the call
  have fl : ∀ {tk'} {b}, FreshB σs T sc tk' σ m0 b d → ∀ i < T, ∀ q, InRange b.1 b.2 q →
      ¬ InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q := fun hf i hi q hq => by
    obtain ⟨-, hc8, hc16, -⟩ := (hD.2.2.1.2.2.2.1 i hi).1
    exact hf.2.2 i hi _ _ hc8 hc16 q hq
  -- a block the call hands out is of the sources
  have hnew : ∀ b ∈ σ'.live, b ∉ σ.live → ∀ q, InRange b.1 b.2 q → Src σs T sc m0 tk q := fun b hb hn q hq => by
    rcases h2'.2.2.2.2.2.1 b hb hn q hq with (ho | hu | ⟨i, hi, hin⟩) | ⟨_, hx, _⟩
    · exact src_own hD ho
    · exact .inr (.inl (none_of_kept' hk0 hu))
    · exact src_line hD hi hin
    · exact absurd hx List.not_mem_nil
  -- built before the call, `TABLES` keeps its bytes, so its buffers
  have hkeep : TablesBuilt d.dmem → gPowBlocks d'.dmem = gPowBlocks d.dmem := fun hb =>
    gPowBlocks_agree fun p hp => hso p fun hw => by
      rcases hw with ⟨hdm, -⟩ | hw
      · exact dispatchMem_tables h hS htk hD hgp0 hrsp hSr he hdm hp
      · rcases hW p hw with hw | ⟨b, hf, hb'⟩ | ⟨hnb, -⟩
        · exact (tables_off h hS (.inl hp)).2.2.1 hw
        · exact (fixed_tables h hp).not_src htk (src_fresh hf hb')
        · exact hnb hb
  refine ⟨⟨⟨lines', hT⟩, fun q hq hm => ?_, hgt, fun b hb => ?_⟩, fun tk' b hf => ?_,
    fun b hb hn q hq => outB_of_src h hS (hnew b hb hn q hq), fun b hb hng hnl hb' => ?_⟩
  pick_goal 4
  · by_cases hbt : TablesBuilt d.dmem
    · rw [hkeep hbt] at hb'
      exact hng hb'
    · rcases hfr hbt b hb' with hn | ⟨i, hi, rfl⟩
      · exact hn hb
      · exact hnl i hi rfl
  pick_goal 2
  · by_cases hbt : TablesBuilt d.dmem
    · rw [hkeep hbt] at hb
      exact hsrc b hb
    · rcases hfr hbt b hb with hn | ⟨i, hi, rfl⟩
      · exact .inr (hnew b (gPowBlocks_live hgt.2 b hb) hn)
      · have e : l i = lines i := he i hi
        exact .inr fun q hq => src_line hD hi (by rw [← e]; exact hq)
  · rw [hso q fun hw => ?_, hrod q hq hm]
    rcases hw with ⟨hdm, -⟩ | hw
    · exact dispatchMem_rod h hS htk hD hk0 hrsp hSr (by
        rcases hdm with hs | ho | hn | hp | (⟨i, hi, hc | hl⟩ | ho | hn)
        · exact .inl hs
        · exact .inr (.inl ho)
        · exact .inr (.inr (.inl hn))
        · exact .inr (.inr (.inr (.inl hp)))
        · exact .inr (.inr (.inr (.inr (.inl ⟨i, hi, .inl hc⟩))))
        · exact .inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr (he i hi ▸ hl)⟩))))
        · exact .inr (.inr (.inr (.inr (.inr (.inl ho)))))
        · exact .inr (.inr (.inr (.inr (.inr (.inr hn)))))) hq
    · rcases hW q hw with hw | ⟨b, hf, hb⟩ | ⟨hnb, hw | ⟨b, hb, hin⟩⟩
      · exact fragIt_rod h hS (.inl hw) hq
      · exact (fixed_rod h hq).not_src htk (src_fresh hf hb)
      · obtain ⟨r, hr, hin⟩ := hq
        exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ ⟨_, List.mem_singleton_self _, hw⟩
          ⟨r, List.mem_cons_of_mem _ (rodD_rs hr), hin⟩
      · rcases hfr hnb b hb with hn | ⟨i, hi, rfl⟩
        · exact (fixed_rod h hq).not_src htk (hnew _ (gPowBlocks_live hgt.2 _ hb) hn q hin)
        · have e : l i = lines i := he i hi
          exact (fixed_rod h hq).not_src htk (src_line hD hi (by rw [← e]; exact hin))
  · have hpos := hf.2.1
    have hne : ∀ i < T, b ≠ lineBlock (lines i) := fun i hi e => by
      subst e
      have hq : InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 (lineBlock (lines i)).1 := by
        have := inR (lineBlock (lines i)).1 hpos
        rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
      exact fl hf i hi _ hq hq
    have hl' : b ∈ σ'.live := h2'.2.1 b hf.1.1 (fun hb => by
      obtain ⟨i, hi, e⟩ := List.mem_map.mp hb
      exact hne i (List.mem_range.mp hi) e.symm) List.not_mem_nil
    have hby : ∀ q, InRange b.1 b.2 q → ¬ RtMem σ T lines d.dmem q := fun q hq hm => by
      obtain ⟨j, hj, rfl⟩ := inRange_eq hq
      rcases hm with ho | hn | ⟨i, hi, hin⟩
      · exact hla.1 b hf.1.1 j hj ho
      · have := hf.1.2.2.1 j hj
        rw [Option.isNone_iff_eq_none.mp hn] at this
        cases this
      · exact fl hf i hi _ hq hin
    refine ⟨⟨hl', hf.1.2.1, fun j hj => hk _ (hf.1.2.2.1 j hj), hf.1.2.2.2⟩, hpos,
      fun i hi n p h8 h16 q hq hin => ?_⟩
    obtain ⟨rfl, rfl⟩ := cell_line h2'.2.2.1.2.2.2.1 hi h8 h16
    rcases h2'.2.2.2.2.1 i hi q hin with hm | ⟨_, hx, _⟩
    · exact hby q hq hm
    · exact List.not_mem_nil hx

/-- **`RunD` meets `RunOk`**, for blocks `tk` of `a.taken` and the workers' cells apart from the runtime's GOT
slots. -/
theorem runD_ok (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S)
    (htk : ∀ x ∈ tk, x ∈ a.taken)
    (hcg : ∀ i < T, GotApart (scratchCell (sc.tbs i) sc.off) scratchCellBytes) :
    RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 tk
      (RunD rt σs T pool wp cell sc m0 tk) where
  pre {σ d Sr} hr hk hrsp hSr := by
    obtain ⟨⟨lines, hD⟩, -⟩ := hr
    refine Fragment.callee_rtPre_on h.rtPre hSr hrsp hk hD.1.1 hD.1.2.1 hD.1.2.2 fun q hq ho => ?_
    rcases src_own hD ho with ho | hu | hx
    · exact .inl ho
    · exact .inr hu
    · exact ((fixed_stack h (Fragment.callee_scratchRet h.rtPre.1 hSr hrsp hq)).not_src htk
        (.inr (.inr hx))).elim
  own {σ d q} hr ho := by
    obtain ⟨⟨lines, hD⟩, -⟩ := hr
    rcases src_own hD ho with ho | hu | ⟨x, hx, hin⟩
    · exact .inl (outB_own h hS ho)
    · exact .inr (.inl hu)
    · rcases List.mem_append.mp hx with hx | hx
      · exact .inr (.inr ⟨x, hx, hin⟩)
      · exact .inl (line_outB h ⟨x, List.mem_append_left _ hx, hin⟩)
  notOwn {σ d q} hr hq hm ho := by
    obtain ⟨⟨lines, hD⟩, -⟩ := hr
    have hs := src_own hD ho
    rcases hq with hq | hq | ⟨r, hr, hin⟩
    · exact (fixed_s1 h hS hq).not_src htk hs
    · exact (fixed_reads h (.inl hq)).not_src htk hs
    · exact (fixed_rod h ⟨r, List.mem_append_right _ hr, hin⟩).not_src htk hs
  walk {σ d d' W} hr hk hs hW :=
    runD_keep h hS htk hr hk hs (fun q hw => (hW q hw).elim .inl fun hw => hw.elim (fun hw => .inr (.inl hw))
      fun ⟨b, hf, _, hb⟩ => .inr (.inr ⟨src_fresh hf hb, b, hf.1.1, hb⟩)) fun q hw hq => by
        obtain ⟨hfr, hit, -, -, -, hfb⟩ := gpow_off h hS htk hr hq
        rcases hW q hw with hw | hw | ⟨b, hf, hbg, hb⟩
        · exact hfr hw
        · exact hit hw
        · exact hfb b hf hbg hb
  callG {σ σ' d d' Sr G} hSr hr hk hrsp hpost hng hkl hnew hG := runD_call h hS htk hr hk hSr hrsp hpost hng hkl hnew hG
  handedG {σ σ' d d' Sr G b} hSr hr hk hrsp hpost hH hb hpos hG :=
    runD_handed h hS htk hr hk hSr hrsp hpost hH hb hpos hG
  realloc {σ σ' d d' Sr G old} hSr hr hk hrsp hold hpost hown hG hlive hnew :=
    runD_realloc h hS htk hr hk hSr hrsp hold hpost hown hG hlive hnew
  rod {σ d q} hr hq hm := hr.2.1 q ⟨_, List.mem_append_right _ hq.choose_spec.1, hq.choose_spec.2⟩ hm
  free {σ σ' d d' Sr b} hSr hr hk hrsp hf hbg hpost hlive := runD_free h hS htk hr hk hSr hrsp hf hbg hpost hlive
  live {σ d b} hr hb hn ht := hr.1.choose_spec.2.1 b hb hn ht
  ready {σ d Sr} hr hk hrsp hSr := runD_ready h hS htk hcg hr hk hrsp hSr
  out {σ d Sr lines q} hr hk hrsp hSr hready hq := runD_out h hS hcg hr hk hrsp hSr hready hq
  rodK hr := hr.2.1
  gpow hr := hr.2.2.1
  dispatch {σ σ' d d' Sr lines W} hSr hr hk hrsp hready hpost hW hgt hfr _ :=
    runD_dispatch h hS htk hr hk hrsp hSr hready hpost hW hgt hfr

/-- The `Blocks`' buffer, if any: the block of `a.taken` S4 frees. -/
def tkB (a : BuildArgs) : List (BitVec 64 × Nat) :=
  if a.blocksCap = 0 then [] else [(a.blocksBuf, 200 * a.blocksCap)]

omit [Kraken.Labels] in
theorem tkB_sub {a : BuildArgs} {x : BitVec 64 × Nat} (hx : x ∈ tkB a) : x ∈ a.taken :=
  List.mem_append_right _ hx

/-- **`RunD` for no block given back is `RunD` for the `Blocks`' buffer**: `DispatchRt` with more blocks freed. -/
theorem RunD.mono {tk tk' : List (BitVec 64 × Nat)} (ht : ∀ x ∈ tk, x ∈ tk') {σ : RtState} {d : MachineData}
    (hr : RunD rt σs T pool wp cell sc m0 tk σ d) : RunD rt σs T pool wp cell sc m0 tk' σ d := by
  obtain ⟨⟨lines, h1, h2, h3, h4, h5, h6, h7⟩, hrod, hgp, hsrc⟩ := hr
  have reg : ∀ {p}, InRegions tk p → InRegions tk' p := fun ⟨x, hx, hin⟩ => ⟨x, ht x hx, hin⟩
  refine ⟨⟨lines, h1, fun b hb hn hf => h2 b hb hn fun h' => hf (ht b h'), h3, h4,
    fun i hi p hp => (h5 i hi p hp).imp_right reg, fun b hb hn p hp => (h6 b hb hn p hp).imp_right reg,
    fun p hp => ?_⟩, hrod, hgp, fun b hb => (hsrc b hb).imp_right fun hs q hq => (hs q hq).mono ht⟩
  rcases h7 p hp with h | h | ⟨x, hx, hin⟩
  · exact .inl h
  · exact .inr (.inl h)
  · rcases List.mem_append.mp hx with hx | hx
    · exact .inr (.inr ⟨x, List.mem_append_left _ (ht x hx), hin⟩)
    · exact .inr (.inr ⟨x, List.mem_append_right _ hx, hin⟩)

/-- **`free` of the `Blocks`' buffer takes `RunD []` to `RunD (tkB a)`**, keeping the blocks handed out. -/
theorem freesTo_runD (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S) :
    FreesTo rt S σs T sc m0 (a.blocksBuf, 200 * a.blocksCap) (RunD rt σs T pool wp cell sc m0 [])
      (RunD rt σs T pool wp cell sc m0 (tkB a)) := by
  intro σ σ' d d' Sr hSr hr hk hrsp hbl hpost hlive
  set b : BitVec 64 × Nat := (a.blocksBuf, 200 * a.blocksCap) with hbdef
  obtain ⟨⟨lines, hD⟩, -⟩ := id hr
  have hla := hD.1.2.1
  have hpos : 0 < b.2 := (hla.2.2 b hbl).2.2.2.2.1
  have hc : a.blocksCap ≠ 0 := fun h0 => by simp [hbdef, h0] at hpos
  have htkB : tkB a = [b] := by simp [tkB, hc, hbdef]
  have hbt : b ∈ a.taken := tkB_sub (htkB ▸ List.mem_singleton_self b)
  have hbs : b ∈ σs.live := h.2.2.2.2.2.2.2.2.2.2.2.2.1 b (List.mem_append_left _ hbt)
  have hr1 := (RunD.mono (tk := []) (tk' := [b]) (fun _ h => absurd h List.not_mem_nil) hr)
  -- `b` is a block handed back, apart from the scratches' lines now
  have hf : FreshB σs T sc [b] σ m0 b d := by
    refine ⟨⟨hbl, fun _ => List.mem_append_right _ (List.mem_singleton_self b), (hla.2.2 b hbl).1,
      (hla.2.2 b hbl).2.1, fun i hi => .inr (.inr ⟨b, List.mem_append_right _ (List.mem_singleton_self b),
        inR _ hi⟩)⟩, hpos, fun i hi n p h8 h16 q hq hl => ?_⟩
    obtain ⟨rfl, rfl⟩ := cell_line hD.2.2.1.2.2.2.1 hi h8 h16
    obtain ⟨j, hj, rfl⟩ := inRange_eq hq
    rcases src_line hD hi hl with ho | hu | ⟨x, hx, hin⟩
    · exact h.rtPre.2.2.1.1 b hbs j hj ho
    · have := (h.rtPre.2.2.1.2.2 b hbs).1 j hj
      unfold Unm at hu
      rw [Option.isNone_iff_eq_none.mp hu] at this
      cases this
    · rw [List.nil_append] at hx
      exact h.scratchPre _ ⟨x, line_reg hx, hin⟩
        ⟨b, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hbt)), hq⟩
  -- `b` is none of `TABLES`' buffers: those of the start are apart from `a.taken`, the others of the sources
  have hbg : b ∉ gPowBlocks d.dmem := fun hb => by
    have hq := inR b.1 hpos
    have hbr : b ∈ buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ a.taken ++
        traceBlocks m0.dmem (off (proveBuildLoc.exec m0) 56) :=
      List.mem_append_left _ (List.mem_append_right _ hbt)
    rcases hr.2.2.2 b hb with hb0 | hs
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ ⟨b, hb0, hq⟩
        ⟨b, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hbr)), hq⟩
    · rcases hs _ hq with ho | hu | ⟨x, hx, hin⟩
      · exact h.rtPre.2.2.1.1 b hbs 0 hpos ho
      · have := (h.rtPre.2.2.1.2.2 b hbs).1 0 hpos
        unfold Unm at hu
        rw [Option.isNone_iff_eq_none.mp hu] at this
        cases this
      · rw [List.nil_append] at hx
        exact h.scratchPre _ ⟨x, line_reg hx, hin⟩ ⟨b, List.mem_append_left _ hbr, hq⟩
  rw [htkB]
  exact runD_free h hS (fun x hx => (List.mem_singleton.mp hx) ▸ hbt) hr1 hk hSr hrsp hf hbg hpost hlive

end

end

end ProverAsm.Layout.X64.Build
