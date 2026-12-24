module

public import ProverAsm.Layout.X64.Build.S3
public import ProverAsm.Layout.X64.Build.D1Drain

/-!
# The build fragment's third segment (S3): its steps

- `taken_s1`: a block of the start's the fragment frees (`a.taken`) holds no byte of S1's regions;
- `fresh_off`, `line_outB`: a block handed out along the fragment is off the frame and the callees' stack, a byte
  of a scratch's line at the start outer memory;
- `rs3_off`: a byte of S3's regions is none of the runtime's and off the callees' stack;
- `blPre`: at `block_lanes_into`'s call leaf its precondition holds (the result's and the slot's frame words, the
  tables kept since the start);
- `step3`: from `c3` or `c3L` a walk reaches a stop, the loop's cut (`c3L`), `block_lanes_into`'s return (`c3B`,
  the padding block the model's) or D3's start (`cD3`, no padding block); `c3_step`, `c3L_step` its instances;
- `c3B_step`: from `c3B` the walk reaches D3's start with the padding block.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement (vtableRegions tlsIndexRegions)
open ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64.Keep (RtK FreshK)
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

/-! ## S3's regions -/

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}

omit [Kraken.Labels] in
/-- `.LCPI325_1`, the second of `buildTables`. -/
theorem lcpi1_mem : (".LCPI325_1", LeanVM.Protocol.KeccakHash.wordBytes 8 ++ List.replicate 8 0) ∈
    buildTables ++ blockLanesTables ++
    runRodata ++ ProverAsm.Statement.Keccak.linearTables ++ tableFillTables ++ keccakPaddingTables :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))))))

/-- `BuildPre`'s tables. -/
theorem _root_.ProverAsm.Contract.Layout.BuildPre.tables
    (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) :
    ProverAsm.Statement.TablesAt m0 S (buildTables ++ blockLanesTables ++ runRodata ++
      ProverAsm.Statement.Keccak.linearTables ++ tableFillTables ++ keccakPaddingTables ++
      ProverAsm.Statement.Keccak.keccakFTables) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- `BuildPre`'s round constants. -/
theorem _root_.ProverAsm.Contract.Layout.BuildPre.rc (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) :
    ProverAsm.Statement.TranscriptTier.RcAt m0.dmem :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- A table of `BuildPre`'s is a region of `buildRod`. -/
theorem rod_of_table {t : Label × List UInt8} (ht : t ∈ buildTables ++ blockLanesTables ++ runRodata ++
    ProverAsm.Statement.Keccak.linearTables ++ tableFillTables ++ keccakPaddingTables) :
    ((Kraken.label! t.1).toBitVec, t.2.length) ∈ buildRod :=
  List.mem_append_left _ (List.mem_map_of_mem (f := fun t : Label × List UInt8 =>
    ((Kraken.label! t.1).toBitVec, t.2.length)) ht)

/-- `.LCPI325_1`'s 16 bytes are among `buildRod`'s. -/
theorem lcpi1_rod : (addrOf ".LCPI325_1", 16) ∈ buildRod := rod_of_table lcpi1_mem

/-- `.LCPI325_0`'s 16 bytes are among `buildRod`'s. -/
theorem lcpi0_rod : (addrOf ".LCPI325_0", 16) ∈ buildRod :=
  rod_of_table (t := (".LCPI325_0", nibbleReduceBytes)) (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ List.mem_cons_self))))))

/-- **`.LCPI325_1`'s 16 bytes** are a `LabOk` region. -/
theorem lcpi1_ok (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S) :
    LabOk σs S (tb + addrOf inTaskDtpoffLabel) m0 (addrOf ".LCPI325_1") 16 :=
  lab_rod h hS (List.mem_append_right _ lcpi1_rod)
    (h.tables _ (List.mem_append_left _ lcpi1_mem)).2.1

omit [Kraken.Labels] in
theorem rs3_eq : rs3 = rs1 ++ [(83, 640), (87, 16), (98, 864), (99, 648), (165, 16), (173, 16 * nCols)] := rfl
omit [Kraken.Labels] in
theorem rs3_len : rs3.length = 25 := rfl
omit [Kraken.Labels] in
theorem rs3_19 : rs3[19]? = some (83, 640) := rfl
omit [Kraken.Labels] in
theorem rs3_20 : rs3[20]? = some (87, 16) := rfl
omit [Kraken.Labels] in
theorem rs3_21 : rs3[21]? = some (98, 864) := rfl
omit [Kraken.Labels] in
theorem rs3_22 : rs3[22]? = some (99, 648) := rfl
omit [Kraken.Labels] in
theorem rs3_23 : rs3[23]? = some (165, 16) := rfl
omit [Kraken.Labels] in
theorem rs3_24 : rs3[24]? = some (173, 16 * nCols) := rfl

/-- A frame byte is a byte of S1's regions at the start. -/
theorem frag_mem {q : BitVec 64} (h : Fragment.InFrag m0 2888 q) :
    InRegions (buildRegions (tb + addrOf inTaskDtpoffLabel) m0) q :=
  ⟨_, List.mem_cons_self, h⟩


/-- The regions of `BuildPre.regions`. -/
abbrev readsB (tb : BitVec 64) (a : BuildArgs) (m0 : MachineData) : List (BitVec 64 × Nat) :=
  buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ a.taken ++
    traceBlocks m0.dmem (off (proveBuildLoc.exec m0) 56) ++
    (vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ buildRod)

/-- A block of `a.taken` and a region of the start's reads or `IN_TASK`'s byte are apart. -/
theorem taken_read (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {x r : BitVec 64 × Nat}
    (hx : x ∈ a.taken) (hr : r ∈ buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)]) {q : BitVec 64}
    (h1 : InRange x.1 x.2 q) (h2 : InRange r.1 r.2 q) : False := by
  have hL := h.regions
  have hp := (List.pairwise_append.mp (List.pairwise_append.mp (List.pairwise_append.mp hL.2).1).1).2.2 r hr x hx
  have hxL : x ∈ readsB tb a m0 :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))
  have hrL : r ∈ readsB tb a m0 :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr))
  exact Fragment.not_apart (hL.1 r hrL).1.1 (hL.1 x hxL).1.1 h2 h1 hp

/-- A block of `a.taken` and a read-only region of `BuildPre`'s are apart. -/
theorem taken_rod (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {x r : BitVec 64 × Nat}
    (hx : x ∈ a.taken)
    (hr : r ∈ vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ buildRod) {q : BitVec 64}
    (h1 : InRange x.1 x.2 q) (h2 : InRange r.1 r.2 q) : False := by
  have hL := h.regions
  have hxA : x ∈ buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ a.taken ++
      traceBlocks m0.dmem (off (proveBuildLoc.exec m0) 56) :=
    List.mem_append_left _ (List.mem_append_right _ hx)
  have hp := (List.pairwise_append.mp hL.2).2.2 x hxA r hr
  exact Fragment.not_apart (hL.1 x (List.mem_append_left _ hxA)).1.1 (hL.1 r (List.mem_append_right _ hr)).1.1 h1 h2
    hp

/-- A block of `a.taken` holds none of the statics a dispatch reads (`SharedApart`). -/
theorem taken_shared (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {x : BitVec 64 × Nat}
    (hx : x ∈ a.taken) {q : BitVec 64} (hd : DispatchReads pool wp T cell m0.dmem q) (h1 : InRange x.1 x.2 q) :
    False := by
  obtain ⟨-, -, -, hreg⟩ := h.frame.sharedApart.2.2.2 q hd
  exact hreg ⟨x, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ hx)))))), h1⟩

/-- **A block of `a.taken` holds no byte of S1's regions.** -/
theorem taken_s1 (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S)
    {x : BitVec 64 × Nat} (hx : x ∈ a.taken) {p : BitVec 64}
    (hp : InRegions (buildRegions (tb + addrOf inTaskDtpoffLabel) m0) p) (hxp : InRange x.1 x.2 p) : False := by
  have hF := h.frame
  have hstk := h.rtPre.1
  have hS0 := hstk.1
  have h8 := hF.1
  have hsub := Fragment.sub_toNat hS0
  have hnwF : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := hF.2.1
  have hxL : x ∈ readsB tb a m0 :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))
  obtain ⟨⟨hnw, hap⟩, -, hgot⟩ := h.regions.1 x hxL
  have hnwS : NoWrap (rspOf m0 - BitVec.ofNat 64 S) (S + 8) := by unfold NoWrap; rw [hsub]; omega
  obtain ⟨r, hr, hin⟩ := hp
  simp only [buildRegions, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hr
  have rd : ∀ {r : BitVec 64 × Nat}, r ∈ buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)] →
      InRange r.1 r.2 p → False := fun hr hin => taken_read h hx hr hxp hin
  have got : ∀ l ∈ runtimeSyms, InRange (gotAddr l) 8 p → False := fun l hl hin => by
    obtain ⟨-, hgnw, -⟩ := h.rtPre.2.2.2.2.1.1 _ hl
    obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hgnw hin
    exact hgot l hl i hi hxp
  rcases hr with (((((rfl | rfl | rfl) | (rfl | rfl)) | ⟨l, hl, rfl⟩) | ⟨q, hq, rfl⟩) | rfl)
  · have hnwf : NoWrap (rspOf m0 - BitVec.ofNat 64 8) 2896 := hF.noWrap
    have hfb := Fragment.fragBase_toNat (m := m0) hF.1
    rw [inRange_iff hnwf] at hin
    rw [show (rspOf m0 - BitVec.ofNat 64 8).toNat = (rspOf m0).toNat - 8 from hfb] at hin
    by_cases hlt : (rspOf m0).toNat ≤ p.toNat
    · exact h.apartFrame _ ⟨_, List.mem_singleton_self _, (inRange_iff hnwF).mpr ⟨hlt, by omega⟩⟩
        ⟨x, hxL, hxp⟩
    · refine Fragment.not_apart hnw hnwS hxp ?_ hap
      rw [inRange_iff hnwS, hsub]
      omega
  · exact rd (by simp [buildReads]) hin
  · exact rd (by simp [buildReads]) hin
  · exact got "malloc" (by simp [runtimeSyms]) hin
  · exact rd (List.mem_append_right _ List.mem_cons_self) hin
  · exact got l ((by decide : ∀ l ∈ gotS1, l ∈ runtimeSyms) l hl) hin
  · simp only [labR, List.mem_cons, List.not_mem_nil, or_false] at hq
    have vt : ∀ l, l ∈ [arithVtableLabel, setVtableLabel, derefVtableLabel, jumpVtableLabel, keccakVtableLabel] →
        InRange (addrOf l) 56 p → False := fun l hl hin => by
      have hv : (addrOf l, 56) ∈ vtableRegions buildVtables :=
        List.mem_map_of_mem (f := fun v : Label × Nat => (addrOf v.1, v.2))
          (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (f := fun l => (l, 56)) hl)))
      exact taken_rod h hx (List.mem_append_left _ (List.mem_append_left _ hv)) hxp hin
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact taken_shared h hx (.inr (.inl hin)) hxp
    · exact taken_shared h hx (.inr (.inr (.inl hin))) hxp
    · exact taken_shared h hx (.inr (.inr (.inr (.inr hin)))) hxp
    · have ht : (globalColumnBasesLabel, [6, 21, 36, 44, 59, 73].flatMap LeanVM.Protocol.KeccakHash.wordBytes) ∈
          buildTables ++ blockLanesTables ++ runRodata ++ ProverAsm.Statement.Keccak.linearTables ++
            tableFillTables ++ keccakPaddingTables :=
        List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            List.mem_cons_self)))))))
      have hlen : ([6, 21, 36, 44, 59, 73].flatMap LeanVM.Protocol.KeccakHash.wordBytes).length = 48 := by decide
      have hrod : (addrOf globalColumnBasesLabel, 48) ∈ buildRod := by
        rw [← hlen]
        exact List.mem_append_left _ (List.mem_map_of_mem (f := fun t : Label × List UInt8 =>
          ((Kraken.label! t.1).toBitVec, t.2.length)) ht)
      exact taken_rod h hx (List.mem_append_right _ hrod) hxp hin
    all_goals exact vt _ (by simp) hin
  · exact rd (by simp [buildReads]) hin


omit [Kraken.Labels] in
/-- A scratch's line is one of the scratches' regions. -/
theorem line_reg {x : BitVec 64 × Nat} (hx : x ∈ sc.blocks T) : x ∈ sc.regions T := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  exact List.mem_flatMap.mpr ⟨i, hi, List.mem_cons_of_mem _ List.mem_cons_self⟩

/-- **A byte of a scratch's line at the start is outer memory**: free scratch memory, none of S1's regions. -/
theorem line_outB (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {q : BitVec 64}
    (hq : InRegions (sc.blocks T ++ []) q) : OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 q := by
  obtain ⟨x, hx, hin⟩ := hq
  rw [List.append_nil] at hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  exact ⟨.inr (.inr (.inr (.inr (.inl ⟨i, List.mem_range.mp hi, .inr hin⟩)))), line_notB h (List.mem_range.mp hi) hin⟩

/-- **A byte of a block handed out along the fragment** is off the callees' stack and the frame, the blocks
`tk` given back the start's. -/
theorem fresh_off (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S)
    {tk : List (BitVec 64 × Nat)} (htk : ∀ x ∈ tk, x ∈ a.taken) {σ : RtState} {b : BitVec 64 × Nat}
    {d : MachineData} (hf : FreshB σs T sc tk σ m0 b d) {q : BitVec 64} (hq : InRange b.1 b.2 q) :
    ¬ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 8) q ∧ ¬ Fragment.InFrag m0 2888 q := by
  obtain ⟨j, hj, rfl⟩ := inRange_eq hq
  have hstk := h.rtPre.1
  have hsub := Fragment.sub_toNat hstk.1
  have hnwF : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
  have hS0 := hstk.1
  have hnwS : NoWrap (rspOf m0 - BitVec.ofNat 64 S) (S + 8) := by
    unfold NoWrap
    rw [hsub]
    omega
  rcases hf.1.2.2.2.2 j hj with ho | hu | ⟨r, hr, hin⟩
  · refine ⟨fun hb => h.rtPre.2.2.2.1 _ (inRange_mono hb (by omega)) ho, fun hfr => (b_off h hS (frag_mem hfr)).1 ho⟩
  · have none : ∀ {p : BitVec 64}, (m0.dmem.get? p).isSome → p = b.1 + BitVec.ofNat 64 j → False := fun hs he => by
      rw [he] at hs
      unfold Unm at hu
      rw [Option.isNone_iff_eq_none.mp hu] at hs
      cases hs
    refine ⟨fun hb => ?_, fun hfr => none (b_off h hS (frag_mem hfr)).2.1 rfl⟩
    obtain ⟨i, hi, he⟩ := inRange_eq (inRange_mono hb (by omega) : scratchRet m0 S (b.1 + BitVec.ofNat 64 j))
    exact none (hstk.2.2 i hi) he.symm
  · rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
      have hreg : lineBlock (sc.lines i) ∈ sc.regions T :=
        List.mem_flatMap.mpr ⟨i, hi, List.mem_cons_of_mem _ List.mem_cons_self⟩
      obtain ⟨hnw, hap⟩ := h.frame.2.2.2.2.2.2 _ hreg
      exact ⟨fun hb => Fragment.not_apart hnw hnwS hin (inRange_mono hb (by omega)) hap,
        fun hfr => (h.frame.byte hfr).2 ⟨_, hreg, hin⟩⟩
    · have hx := htk r hr
      obtain ⟨⟨hnw, hap⟩, -, -⟩ := h.regions.1 r
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx)))
      exact ⟨fun hb => Fragment.not_apart hnw hnwS hin (inRange_mono hb (by omega)) hap,
        fun hfr => taken_s1 h hS hx (frag_mem hfr) hin⟩

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {tk : List (BitVec 64 × Nat)} {R : RtState → MachineData → Prop} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop}
  {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **A byte of S3's regions** is none of the runtime's at a state `R` holds of whose live blocks are apart, and
off the callees' stack. -/
theorem rs3_off (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 tk R) (hA : At2 k m0 8 Out H A P g st)
    (hAr : A.rs = rs3)
    (hAl : A.labels = labs1)
    (hg : g 18 = startG (tb + addrOf inTaskDtpoffLabel) m0 18 ∧ g 19 = startG (tb + addrOf inTaskDtpoffLabel) m0 19 ∧
      g 56 = tb + addrOf inTaskDtpoffLabel)
    (h83 : g 83 = pool) (h87 : g 87 = addrOf ".LCPI325_0") (h165 : g 165 = addrOf ".LCPI325_1")
    {σ : RtState} {d : MachineData} (hr : R σ d) (hla : LiveApart σ d.dmem) (hb3 : Blocks3 σs T sc m0 g σ d)
    {r : Nat} {b : BitVec 64} {n : Nat} (hrb : (A.envAt k g st.data).regions[r]? = some (b, n)) {i : Nat}
    (hi : i < n) :
    ¬ σ.own (b + BitVec.ofNat 64 i) ∧ ¬ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 8) (b + BitVec.ofNat 64 i) := by
  have hrb' := hrb
  rw [show (A.envAt k g st.data).regions = A.regions g from rfl, Cut.regions_get, hAr] at hrb'
  have below : ∀ {q : BitVec 64}, ¬ scratchRet m0 S q → ¬ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 8) q :=
    fun hq hb => hq (inRange_mono hb (by omega))
  have fresh : ∀ {x : BitVec 64 × Nat}, FreshB σs T sc [] σ m0 x d → b = x.1 → n = x.2 →
      ¬ σ.own (b + BitVec.ofNat 64 i) ∧ ¬ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 8) (b + BitVec.ofNat 64 i) := by
    rintro x hf rfl rfl
    exact ⟨hla.1 _ hf.1.1 i hi, (fresh_off h hS8 (fun _ h => absurd h List.not_mem_nil) hf (inR _ hi)).1⟩
  rcases (show r < 19 ∨ r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 24 ∨ 25 ≤ r by omega) with
    hr19 | rfl | rfl | rfl | rfl | rfl | rfl | hr25
  · have hreg := s1_regionOf hA (rest := [(83, 640), (87, 16), (98, 864), (99, 648), (165, 16), (173, 16 * nCols)])
      (by rw [hAr]; exact rs3_eq) hAl hg hr19 hrb hi
    obtain ⟨-, hsome, hbel⟩ := b_off h hS8 hreg
    exact ⟨hRO.notOwn hr (.inl hreg) hsome, hbel⟩
  · rw [rs3_19, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrb'
    obtain ⟨rfl, rfl⟩ := hrb'
    rw [h83]
    have hp : PoolMem pool wp T m0.dmem (pool + BitVec.ofNat 64 i) := .inl (inR _ hi)
    obtain ⟨hret, -, -, -⟩ := h.frame.sharedApart.2.2.2 _ (.inl hp)
    obtain ⟨-, hpool, -, -⟩ := h.2.2.2.2.1
    exact ⟨hRO.notOwn hr (.inr (.inl hp)) (hpool.pool.2.2.1 i hi), below hret⟩
  · rw [rs3_20, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrb'
    obtain ⟨rfl, rfl⟩ := hrb'
    rw [h87]
    obtain ⟨-, hmap, -, hby⟩ := lcpi0_ok (σ := σs) h hS8
    exact ⟨hRO.notOwn hr (.inr (.inr ⟨_, lcpi0_rod, inR _ hi⟩)) (hmap i hi), below (hby i hi).2⟩
  · rw [rs3_21, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrb'
    obtain ⟨rfl, rfl⟩ := hrb'
    exact fresh hb3.1 rfl rfl
  · rw [rs3_22, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrb'
    obtain ⟨rfl, rfl⟩ := hrb'
    exact fresh hb3.2.1 rfl rfl
  · rw [rs3_23, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrb'
    obtain ⟨rfl, rfl⟩ := hrb'
    rw [h165]
    obtain ⟨-, hmap, -, hby⟩ := lcpi1_ok h hS8
    exact ⟨hRO.notOwn hr (.inr (.inr ⟨_, lcpi1_rod, inR _ hi⟩))
      (hmap i hi), below (hby i hi).2⟩
  · rw [rs3_24, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrb'
    obtain ⟨rfl, rfl⟩ := hrb'
    exact fresh hb3.2.2.1 rfl rfl
  · rw [List.getElem?_eq_none (by rw [rs3_len]; omega)] at hrb'
    cases hrb'

end

/-! ## The edges' ghosts -/

theorem σ3L_ge (S' : SState) : ∀ q ∈ σ3L S', 200 ≤ q.1 := fun q hq => by
  have := List.mem_map_of_mem (f := Prod.fst) hq
  simp only [σ3L, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at this
  omega

theorem σ3B_ge (S' : SState) : ∀ q ∈ σ3B S', 200 ≤ q.1 := fun q hq => by
  have := List.mem_map_of_mem (f := Prod.fst) hq
  simp only [σ3B, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at this
  omega

theorem σ3D_ge (S' : SState) : ∀ q ∈ σ3D S', 200 ≤ q.1 := fun q hq => by
  have := List.mem_map_of_mem (f := Prod.fst) hq
  simp only [σ3D, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at this
  omega

/-- An edge's writes lie in its range list. -/
theorem writes_of_edgeOk2' {σ : List (Nat × Sym)} {A B : Cut2} {p : Nat} {S' : SState}
    {lim : List (Nat × Nat × Nat)} (h : edgeOk2 σ A B p S' lim = true) : writesWithin S' lim = true := by
  simp only [edgeOk2, Bool.and_eq_true] at h
  exact h.1.1.2

/-! ## The facts across a walk -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {tk : List (BitVec 64 × Nat)} {R : RtState → MachineData → Prop} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop}
  {A : Cut2} {g : Nat → BitVec 64} {st st1 : MachineState} {S' : SState}

/-- **S3's facts across a walk** to ghosts `g'` that keep those below `200`, `X` to `X'`. -/
theorem p3_walk (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 tk R)
    {X X' : RtState → MachineData → Prop}
    (hA : At2 k m0 8 Out H A (P3X R X σs T sc pool wp k tb (tb + addrOf inTaskDtpoffLabel) m0) g st) (hAr : A.rs = rs3)
    (hm : Match (A.envAt k g st.data) S' st1.data) (hw : writesWithin S' lim3 = true)
    {g' : Nat → BitVec 64} (he : ∀ j < 200, g' j = g j) (hX : ∀ σ, X σ st.data → X' σ st1.data) :
    P3X R X' σs T sc pool wp k tb (tb + addrOf inTaskDtpoffLabel) m0 g' st1.data := by
  obtain ⟨hPR, h165⟩ := hA.p
  have h56 : g 56 = tb + addrOf inTaskDtpoffLabel := hPR.1.1.1.2.2.2.1
  refine ⟨PR.step hPR (fun j hj => he j (by omega)) hm.df (hm.kept_ro hA.wf) fun σ hr => ?_,
    (he 165 (by omega)).trans h165⟩
  obtain ⟨hr, hb, hx⟩ := hr
  obtain ⟨hr', hb', -⟩ := run3_walk h hS8 hRO hA hAr h56 hr hb hm hw
  refine ⟨hr', ?_, hX σ hx⟩
  unfold Blocks3
  rw [he 98 (by omega), he 99 (by omega), he 173 (by omega)]
  exact hb'

/-- The bounds of a cut with S3's regions and `boundsD`'s. -/
theorem bounds3 (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    {P : (Nat → BitVec 64) → MachineData → Prop} (hA : At2 k m0 8 Out H A P g st) {B : Cut2} (hBr : B.rs = rs3)
    {g' : Nat → BitVec 64} (h17 : g' 17 = g 17) (h87 : g' 87 = addrOf ".LCPI325_0") (d : MachineData) :
    ∀ q ∈ boundsD, (q.1.eval (B.envAt k g' d)).toNat < q.2 :=
  boundsD_at h hA (B := { B with bounds := boundsD }) (by rw [hBr]; rfl) (by rw [hBr]; rfl) rfl h17 h87 d

end

/-! ## `block_lanes_into`'s precondition -/

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}

/-- A table of `BuildPre`'s or the round constants: a region of `buildRod`, data memory at the start. -/
theorem rodT (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    {t : Label × List UInt8} (ht : t ∈ buildTables ++ blockLanesTables ++ runRodata ++
      ProverAsm.Statement.Keccak.linearTables ++ tableFillTables ++ keccakPaddingTables ++
      ProverAsm.Statement.Keccak.keccakFTables) :
    ((Kraken.label! t.1).toBitVec, t.2.length) ∈ buildRod ∧
      Mapped m0.dmem (Kraken.label! t.1).toBitVec t.2.length := by
  refine ⟨?_, (h.tables t ht).2.1⟩
  rcases List.mem_append.mp ht with ht | ht
  · exact rod_of_table ht
  · rw [List.mem_singleton.mp ht]
    exact List.mem_append_right _ (List.mem_cons_self (a := (ProverAsm.Statement.TranscriptTier.rcAddr, 192)))

omit [Kraken.Labels] in
/-- `block_lanes_into`'s tables among `BuildPre`'s. -/
theorem blT_mem {t : Label × List UInt8} (ht : t ∈ blockLanesTables ++ ProverAsm.Statement.Keccak.linearTables ++
    ProverAsm.Statement.Keccak.keccakFTables) :
    t ∈ buildTables ++ blockLanesTables ++ runRodata ++ ProverAsm.Statement.Keccak.linearTables ++ tableFillTables ++
      keccakPaddingTables ++ ProverAsm.Statement.Keccak.keccakFTables := by
  simp only [List.mem_append] at ht ⊢
  tauto

end

section
variable [Host] {k : Nat} {rt : Runtime} {S Sb : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {tk : List (BitVec 64 × Nat)} {R : RtState → MachineData → Prop}

/-- **`block_lanes_into`'s tables** at a call from the fragment's base, `R` at the call. -/
theorem blTables (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 tk R) (hSb : Sb + 8 ≤ S) {σ : RtState}
    {d : MachineData}
    (hr : R σ d) (hk0 : Kept m0.dmem d.dmem) (hrsp : rspOf d = Fragment.fragBase m0) :
    ProverAsm.Statement.TablesAt d Sb (blockLanesTables ++ ProverAsm.Statement.Keccak.linearTables ++
      ProverAsm.Statement.Keccak.keccakFTables) ∧ ProverAsm.Statement.TranscriptTier.RcAt d.dmem ∧
    ∀ r ∈ ProverAsm.Statement.tableRegions (blockLanesTables ++ ProverAsm.Statement.Keccak.linearTables) ++
      [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize)],
      ∀ i < r.2, ¬ σ.own (off r.1 i) := by
  have hrc : (ProverAsm.Statement.Keccak.rcLabel, ProverAsm.Statement.Keccak.rcBytes) ∈
      blockLanesTables ++ ProverAsm.Statement.Keccak.linearTables ++ ProverAsm.Statement.Keccak.keccakFTables :=
    List.mem_append_right _ List.mem_cons_self
  refine ⟨fun t ht => ?_, fun i hi => ?_, fun r hr' i hi => ?_⟩
  · obtain ⟨⟨hby, hal⟩, hmap, hnw, hap⟩ := h.tables t (blT_mem ht)
    obtain ⟨hrod, -⟩ := rodT h (blT_mem ht)
    refine ⟨⟨fun i hi => ?_, hal⟩, fun i hi => hk0 _ (hmap i hi), hnw, ?_⟩
    · rw [hRO.rod hr ⟨_, hrod, inR _ hi⟩ (hmap i hi)]
      exact hby i hi
    · exact (OffStack.callee h.rtPre.1 hSb hrsp ⟨hnw, hap⟩).2
  · obtain ⟨hrod, hmap⟩ := rodT h (blT_mem hrc)
    rw [hRO.rod hr ⟨_, hrod, inR _ hi⟩ (hmap i hi)]
    exact h.rc i hi
  · have hr2 : ∃ t ∈ blockLanesTables ++ ProverAsm.Statement.Keccak.linearTables ++
        ProverAsm.Statement.Keccak.keccakFTables, r = ((Kraken.label! t.1).toBitVec, t.2.length) := by
      rcases List.mem_append.mp hr' with hr' | hr'
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr'
        exact ⟨t, List.mem_append_left _ ht, rfl⟩
      · rw [List.mem_singleton.mp hr']
        exact ⟨_, hrc, rfl⟩
    obtain ⟨t, ht, rfl⟩ := hr2
    obtain ⟨hrod, hmap⟩ := rodT h (blT_mem ht)
    exact hRO.notOwn hr (.inr (.inr ⟨_, hrod, inR _ hi⟩)) (hmap i hi)

end

/-! ## The steps -/

section
variable [Host] {k : Nat} {rt : Runtime} {S Sb : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {tk : List (BitVec 64 × Nat)} {R : RtState → MachineData → Prop}

/-- The cuts S3's walks reach: the loop's, `block_lanes_into`'s return, D3's start, or a stop. -/
def Next3 (k : Nat) (S : Nat) (σs : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Scratches) (tb it : BitVec 64)
    (m0 : MachineData) (R : RtState → MachineData → Prop) (st : MachineState) : Prop :=
  (∃ g, At2 k m0 8 (OutB S σs pool wp T sc it m0) (fun _ _ => False) c3L (P3 R σs T sc pool wp k tb it m0) g st) ∨
  (∃ g, At2 k m0 8 (OutB S σs pool wp T sc it m0) (fun _ _ => False) c3B (P3B R σs T sc pool wp k tb it m0) g st) ∨
  (∃ g, At2 k m0 8 (OutB S σs pool wp T sc it m0) (fun _ _ => False) cD3 (PD3 R σs T sc pool wp k tb it m0) g st) ∨
  AtStop st

/-- **`block_lanes_into`'s call** from a cut of S3 before it: its contract (with `Sb + 8 ≤ S` bytes of stack)
returns at `c3B`, the padding block the model's, or stops. -/
theorem call3 (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hSb : Sb + 8 ≤ S) (hbl : BlockLanesIntoSpec rt Sb)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 [] R)
    {A : Cut2} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) A
      (P3 R σs T sc pool wp k tb (tb + addrOf inTaskDtpoffLabel) m0) g st)
    (hAr : A.rs = rs3) (hAd : A.dirty = dirty3) (hAa : A.aliases = c3.aliases) (hAl : A.labels = labs1)
    {lf : Leaf} (hm : Match (A.envAt k g st.data) lf.S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call blockLanesIntoLabel 1829))
    (hrsp : lf.S.reg .rsp = some (.ptr 0 0)) (hrdi : lf.S.reg .rdi = some (.ptr 0 2200))
    (hrsi : lf.S.reg .rsi = some (.lit 12)) (hrdx : lf.S.reg .rdx = some (.ptr 0 1352)) (hslot : slot3 lf.S = true)
    (hok : callOk2 (σ3B lf.S) [] resBL A c3B rs3.length lf.S lim3 [(0, 2200, 2224)] [] = true) :
    Eventually (step1 Host.exe) (fun st2 => (∃ g, At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0)
      (fun _ _ => False) c3B (P3B R σs T sc pool wp k tb (tb + addrOf inTaskDtpoffLabel) m0) g st2) ∨ AtStop st2) st1 := by
  obtain ⟨hPR, h165⟩ := hA.p
  obtain ⟨⟨⟨hB, σ, ⟨hr, hb3, -⟩, hbuf⟩, h23⟩, h83, h86, hT, h87⟩ := id hPR
  have hg : g 18 = startG (tb + addrOf inTaskDtpoffLabel) m0 18 ∧ g 19 = startG (tb + addrOf inTaskDtpoffLabel) m0 19 ∧
      g 56 = tb + addrOf inTaskDtpoffLabel :=
    ⟨hB.2.1, hB.2.2.1, hB.2.2.2.1⟩
  have hF := h.frame
  have hstk := h.rtPre.1
  have hrs0 : A.rs[0]? = some (17, 2888 + 8) := by rw [hAr]; rfl
  have hreg0 := Fragment.region0 hA hrs0 st.data
  have hb0 : (A.envAt k g st.data).base 0 = Fragment.fragBase m0 := ProverAsm.Commit.X64.Keep.base0 hA hrs0 _
  have hk : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk
  have hw := writes_of_callOk2 hok
  obtain ⟨hr1, hb31, -⟩ := run3_walk h hS8 hRO hA hAr hg.2.2 hr hb3 hm hw
  have hrsp1 : rspOf st1.data = Fragment.fragBase m0 := ProverAsm.Commit.X64.Keep.rsp_frag hA hrs0 hm hrsp
  have hpre := hRO.pre hr1 hk0 hrsp1 hSb
  have hla : LiveApart σ st1.data.dmem := hpre.2.2.1
  have hfb := Fragment.fragBase_toNat (m := m0) hF.1
  have hnwF : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := hF.2.1
  -- the result's and the slot's frame words
  have hrdi' : reg st1.data .rdi = Fragment.fragBase m0 + BitVec.ofNat 64 2200 := by
    rw [show reg st1.data .rdi = _ from hm.regs _ _ hrdi]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 2200 = _
    rw [hb0]
    rfl
  have hrdx' : reg st1.data .rdx = Fragment.fragBase m0 + BitVec.ofNat 64 1352 := by
    rw [show reg st1.data .rdx = _ from hm.regs _ _ hrdx]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 1352 = _
    rw [hb0]
    rfl
  have hrsi' : reg st1.data .rsi = BitVec.ofNat 64 12 := hm.regs _ _ hrsi
  have e2200 : Fragment.fragBase m0 + BitVec.ofNat 64 2200 = off (rspOf m0) 2192 :=
    Fragment.fragBase_add m0 (j := 2200) (by omega)
  have e1352 : Fragment.fragBase m0 + BitVec.ofNat 64 1352 = off (rspOf m0) 1344 :=
    Fragment.fragBase_add m0 (j := 1352) (by omega)
  have slot : ∀ {o : Nat}, o + 24 ≤ 2888 → ∀ x, InRange (off (rspOf m0) o) 24 x → Fragment.InFrag m0 2888 x :=
    fun ho x hx => hF.inFrag_slot ho hx
  have fmap : ∀ j < 2896, (st1.data.dmem.get? (Fragment.fragBase m0 + BitVec.ofNat 64 j)).isSome :=
    fun j hj => hk _ (hA.wf.mapped 0 _ _ hreg0 j hj)
  have toN : ∀ o, o < 2888 → (off (rspOf m0) o).toNat = (rspOf m0).toNat + o :=
    fun o ho => toNat_add_ofNat _ _ (by omega)
  have regOf : ∀ {o : Nat}, o + 24 ≤ 2888 →
      OffStack st1.data Sb (off (rspOf m0) o) 24 ∧ (∀ i < 24, ¬ σ.own (off (off (rspOf m0) o) i)) ∧
        GotApart (off (rspOf m0) o) 24 := fun ho =>
    ⟨hF.offStack hstk hSb hrsp1 (by decide) ho, fun i hi => hRO.notOwn hr1
      (.inl (frag_mem (slot ho _ (inR _ hi)))) (hF.isSome hstk hS8 (slot ho _ (inR _ hi))),
      ProverAsm.Commit.X64.Keep.GotApart.sub hF.gotApart (slot ho)⟩
  obtain ⟨htab, hrc, hro⟩ := blTables h hRO hSb hr1 hk0 hrsp1
  have hpreB : BlockLanesIntoPre rt Sb σ 12 st1.data := by
    refine ⟨hpre, ?_, hm.df.trans hB.1, by rw [hrsi']; rfl, by decide, by decide, ?_, ?_, ?_, ?_, htab, hrc, hro⟩
    · rw [hrsp1, hfb]
      have h16 := h.2.1
      have h8 := hF.1
      omega
    · rw [hrdx']
      refine ProverAsm.Bus.X64.usizeAt_of_bytes (x := 0#64) fun i hi => ?_
      rw [ProverAsm.Runtime.add_ofNat_add, hm.mem 0 _ 2896 hreg0 (1352 + i) (by omega)]
      have hf := List.all_eq_true.mp hslot i (List.mem_range.mpr hi)
      rw [beq_iff_eq] at hf
      unfold memByte
      rw [hf]
      rfl
    · intro i hi
      rw [hrdx', ProverAsm.Runtime.add_ofNat_add]
      exact fmap _ (by omega)
    · intro i hi
      rw [hrdi', ProverAsm.Runtime.add_ofNat_add]
      exact fmap _ (by omega)
    · rw [hrdi', hrdx', e2200, e1352]
      refine ⟨fun r hr => ?_, List.pairwise_pair.mpr ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact regOf (by decide)
        · exact regOf (by decide)
      · unfold Apart
        rw [toN _ (by decide), toN _ (by decide)]
        omega
  refine (At2.callS (Stp := AtStop) (B := c3B) (σ := σ3B lf.S) (res := []) (resM := resBL) (p := rs3.length)
    (lim := lim3) (clim := [(0, 2200, 2224)]) (cp := [])
    (Rc := fun q => σ.own q ∨ scratch st1.data Sb q ∨ (st1.data.dmem.get? q).isNone) (H' := fun _ _ => False)
    (P' := P3B R σs T sc pool wp k tb (tb + addrOf inTaskDtpoffLabel) m0) hA hm hpc (hbl σ 12) hpreB rfl hok
    fun st2 hq => ?_).mono
    fun _ h => h.imp (fun h => ⟨_, h⟩) id
  obtain ⟨σ', ptr, cap, hpost, hng, hlive, hdf2, hvec, hcap, hfresh, hwords⟩ := hq
  have hkl : KeepsLive σ σ' := fun b hb => by rw [hlive]; exact List.mem_cons_of_mem _ hb
  set g'' := gC (σ3B lf.S) [] resBL (A.envAt k g st.data) st2.data with hg''
  have he : ∀ j < 200, g'' j = g j := fun j hj =>
    (gC_gok _ _ _ _ st2.data j (by simp [exOf, resBL]; omega)).trans (gOf_low (σ3B_ge lf.S) _ hj)
  have h87'' : g'' 87 = addrOf ".LCPI325_0" := (he 87 (by omega)).trans h87
  have h165'' : g'' 165 = addrOf ".LCPI325_1" := (he 165 (by omega)).trans h165
  have hk12 : Kept st1.data.dmem st2.data.dmem := hpost.1.2
  -- the result's words
  have hw208 : g'' 208 = BitVec.ofNat 64 cap := by
    show word st2.data.dmem ((A.envAt k g st.data).base 0 + BitVec.ofNat 64 2200) = _
    rw [hb0, ← hrdi']
    exact ProverAsm.Bus.X64.word_of_usizeAt hcap
  obtain ⟨cap', hc', hp', hl', hle, hlt, -, -⟩ := hvec
  have hcc : cap' = cap := by
    have e := (ProverAsm.Bus.X64.word_of_usizeAt hc').symm.trans (ProverAsm.Bus.X64.word_of_usizeAt hcap)
    have := congrArg BitVec.toNat e
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc'.1, Nat.mod_eq_of_lt hcap.1] at this
  subst hcc
  have hw209 : g'' 209 = ptr := by
    show word st2.data.dmem ((A.envAt k g st.data).base 0 + BitVec.ofNat 64 2208) = _
    rw [hb0, show Fragment.fragBase m0 + BitVec.ofNat 64 2208 = off (reg st1.data .rdi) 8 by
      rw [hrdi']; show _ = _ + _ + _; rw [BitVec.add_assoc]; rfl, ProverAsm.Bus.X64.word_of_usizeAt hp']
    exact BitVec.eq_of_toNat_eq (by simp)
  have hw210 : g'' 210 = BitVec.ofNat 64 (blockLanesWords 12) := by
    show word st2.data.dmem ((A.envAt k g st.data).base 0 + BitVec.ofNat 64 2216) = _
    rw [hb0, show Fragment.fragBase m0 + BitVec.ofNat 64 2216 = off (reg st1.data .rdi) 16 by
      rw [hrdi']; show _ = _ + _ + _; rw [BitVec.add_assoc]; rfl]
    exact ProverAsm.Bus.X64.word_of_usizeAt hl'
  have hcapN : (g'' 208).toNat = cap' := by
    rw [hw208, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap.1]
  have hwords' : blockLanesWords 12 = 25600 := rfl
  have hpos : 0 < 8 * cap' := by omega
  refine ⟨CallEff.of_rtpost_in hpost hk0
      (fun _ ha => (hRO.own hr1 ha).imp_right fun h => h.resolve_right fun ⟨_, hm, _⟩ => List.not_mem_nil hm)
      (fun _ ha => .inl (outB_below h hS8 (Fragment.callee_scratch hstk hSb hrsp1 ha).1)) (fun q hq => ?_)
      (fun r b n hr i hi => hk _ (hA.wf.mapped r b n hr i hi)) (fun r b n hrb i hi hh => ?_),
    fun c hc => absurd hc List.not_mem_nil, fresh2_none (Nat.le_refl _),
    alias3 hA hAr hAa (B := c3B) rfl he h87'' h165'' st2.data,
    bounds3 h hA (B := c3B) rfl (he 17 (by omega)) h87'' st2.data, fun q hq => ?_, ?_⟩
  · -- the result's 24 bytes, frame range `(0, 2200, 2224)`
    rw [hrdi'] at hq
    have hnw : NoWrap (Fragment.fragBase m0 + BitVec.ofNat 64 2200) 24 := by
      unfold NoWrap
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
    rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega)] at hq
    exact ⟨_, List.mem_singleton_self _, _, _, hreg0, by simp only; omega, by simp only; omega⟩
  · obtain ⟨ho, hbel⟩ := rs3_off h hS8 hRO hA hAr hAl hg h83 h87 h165 hr1 hla hb31 hrb hi
    exact hh.elim ho fun hs => hbel (Fragment.callee_scratch hstk hSb hrsp1 hs).1
  · rcases hq with hq | hq
    · refine .inl ?_
      rw [hAd] at hq
      exact inLim_sub (regions3 hAr rfl he) (fun q hq => lim3_sub q hq) hq
    · exact hq.elim
  · -- the facts after the call
    have hG : ∀ q, InRange (reg st1.data .rdi) 24 q → Fragment.InFrag m0 2888 q := fun q hq => by
      rw [hrdi', e2200] at hq
      exact slot (by decide) _ hq
    obtain ⟨hR', hkb⟩ := hRO.call hSb hr1 hk0 hrsp1 hpost hng hkl (fun b hb hnb => by
      rw [hlive] at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hfresh.1
      · exact absurd hb hnb) hG
    refine ⟨PR.move hPR (fun j hj => he j (by omega)) (hdf2.trans hB.1.symm) ⟨hR', ?_, ?_⟩
      (hbuf.imp id fun hf => hf.keep (hkl _ hf.1) ((hm.kept_ro hA.wf).trans hk12)), h165''⟩
    · obtain ⟨hO, hI, hW, hng⟩ := hb31
      unfold Blocks3
      rw [he 98 (by omega), he 99 (by omega), he 173 (by omega),
        gPow_call h hS8 hRO (fun _ h => absurd h List.not_mem_nil) hSb hr1 hrsp1 hpost fun q hq => .inl (hG q hq)]
      exact ⟨hkb _ _ hO (hkl _ hO.1.1), hkb _ _ hI (hkl _ hI.1.1), hkb _ _ hW (hkl _ hW.1.1), hng⟩
    · have hne : (ptr, 8 * cap') ≠ (g 22, 8 * (g 26).toNat) := fun heq => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj heq
        rcases hbuf with h26 | hfb
        · have : (g 26).toNat = 0 := by rw [h26]; rfl
          omega
        · rcases (hfresh.1.2.2 0 hpos).1 with ho | hu | hf
          · rw [h1] at ho
            exact hla.1 _ hfb.1 0 (by omega) ho
          · rw [h1] at hu
            have := hk _ (hfb.2.2.1 0 (by omega))
            rw [Option.isNone_iff_eq_none.mp hu] at this
            cases this
          · exact hf
      refine ⟨⟨?_, by rw [hcapN]; exact hlt, by rw [hw210, BitVec.toNat_ofNat]; rfl, by
        rw [hw210, hcapN, BitVec.toNat_ofNat]; exact hle, fun i hi => by rw [hw209]; exact hwords i hi, ?_⟩,
        by rw [hw209, hcapN, he 22 (by omega), he 26 (by omega)]; exact hne⟩
      · rw [hw209, hcapN]
        exact hRO.handed hSb hr1 hk0 hrsp1 hpost hfresh.1 hfresh.2.1 hpos hG
      · rw [hw209, hcapN]
        exact handed_notGPow h hS8 hRO (fun _ h => absurd h List.not_mem_nil) hSb hr1 hk0 hrsp1 hpost
          (fun q hq => .inl (hG q hq)) hfresh.1 hpos

end

section
variable [Host] {k : Nat} {rt : Runtime} {S Sb : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {tk : List (BitVec 64 × Nat)} {R : RtState → MachineData → Prop}

omit [Host] in
/-- `wordOf8` of a padding-free leaf: `160(%rsp)`'s `-1`. -/
theorem pad3_none {A : Cut2} {S' : SState} (hAi : A.i ≠ 1829) (h : pad3 A S' = true) :
    wordOf8 S' 0 168 = .lit 18446744073709551615 := by
  unfold pad3 at h
  simp only [show (A.i == 1829) = false by simpa using hAi, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at h
  exact h

/-- **A walk of S3** from a cut that `block_lanes_into` returns from to 1829. -/
theorem walk3 (hp : Placed code k) {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 Out H A P g st) (hAret : A.i ≠ 1829 → A.ret = 1829)
    (hwk : leavesOk (run code jt cuts3 A.i A.S) (leaf3Ok A) = true) {Q : MachineState → Prop}
    (cont : ∀ lf, leaf3Ok A lf = true → ∀ st', lf.Holds (A.envAt k g st.data) k st' →
      Eventually (step1 Host.exe) Q st') :
    Eventually (step1 Host.exe) Q st :=
  At2.walkOk hp hA hwk (fun _ hl => leaf3_ret hAret hl) cont

/-- **A walk of S3 from `c3` or `c3L`**: a stop, the loop's cut, `block_lanes_into`'s return or D3's start. -/
theorem step3 (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S) (hSb : Sb + 8 ≤ S) (hbl : BlockLanesIntoSpec rt Sb)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 [] R) {A : Cut2} (hAr : A.rs = rs3)
    (hAd : A.dirty = dirty3)
    (hAa : A.aliases = c3.aliases) (hAl : A.labels = labs1) (hAi : A.i ≠ 1829) (hAret : A.ret = 1829)
    (hwk : leavesOk (run code jt cuts3 A.i A.S) (leaf3Ok A) = true) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) A
      (P3 R σs T sc pool wp k tb (tb + addrOf inTaskDtpoffLabel) m0) g st) :
    Eventually (step1 Host.exe) (Next3 k S σs T pool wp sc tb (tb + addrOf inTaskDtpoffLabel) m0 R) st := by
  have h87 : g 87 = addrOf ".LCPI325_0" := hA.p.1.2.2.2.2
  have h165 : g 165 = addrOf ".LCPI325_1" := hA.p.2
  have hrs : A.rs[0]? = some (17, 2896) := by rw [hAr]; rfl
  refine walk3 hp hA (fun _ => hAret) hwk fun lf hl st1 hh => ?_
  obtain ⟨hm, hc, hpc⟩ := hh
  rcases leaf3_cases hl with ⟨j, hs, hj, hrsp⟩ | ⟨hs, hok, hbd⟩ | ⟨hs, hok, hpad⟩ |
    ⟨hs, -, hrsp, hrdi, hrsi, hrdx, hslot, hok⟩
  · rw [hs] at hpc
    exact (stop_leaf hp hA hrs hm hrsp hj hpc).mono fun _ h => .inr (.inr (.inr h))
  · -- the spare slots' loop
    rw [hs] at hpc
    have he : ∀ j < 200, gOf (σ3L lf.S) (A.envAt k g st.data) j = g j := fun j hj => gOf_low (σ3L_ge _) _ hj
    refine .done _ (.inl ⟨_, edge3 hA hAr hAd hAa (B := c3L) rfl rfl rfl (σ3L_ge _) hm hpc hok h87 h165
      (fun q hq => ?_) (p3_walk h hS8 hRO hA hAr hm (writes_of_edgeOk2' hok) he fun _ _ => trivial)⟩)
    rcases List.mem_append.mp hq with hq | hq
    · exact bounds3 h hA (B := c3L) rfl (he 17 (by omega)) ((he 87 (by omega)).trans h87) _ q hq
    · rw [List.mem_singleton.mp hq]
      exact bound3L_eval hbd hc
  · -- D3's start, no padding block
    rw [hs] at hpc
    have he : ∀ j < 200, gOf (σ3D lf.S) (A.envAt k g st.data) j = g j := fun j hj => gOf_low (σ3D_ge _) _ hj
    have h206 : gOf (σ3D lf.S) (A.envAt k g st.data) 206 = BitVec.allOnes 64 := by
      show (wordOf8 lf.S 0 168).eval _ = _
      rw [pad3_none hAi hpad]
      rfl
    exact .done _ (.inr (.inr (.inl ⟨_, edge3 hA hAr hAd hAa (B := cD3) rfl rfl rfl (σ3D_ge _) hm hpc
      (by simpa using hok) h87 h165
      (bounds3 h hA (B := cD3) rfl (he 17 (by omega)) ((he 87 (by omega)).trans h87) _)
      (p3_walk h hS8 hRO hA hAr hm (writes_of_edgeOk2' hok) he fun _ _ => .inl h206)⟩)))
  · -- `block_lanes_into`
    rw [hs] at hpc
    exact (call3 h hS8 hSb hbl hRO hA hAr hAd hAa hAl hm hpc hrsp hrdi hrsi hrdx hslot hok).mono
      fun _ h => h.elim (fun h => .inr (.inl h)) fun h => .inr (.inr (.inr h))

/-- **From S3's start** (`c3`). -/
theorem c3_step (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S) (hSb : Sb + 8 ≤ S) (hbl : BlockLanesIntoSpec rt Sb)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 [] R)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) c3
      (P3 R σs T sc pool wp k tb (tb + addrOf inTaskDtpoffLabel) m0) g st) :
    Eventually (step1 Host.exe) (Next3 k S σs T pool wp sc tb (tb + addrOf inTaskDtpoffLabel) m0 R) st :=
  step3 (A := c3) hp h hS8 hSb hbl hRO rfl rfl rfl rfl (by decide) rfl wk3_ok hA

/-- **From the spare slots' loop** (`c3L`). -/
theorem c3L_step (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S) (hSb : Sb + 8 ≤ S) (hbl : BlockLanesIntoSpec rt Sb)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 [] R)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) c3L
      (P3 R σs T sc pool wp k tb (tb + addrOf inTaskDtpoffLabel) m0) g st) :
    Eventually (step1 Host.exe) (Next3 k S σs T pool wp sc tb (tb + addrOf inTaskDtpoffLabel) m0 R) st :=
  step3 (A := c3L) hp h hS8 hSb hbl hRO rfl rfl rfl rfl (by decide) rfl wk3L_ok hA

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {tk : List (BitVec 64 × Nat)} {R : RtState → MachineData → Prop}

/-- **The padding block across memory that changes only frame bytes.** -/
theorem PadAt.frame (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    {cap ptr len : BitVec 64} {σ : RtState} {d d' : MachineData} (hpad : PadAt σs T sc m0 cap ptr len σ d)
    (hk : Kept d.dmem d'.dmem) {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ q, W q → Fragment.InFrag m0 2888 q) : PadAt σs T sc m0 cap ptr len σ d' := by
  obtain ⟨hf, hlt, hlen, hle, hw, hng⟩ := hpad
  refine ⟨hf.frame h hk hs hW, hlt, hlen, hle, fun i hi => (hw i hi).of_agree fun j hj => hs _ fun hq => ?_, by
    rw [gPow_walk (σ := σ) h hS8 (fun _ h => absurd h List.not_mem_nil) hs fun q hq => .inl (hW q hq)]
    exact hng⟩
  have hin : InRange ptr (8 * cap.toNat) (ptr + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j) := inR2 ptr (by omega)
  exact (fresh_off h hS8 (fun _ h => absurd h List.not_mem_nil) hf hin).2 (hW _ hq)

/-- **From `block_lanes_into`'s return** (`c3B`): `wk3B` reaches D3's start with the padding block. -/
theorem c3B_step (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S) (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 tk R) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) c3B
      (P3B R σs T sc pool wp k tb (tb + addrOf inTaskDtpoffLabel) m0) g st) :
    Eventually (step1 Host.exe) (Next3 k S σs T pool wp sc tb (tb + addrOf inTaskDtpoffLabel) m0 R) st := by
  have h87 : g 87 = addrOf ".LCPI325_0" := hA.p.1.2.2.2.2
  have h165 : g 165 = addrOf ".LCPI325_1" := hA.p.2
  have hrs : c3B.rs[0]? = some (17, 2896) := rfl
  have hA' : At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) c3B
      (P3X R (PadG σs T sc m0 g (g 208) (g 209) (g 210)) σs T sc pool wp k tb (tb + addrOf inTaskDtpoffLabel) m0) g st :=
    { hA with p := hA.p }
  refine walk3 hp hA (fun h => absurd rfl h) wk3B_ok fun lf hl st1 hh => ?_
  obtain ⟨hm, hc, hpc⟩ := hh
  rcases leaf3_cases hl with ⟨j, hs, hj, hrsp⟩ | ⟨hs, hok, hbd⟩ | ⟨hs, hok, hpad⟩ | ⟨-, hi, -⟩
  · rw [hs] at hpc
    exact (stop_leaf hp hA hrs hm hrsp hj hpc).mono fun _ h => .inr (.inr (.inr h))
  · rw [hs] at hpc
    have he : ∀ j < 200, gOf (σ3L lf.S) (c3B.envAt k g st.data) j = g j := fun j hj => gOf_low (σ3L_ge _) _ hj
    refine .done _ (.inl ⟨_, edge3 hA rfl rfl rfl (B := c3L) rfl rfl rfl (σ3L_ge _) hm hpc hok h87 h165
      (fun q hq => ?_) (p3_walk h hS8 hRO hA' rfl hm (writes_of_edgeOk2' hok) he fun _ _ => trivial)⟩)
    rcases List.mem_append.mp hq with hq | hq
    · exact bounds3 h hA (B := c3L) rfl (he 17 (by omega)) ((he 87 (by omega)).trans h87) _ q hq
    · rw [List.mem_singleton.mp hq]
      exact bound3L_eval hbd hc
  · rw [hs] at hpc
    have he : ∀ j < 200, gOf (σ3D lf.S) (c3B.envAt k g st.data) j = g j := fun j hj => gOf_low (σ3D_ge _) _ hj
    unfold pad3 at hpad
    simp only [show (c3B.i == 1829) = true from rfl, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hpad
    obtain ⟨⟨⟨⟨h168, h856⟩, h864⟩, h13⟩, hwB⟩ := hpad
    have hF := h.frame
    have hfr : ∀ q, InLim (c3B.envAt k g st.data) dirtyB q → Fragment.InFrag m0 2888 q := fun q hq =>
      Fragment.inFrag_of_inLim (Fragment.region0 hA hrs _) hF.noWrap (by decide) hq
    refine .done _ (.inr (.inr (.inl ⟨_, edge3 hA rfl rfl rfl (B := cD3) rfl rfl rfl (σ3D_ge _) hm hpc hok h87 h165
      (bounds3 h hA (B := cD3) rfl (he 17 (by omega)) ((he 87 (by omega)).trans h87) _)
      (p3_walk h hS8 hRO hA' rfl hm (writes_of_edgeOk2' hok) he fun σ hx => .inr ?_)⟩)))
    have hcap : g 208 ≠ BitVec.allOnes 64 := fun he' => by
      have := hx.1.2.1
      rw [he'] at this
      simp at this
    have e206 : gOf (σ3D lf.S) (c3B.envAt k g st.data) 206 = g 208 := by
      show (wordOf8 lf.S 0 168).eval _ = _
      rw [h168]
      rfl
    have e207 : gOf (σ3D lf.S) (c3B.envAt k g st.data) 207 = g 209 := by
      show (wordOf8 lf.S 0 856).eval _ = _
      rw [h856]
      have hne : (low .W64 (g 208) == low .W64 (18446744073709551615#64)) = false := by
        simp only [low_W64, beq_eq_false_iff_ne]
        exact hcap
      show (if (!(low .W64 (g 208) == low .W64 (18446744073709551615#64))) = true then g 209 else 0#64) = g 209
      rw [hne]
      rfl
    have e208 : gOf (σ3D lf.S) (c3B.envAt k g st.data) 208 = g 210 := by
      show (wordOf8 lf.S 0 864).eval _ = _
      rw [h864]
      rfl
    have e211 : gOf (σ3D lf.S) (c3B.envAt k g st.data) 211 = g 209 := by
      show (regOf lf.S .r13).eval _ = _
      rw [h13]
      rfl
    rw [e206, e207, e208, e211]
    exact ⟨⟨hx.1.frame h hS8 (hm.kept_ro hA.wf) (hm.sameOutside_within hA.wf hwB) hfr,
      by rw [he 22 (by omega), he 26 (by omega)]; exact hx.2⟩, rfl⟩
  · exact absurd rfl hi

end

end

end ProverAsm.Layout.X64.Build
