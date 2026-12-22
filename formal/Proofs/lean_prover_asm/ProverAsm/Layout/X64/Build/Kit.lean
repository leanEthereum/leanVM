module

public import ProverAsm.Layout.X64.Build.Cuts
public import ProverAsm.Contract.Layout.Build
public import ProverAsm.Commit.X64.Keep.Start
public import ProverAsm.Commit.X64.Finish.DropFacts

/-!
# What the build fragment's cut proofs share

The fragment runs from `m0` (`BuildPre`, `proveBuildLoc`) as a function entered with `fsz = 8`: ghost 17, region 0's
base, is RSP − 8, so that frame slot `o(%rsp)` is offset `o + 8` of region 0.

- `startG`, `buildRegions`: the start's ghosts and S1's regions over them: the frame, the execution's 296 bytes and
  the steps' `Blocks` (`buildReads`), `malloc`'s GOT slot;
- `OutB`: the outer memory, what code that dispatches may write from `m0` (`DispatchMem`, `BuildPost`'s frame) but
  `buildRegions`; `b_off` and `outB_own`, `outB_below`, `outB_unm`: the regions are none of the runtime's, data
  memory, and above the callees' stack, so the runtime's memory, the stack below the frame and the unmapped bytes
  are outer memory;
- `execAt_mapped`, `blocksAt_mapped`: the execution's 296 bytes are data memory, from `ExecAt`'s 37 words, and
  the `Blocks`' 24 from its `Vec`;
- `frameAligned_ok`: the frame's aligned slots (`frameAligned`) at any cut whose region 0 is the frame.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Commit.X64.Finish (usize_mapped)
open LeanVM.Semantics
open ProverAsm.Statement (vtableRegions tlsIndexRegions)

@[expose] public section

/-! ## Mapped words -/

/-- Two adjacent mapped ranges are one. -/
private theorem mapped_append {d : DataMem} {a : BitVec 64} {n n' : Nat} (h : Mapped d a n)
    (h' : Mapped d (off a n) n') : Mapped d a (n + n') := fun i hi => by
  rcases Nat.lt_or_ge i n with hi' | hi'
  · exact h i hi'
  · have := h' (i - n) (by omega)
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show n + (i - n) = i by omega] at this

/-- A `Vec`'s 24 bytes are data memory. -/
theorem vecAt_mapped {d : DataMem} {a p : BitVec 64} {n : Nat} (h : VecAt d a p n) : Mapped d a 24 := by
  obtain ⟨_, h0, h8, h16, -⟩ := h
  exact mapped_append (n := 16) (mapped_append (n := 8) (usize_mapped h0) (usize_mapped h8)) (usize_mapped h16)

/-- A `Rows<T>`'s 32 bytes are data memory. -/
theorem rowsAt_mapped {α : Type} {size : Nat} {rowAt : DataMem → BitVec 64 → α → Prop} {d : DataMem}
    {a : BitVec 64} {rows : Array α} (h : RowsAt size rowAt d a rows) : Mapped d a 32 := by
  obtain ⟨h24, _, _, hv, -⟩ := h
  exact mapped_append (n := 24) (vecAt_mapped hv) (usize_mapped h24)

/-- A `Trace`'s 224 bytes are data memory. -/
theorem traceAt_mapped {d : DataMem} {a : BitVec 64} {tr : ProverAsm.Model.Witness.Tables.Trace}
    {bc : Array Nat} {n : Nat} (h : TraceAt d a tr bc n) : Mapped d a 224 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, ⟨_, hv, -⟩, h216⟩ := h
  exact mapped_append (n := 216) (mapped_append (n := 192) (mapped_append (n := 160)
    (mapped_append (n := 128) (mapped_append (n := 96) (mapped_append (n := 64) (mapped_append (n := 32)
      (rowsAt_mapped h0) (rowsAt_mapped h1)) (rowsAt_mapped h2)) (rowsAt_mapped h3)) (rowsAt_mapped h4))
    (rowsAt_mapped h5)) (vecAt_mapped hv)) (usize_mapped h216)

/-- **The execution's 296 bytes are data memory**: its 37 words. -/
theorem execAt_mapped {d : DataMem} {e : BitVec 64} {a : BuildArgs} (h : ExecAt d e a) : Mapped d e 296 := by
  obtain ⟨⟨h24, hv, -⟩, -, h32, h40, h48, htr, h280, h288⟩ := h
  exact mapped_append (n := 288) (mapped_append (n := 280) (mapped_append (n := 56) (mapped_append (n := 48)
    (mapped_append (n := 40) (mapped_append (n := 32) (mapped_append (n := 24) (vecAt_mapped hv)
      (usize_mapped h24)) (usize_mapped h32)) (usize_mapped h40)) (usize_mapped h48)) (traceAt_mapped htr))
    (usize_mapped h280)) (usize_mapped h288)

/-- The steps' `Blocks`' 24 bytes are data memory. -/
theorem blocksAt_mapped {d : DataMem} {a buf : BitVec 64} {bs : Array KeccakState} (h : BlocksAt d a buf bs) :
    Mapped d a 24 :=
  vecAt_mapped h.1

/-! ## The precondition's parts -/

/-- The tables and the constants the fragment and its callees read, among `BuildPre`'s regions. -/
def buildRod [Kraken.Labels] : List (BitVec 64 × Nat) :=
  ProverAsm.Statement.tableRegions (ProverAsm.Statement.Build.X64.buildTables ++
    ProverAsm.Statement.Build.X64.blockLanesTables ++ ProverAsm.Statement.Build.X64.runRodata ++
    ProverAsm.Statement.Keccak.linearTables ++ ProverAsm.Statement.Build.X64.tableFillTables ++
    ProverAsm.Statement.Build.X64.keccakPaddingTables) ++
    [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize), (addrOf gPowersConst, 16)]

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat}
  {pool wp cell tb tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : BuildArgs} {m : MachineData}

/-- The enclosing frame. -/
theorem _root_.ProverAsm.Contract.Layout.BuildPre.frame
    (h : BuildPre rt S σ T pool wp cell tb tlsIndex dtpoff sc proveBuildLoc a m) :
    FragmentFrame σ pool wp cell T sc S 2888 (proveBuildLoc.frame m ++ a.taken ++ [(tb + dtpoff, 1)] ++
      buildReads proveBuildLoc m ++ (vtableRegions buildVtables ++ tlsIndexRegions [tlsIndex])) m :=
  h.2.2.1

/-- The runtime. -/
theorem _root_.ProverAsm.Contract.Layout.BuildPre.rtPre
    (h : BuildPre rt S σ T pool wp cell tb tlsIndex dtpoff sc proveBuildLoc a m) :
    RtPre rt S σ m :=
  h.2.2.2.1

/-- The arguments. -/
theorem _root_.ProverAsm.Contract.Layout.BuildPre.args
    (h : BuildPre rt S σ T pool wp cell tb tlsIndex dtpoff sc proveBuildLoc a m) :
    a.At proveBuildLoc m m.dmem :=
  h.2.2.2.2.2.2.2.2.2.1

/-- The execution, the `Blocks`, the blocks and the vtables: off the stack, none of the runtime's, pairwise
apart. -/
theorem _root_.ProverAsm.Contract.Layout.BuildPre.regions
    (h : BuildPre rt S σ T pool wp cell tb tlsIndex dtpoff sc proveBuildLoc a m) :
    Regions σ m S
      (buildReads proveBuildLoc m ++ [(tb + dtpoff, 1)] ++ a.taken ++
        traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) ++
        (vtableRegions buildVtables ++ tlsIndexRegions [tlsIndex] ++ buildRod)) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The execution, the `Blocks`, the blocks and the vtables are apart from the frame. -/
theorem _root_.ProverAsm.Contract.Layout.BuildPre.apartFrame
    (h : BuildPre rt S σ T pool wp cell tb tlsIndex dtpoff sc proveBuildLoc a m) :
    RegionsApart [(rspOf m, 2888)]
      (buildReads proveBuildLoc m ++ [(tb + dtpoff, 1)] ++ a.taken ++
        traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) ++
        (vtableRegions buildVtables ++ tlsIndexRegions [tlsIndex] ++ buildRod)) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- A region of `buildReads` or `IN_TASK`'s byte: off the stack, none of the runtime's, apart from the GOT slots
and the frame. -/
theorem _root_.ProverAsm.Contract.Layout.BuildPre.read
    (h : BuildPre rt S σ T pool wp cell tb tlsIndex dtpoff sc proveBuildLoc a m)
    {r : BitVec 64 × Nat} (hr : r ∈ buildReads proveBuildLoc m ++ [(tb + dtpoff, 1)]) :
    OffStack m S r.1 r.2 ∧ (∀ i < r.2, ¬ σ.own (off r.1 i)) ∧ GotApart r.1 r.2 ∧
      RegionsApart [(rspOf m, 2888)] [r] := by
  have hr' : r ∈ buildReads proveBuildLoc m ++ [(tb + dtpoff, 1)] ++ a.taken ++
      traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) ++
        (vtableRegions buildVtables ++ tlsIndexRegions [tlsIndex] ++ buildRod) :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr))
  obtain ⟨h1, h2, h3⟩ := h.regions.1 r hr'
  exact ⟨h1, h2, h3, fun p hp hq => h.apartFrame p hp (by
    obtain ⟨q, hq, hin⟩ := hq
    exact ⟨q, by rw [List.mem_singleton.mp hq]; exact hr', hin⟩)⟩

/-- The execution's, the `Blocks`' and `IN_TASK`'s bytes are data memory. -/
theorem _root_.ProverAsm.Contract.Layout.BuildPre.read_mapped
    (h : BuildPre rt S σ T pool wp cell tb tlsIndex dtpoff sc proveBuildLoc a m)
    {r : BitVec 64 × Nat} (hr : r ∈ buildReads proveBuildLoc m ++ [(tb + dtpoff, 1)]) : Mapped m.dmem r.1 r.2 := by
  obtain ⟨hex, -, hbl, -⟩ := h.args
  simp only [buildReads, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact execAt_mapped hex
  · exact blocksAt_mapped hbl
  · exact h.2.2.2.2.2.2.2.2.1.1

end

/-! ## The start's ghosts and regions -/

section
variable [Kraken.Labels]

/-- The ghosts at the start `m`, `IN_TASK` at `it`: the fixed ones; the bases of the execution (18), the `Blocks`
(19) and `malloc`'s GOT slot (20); the program's length, the frame word `112` (21); `IN_TASK`'s base (56); the GOT
slots of `gotS1` (57, 58, 59, 70). -/
def startG (it : BitVec 64) (m : MachineData) (j : Nat) : BitVec 64 :=
  if j < 18 then fixedG m 8 j else
  match j with
  | 18 => proveBuildLoc.exec m
  | 19 => proveBuildLoc.blocks m
  | 20 => gotAddr "malloc"
  | 21 => word m.dmem (frameAt m 112)
  | 56 => it
  | 57 => gotAddr "free"
  | 58 => gotAddr "syscall"
  | 59 => gotAddr "memset"
  | 70 => gotAddr "memcpy"
  | _ => 0

/-- S1's regions at the start `m`, `IN_TASK` at `it`: the frame from RSP − 8, the execution, the `Blocks`,
`malloc`'s GOT slot, `IN_TASK`'s byte, the GOT slots of `gotS1`. -/
def buildRegions (it : BitVec 64) (m : MachineData) : List (BitVec 64 × Nat) :=
  [(rspOf m - BitVec.ofNat 64 8, 2896)] ++ buildReads proveBuildLoc m ++ [(gotAddr "malloc", 8), (it, 1)] ++
    gotS1.map fun l => (gotAddr l, 8)

theorem c0_regions (it : BitVec 64) (m : MachineData) : c0.regions (startG it m) = buildRegions it m := rfl

/-- The fragment's outer memory, `IN_TASK` at `it`: what code that dispatches may write from `m0`, but S1's
regions. -/
def OutB (S : Nat) (σ0 : RtState) (pool wp : BitVec 64) (T : Nat) (sc : Scratches) (it : BitVec 64)
    (m0 : MachineData) (p : BitVec 64) : Prop :=
  DispatchMem S σ0 pool wp T sc m0 p ∧ ¬ InRegions (buildRegions it m0) p

variable {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell tb tlsIndex dtpoff : BitVec 64}
  {sc : Scratches} {a : BuildArgs} {m0 : MachineData}

/-- **S1's regions at the start** are none of the runtime's, data memory, and above the `S - 8` bytes of stack
below the frame that the fragment's callees use. -/
theorem b_off (h : BuildPre rt S σ0 T pool wp cell tb tlsIndex dtpoff sc proveBuildLoc a m0) (hS : 8 ≤ S)
    {p : BitVec 64} (hp : InRegions (buildRegions (tb + dtpoff) m0) p) :
    ¬ σ0.own p ∧ (m0.dmem.get? p).isSome ∧ ¬ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 8) p := by
  have hF := h.frame
  have hRt := h.rtPre
  have hstk := hRt.1
  have hS0 := hstk.1
  have hsub := Fragment.sub_toNat hS0
  have hl := (rspOf m0).isLt
  obtain ⟨r, hr, hin⟩ := hp
  simp only [buildRegions, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hr
  have rd : ∀ {r : BitVec 64 × Nat}, r ∈ buildReads proveBuildLoc m0 ++ [(tb + dtpoff, 1)] → InRange r.1 r.2 p →
      ¬ σ0.own p ∧ (m0.dmem.get? p).isSome ∧ ¬ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 8) p := by
    intro r hr hin
    obtain ⟨hoff, hno, -, -⟩ := h.read hr
    obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hoff.1 hin
    refine ⟨hno i hi, h.read_mapped hr i hi, fun hb => ?_⟩
    have hin' := (inRange_iff hoff.1).mp hin
    have hap := hoff.2
    unfold Apart at hap
    rw [hsub] at hap
    rw [inRange_iff (by rw [hsub]; omega), hsub] at hb
    omega
  have got : ∀ l ∈ runtimeSyms, InRange (gotAddr l) 8 p →
      ¬ σ0.own p ∧ (m0.dmem.get? p).isSome ∧ ¬ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 8) p := by
    intro l hl hin
    obtain ⟨hw, hnw, hno⟩ := hRt.2.2.2.2.1.1 _ hl
    obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hnw hin
    refine ⟨hno i hi, hw.1 i hi, fun hb => hRt.2.2.2.2.2 _ hl i hi ?_⟩
    unfold scratchRet InRange at *
    omega
  rcases hr with ((rfl | hr) | (rfl | rfl)) | ⟨l, hl, rfl⟩
  · have hfr : Fragment.InFrag m0 2888 p := hin
    exact ⟨(hF.byte hfr).1, hF.isSome hstk hS hfr, hF.not_below hstk hfr⟩
  · exact rd (List.mem_append_left _ hr) hin
  · exact got "malloc" (by simp [runtimeSyms]) hin
  · exact rd (List.mem_append_right _ List.mem_cons_self) hin
  · exact got l ((by decide : ∀ l ∈ gotS1, l ∈ runtimeSyms) l hl) hin

/-- The runtime's memory at the start is outer memory. -/
theorem outB_own (h : BuildPre rt S σ0 T pool wp cell tb tlsIndex dtpoff sc proveBuildLoc a m0) (hS : 8 ≤ S)
    {p : BitVec 64} (hp : σ0.own p) : OutB S σ0 pool wp T sc (tb + dtpoff) m0 p :=
  ⟨.inr (.inl hp), fun hk => (b_off h hS hk).1 hp⟩

/-- The stack below the frame is outer memory. -/
theorem outB_below (h : BuildPre rt S σ0 T pool wp cell tb tlsIndex dtpoff sc proveBuildLoc a m0) (hS : 8 ≤ S)
    {p : BitVec 64} (hp : InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 8) p) :
    OutB S σ0 pool wp T sc (tb + dtpoff) m0 p :=
  ⟨.inl (Nat.lt_of_lt_of_le hp (Nat.sub_le S 8)), fun hk => (b_off h hS hk).2.2 hp⟩

/-- What was not data memory at the start is outer memory. -/
theorem outB_unm (h : BuildPre rt S σ0 T pool wp cell tb tlsIndex dtpoff sc proveBuildLoc a m0) (hS : 8 ≤ S)
    {p : BitVec 64} (hp : (m0.dmem.get? p).isNone) : OutB S σ0 pool wp T sc (tb + dtpoff) m0 p := by
  refine ⟨.inr (.inr (.inl hp)), fun hk => ?_⟩
  have := (b_off h hS hk).2.1
  rw [Option.isNone_iff_eq_none.mp hp] at this
  cases this

end

/-! ## The frame's aligned slots -/

/-- **The frame's aligned slots** (`frameAligned`) at any cut whose region 0 is the frame, from RSP `0` modulo
`16`. -/
theorem frameAligned_ok [Kraken.Labels] {m0 : MachineData} (h8 : 8 ≤ (rspOf m0).toNat)
    (hnw : (rspOf m0).toNat + 2888 ≤ 2 ^ 64) (h16 : (rspOf m0).toNat % 16 = 0) {env : Env}
    (h0 : env.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 8, 2896)) :
    ∀ q ∈ frameAligned, (q.1.eval env).toNat < q.2 := by
  have hfb := Fragment.fragBase_toNat (m := m0) h8
  have one : ∀ o, 8 ≤ o → o < 2896 → (o - 8) % 16 = 0 →
      ((alignFactAt 0 o 16).1.eval env).toNat < (alignFactAt 0 o 16).2 := fun o h1 h2 h3 => by
    show (BinOp.apply .and .W64 ((Sym.ptr 0 (o : Int)).eval env) (BitVec.ofNat 64 15)).toNat < 1
    rw [eval_ptr h0 o]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
    rw [toNat_add_ofNat _ _ (by rw [hfb]; omega), hfb, show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    omega
  intro q hq
  simp only [frameAligned, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact one 168 (by omega) (by omega) (by omega)
  · exact one 696 (by omega) (by omega) (by omega)
  · exact one 1352 (by omega) (by omega) (by omega)

end

end ProverAsm.Layout.X64.Build
