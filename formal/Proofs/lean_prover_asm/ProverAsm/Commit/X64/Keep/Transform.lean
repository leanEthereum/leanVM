module

public import ProverAsm.Commit.X64.Keep.Window
public import ProverAsm.Commit.X64.Absorb.ASink
public import ProverAsm.Commit.X64.Keep.Sink
public meta import ProverAsm.Commit.X64.Keep.Walks

/-!
# `commit_keeping`'s windows: `transform`'s call (`cL` to `cT`)

From the loop's head `cL` the walk `wL` writes the window and the source and calls `transform` once a window
(`wL_regs`, `wL_words`). At the call `TransformPre` holds (`transform_pre`) for the window `w` of `2^b`
(`keepArgs`): its machine clauses from the cut (`PL`), the words `wL` wrote, the start's read-only data
(`rodata_same`, `vtablesAt_leaf`, `msg_same`) and the runtime after the dispatches so far (`rtPre_dispatch`);
its sink clauses from the Merkle builder's state `J` (`SinkReady`). After `transform` the cut is `cT` with `PT`
(`cL_step`): the window done (`J` one window on, `SinkStep`), the runtime after one more dispatch
(`DispatchRt.trans`), the result's plan and the window's words (`ResultAt`). The call's footprint
(`transform_eff`) is what code that dispatches may write, the window's words, and the sink's (`SinkFoot`): the
builder's slot and the blocks it allocates.

The hypotheses on `J` (`JFrame`, `SinkReady`, `SinkFoot`, `SinkStep`) are the bridge's (`commit-merkle-bridge`).
`TransformPre`'s `SharedApart` comes from `FragmentFrame`'s (`call_regions`): the bytes a dispatch reads are the
start's and protected.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle LeanVM.Parameters
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels]

/-- `commit_keeping`'s sink: its environment at `296(%rsp)` (the builder's address), the closure's vtable and
its `call` slot's function. -/
def keepSink (m0 : MachineData) : Sink :=
  ⟨frameAt m0 296, addrOf commitSinkVtableLabel, Kraken.label! Keep.Sink.closureLabel⟩

/-- **`transform`'s arguments at the window `w`** (`w` windows left, `2^b` in all): the table's dimension `N`,
the window at `320(%rsp)` over the buffer `buf`, `row_words` a row, from row `2^(N - b) · (w - 1)`, `2^(N - b)`
rows; `start = log_inv_rate`; the source at `240(%rsp)` over the message; the sink. -/
def keepArgs (m0 : MachineData) (msg : List K) (b w : Nat) (buf : BitVec 64) : TransformArgs where
  N := codeLogOf m0
  win := frameAt m0 320
  w := buf
  numNtts := rwOf m0
  firstRow := 2 ^ (codeLogOf m0 - b) * (w - 1)
  windowRows := 2 ^ (codeLogOf m0 - b)
  start := proveCommitLoc.rate m0
  src := frameAt m0 240
  msgPtr := proveCommitLoc.msg m0
  msg := msg
  nLanes := nLanesOf m0
  sink := keepSink m0

/-- **`transform`'s result** at `res` for the arguments `a` (`TransformPost`'s last clauses): the plan, the
defer flag, and the window's words. -/
def ResultAt (a : TransformArgs) (res : BitVec 64) (d : DataMem) : Prop :=
  ∃ deferred : Bool, ∃ deep maxG, UsizeAt d res a.N ∧ UsizeAt d (off res 8) a.numNtts ∧
    UsizeAt d (off res 16) a.start ∧ UsizeAt d (off res 24) deep ∧ UsizeAt d (off res 32) maxG ∧
    a.start ≤ deep ∧ deep ≤ a.N ∧ BytesAt d (off res 40) [if deferred = true then 1 else 0] ∧
    (deferred = true → 0 < deep ∧ deep < a.N) ∧ (a.windowRows < 2 ^ a.N → deferred = true) ∧
    ∀ r < a.windowRows, ∀ l < a.numNtts,
      BytesAt d (off a.w (8 * (r * a.numNtts + l)))
        (if deferred = true then beforeDeepAt a.N a.start deep a.lane (a.firstRow + r) l
          else codewordAt a.N a.start a.lane (a.firstRow + r) l).toBytes

/-- **The facts at `cT`**, after the window `w = g48 + 1`: `PL`'s, `J` one window on, and `transform`'s result
for that window at `480(%rsp)`. -/
def PT (rt : Runtime) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (m0 : MachineData)
    (msg : List K) (J : JRel) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  d.df = false ∧ GhostN m0 g ∧ g 34 = BitVec.ofNat 64 (2 ^ logRowsOf m0) ∧ FlagOk T m0 g ∧
    g 43 = BitVec.ofNat 64 (winWords m0 (g 38).toNat) ∧
    g 47 = BitVec.ofNat 64 (2 ^ (codeLogOf m0 - (g 38).toNat)) ∧ g 49 = g 38 ∧
    g 46 = BinOp.apply .merge .W8 (BitVec.ofNat 64 (2 ^ logRowsOf m0))
      (if winWords m0 (g 38).toNat < 8388608 then 0#64 else 1#64) ∧
    (g 48).toNat < 2 ^ (g 38).toNat ∧
    ∃ σ lines ev tb, DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d ∧
      NttL σ0 m0 σ T lines (g 42, 8 * winWords m0 (g 38).toNat) ev tb d ∧
      FreshK σ0 σ m0 (g 42, 8 * winWords m0 (g 38).toNat) d ∧ OffLines T lines (g 42, 8 * winWords m0 (g 38).toNat) ∧
      ((g 42).toNat % 8 = 0 ∧ g 42 ≠ 0#64) ∧
      J (otherBlocks m0 (g 42, 8 * winWords m0 (g 38).toNat) ev tb) (2 ^ (g 38).toNat - (g 48).toNat) σ lines d ∧
      ResultAt (keepArgs m0 msg (g 38).toNat ((g 48).toNat + 1) (g 42)) (frameAt m0 480) d.dmem

/-! ## What the bridge gives about the builder's state `J` -/

/-- **A protected byte**: none of the runtime's at the start, data memory then, and in no worker's scratch (the
frame's, the stack's below it, the start's regions', `GLOBAL_PANIC_COUNT`'s). No dispatch since the start makes it
the runtime's, a scratch's or a block's. -/
def Prot (σ0 : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (p : BitVec 64) : Prop :=
  ¬ σ0.own p ∧ (m0.dmem.get? p).isSome ∧ ¬ InRegions (sc.regions T) p

/-- **The tables of the Merkle sink's invariant**: `absorb`'s with the `call_mut` slot's bytes at the start
(`absorbTabs`), then the sink's environment holding the builder's address (`envTab`). -/
def keepTabs (m0 : MachineData) : List (BitVec 64 × List UInt8) :=
  absorbTabs (slotBytes m0.dmem) ++ [envTab m0]

/-- `J` reads no protected byte but the builder's: the frame's slots and the stack below the frame may change. -/
def JFrame (σ0 : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData)
    (J : JRel) : Prop :=
  ∀ os i σ lines (d d' : MachineData), J os i σ lines d → Kept d.dmem d'.dmem →
    SameOutside d.dmem d'.dmem (fun a => Prot σ0 T sc m0 a ∧ ¬ InRange (frameAt m0 1344) 328 a) → J os i σ lines d'

end

section
variable [Host]

/-- **The sink's clauses of `TransformPre`** at `transform`'s call `d` (`Sr` bytes of stack, the sink's `Ss`), for
the arguments `a`, the table's buffers at `ev` and `tb`, the scratches holding `lines`. -/
def SinkClauses (rt : Runtime) (Sr Ss : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (m0 : MachineData)
    (a : TransformArgs) (j : SinkJob) (Jb : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat))
    (ev tb : BitVec 64) (d : MachineData) : Prop :=
  let k := a.blockLog T
  let blk := blockRows a.N a.start a.numNtts k a.lane
  j.Ready a.firstRow a.windowRows k blk d.dmem ∧ (∀ p, scratchRet d Sr p → ¬ Jb p) ∧
    (∀ p, InRegions (transformWrites d a sc) p → ¬ Jb p) ∧
    (∀ i < a.windowRows / 2 ^ k, j.Fits k (a.firstRow + i * 2 ^ k) (2 ^ k * a.numNtts) d.dmem) ∧
    (∀ p, InRange ProverAsm.Statement.TranscriptTier.panicCountAddr 8 p ∨ DispatchShared pool wp T cell d.dmem p →
      ¬ Jb p) ∧
    SinkAdmissible Host.exe rt Ss a.sink j a.firstRow k blk σ T sc cell (a.blockEff j k) j.Same
      (j.Ready a.firstRow a.windowRows k blk) j.Inv Jb H (a.claimReady j k)
      (fun p ↦ ∃ i < T, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes p)
      (a.regions (frameAt m0 480) (frameAt m0 1712) ev tb ++ ProverAsm.Statement.tableRegions transformTables ++
        sc.regions T) (a.windowRows / 2 ^ k) ∧
    HeapReads Jb H ∧ HeapPre Sr σ T sc.tbs sc.off sc.lines H d ∧ HeapIgnores H (InRegions (transformWrites d a sc)) ∧
    (∀ p, Jb p → (d.dmem.get? p).isSome) ∧
    (∀ i < 8 * (a.windowRows * a.numNtts), ∀ b ∈ H d.dmem, ¬ InRange b.1 b.2 (off a.w i)) ∧
    (∀ b ∈ H d.dmem, ∀ p, InRange b.1 b.2 p → ¬ PoolMem pool wp T d.dmem p) ∧
    ∀ p, RtMem σ T sc.lines d.dmem p → j.Fresh p

/-- **`J` at `transform`'s call gives the sink's clauses**, for the window `w` of `2^b`, entered at the frame's
base with the runtime after the dispatches so far, the window's buffer and the table's handed out along the
fragment and off the scratches' lines, RDI at the result's slot `480(%rsp)`, the read-only data `CommitPre` names
with its bytes at the start (`RoKept`) and the sink's environment holding the builder's address (`envTab`); and the
window's buffer off the job's `Fresh`, as `TransformSpec` asks. -/
def SinkReady (rt : Runtime) (Sr Ss : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (m0 : MachineData) (msg : List K) (j : SinkJob) (Jb : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat))
    (J : JRel) : Prop :=
  ∀ b w buf ev tb σ lines (d : MachineData), b ≤ 1 → 0 < w → w ≤ 2 ^ b → rspOf d = Fragment.fragBase m0 →
    reg d .rdi = frameAt m0 480 → RoKept m0 d → BytesAt d.dmem (envTab m0).1 (envTab m0).2 →
    DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d →
    FreshK σ0 σ m0 (buf, 8 * winWords m0 b) d → OffLines T lines (buf, 8 * winWords m0 b) →
    (∀ r ∈ tableBlocks m0 ev tb, 0 < r.2 → FreshK σ0 σ m0 r d ∧ OffLines T lines r) →
    J (otherBlocks m0 (buf, 8 * winWords m0 b) ev tb) (2 ^ b - w) σ lines d →
    SinkClauses rt Sr Ss σ T pool wp cell { sc with lines := lines } m0 (keepArgs m0 msg b w buf) j Jb H ev tb d ∧
      ∀ p, InRange buf (8 * winWords m0 b) p → ¬ j.Fresh p

end

section
variable [Kraken.Labels]

/-- **A byte the sink may take** besides the builder's slot and the runtime's: of the memory the runtime could
change at the start (the scratches then holding `lines`), or of a block live at `σ` that was not then, in neither
case a byte of the other blocks `os` (`otherBlocks`: the window's buffer, the table's). -/
def NewB (σ0 σ : RtState) (T : Nat) (lines : Nat → BitVec 64 × Nat) (m0 : MachineData)
    (os : List (BitVec 64 × Nat)) (a : BitVec 64) : Prop :=
  (RtMem σ0 T lines m0.dmem a ∧ ¬ InRegions os a) ∨ ∃ c ∈ σ.live, c ∉ σ0.live ∧ c ∉ os ∧ InRange c.1 c.2 a

/-- **What the sink's calls change** of the memory at `transform`'s call: the builder's slot, the runtime's
memory, what was unmapped, what the sink may take (`NewB`), none of the other blocks', the window's buffer, and
the workers' scratch cells (the claims' `Free`: the pool's trampoline borrows them around each claim).
The sink's `Same` renames the blocks its calls allocate: `sinkRun`'s model places them where it likes, and the
fragment's model places them in the window's buffer, which `transform` writes anyway; the real blocks stay
inside a block the job allocates and keeps live (in its heap `H`, `TransformPost`). -/
def SinkFoot (σ0 : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (msg : List K) (j : SinkJob)
    (J : JRel) : Prop :=
  ∀ b w buf ev tb σ lines (d : MachineData) bs dd, b ≤ 1 → 0 < w → w ≤ 2 ^ b →
    J (otherBlocks m0 (buf, 8 * winWords m0 b) ev tb) (2 ^ b - w) σ lines d →
    Blocks (keepArgs m0 msg b w buf).firstRow (keepArgs m0 msg b w buf).windowRows
      ((keepArgs m0 msg b w buf).blockLog T) bs →
    j.Same dd (sinkRun j.eff (codeLogOf m0) (proveCommitLoc.rate m0) (rwOf m0)
      ((keepArgs m0 msg b w buf).blockLog T) (keepArgs m0 msg b w buf).lane bs d.dmem) →
    SameOutside d.dmem dd (fun p => InRange (frameAt m0 1344) 328 p ∨ σ.own p ∨ (d.dmem.get? p).isNone ∨
      NewB σ0 σ T sc.lines m0 (otherBlocks m0 (buf, 8 * winWords m0 b) ev tb) p ∨
      InRange buf (8 * winWords m0 b) p ∨ ∃ i < T, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes p)

/-- **`J` one window on**: after `transform`'s call on the window `w` from the frame's base (`d`, the runtime
after the dispatches since the start, the window's buffer handed out along the fragment and off the scratches'
lines), its blocks `bs` handed to the sink and the dispatch's return (mapped memory kept), the job's heap `H` in
place there (`JobHeap` at the workers' new lines, `TransformPost`: the blocks the sink's calls allocated and keep
are live and no scratch line). The Merkle builder's flags' block, one of `H`'s, is apart from the window's
buffer: both are live at `σ'`, of different sizes (`G0 < 8 · winWords`), so distinct entries of `σ'.live`, which
`LiveDisjoint` keeps apart. -/
def SinkStep (rt : Runtime) (Sr : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (m0 : MachineData) (msg : List K) (j : SinkJob) (H : DataMem → List (BitVec 64 × Nat)) (J : JRel) : Prop :=
  ∀ b w buf ev tb σ σ' lines lines' (d d' : MachineData) bs dd, b ≤ 1 → 0 < w → w ≤ 2 ^ b →
    rspOf d = Fragment.fragBase m0 → DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d →
    FreshK σ0 σ m0 (buf, 8 * winWords m0 b) d → OffLines T lines (buf, 8 * winWords m0 b) →
    J (otherBlocks m0 (buf, 8 * winWords m0 b) ev tb) (2 ^ b - w) σ lines d →
    Blocks (keepArgs m0 msg b w buf).firstRow (keepArgs m0 msg b w buf).windowRows
      ((keepArgs m0 msg b w buf).blockLog T) bs →
    j.Same dd (sinkRun j.eff (codeLogOf m0) (proveCommitLoc.rate m0) (rwOf m0)
      ((keepArgs m0 msg b w buf).blockLog T) (keepArgs m0 msg b w buf).lane bs d.dmem) →
    DispatchRt rt σ σ' pool wp cell T { sc with lines := lines } [] lines' d d' →
    SameOutside dd d'.dmem (fun p ↦ (DispatchMem Sr σ pool wp T { sc with lines := lines } d p ∧
      ¬ NewLive σ σ' T lines lines' p) ∨ InRange (frameAt m0 480) 48 p ∨
      InRange buf (8 * winWords m0 b) p ∨ InRange (frameAt m0 240) 32 p ∨
      InRange (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 p) →
    Kept d.dmem d'.dmem → JobHeap σ' T sc.tbs sc.off lines' H d'.dmem →
    J (otherBlocks m0 (buf, 8 * winWords m0 b) ev tb) (2 ^ b - w + 1) σ' lines' d'

end

/-! ## The bytes at the call: protected or handed out -/

section
variable [Kraken.Labels]

omit [Kraken.Labels] in
/-- A byte of a block handed out along the fragment was the runtime's or not data memory at the start. -/
theorem FreshK.byte {σ0 σ : RtState} {m0 d : MachineData} {r : BitVec 64 × Nat} (hf : FreshK σ0 σ m0 r d)
    {p : BitVec 64} (hp : InRange r.1 r.2 p) : σ0.own p ∨ Unm m0 p := by
  obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hf.2.2.2.1 hp
  exact hf.2.2.2.2 i hi

omit [Kraken.Labels] in
theorem not_new_of {σ0 : RtState} {m0 : MachineData} {p : BitVec 64} (ho : ¬ σ0.own p)
    (hm : (m0.dmem.get? p).isSome) (hn : σ0.own p ∨ Unm m0 p) : False := by
  rcases hn with h | hu
  · exact ho h
  · unfold Unm at hu
    rw [Option.isNone_iff_eq_none.mp hu] at hm
    cases hm

omit [Kraken.Labels] in
/-- A protected byte is in no block handed out along the fragment. -/
theorem Prot.not_fresh {σ0 σ : RtState} {T : Nat} {sc : Scratches} {m0 d : MachineData} {p : BitVec 64}
    (h : Prot σ0 T sc m0 p) {r : BitVec 64 × Nat} (hf : FreshK σ0 σ m0 r d) (hp : InRange r.1 r.2 p) : False :=
  not_new_of h.1 h.2.1 (hf.byte hp)

/-- A protected byte is none of the runtime's after the dispatches since the start. -/
theorem Prot.not_own {rt : Runtime} {σ0 σ : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
    {lines : Nat → BitVec 64 × Nat} {m0 d : MachineData} (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d)
    {p : BitVec 64} (h : Prot σ0 T sc m0 p) : ¬ σ.own p := fun ho => by
  rcases hrt.2.2.2.2.2.2 p ho with h1 | h1 | h1
  · exact h.1 h1
  · exact not_new_of h.1 h.2.1 (.inr h1)
  · exact h.2.2 (blocks_regions h1)

/-- A protected byte is in no worker's scratch after the dispatches since the start. -/
theorem Prot.not_scratch {rt : Runtime} {σ0 σ : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
    {lines : Nat → BitVec 64 × Nat} {m0 d : MachineData} (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d)
    {p : BitVec 64} (h : Prot σ0 T sc m0 p) : ¬ InRegions ({ sc with lines := lines }.regions T) p := by
  rintro ⟨r, hr, hin⟩
  obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact h.2.2 ⟨_, List.mem_flatMap.mpr ⟨i, hi, List.mem_cons_self⟩, hin⟩
  · rw [List.mem_singleton.mp hr] at hin
    rcases hrt.2.2.2.2.1 i (List.mem_range.mp hi) p hin with (h1 | h1 | ⟨j, hj, h1⟩) | ⟨r, hr, -⟩
    · exact h.1 h1
    · exact not_new_of h.1 h.2.1 (.inr h1)
    · exact h.2.2 ⟨_, List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj,
        List.mem_cons_of_mem _ List.mem_cons_self⟩, h1⟩
    · exact absurd hr List.not_mem_nil

omit [Kraken.Labels] in
theorem apart_symm {a b : BitVec 64} {n k : Nat} (h : Apart a n b k) : Apart b k a n := by
  unfold Apart at *
  omega

omit [Kraken.Labels] in
/-- Bytes from a byte list are data memory. -/
theorem mapped_of_bytes {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) :
    Mapped d a bs.length := fun i hi => by rw [h i hi]; rfl

omit [Kraken.Labels] in
/-- Words in memory that agrees on their bytes. -/
theorem wordOf_agree {d d' : DataMem} {a : BitVec 64} {n : Nat}
    (h : ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : wordOf d' a n = wordOf d a n := by
  unfold wordOf
  congr 1
  exact List.map_congr_left fun i hi => by rw [h i (List.mem_range.mp hi)]

omit [Kraken.Labels] in
/-- A sum of numbers each at most `c`. -/
theorem sum_le_mul {c : Nat} : ∀ {l : List Nat}, (∀ x ∈ l, x ≤ c) → l.sum ≤ l.length * c
  | [], _ => Nat.zero_le _
  | x :: l, h => by
    rw [List.sum_cons, List.length_cons, Nat.succ_mul]
    have := sum_le_mul fun y hy => h y (List.mem_cons_of_mem _ hy)
    have := h x List.mem_cons_self
    omega

omit [Kraken.Labels] in
/-- The evaluations of `standard(N)`: at most `N` a row. -/
theorem evals_le (N : Nat) : (nttEvals N).length ≤ N * N := by
  unfold nttEvals
  rw [List.length_flatMap]
  have := sum_le_mul (c := N) (l := (List.range N).map fun i => (evalRow N i).length) fun x hx => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    simp [evalRow]
  simpa using this

omit [Kraken.Labels] in
/-- The evaluations of `standard(N)`, `N ≥ 1`, are some. -/
theorem evals_pos {N : Nat} (hN : 0 < N) : 0 < (nttEvals N).length := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  unfold nttEvals
  rw [List.range_succ_eq_map, List.flatMap_cons, List.length_append]
  simp [evalRow]

end

section
variable [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData}

/-- A frame byte is protected. -/
theorem prot_frame (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {p : BitVec 64}
    (hp : Fragment.InFrag m0 2888 p) : Prot σ0 T sc m0 p :=
  ⟨(h.2.2.1.byte hp).1, h.2.2.1.isSome h.2.2.2.1.1 hS hp, (h.2.2.1.byte hp).2⟩

/-- A byte of one of `CommitPre`'s regions, mapped at the start, is protected. -/
theorem prot_rs (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {r : BitVec 64 × Nat}
    (hr : r ∈ rsK sc m0 msg) (hmap : Mapped m0.dmem r.1 r.2) {p : BitVec 64} (hp : InRange r.1 r.2 p) :
    Prot σ0 T sc m0 p := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨hreg, -⟩, -, -, -, hsp, -⟩ := h
  obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange (hreg r hr).1.1 hp
  exact ⟨(hreg r hr).2.1 i hi, hmap i hi, fun hs => hsp _ hs ⟨r, List.mem_append_left _ hr, hp⟩⟩

/-- `GLOBAL_PANIC_COUNT`'s bytes are protected. -/
theorem prot_panic (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {p : BitVec 64}
    (hp : InRange ProverAsm.Statement.TranscriptTier.panicCountAddr 8 p) : Prot σ0 T sc m0 p := by
  obtain ⟨-, -, -, -, hPR, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hPF, hRO, -⟩ := h
  obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hPF.1.1 hp
  exact ⟨((hRO _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))).2 i hi).1,
    (ProverX64V3Clmul.Runtime.PoolAt.noPanic hPR.2.1.pool).1 i hi,
    fun ⟨r, hr, hin⟩ => hPF.2 _ ⟨_, List.mem_singleton_self _, hp⟩ ⟨r, List.mem_append_right _ hr, hin⟩⟩

/-- A byte of a callee's stack (entered at the frame's base with `Sr + 8 ≤ S` bytes) is none of the runtime's at the
start and data memory then. -/
theorem callee_old (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSr : Sr + 8 ≤ S)
    {d : MachineData} (hd : rspOf d = Fragment.fragBase m0) {p : BitVec 64} (hs : scratchRet d Sr p) :
    ¬ σ0.own p ∧ (m0.dmem.get? p).isSome := by
  have hstk : StackOk m0 S := h.2.2.2.1.1
  have hS0 := hstk.1
  have hsub := Fragment.sub_toNat hS0
  have h0 := Fragment.callee_scratchRet hstk hSr hd hs
  refine ⟨h.2.2.2.1.2.2.2.1 p h0, ?_⟩
  unfold scratchRet at h0
  rw [inRange_iff (by rw [hsub]; have := hstk.2.1; omega), hsub] at h0
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 S) (a := p) (n := S + 8)
    (by rw [hsub]; omega) (by rw [hsub]; omega)
  exact hstk.2.2 i hi

/-- **A block handed out along the fragment is off a callee's stack.** -/
theorem offStack_fresh (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSr : Sr + 8 ≤ S)
    {d d' : MachineData} (hd : rspOf d = Fragment.fragBase m0) {σ : RtState} {r : BitVec 64 × Nat}
    (hf : FreshK σ0 σ m0 r d') (hn : 0 < r.2) : OffStack d Sr r.1 r.2 := by
  have hstk : StackOk m0 S := h.2.2.2.1.1
  have hS0 := hstk.1
  have hl := (rspOf m0).isLt
  have hb := Fragment.fragBase_toNat (m := m0) (by omega)
  have hsub' : (rspOf d - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - 8 - Sr := by
    rw [hd, Fragment.sub_toNat (by rw [hb]; omega), hb]
  refine ⟨hf.2.2.2.1, Fragment.apart_of_disjoint hn (by omega) hf.2.2.2.1
    (by unfold NoWrap; rw [hsub']; omega) fun p hp hs => ?_⟩
  have := callee_old h hSr hd hs
  exact not_new_of this.1 this.2 (hf.byte hp)

/-- Two frame slots that do not overlap are apart. -/
theorem apart_slots (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {o n o' n' : Nat}
    (hn : 0 < n) (hn' : 0 < n') (hon : o + n ≤ 2888) (ho'n' : o' + n' ≤ 2888) (hap : o + n ≤ o' ∨ o' + n' ≤ o) :
    Apart (frameAt m0 o) n (frameAt m0 o') n' := by
  have hnw : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.2.2.1.2.1
  unfold Apart
  rw [show (frameAt m0 o).toNat = (rspOf m0).toNat + o from toNat_add_ofNat _ _ (by omega),
    show (frameAt m0 o').toNat = (rspOf m0).toNat + o' from toNat_add_ofNat _ _ (by omega)]
  omega

/-- A frame slot does not wrap. -/
theorem noWrap_slot (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {o n : Nat}
    (hn : 0 < n) (hon : o + n ≤ 2888) : NoWrap (frameAt m0 o) n := by
  have hnw : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.2.2.1.2.1
  unfold NoWrap
  rw [show (frameAt m0 o).toNat = (rspOf m0).toNat + o from toNat_add_ofNat _ _ (by omega)]
  omega

/-- The frame slot `o` of `n` bytes is in `proveCommitLoc`'s frame slot `o'` of `n'`. -/
theorem slot_loc (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {o n o' n' : Nat}
    (hm : (o', n') ∈ [(0, 8), (80, 8), (96, 8), (104, 8), (112, 8), (120, 8), (144, 8), (160, 8), (192, 8),
      (240, 40), (296, 8), (320, 72), (480, 328), (1264, 40), (1344, 328), (1712, 48)])
    (h1 : o' ≤ o) (h2 : o + n ≤ o' + n') (h3 : o' + n' ≤ 2888) (hn : 0 < n) {p : BitVec 64}
    (hp : InRange (frameAt m0 o) n p) : InRegions (proveCommitLoc.frame m0) p := by
  have hnw : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.2.2.1.2.1
  refine ⟨(frameAt m0 o', n'), List.mem_map.mpr ⟨(o', n'), hm, rfl⟩, ?_⟩
  have e1 : (frameAt m0 o).toNat = (rspOf m0).toNat + o := toNat_add_ofNat _ _ (by omega)
  have e2 : (frameAt m0 o').toNat = (rspOf m0).toNat + o' := toNat_add_ofNat _ _ (by omega)
  rw [inRange_iff (by rw [e1]; omega), e1] at hp
  show InRange (frameAt m0 o') n' p
  rw [inRange_iff (by rw [e2]; omega), e2]
  omega

end

/-! ## The regions of `transform`'s call -/

section
variable [Kraken.Labels]

/-- `TransformPre`'s regions after the tables: those of the dispatches `transform` inlines and `SCRATCH`'s
`tls_index`. -/
def inlR (sc : Scratches) : List (BitVec 64 × Nat) :=
  inlineDispatchRegions sc transformVtables ++ ProverAsm.Statement.tlsIndexRegions [addrOf scratchTlsIndexLabel]

/-- The regions of `transform`'s call at the window over `buf` of `n` bytes, the table's buffers at `ev`, `tb`: the
stack argument's word (the frame's slot `0`, the sink's vtable) first. -/
abbrev callRegions (sc : Scratches) (m0 : MachineData) (msg : List K) (buf : BitVec 64) (n : Nat) (ev tb : BitVec 64) :
    List (BitVec 64 × Nat) :=
  (frameAt m0 0, 8) :: ([(frameAt m0 480, 48), (frameAt m0 320, windowBytes), (buf, n), (frameAt m0 240, 32),
    (proveCommitLoc.msg m0, 8 * msg.length)] ++ nttRegions (frameAt m0 1712) ev tb (codeLogOf m0) ++
    ProverAsm.Statement.tableRegions transformTables ++ inlR sc)

/-- A region `Regions` takes at `d` (`Sr` bytes of stack, the runtime at `σ`). -/
def RegItem (σ : RtState) (Sr : Nat) (d : MachineData) (r : BitVec 64 × Nat) : Prop :=
  OffStack d Sr r.1 r.2 ∧ (∀ i < r.2, ¬ σ.own (off r.1 i)) ∧ GotApart r.1 r.2

/-- A region of protected bytes: a frame slot or one of the start's regions. -/
def RegP (σ0 σ : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (msg : List K) (Sr : Nat) (d : MachineData)
    (r : BitVec 64 × Nat) : Prop :=
  RegItem σ Sr d r ∧ 0 < r.2 ∧
    ∀ p, InRange r.1 r.2 p → Prot σ0 T sc m0 p ∧ InRegions (rsK sc m0 msg ++ proveCommitLoc.frame m0) p

/-- A block handed out along the fragment, off the scratches' lines. -/
def RegF (σ0 σ : RtState) (T : Nat) (lines : Nat → BitVec 64 × Nat) (m0 : MachineData) (Sr : Nat) (d : MachineData)
    (r : BitVec 64 × Nat) : Prop :=
  RegItem σ Sr d r ∧ 0 < r.2 ∧ FreshK σ0 σ m0 r d ∧ OffLines T lines r

theorem apart_PF {σ0 σ : RtState} {T : Nat} {sc : Scratches} {lines : Nat → BitVec 64 × Nat} {m0 : MachineData}
    {msg : List K} {Sr : Nat} {d : MachineData} {r r' : BitVec 64 × Nat} (hp : RegP σ0 σ T sc m0 msg Sr d r)
    (hf : RegF σ0 σ T lines m0 Sr d r') : Apart r.1 r.2 r'.1 r'.2 :=
  Fragment.apart_of_disjoint hp.2.1 hf.2.1 hp.1.1.1 hf.1.1.1 fun p h1 h2 => (hp.2.2 p h1).1.not_fresh hf.2.2.1 h2

theorem apart_FP {σ0 σ : RtState} {T : Nat} {sc : Scratches} {lines : Nat → BitVec 64 × Nat} {m0 : MachineData}
    {msg : List K} {Sr : Nat} {d : MachineData} {r r' : BitVec 64 × Nat} (hf : RegF σ0 σ T lines m0 Sr d r)
    (hp : RegP σ0 σ T sc m0 msg Sr d r') : Apart r.1 r.2 r'.1 r'.2 :=
  apart_symm (apart_PF hp hf)

end

section
variable [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData}

/-- The frame list `proveCommitLoc` names, as offsets. -/
abbrev frameOffs : List (Nat × Nat) :=
  [(0, 8), (80, 8), (96, 8), (104, 8), (112, 8), (120, 8), (144, 8), (160, 8), (192, 8), (240, 40), (296, 8),
    (320, 72), (480, 328), (1264, 40), (1344, 328), (1712, 48)]

/-- **A frame slot at the call**, in `proveCommitLoc`'s frame slot `o'` of `n'`. -/
theorem regP_slot (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSr : Sr + 8 ≤ S)
    {σ : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData}
    (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d) (hd : rspOf d = Fragment.fragBase m0)
    {o n o' n' : Nat} (hm : (o', n') ∈ frameOffs) (h1 : o' ≤ o) (h2 : o + n ≤ o' + n') (h3 : o' + n' ≤ 2888)
    (hn : 0 < n) : RegP σ0 σ T sc m0 msg Sr d (frameAt m0 o, n) := by
  have hF := h.2.2.1
  have hstk : StackOk m0 S := h.2.2.2.1.1
  have hon : o + n ≤ 2888 := by omega
  have hoff := hF.offStack hstk hSr hd hn hon
  have hP : ∀ p, InRange (frameAt m0 o) n p →
      Prot σ0 T sc m0 p ∧ InRegions (rsK sc m0 msg ++ proveCommitLoc.frame m0) p := fun p hp => by
    obtain ⟨q, hq, hq'⟩ := slot_loc h hm h1 h2 h3 hn hp
    exact ⟨prot_frame h (by omega) (hF.inFrag_slot hon hp), ⟨q, List.mem_append_right _ hq, hq'⟩⟩
  have hnw := hoff.1
  unfold NoWrap at hnw
  exact ⟨⟨hoff, fun i hi => (hP _ (inRange_add _ hi)).1.not_own hrt,
    GotApart.sub hF.gotApart fun x hx => hF.inFrag_slot hon hx⟩, hn, hP⟩

/-- **One of the start's regions at the call**, mapped at the start. -/
theorem regP_rs (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSr : Sr + 8 ≤ S)
    {σ : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData}
    (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d) (hd : rspOf d = Fragment.fragBase m0)
    {r : BitVec 64 × Nat} (hr : r ∈ rsK sc m0 msg) (hmap : Mapped m0.dmem r.1 r.2) (hn : 0 < r.2) :
    RegP σ0 σ T sc m0 msg Sr d r := by
  obtain ⟨hos, -, hgot⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 r hr
  have hP : ∀ p, InRange r.1 r.2 p → Prot σ0 T sc m0 p ∧ InRegions (rsK sc m0 msg ++ proveCommitLoc.frame m0) p :=
    fun p hp => ⟨prot_rs h hr hmap hp, ⟨r, List.mem_append_left _ hr, hp⟩⟩
  have hnw := hos.1
  unfold NoWrap at hnw
  exact ⟨⟨hos.callee h.2.2.2.1.1 hSr hd, fun i hi => (hP _ (inRange_add _ hi)).1.not_own hrt, hgot⟩,
    hn, hP⟩

/-- **A block handed out along the fragment at the call**, off the scratches' lines. -/
theorem regF_fresh (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSr : Sr + 8 ≤ S)
    {σ : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData}
    (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d) (hd : rspOf d = Fragment.fragBase m0)
    {r : BitVec 64 × Nat} (hf : FreshK σ0 σ m0 r d) (hl : OffLines T lines r) (hn : 0 < r.2) :
    RegF σ0 σ T lines m0 Sr d r :=
  ⟨⟨offStack_fresh h hSr hd hf hn, fun i hi => hrt.1.2.1.1 r hf.1 i hi, hrt.1.2.2.2.1 r hf.1⟩, hn, hf, hl⟩

/-- A frame slot and one of the start's regions are apart. -/
theorem apart_slot_rs (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {o n o' n' : Nat}
    (hm : (o', n') ∈ frameOffs) (h1 : o' ≤ o) (h2 : o + n ≤ o' + n') (h3 : o' + n' ≤ 2888) (hn : 0 < n)
    {r : BitVec 64 × Nat} (hr : r ∈ rsK sc m0 msg) (hrn : 0 < r.2) :
    Apart (frameAt m0 o, n).1 (frameAt m0 o, n).2 r.1 r.2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨hreg, -⟩, -, -, hap, -⟩ := id h
  exact Fragment.apart_of_disjoint hn hrn (noWrap_slot h hn (by omega)) (hreg r hr).1.1 fun p h1' h2' =>
    hap p (slot_loc h hm h1 h2 h3 hn h1') ⟨r, hr, h2'⟩

omit [Kraken.Labels] in
/-- The message and `transform`'s tables are among `CommitPre`'s regions, in order. -/
theorem start_sub (m0 : MachineData) (msg : List K) [Kraken.Labels] :
    ((proveCommitLoc.msg m0, 8 * msg.length) :: ProverAsm.Statement.tableRegions transformTables).Sublist
      (rsK sc m0 msg) := by
  simp only [rsK, ProverAsm.Statement.tableRegions, commitTables, List.map_append, List.append_assoc,
    List.cons_append]
  exact .cons_cons _ (((List.sublist_append_left _ _).trans (List.sublist_append_right _ _)).trans
    (List.sublist_append_right _ _))

/-- The message and `transform`'s tables are pairwise apart. -/
theorem start_pairwise (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) :
    ((proveCommitLoc.msg m0, 8 * msg.length) :: ProverAsm.Statement.tableRegions transformTables).Pairwise
      fun r r' => Apart r.1 r.2 r'.1 r'.2 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.sublist (start_sub m0 msg)

/-- `transform`'s tables each have some bytes. -/
theorem transformTables_pos : ∀ r ∈ ProverAsm.Statement.tableRegions transformTables, 0 < r.2 := by
  intro r hr
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
  have : transformTables.all (fun t => 0 < t.2.length) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp this t ht)

/-- A table of `transform`'s at the call. -/
theorem regP_table (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSr : Sr + 8 ≤ S)
    {σ : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData}
    (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d) (hd : rspOf d = Fragment.fragBase m0)
    {r : BitVec 64 × Nat} (hr : r ∈ ProverAsm.Statement.tableRegions transformTables) :
    RegP σ0 σ T sc m0 msg Sr d r := by
  refine regP_rs h hSr hrt hd ((start_sub m0 msg).subset (List.mem_cons_of_mem _ hr)) ?_ (transformTables_pos r hr)
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
  exact mapped_of_bytes (h.2.2.2.2.2.2.1 t (List.mem_append_left _ (List.mem_append_right _ ht))).1.1

/-- The message at the call. -/
theorem regP_msg (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSr : Sr + 8 ≤ S)
    {σ : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData}
    (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d) (hd : rspOf d = Fragment.fragBase m0) :
    RegP σ0 σ T sc m0 msg Sr d (proveCommitLoc.msg m0, 8 * msg.length) := by
  obtain ⟨nl, hmsg, h1, -⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hks := h.2.2.2.2.2.2.2.2.2.2.1
  refine regP_rs h hSr hrt hd ((start_sub m0 msg).subset List.mem_cons_self) ?_ ?_
  · have := mapped_of_bytes hks.2
    rwa [ProverAsm.Contract.Commit.length_flatMap_toBytes] at this
  · show 0 < 8 * msg.length
    rw [hmsg]
    exact Nat.mul_pos (by decide) (Nat.mul_pos h1 (Nat.two_pow_pos _))

omit [Kraken.Labels] in
/-- The table's two buffers, live at `σ` with `N ≤ 63`, are apart: their sizes differ. -/
theorem apart_ev_tb {σ : RtState} {d : DataMem} (hla : LiveApart σ d) {N : Nat} {ev tb : BitVec 64}
    (he : (ev, 8 * (nttEvals N).length) ∈ σ.live) (ht : (tb, tableBytes * N) ∈ σ.live) (hN : 0 < N)
    (h63 : N ≤ 63) : Apart ev (8 * (nttEvals N).length) tb (tableBytes * N) :=
  pairwise_of_mem (fun _ _ h => apart_symm h) hla.2.1 he ht fun e => by
    have h2 := congrArg Prod.snd e
    have := evals_le N
    have : N * N ≤ 63 * N := Nat.mul_le_mul_right _ h63
    simp only at h2
    rw [show tableBytes = 6144 from rfl] at h2
    omega

/-- `CommitPre`'s clause: what the dispatches `transform` inlines need. -/
theorem commit_inline (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) :
    InlineDispatchPre S σ0 T pool wp sc transformVtables m0 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- **A frame slot holds no byte of the dispatcher's `IN_TASK`**: the frame is apart from `CommitPre`'s
regions. -/
theorem slot_not_inTask (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {o n : Nat}
    (hm : (o, n) ∈ frameOffs) (h3 : o + n ≤ 2888) (hn : 0 < n) {p : BitVec 64} (hp : InRange (frameAt m0 o) n p)
    (hi : InRange (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 p) : False := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hap, -⟩ := id h
  exact hap p (slot_loc h hm (Nat.le_refl _) (Nat.le_refl _) h3 hn hp)
    ⟨(sc.tbs 0 + addrOf inTaskDtpoffLabel, 1), inK_mem (r := (sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)) (m0 := m0)
      (msg := msg) (by simp [inK]), hi⟩

/-- **The dispatcher's `IN_TASK` byte is protected**: one of `CommitPre`'s regions, mapped at the start. -/
theorem prot_inTask (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {p : BitVec 64}
    (hp : InRange (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 p) : Prot σ0 T sc m0 p :=
  prot_rs h (r := (sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)) (inK_mem (by simp [inK])) (commit_inline h).2.2.2.2.1 hp

/-- `CommitPre`'s clause: `SCRATCH`'s `tls_index`. -/
theorem commit_scratchTls (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) :
    ProverAsm.Statement.TlsIndexAt m0.dmem (addrOf scratchTlsIndexLabel) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- `CommitPre`'s clause: `SCRATCH`'s `@DTPOFF`. -/
theorem commit_scratchDtpoff (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) :
    ScratchDtpoff sc.off :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- `CommitPre`'s clause: `__cxa_thread_atexit_impl` linked. -/
theorem commit_cxa (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) : CxaThreadAtexitLinked :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- `CommitPre`'s clause: the stack off the live blocks. -/
theorem commit_stackOffLive (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) :
    StackOffLive σ0 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- `CommitPre`'s last clause: no byte of the hole is data memory. -/
theorem commit_holeUnmapped (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) :
    HoleUnmapped m0.dmem :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

omit [Kraken.Labels] in
/-- `CommitPre`'s regions, split before the vtables: the message, the result's fields and the tables, then the
vtables, the round constants, `IN_TASK`'s byte and the `tls_index`. -/
theorem rsK_split (sc : Scratches) (m0 : MachineData) (msg : List K) [Kraken.Labels] :
    rsK sc m0 msg = ((proveCommitLoc.msg m0, 8 * msg.length) :: proveCommitLoc.results m0 ++
      ProverAsm.Statement.tableRegions commitTables) ++
      (ProverAsm.Statement.vtableRegions (ProverAsm.Statement.dispatchVtables (commitVtables ++ transformVtables)) ++
        [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize),
          claimOnceSlot] ++ inK sc) := by
  simp only [rsK, rsK0, inK, List.append_assoc, List.cons_append]

omit [Kraken.Labels] in
/-- `transform`'s vtables' regions are among `CommitPre`'s, after `commit_keeping`'s. -/
theorem vt_transform_sub [Kraken.Labels] :
    (ProverAsm.Statement.vtableRegions (ProverAsm.Statement.dispatchVtables transformVtables)).Sublist
      (ProverAsm.Statement.vtableRegions
        (ProverAsm.Statement.dispatchVtables (commitVtables ++ transformVtables))) := by
  simp only [ProverAsm.Statement.vtableRegions, ProverAsm.Statement.dispatchVtables, List.map_append]
  exact List.sublist_append_right _ _

omit [Kraken.Labels] in
/-- The regions the inlined dispatches read, reordered as they are in `CommitPre`'s regions. -/
theorem inline_perm (sc : Scratches) [Kraken.Labels] :
    (ProverAsm.Statement.vtableRegions (ProverAsm.Statement.dispatchVtables transformVtables) ++ inK sc).Perm
      (inlR sc) := by
  simp only [inK, inlR, inlineDispatchRegions, ProverAsm.Statement.tlsIndexRegions, List.map_cons, List.map_nil,
    List.append_assoc, List.cons_append]
  exact List.perm_middle

omit [Kraken.Labels] in
/-- The regions the inlined dispatches read are among `CommitPre`'s. -/
theorem inline_rsK [Kraken.Labels] {sc : Scratches} {m0 : MachineData} {msg : List K} {r : BitVec 64 × Nat}
    (hr : r ∈ inlR sc) : r ∈ rsK sc m0 msg := by
  rcases List.mem_append.mp ((inline_perm sc).mem_iff.mpr hr) with hr | hr
  · exact rsK0_mem (roK_rs (List.mem_append_left _ (List.mem_append_right _ (vt_transform_sub.subset hr))))
  · exact inK_mem hr

/-- **The regions the inlined dispatches read are apart**, and apart from the message and `transform`'s tables. -/
theorem inline_apart (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) :
    (inlR sc).Pairwise (fun r r' => Apart r.1 r.2 r'.1 r'.2) ∧
      ∀ r ∈ (proveCommitLoc.msg m0, 8 * msg.length) :: ProverAsm.Statement.tableRegions transformTables,
        ∀ t ∈ inlR sc, Apart r.1 r.2 t.1 t.2 := by
  have hpw := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2
  change List.Pairwise _ (rsK sc m0 msg) at hpw
  rw [rsK_split] at hpw
  obtain ⟨-, hR, hLR⟩ := List.pairwise_append.mp hpw
  have hsub :
      (ProverAsm.Statement.vtableRegions (ProverAsm.Statement.dispatchVtables transformVtables) ++ inK sc).Sublist
      (ProverAsm.Statement.vtableRegions (ProverAsm.Statement.dispatchVtables (commitVtables ++ transformVtables)) ++
        [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize),
          claimOnceSlot] ++ inK sc) :=
    (vt_transform_sub.trans (List.sublist_append_left _ _)).append (List.Sublist.refl _)
  have hR' : ∀ t ∈ inlR sc, t ∈
      ProverAsm.Statement.vtableRegions (ProverAsm.Statement.dispatchVtables (commitVtables ++ transformVtables)) ++
        [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize),
          claimOnceSlot] ++ inK sc :=
    fun t ht => hsub.subset ((inline_perm sc).mem_iff.mpr ht)
  refine ⟨(hR.sublist hsub).perm (inline_perm sc) fun h => apart_symm h, fun r hr t ht => hLR r ?_ t (hR' t ht)⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · exact List.mem_append_left _ List.mem_cons_self
  · refine List.mem_append_right _ ?_
    unfold ProverAsm.Statement.tableRegions commitTables
    rw [List.map_append, List.map_append]
    exact List.mem_append_left _ (List.mem_append_right _ hr)

/-- **A region the inlined dispatches read** at the call: one of `CommitPre`'s, mapped at the start. -/
theorem regP_inline (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSr : Sr + 8 ≤ S)
    {σ : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData}
    (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d) (hd : rspOf d = Fragment.fragBase m0)
    {r : BitVec 64 × Nat} (hr : r ∈ inlR sc) :
    RegP σ0 σ T sc m0 msg Sr d r := by
  obtain ⟨hro, -, htls, -, hit⟩ := commit_inline h
  have hrs := inline_rsK (m0 := m0) (msg := msg) hr
  unfold inlR at hr
  rcases List.mem_append.mp hr with hr | hr
  swap
  · simp only [ProverAsm.Statement.tlsIndexRegions, List.map_cons, List.map_nil, List.mem_singleton] at hr
    subst hr
    exact regP_rs h hSr hrt hd hrs (commit_scratchTls h).1 (show 0 < 16 by decide)
  simp only [inlineDispatchRegions, List.mem_cons, List.mem_append] at hr
  rcases hr with (rfl | hr) | hr
  · exact regP_rs h hSr hrt hd hrs hit.1 Nat.one_pos
  · refine regP_rs h hSr hrt hd hrs (hro r (List.mem_append_left _ hr)).1 ?_
    simp only [ProverAsm.Statement.vtableRegions, ProverAsm.Statement.dispatchVtables, List.map_map,
      List.mem_map] at hr
    obtain ⟨v, -, rfl⟩ := hr
    exact Nat.succ_pos _
  · simp only [ProverAsm.Statement.tlsIndexRegions, List.map_cons, List.map_nil, List.mem_singleton] at hr
    subst hr
    exact regP_rs h hSr hrt hd hrs htls (show 0 < 16 by decide)

/-- **The regions of `transform`'s call** at the window over `buf` of `n` bytes, the table's buffers at `ev` and
`tb`, the runtime after the dispatches since the start, the bytes the inlined dispatches read among them:
`TransformPre`'s `Regions`, `ScratchPre`, `PanicFree`, `RodataSafe` and `SharedApart`. -/
theorem call_regions (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSr : Sr + 8 ≤ S)
    {σ : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData}
    (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d) (hk : Kept m0.dmem d.dmem)
    (hd : rspOf d = Fragment.fragBase m0)
    {buf : BitVec 64} {n : Nat} (hfb : FreshK σ0 σ m0 (buf, n) d) (hlb : OffLines T lines (buf, n)) (hn : 0 < n)
    {ev tb : BitVec 64}
    (hft : ∀ r ∈ [(ev, 8 * (nttEvals (codeLogOf m0)).length), (tb, tableBytes * codeLogOf m0)], 0 < r.2 →
      FreshK σ0 σ m0 r d ∧ OffLines T lines r ∧ Apart buf n r.1 r.2) :
    Regions σ d Sr (callRegions sc m0 msg buf n ev tb) ∧
      ScratchPre T { sc with lines := lines } (callRegions sc m0 msg buf n ev tb) ∧
      PanicFree Sr (callRegions sc m0 msg buf n ev tb ++ { sc with lines := lines }.regions T) d ∧
      ProverAsm.Statement.RodataSafe σ pool wp T d.dmem (ProverAsm.Statement.tableRegions transformTables ++
        [(ProverAsm.Statement.TranscriptTier.panicCountAddr, 8)] ++
        ProverAsm.Statement.tlsIndexRegions [addrOf scratchTlsIndexLabel]) ∧
      SharedApart σ Sr pool wp T cell { sc with lines := lines } (callRegions sc m0 msg buf n ev tb) d := by
  have h57 : codeLogOf m0 ≤ 57 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hρ1 : 1 ≤ proveCommitLoc.rate m0 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hPF, hRO, -⟩ := id h
  have hN : 0 < codeLogOf m0 := by unfold codeLogOf; omega
  have hstk : StackOk m0 S := h.2.2.2.1.1
  have hevp : 0 < 8 * (nttEvals (codeLogOf m0)).length := Nat.mul_pos (by decide) (evals_pos hN)
  have htbp : 0 < tableBytes * codeLogOf m0 := Nat.mul_pos (by decide) hN
  have hE := hft _ List.mem_cons_self hevp
  have hT := hft _ (List.mem_cons_of_mem _ List.mem_cons_self) htbp
  -- each region, protected or handed out
  have r480 : RegP σ0 σ T sc m0 msg Sr d (frameAt m0 480, 48) :=
    regP_slot (o' := 480) (n' := 328) h hSr hrt hd (by decide) (by decide) (by decide) (by decide) (by decide)
  have r320 : RegP σ0 σ T sc m0 msg Sr d (frameAt m0 320, windowBytes) :=
    regP_slot (o' := 320) (n' := 72) h hSr hrt hd (by decide) (by decide) (by decide) (by decide) (by decide)
  have r240 : RegP σ0 σ T sc m0 msg Sr d (frameAt m0 240, 32) :=
    regP_slot (o' := 240) (n' := 40) h hSr hrt hd (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1712 : RegP σ0 σ T sc m0 msg Sr d (frameAt m0 1712, nttBytes) :=
    regP_slot (o' := 1712) (n' := 48) h hSr hrt hd (by decide) (by decide) (by decide) (by decide) (by decide)
  have rM : RegP σ0 σ T sc m0 msg Sr d (proveCommitLoc.msg m0, 8 * msg.length) := regP_msg h hSr hrt hd
  have rB : RegF σ0 σ T lines m0 Sr d (buf, n) := regF_fresh h hSr hrt hd hfb hlb hn
  have rE : RegF σ0 σ T lines m0 Sr d (ev, 8 * (nttEvals (codeLogOf m0)).length) :=
    regF_fresh h hSr hrt hd hE.1 hE.2.1 hevp
  have rT : RegF σ0 σ T lines m0 Sr d (tb, tableBytes * codeLogOf m0) := regF_fresh h hSr hrt hd hT.1 hT.2.1 htbp
  have r0 : RegP σ0 σ T sc m0 msg Sr d (frameAt m0 0, 8) :=
    regP_slot (o' := 0) (n' := 8) h hSr hrt hd (by decide) (by decide) (by decide) (by decide) (by decide)
  have rTab : ∀ r ∈ ProverAsm.Statement.tableRegions transformTables, RegP σ0 σ T sc m0 msg Sr d r :=
    fun r hr => regP_table h hSr hrt hd hr
  have hcls : ∀ r ∈ callRegions sc m0 msg buf n ev tb,
      RegP σ0 σ T sc m0 msg Sr d r ∨ RegF σ0 σ T lines m0 Sr d r := by
    intro r hr
    simp only [callRegions, nttRegions, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc]
      at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hr | hr
    exacts [.inl r0, .inl r480, .inl r320, .inr rB, .inl r240, .inl rM, .inl r1712, .inr rE, .inr rT,
      .inl (rTab r hr), .inl (regP_inline h hSr hrt hd hr)]
  have hMrs : (proveCommitLoc.msg m0, 8 * msg.length) ∈ rsK sc m0 msg := (start_sub m0 msg).subset List.mem_cons_self
  have hTrs : ∀ t ∈ ProverAsm.Statement.tableRegions transformTables, t ∈ rsK sc m0 msg :=
    fun t ht => (start_sub m0 msg).subset (List.mem_cons_of_mem _ ht)
  have hsp := start_pairwise h
  rw [List.pairwise_cons] at hsp
  have hIA := inline_apart h
  refine ⟨⟨fun r hr => (hcls r hr).elim (·.1) (·.1), List.pairwise_cons.mpr ⟨?_, List.pairwise_append.mpr
    ⟨List.pairwise_append.mpr ⟨?_, hsp.2, ?_⟩, hIA.1, ?_⟩⟩⟩, ?_, ?_, ?_, ?_⟩
  · -- the stack argument's word, the frame's slot `0`
    intro r hr
    simp only [nttRegions, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hr
    have f0 : ∀ (o n : Nat), 0 < n → o + n ≤ 2888 → 8 ≤ o → Apart (frameAt m0 0) 8 (frameAt m0 o) n :=
      fun _ _ a b c => apart_slots h (by decide) a (by decide) b (.inl c)
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hr | hr
    exacts [f0 480 48 (by decide) (by decide) (by decide), f0 320 windowBytes (by decide) (by decide) (by decide),
      apart_PF r0 rB, f0 240 32 (by decide) (by decide) (by decide),
      apart_slot_rs (o' := 0) (n' := 8) h (by decide) (by decide) (by decide) (by decide) (by decide) hMrs rM.2.1,
      f0 1712 nttBytes (by decide) (by decide) (by decide), apart_PF r0 rE, apart_PF r0 rT,
      apart_slot_rs (o' := 0) (n' := 8) h (by decide) (by decide) (by decide) (by decide) (by decide)
        (hTrs r hr) (rTab r hr).2.1,
      apart_slot_rs (o' := 0) (n' := 8) h (by decide) (by decide) (by decide) (by decide) (by decide)
        (inline_rsK hr) (regP_inline (msg := msg) h hSr hrt hd hr).2.1]
  · -- the arguments' regions
    show List.Pairwise _ [(frameAt m0 480, 48), (frameAt m0 320, windowBytes), (buf, n), (frameAt m0 240, 32),
      (proveCommitLoc.msg m0, 8 * msg.length), (frameAt m0 1712, nttBytes), (ev, 8 * (nttEvals (codeLogOf m0)).length),
      (tb, tableBytes * codeLogOf m0)]
    have ff : ∀ {o n o' n' : Nat}, 0 < n → 0 < n' → o + n ≤ 2888 → o' + n' ≤ 2888 → o + n ≤ o' ∨ o' + n' ≤ o →
        Apart (frameAt m0 o, n).1 (frameAt m0 o, n).2 (frameAt m0 o', n').1 (frameAt m0 o', n').2 :=
      fun a b c e f => apart_slots h a b c e f
    refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil)))))))
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [ff (by decide) (by decide) (by decide) (by decide) (by decide), apart_PF r480 rB,
        ff (by decide) (by decide) (by decide) (by decide) (by decide),
        apart_slot_rs (o' := 480) (n' := 328) h (by decide) (by decide) (by decide) (by decide) (by decide) hMrs rM.2.1,
        ff (by decide) (by decide) (by decide) (by decide) (by decide), apart_PF r480 rE, apart_PF r480 rT]
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [apart_PF r320 rB, ff (by decide) (by decide) (by decide) (by decide) (by decide),
        apart_slot_rs (o' := 320) (n' := 72) h (by decide) (by decide) (by decide) (by decide) (by decide) hMrs rM.2.1,
        ff (by decide) (by decide) (by decide) (by decide) (by decide), apart_PF r320 rE, apart_PF r320 rT]
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      exacts [apart_FP rB r240, apart_FP rB rM, apart_FP rB r1712, hE.2.2, hT.2.2]
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      exacts [apart_slot_rs (o' := 240) (n' := 40) h (by decide) (by decide) (by decide) (by decide) (by decide) hMrs
          rM.2.1, ff (by decide) (by decide) (by decide) (by decide) (by decide), apart_PF r240 rE, apart_PF r240 rT]
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      exacts [apart_symm (apart_slot_rs (o' := 1712) (n' := 48) h (by decide) (by decide) (by decide) (by decide)
          (by decide) hMrs rM.2.1), apart_PF rM rE, apart_PF rM rT]
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      exacts [apart_PF r1712 rE, apart_PF r1712 rT]
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rw [hr]
      exact apart_ev_tb hrt.1.2.1 hE.1.1 hT.1.1 hN (by omega)
    · intro r hr
      exact absurd hr List.not_mem_nil
  · -- the arguments' regions and the tables
    intro r hr t ht
    simp only [nttRegions, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [apart_slot_rs (o' := 480) (n' := 328) h (by decide) (by decide) (by decide) (by decide) (by decide)
        (hTrs t ht) (rTab t ht).2.1,
      apart_slot_rs (o' := 320) (n' := 72) h (by decide) (by decide) (by decide) (by decide) (by decide)
        (hTrs t ht) (rTab t ht).2.1,
      apart_FP rB (rTab t ht),
      apart_slot_rs (o' := 240) (n' := 40) h (by decide) (by decide) (by decide) (by decide) (by decide)
        (hTrs t ht) (rTab t ht).2.1,
      hsp.1 t ht,
      apart_slot_rs (o' := 1712) (n' := 48) h (by decide) (by decide) (by decide) (by decide) (by decide)
        (hTrs t ht) (rTab t ht).2.1,
      apart_FP rE (rTab t ht), apart_FP rT (rTab t ht)]
  · -- the arguments' regions and the tables, and the regions the inlined dispatches read
    intro r hr t ht
    have hI : t ∈ rsK sc m0 msg := inline_rsK ht
    have rI := regP_inline (msg := msg) h hSr hrt hd ht
    simp only [nttRegions, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hr
    exacts [apart_slot_rs (o' := 480) (n' := 328) h (by decide) (by decide) (by decide) (by decide) (by decide)
        hI rI.2.1,
      apart_slot_rs (o' := 320) (n' := 72) h (by decide) (by decide) (by decide) (by decide) (by decide) hI rI.2.1,
      apart_FP rB rI,
      apart_slot_rs (o' := 240) (n' := 40) h (by decide) (by decide) (by decide) (by decide) (by decide) hI rI.2.1,
      hIA.2 _ List.mem_cons_self t ht,
      apart_slot_rs (o' := 1712) (n' := 48) h (by decide) (by decide) (by decide) (by decide) (by decide) hI rI.2.1,
      apart_FP rE rI, apart_FP rT rI, hIA.2 r (List.mem_cons_of_mem _ hr) t ht]
  · -- the scratches
    rintro p hs ⟨r, hr, hin⟩
    rcases hcls r hr with hP | hF
    · exact (hP.2.2 p hin).1.not_scratch hrt hs
    · obtain ⟨q, hq, hq'⟩ := hs
      obtain ⟨i, hi, hq⟩ := List.mem_flatMap.mp hq
      rcases List.mem_cons.mp hq with rfl | hq
      · have htls := h.2.2.2.2.1.2.2.2.1 i (List.mem_range.mp hi)
        exact not_new_of (htls.2.2.2 p hq').1 (mapped_at htls.1.2.2.2.2.2.2.2.2.1 hq') (hF.2.2.1.byte hin)
      · rw [List.mem_singleton.mp hq] at hq'
        exact hF.2.2.2 i (List.mem_range.mp hi) p hq' hin
  · -- `GLOBAL_PANIC_COUNT`
    refine ⟨hPF.1.callee hstk hSr hd, fun p hp ⟨r, hr, hin⟩ => ?_⟩
    obtain ⟨q, hq, hqp⟩ := hp
    rw [List.mem_singleton.mp hq] at hqp
    have hpp := prot_panic h hqp
    rcases List.mem_append.mp hr with hr | hr
    · rcases hcls r hr with hP | hF
      · obtain ⟨q', hq', hq''⟩ := (hP.2.2 p hin).2
        exact hPF.2 p ⟨_, List.mem_singleton_self _, hqp⟩ ⟨q', List.mem_append_left _ hq', hq''⟩
      · exact hpp.not_fresh hF.2.2.1 hin
    · exact hpp.not_scratch hrt ⟨r, hr, hin⟩
  · -- the tables and `GLOBAL_PANIC_COUNT`: mapped at the start, so still (`hk`), none of the runtime's and none
    -- of the pool's
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    swap
    · -- `SCRATCH`'s `tls_index`
      have hro := hRO r (List.mem_append_right _ hr)
      have hrs : r ∈ rsK sc m0 msg := inK_mem (List.mem_append_right _ (by
        simp only [ProverAsm.Statement.tlsIndexRegions, List.map_cons, List.map_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hr ⊢
        exact .inr hr))
      refine ⟨fun i hi => hk _ (hro.1 i hi), fun i hi => ?_⟩
      have hp := prot_rs h hrs hro.1 (inRange_add _ hi)
      exact ⟨hp.not_own hrt, fun hpm => (hro.2 i hi).2 (hrt.2.2.2.1 _ hpm)⟩
    rcases List.mem_append.mp hr with hr | hr
    · have hc : r ∈ ProverAsm.Statement.tableRegions commitTables := by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
        exact List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_right _ ht))
      have hro := hRO r (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hc)))
      refine ⟨fun i hi => hk _ (hro.1 i hi), fun i hi => ?_⟩
      have hp := ((rTab r hr).2.2 _ (inRange_add _ hi)).1
      exact ⟨hp.not_own hrt, fun hpm => (hro.2 i hi).2 (hrt.2.2.2.1 _ hpm)⟩
    · obtain rfl := List.mem_singleton.mp hr
      have hro := hRO _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
      refine ⟨fun i hi => hk _ (hro.1 i hi), fun i hi => ?_⟩
      have hp := prot_panic (msg := msg) h (inRange_add _ hi)
      exact ⟨hp.not_own hrt, fun hpm => (hro.2 i hi).2 (hrt.2.2.2.1 _ hpm)⟩
  · -- the bytes a dispatch reads: the start's, protected, so apart from the regions and the new lines
    have hFF := h.2.2.1
    have hsh := hFF.sharedApart
    refine ⟨fun q hq => hsh.1 q (hrt.2.2.2.1 q hq), hsh.2.1, hsh.2.2.1, fun q hq => ?_⟩
    have hq0 : DispatchReads pool wp T cell m0.dmem q := hq.imp_left (hrt.2.2.2.1 q)
    have hr := hFF.reads hq0
    have hp : Prot σ0 T sc m0 q := ⟨hr.2.1, poolReads_mapped h.2.2.2.2.1 (.inl hq0),
      fun ⟨r, hr', hin⟩ => hr.2.2.2 ⟨r, List.mem_append_left _ hr', hin⟩⟩
    refine ⟨fun hs => hr.1 (Fragment.callee_scratchRet hstk hSr hd hs), hp.not_own hrt, hr.2.2.1, ?_⟩
    rintro ⟨r, hr', hin⟩
    rcases List.mem_append.mp hr' with hl | hc
    · exact hp.not_scratch hrt ⟨r, hl, hin⟩
    · rcases hcls r hc with hP | hF
      · obtain ⟨q', hq', hq''⟩ := (hP.2.2 q hin).2
        exact hr.2.2.2 ⟨q', List.mem_append_right _ (List.mem_cons_of_mem _ hq'), hq''⟩
      · exact hp.not_fresh hF.2.2.1 hin

end

/-! ## The start's read-only data at a call, and the frame's addresses -/

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData}

/-- **A callee finds its vtables** at a call from the fragment: vtables of `commitVtables ++ transformVtables`,
their `call` slots as at the start. -/
theorem vtablesAt_leaf (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {d : MachineData} (hf : FragSame S σ0 pool wp T sc m0 d) {vs : List (Label × Label)}
    (hvs : ∀ v ∈ vs, v ∈ commitVtables ++ transformVtables) : VtablesAt d.dmem vs := by
  intro v hv
  have hv' := hvs v hv
  have hvt : VtableSlotAt m0.dmem (addrOf v.1) vtableCall (Kraken.label! v.2) := h.2.2.2.2.2.2.2.1 v hv'
  obtain ⟨⟨hmap, hw⟩, hnw⟩ := hvt
  have hr : ((addrOf v.1, vtableCall + 8) : BitVec 64 × Nat) ∈ roK := by
    have h1 : ((v.1, vtableCall + 8) : Label × Nat) ∈
        ProverAsm.Statement.dispatchVtables (commitVtables ++ transformVtables) :=
      List.mem_map.mpr ⟨v, hv', rfl⟩
    have h2 : ((addrOf v.1, vtableCall + 8) : BitVec 64 × Nat) ∈
        ProverAsm.Statement.vtableRegions (ProverAsm.Statement.dispatchVtables (commitVtables ++ transformVtables)) :=
      List.mem_map.mpr ⟨_, h1, rfl⟩
    exact List.mem_append_left _ (List.mem_append_right _ h2)
  have hb : ∀ i < 8, d.dmem.get? (addrOf v.1 + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i) =
      m0.dmem.get? (addrOf v.1 + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i) := fun i hi => by
    have hm := hmap i hi
    have e : addrOf v.1 + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i =
        addrOf v.1 + BitVec.ofNat 64 (vtableCall + i) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [e] at hm ⊢
    exact rodata_same (r := (addrOf v.1, vtableCall + 8)) h hS hf (.inr (.inl hr)) (Nat.add_lt_add_left hi _) hm
  exact ⟨⟨fun i hi => by rw [hb i hi]; exact hmap i hi, (wordOf_agree hb).trans hw⟩, hnw⟩

/-- **What the dispatches `transform` inlines need, at its call** from the fragment, entered at the frame's base
with `Sr + 8 ≤ S` bytes after dispatches from the start (`DispatchRt`): the vtables and the `tls_index` none of the
runtime's or the pool's, the workers' scratches off the callee's stack (`scratch_callee_dispatch`), and the
`tls_index` and `IN_TASK` as at the start (`rodata_same`). -/
theorem inline_leaf (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSr : Sr + 8 ≤ S)
    {σ : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData}
    (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d) (hd : rspOf d = Fragment.fragBase m0)
    (hf : FragSame S σ0 pool wp T sc m0 d) (hk : Kept m0.dmem d.dmem) :
    InlineDispatchPre Sr σ T pool wp { sc with lines := lines } transformVtables d := by
  have hS8 : 8 ≤ S := by omega
  obtain ⟨hro, -, htls, htls8, hit⟩ := commit_inline h
  have sameI : ∀ i < 1, d.dmem.get? (sc.tbs 0 + addrOf inTaskDtpoffLabel + BitVec.ofNat 64 i) =
      m0.dmem.get? (sc.tbs 0 + addrOf inTaskDtpoffLabel + BitVec.ofNat 64 i) := fun i hi =>
    rodata_same (r := (sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)) h hS8 hf (.inr (.inr (by simp [inK]))) hi (hit.1 i hi)
  have sameT : ∀ i < 16, d.dmem.get? (addrOf inTaskTlsIndexLabel + BitVec.ofNat 64 i) =
      m0.dmem.get? (addrOf inTaskTlsIndexLabel + BitVec.ofNat 64 i) := fun i hi =>
    rodata_same (r := (addrOf inTaskTlsIndexLabel, 16)) h hS8 hf
      (.inr (.inr (by simp [inK, ProverAsm.Statement.tlsIndexRegions]))) hi (htls i hi)
  refine ⟨fun r hr => ⟨fun i hi => hk _ ((hro r hr).1 i hi), fun i hi => ⟨?_, fun hp =>
      ((hro r hr).2 i hi).2 (hrt.2.2.2.1 _ hp)⟩⟩,
    h.2.2.1.scratch_callee_dispatch h.2.2.2.1 hSr hd hrt, fun i hi => hk _ (htls i hi),
    htls8.of_agree fun i hi => ?_, hit.of_agree sameI⟩
  · have hrI : r ∈ inlR sc := by
      unfold inlR inlineDispatchRegions
      exact List.mem_append_left _ (List.mem_cons_of_mem _ hr)
    exact (regP_inline (msg := msg) h hSr hrt hd hrI).1.2.1 i hi
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact sameT (8 + i) (by omega)

/-- **`SCRATCH`'s `tls_index`, at `transform`'s call** from the fragment, as at the start (`rodata_same`). -/
theorem scratchTls_leaf (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {d : MachineData} (hf : FragSame S σ0 pool wp T sc m0 d) (hk : Kept m0.dmem d.dmem) :
    ProverAsm.Statement.TlsIndexAt d.dmem (addrOf scratchTlsIndexLabel) := by
  obtain ⟨hm, hnw, hw⟩ := commit_scratchTls h
  have same : ∀ i < 16, d.dmem.get? (addrOf scratchTlsIndexLabel + BitVec.ofNat 64 i) =
      m0.dmem.get? (addrOf scratchTlsIndexLabel + BitVec.ofNat 64 i) := fun i hi =>
    rodata_same (r := (addrOf scratchTlsIndexLabel, 16)) h hS hf
      (.inr (.inr (by simp [inK, ProverAsm.Statement.tlsIndexRegions]))) hi (hm i hi)
  refine ⟨fun i hi => hk _ (hm i hi), hnw, hw.of_agree fun i hi => ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact same (8 + i) (by omega)

/-- **The message keeps its words** along the fragment. -/
theorem msg_leaf (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {d : MachineData} (hf : FragSame S σ0 pool wp T sc m0 d) : KsAt d.dmem (proveCommitLoc.msg m0) msg := by
  have hks := h.2.2.2.2.2.2.2.2.2.2.1
  have hmap := mapped_of_bytes hks.2
  rw [ProverAsm.Contract.Commit.length_flatMap_toBytes] at hmap
  refine ksAt_agree hks fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hks.1 hx
  exact rodata_same h hS hf (.inl rfl) hi (hmap i hi)

omit [Host] in
/-- Byte `j = o + 8` of the frame's region (from `fragBase`) is the frame's `o`. -/
theorem fragBase_frame (m0 : MachineData) {o j : Nat} (hj : j = o + 8) :
    Fragment.fragBase m0 + BitVec.ofNat 64 j = frameAt m0 o := by
  subst hj
  rw [Fragment.fragBase_add m0 (by omega), Nat.add_sub_cancel]
  rfl

omit [Host] in
theorem off_frame (m0 : MachineData) (o j : Nat) : off (frameAt m0 o) j = frameAt m0 (o + j) := by
  show rspOf m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 j = rspOf m0 + BitVec.ofNat 64 (o + j)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- The message's address, ghost 23. -/
theorem msg_ghost (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) :
    startG m0 23 = proveCommitLoc.msg m0 := by
  have hmap : Mapped m0.dmem (rspOf m0) 2888 := h.2.2.1.2.2.1
  have e := word_frameAt hmap (o := 1832) (by omega)
  apply BitVec.eq_of_toNat_eq
  show (word m0.dmem (frameAt m0 1832)).toNat = (BitVec.ofNat 64 (frameWord m0 1832)).toNat
  rw [BitVec.toNat_ofNat, e, Nat.mod_eq_of_lt (e ▸ (word m0.dmem (frameAt m0 1832)).isLt)]

/-- The message's length, ghost 24. -/
theorem len_ghost (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) :
    (startG m0 24).toNat = msg.length := by
  have hmap : Mapped m0.dmem (rspOf m0) 2888 := h.2.2.1.2.2.1
  exact (word_frameAt hmap (o := 1840) (by omega)).trans h.2.2.2.2.2.2.2.2.2.2.2.1

end

/-! ## `transform`'s entry -/

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr Ss : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData}

/-- **At `transform`'s call** from `cL` (`wL`'s leaf), the window `w = g48` of `2^b` (`b = g38`): the runtime after
the dispatches so far, the table, the window's buffer and `J` as at the cut, the window's buffer off the job's
`Fresh`, and `TransformPre` for `keepArgs` with `Sr + 8 ≤ S` bytes of stack and its sink's clauses from `J`
(`SinkReady`). -/
theorem transform_pre (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSr : Sr + 8 ≤ S)
    {j : SinkJob} {Jb : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)}
    {J : JRel} (hJF : JFrame σ0 T sc m0 J)
    (hJR : SinkReady rt Sr Ss σ0 T pool wp cell sc m0 msg j Jb H J)
    {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cL (PL rt σ0 T pool wp cell sc m0 J) g st)
    (hm : Match (cL.envAt k g st.data) wL.S0 st1.data) :
    ∃ σ lines ev tb, DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 st1.data ∧
      NttL σ0 m0 σ T lines (g 42, 8 * winWords m0 (g 38).toNat) ev tb st1.data ∧
      FreshK σ0 σ m0 (g 42, 8 * winWords m0 (g 38).toNat) st1.data ∧
      OffLines T lines (g 42, 8 * winWords m0 (g 38).toNat) ∧
      J (otherBlocks m0 (g 42, 8 * winWords m0 (g 38).toNat) ev tb) (2 ^ (g 38).toNat - (g 48).toNat) σ lines
        st1.data ∧ WordAt st1.data.dmem (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 0 ∧
      (∀ p, InRange (g 42) (8 * winWords m0 (g 38).toNat) p → ¬ j.Fresh p) ∧
      TransformPre Host.exe rt Sr Ss σ T pool wp cell { sc with lines := lines }
        (keepArgs m0 msg (g 38).toNat (g 48).toNat (g 42)) j Jb H st1.data := by
  obtain ⟨hdf, hG, v34, hfl, v43, v47, v49, v46, hw0, hwb, σ, lines, ev, tb, hrt, hnl, hfb, hlb, hal, hJ⟩ := hA.p
  have hS8 : 8 ≤ S := by omega
  have hF := h.2.2.1
  obtain ⟨-, h57, hρ1, hrw8, hrw64, -, -⟩ := plan_vals h
  obtain ⟨h22, -, h24, hL, -, hnl1, hnl64⟩ := start_vals h
  obtain ⟨b, hb1, v38⟩ : ∃ b, b ≤ 1 ∧ g 38 = BitVec.ofNat 64 b :=
    hfl.elim (fun e => ⟨0, by omega, e⟩) fun e => ⟨1, Nat.le_refl _, e.1⟩
  have hb38 : (g 38).toNat = b := by rw [v38, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hN : b ≤ codeLogOf m0 := by unfold codeLogOf; omega
  have hW63 : winWords m0 b ≤ 2 ^ 63 :=
    Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (show codeLogOf m0 - b ≤ 57 by omega)) hrw64)
      (by decide)
  rw [hb38] at hnl hfb hlb hJ hwb v43 v47 ⊢
  have hrs : cL.rs[0]? = some (17, 2888 + 8) := rfl
  have h0 := Fragment.region0 hA hrs st.data
  obtain ⟨rdi, rsi, rdx, rcx, r8, r9, rsp⟩ := wL_regs
  obtain ⟨-, -, hwr⟩ := wL_ok
  obtain ⟨w8, w248, w256, w264, w272, w328, w336, w344, w352, -⟩ := wL_words
  have hk : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk1 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk
  have hs1 := hm.sameOutside_within hA.wf hwr
  have hWL : ∀ a, InLim (cL.envAt k g st.data) limL a → SlotW m0 a := fun a ha =>
    slotW_of_inLim hF.1 hF.2.1 h0 (by decide) ha
  have hrt1 := dispatchRt_walk h hS8 hrt hk hs1 hWL
  have hrsp := rsp_frag hA hrs hm rsp
  have hfs := fragSame_leaf h hA hrs (by decide) hm (by decide) hwr
  have hfb1 := hfb.keep hfb.1 hk
  obtain ⟨hN0, hft⟩ := hnl
  -- the walk writes none of the table's bytes
  have hN1 : NttAt st1.data.dmem (frameAt m0 1712) ev tb (codeLogOf m0) :=
    nttAt_agree hN0 (noWrap_slot h (by decide) (by decide)) fun a ⟨r, hr, ha⟩ => hs1 a fun hw => by
      obtain ⟨hfr, hn⟩ := lim_frame h h0 (o := 1712) (n := 48) (by decide) (by decide) hw
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hn ha
      · exact (prot_frame h hS8 hfr).not_fresh (hft r hr (Nat.lt_of_le_of_lt (Nat.zero_le _) ha)).1 ha
  have hJ1 : J (otherBlocks m0 (g 42, 8 * winWords m0 b) ev tb) (2 ^ b - (g 48).toNat) σ lines st1.data :=
    hJF _ _ _ _ _ _ hJ hk
    (hs1.mono fun a ha => ⟨prot_frame h hS8 (slotW_frag h (hWL a ha)),
      (lim_frame h h0 (o := 1344) (n := 328) (by decide) (by decide) ha).2⟩)
  refine ⟨σ, lines, ev, tb, hrt1, ⟨hN1, fun r hr hn => ⟨(hft r hr hn).1.keep (hft r hr hn).1.1 hk,
    (hft r hr hn).2⟩⟩, hfb1, hlb, hJ1, (inline_leaf h hSr hrt1 hrsp hfs hk1).2.2.2.2, ?_⟩
  -- the registers and the words `wL` wrote
  have hrdi : reg st1.data .rdi = frameAt m0 480 := reg_frame hA hrs hm rdi rfl
  have hrsi : reg st1.data .rsi = frameAt m0 1712 := reg_frame hA hrs hm rsi rfl
  have hrdx : reg st1.data .rdx = frameAt m0 320 := reg_frame hA hrs hm rdx rfl
  have hr8 : reg st1.data .r8 = frameAt m0 240 := reg_frame hA hrs hm r8 rfl
  have hr9 : reg st1.data .r9 = frameAt m0 296 := reg_frame hA hrs hm r9 rfl
  have hrcx : (reg st1.data .rcx).toNat = proveCommitLoc.rate m0 := by
    show (st1.data.regs.get64 .rcx).toNat = _
    rw [hm.regs _ _ rcx]
    show (g 22).toNat = _
    rw [hG.1 22 (by omega) (by omega)]
    exact h22
  have U : ∀ {o jj : Nat} {v : Sym}, jj = o + 8 → jj + 8 ≤ 2896 →
      (∀ t ∈ List.range 8, findWrite 0 (jj + t) wL.S0.mem = some (v, t)) →
      UsizeAt st1.data.dmem (frameAt m0 o) (v.eval (cL.envAt k g st.data)).toNat := fun hj hle hw => by
    have := ProverAsm.Bus.X64.Coarsen.usize_leaf hm h0 hle fun t ht => hw t (List.mem_range.mpr ht)
    rwa [fragBase_frame m0 hj] at this
  have hframe : ∀ {o n : Nat}, o + n ≤ 2888 → Mapped st1.data.dmem (frameAt m0 o) n := fun hon i hi =>
    hk1 _ (hF.2.2.1.shift hon i hi)
  have hwr1 : 0 < rwOf m0 := by omega
  have hpos : 0 < 8 * winWords m0 b := Nat.mul_pos (by decide) (Nat.mul_pos (Nat.two_pow_pos _) hwr1)
  have hft1 : ∀ r ∈ [(ev, 8 * (nttEvals (codeLogOf m0)).length), (tb, tableBytes * codeLogOf m0)], 0 < r.2 →
      FreshK σ0 σ m0 r st1.data ∧ OffLines T lines r ∧ Apart (g 42) (8 * winWords m0 b) r.1 r.2 :=
    fun r hr hn => ⟨(hft r hr hn).1.keep (hft r hr hn).1.1 hk, (hft r hr hn).2⟩
  have hCR := call_regions (msg := msg) h hSr hrt1 hk1 hrsp hfb1 hlb hpos hft1
  have hstk : off (rspOf st1.data) 8 = frameAt m0 0 := by
    show rspOf st1.data + BitVec.ofNat 64 8 = _
    rw [hrsp, fragBase_frame m0 (o := 0) rfl]
  obtain ⟨hR, hSP, hPF, hRS, hSA⟩ := hCR
  obtain ⟨⟨sReady, sStack, sWin, sFits, sShared, sAdm, sHR, sHP, sHI, sJM, sWH, sPool, sFr⟩, sAw⟩ :=
    hJR b (g 48).toNat (g 42) ev tb σ lines st1.data hb1 hw0 hwb hrsp hrdi (roKept_of h hS8 hfs)
      (fun i hi => by
        rw [hs1 _ fun hw => (lim_frame h h0 (o := 296) (n := 8) (by decide) (by decide) hw).2 (by
          rw [envTab_length] at hi
          exact ProverAsm.Runtime.inRange_add hi)]
        exact envTab_cut hA hrs (by decide) i hi) hrt1 hfb1 hlb
      (fun r hr hn => ⟨(hft1 r hr hn).1, (hft1 r hr hn).2.1⟩) hJ1
  refine ⟨sAw, ?_⟩
  have hlen : msg.length = nLanesOf m0 * 2 ^ (proveCommitLoc.logN m0 - 6) := (len_ghost h).symm.trans h24
  have e48 : g 48 = BitVec.ofNat 64 (g 48).toNat := ProverAsm.Commit.X64.Absorb.eq_ofNat_toNat rfl
  have hpow : 2 ^ (codeLogOf m0 - b) * 2 ^ b = 2 ^ codeLogOf m0 := by
    rw [← Nat.pow_add, Nat.sub_add_cancel hN]
  have hfr : 2 ^ (codeLogOf m0 - b) * ((g 48).toNat - 1) + 2 ^ (codeLogOf m0 - b) ≤ 2 ^ codeLogOf m0 := by
    rw [← hpow, Nat.mul_sub_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ hw0)]
    exact Nat.mul_le_mul_left _ hwb
  have hN64 : 2 ^ codeLogOf m0 < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  dsimp only [TransformPre]
  rw [hrdi, hrsi]
  refine ⟨?c1, ?c2, ?c3, ?c4, ?c5, ?c6, ?c6w, ?c7, ?c8, ?c9, ev, tb, ?c10, ?c11, ⟨?w1, ?w2, ?w3, ?w4, ?w5, ?w6, ?w7, ?w8⟩,
    ?c13, ?c14, ?c15, ?c16, ?c17, ?c18, ?c19, ?c20, ?c21, ?c22, ?c23, ?c24, ?c25, ?c26, ?c27, ?c28, ?c29, ?c30,
    ?c31, ?c32, ?c33, ?c34, ?c35, ?c36, ?c37, ?c38, ?c38i, ?c38t, ?c38d, ?c38x, ?c39, ?c40, ?c41, ?c42, ?c43⟩
  case c1 => exact hm.df.trans hdf
  case c2 => exact rsp_call h hrsp
  case c3 => exact rtPre_dispatch h hSr hrt1 hk1 hrsp
  case c4 => exact hrt1.2.2.1
  case c5 => exact sReady
  case c6 => exact sStack
  case c6w => exact sWin
  case c7 => exact sFits
  case c8 => exact tablesAt_leaf h hSr hfs hk1 hrsp fun t ht => List.mem_append_left _ (List.mem_append_right _ ht)
  case c9 => exact vtablesAt_leaf h hS8 hfs fun v hv => List.mem_append_right _ hv
  case c10 => exact hN1
  case c11 => exact hrdx
  case w6 => exact hfb.2.2.2.1
  case w7 => exact hal.1
  case w8 => exact hfb1.2.2.1
  case c13 => exact hrcx
  case c14 => exact hρ1
  case c15 => show proveCommitLoc.rate m0 ≤ codeLogOf m0; unfold codeLogOf; omega
  case c16 => show codeLogOf m0 ≤ 63; omega
  case c18 => exact Nat.mul_mod_right _ _
  case c19 => exact hfr
  case c20 => exact hr8
  case c21 => exact U (jj := 248) rfl (by decide) w248
  case c25 => exact msg_leaf h hS8 hfs
  case c27 => exact hnl1
  case c28 => show nLanesOf m0 ≤ rwOf m0; unfold rwOf X64.rowWordsOf; exact Nat.le_min.mpr ⟨by omega, hnl64⟩
  case c29 => exact hr9
  case c33 =>
    have hv : VtableSlotAt st1.data.dmem (addrOf commitSinkVtableLabel) vtableCall
        (Kraken.label! Keep.Sink.closureLabel) :=
      vtablesAt_leaf h hS8 hfs (vs := commitVtables) (fun v hv => List.mem_append_left _ hv)
        (commitSinkVtableLabel, Keep.Sink.closureLabel) (List.mem_singleton.mpr rfl)
    exact hv
  case c34 => exact hframe (by decide)
  case c35 => rw [hstk]; exact hR
  case c36 => rw [hstk]; exact hSP
  case c37 => rw [hstk]; exact hPF
  case c38 => exact hRS
  case c38i => exact inline_leaf h hSr hrt1 hrsp hfs hk1
  case c38t => exact scratchTls_leaf h hS8 hfs hk1
  case c38d => exact commit_scratchDtpoff h
  case c38x => exact commit_cxa h
  case c39 => rw [hstk]; exact hSA
  case c40 => exact fun p hp => sShared p (DispatchReads.panic_or_shared hp)
  case c41 => exact sAdm
  case c42 => exact sHR
  case c43 =>
    exact ⟨sHP, sHI, hF.stackOffLive_callee h.2.2.2.1 (commit_stackOffLive h) hSr hrsp hrt1, sJM, sWH, sPool, sFr,
      show rwOf m0 ≤ 4096 by unfold rwOf X64.rowWordsOf; exact Nat.le_trans (Nat.min_le_right _ _) (by decide)⟩
  case w1 => exact U (jj := 328) rfl (by decide) w328
  case w2 =>
    show UsizeAt _ (off (frameAt m0 320) 8) _
    rw [off_frame]
    have := U (jj := 336) rfl (by decide) w336
    change UsizeAt _ _ (g 43).toNat at this
    rwa [v43, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  case w3 =>
    show UsizeAt _ (off (frameAt m0 320) 16) _
    rw [off_frame]
    have := U (jj := 344) rfl (by decide) w344
    change UsizeAt _ _ (g 33).toNat at this
    rwa [hG.2.2.2, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show X64.rowWordsOf (nLanesOf m0) < 2 ^ 64 from Nat.lt_of_le_of_lt hrw64 (by decide))] at this
  case w4 =>
    -- the first row, `2^(N - b) · (w - 1)`
    show UsizeAt _ (off (frameAt m0 320) 24) _
    rw [off_frame]
    have := U (jj := 352) rfl (by decide) w352
    have e : ((Sym.bin .mul .W64 (.var 47) (.bin .sub .W64 (.var 48) (.lit 1))).eval
        (cL.envAt k g st.data)).toNat = 2 ^ (codeLogOf m0 - b) * ((g 48).toNat - 1) := by
      show (BinOp.apply .mul .W64 (g 47) (BinOp.apply .sub .W64 (g 48) (BitVec.ofNat 64 1))).toNat = _
      have hlt : (g 48).toNat < 2 ^ 64 := (g 48).isLt
      have hsub : BinOp.apply .sub .W64 (g 48) (BitVec.ofNat 64 1) = BitVec.ofNat 64 ((g 48).toNat - 1) := by
        conv_lhs => rw [e48]
        exact sub_nat hw0 hlt
      rw [v47, hsub, mul_nat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hfr) hN64)]
    rwa [e] at this
  case w5 =>
    show Mapped _ (off (frameAt m0 320) 32) 1
    rw [off_frame]
    exact hframe (by decide)
  case c17 =>
    -- the windows: the whole domain, or half of it when the plan rebuilds from the lanes
    rcases hfl with e | ⟨e, hrb⟩
    · have : b = 0 := by rw [← hb38, e]; rfl
      subst this
      exact .inl (by simp [keepArgs])
    · have : b = 1 := by rw [← hb38, e]; rfl
      subst this
      exact .inr ⟨rfl, hrb⟩
  case c22 =>
    show UsizeAt _ (off (frameAt m0 240) 8) _
    rw [off_frame]
    have := U (jj := 256) rfl (by decide) w256
    change UsizeAt _ _ (g 23).toNat at this
    rwa [hG.1 23 (by omega) (by omega), msg_ghost h] at this
  case c23 =>
    show UsizeAt _ (off (frameAt m0 240) 16) _
    rw [off_frame]
    have := U (jj := 264) rfl (by decide) w264
    change UsizeAt _ _ (g 24).toNat at this
    rwa [hG.1 24 (by omega) (by omega), len_ghost h] at this
  case c24 =>
    show UsizeAt _ (off (frameAt m0 240) 24) _
    rw [off_frame]
    have := U (jj := 272) rfl (by decide) w272
    change UsizeAt _ _ (g 32).toNat at this
    rwa [hG.2.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  case c26 =>
    show msg.length = nLanesOf m0 * 2 ^ (codeLogOf m0 - proveCommitLoc.rate m0)
    rw [hlen]
    unfold codeLogOf
    rw [Nat.add_sub_cancel]
  case c30 =>
    intro e
    have hnw : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := hF.2.1
    have h1 : (frameAt m0 296).toNat = (rspOf m0).toNat + 296 := toNat_add_ofNat _ _ (by omega)
    have e' : frameAt m0 296 = 0#64 := e
    rw [e'] at h1
    simp at h1
  case c31 =>
    show Mapped _ (rspOf st1.data + BitVec.ofNat 64 8) 8
    rw [hrsp, fragBase_frame m0 (o := 0) rfl]
    exact hframe (by decide)
  case c32 =>
    show wordOf st1.data.dmem (rspOf st1.data + BitVec.ofNat 64 (8 * 1)) 8 = _
    rw [hrsp]
    exact ProverAsm.Commit.X64.Absorb.usizeAt_wordOf
      (ProverAsm.Bus.X64.Coarsen.usize_leaf (off := 8) hm h0 (by decide) fun t ht => w8 t (List.mem_range.mpr ht))

end
