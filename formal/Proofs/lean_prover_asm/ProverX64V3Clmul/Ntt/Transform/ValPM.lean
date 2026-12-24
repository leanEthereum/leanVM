module

public import ProverX64V3Clmul.Ntt.Transform.Base
public import ProverX64V3Clmul.Ntt.Transform.Exit
public import ProverX64V3Clmul.Ntt.Transform.ValWin
public import ProverX64V3Clmul.Ntt.HandOver.Rows
public import ProverAsm.Commit.X64.Twiddle

/-!
# `transform`'s phase memory: the instance

`Call.pm` is the phase-memory part of `transform`'s facts (`PMem`), by phase of the run, each tied to the
model's state (`transform`'s stages on the lane-major message, for some window and scratch at the entry and some
pool of `transform`'s threads):

| cuts | phase | the window holds |
| --- | --- | --- |
| `c66` to `c291` | before the transpose | some buffer |
| `c427` to `c439` | after it | the transposed buffer (`prepSource`, `Call.s1`) |
| `c816`, `c820` | after the gathered passes | their buffer (`gatheredPasses`, `Call.s2`) |
| `c841` to `c1022` | after `replicate` | its buffer (`replicateSource`, `Call.s3`) |
| `c1158` to `c1231` | after the deep pass | deferred: the return's (`Call.Ends`, the read-only bytes as at the entry); else the model's (`Call.s4`) |
| `c1417` | after the hand-over | the return's (`Call.Ends`) |

and, with it, no sink call yet, the dispatches' facts and the job's heap (`Call.Mid`) and `IN_TASK` clear.
`pm_ok`: the walks keep it (`PMOk`): their writes, the frame and the source, are `transform`'s stack and writes,
and along an edge that skips a phase the plan makes the skipped stage the identity (`Call.EdgeOk`). `pm_exit`:
the returns get `Call.Ends` (`PMExit`).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Ntt LeanVM.Parameters
open ProverAsm.Contract.Commit.TransformJobs (winBuf winAddr)

@[expose] public section

section
variable [Kraken.Labels]

/-- The read-only regions a dispatch inlined in `transform` reads besides `IN_TASK`: the jobs' vtables and the
`tls_index`es of `IN_TASK` and `SCRATCH` (the tail of `TransformPre`'s regions after `IN_TASK`'s byte). -/
abbrev roRs : List (BitVec 64 × Nat) :=
  vtableRegions (dispatchVtables transformVtables) ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++
    tlsIndexRegions [addrOf scratchTlsIndexLabel]

/-- A read-only region the dispatches read is among `TransformPre`'s, after `IN_TASK`'s byte. -/
theorem mem_ro {sc : Scratches} {r : BitVec 64 × Nat} (hr : r ∈ roRs) :
    r ∈ trInl sc :=
  List.mem_cons_of_mem _ hr

end

namespace Call
variable [Kraken.Labels] (c : Call)

/-- The dispatcher's `IN_TASK` byte. -/
abbrev itA : BitVec 64 := c.sc.tbs 0 + addrOf inTaskDtpoffLabel

/-- The model's source: the lane-major message. -/
abbrev msrc : Source := .lanes c.a.msg.toArray c.a.nLanes

/-- The model's transpose (`prepSource`) on the window `f`. -/
def s1 (f : Buf) : Source × Buf := prepSource c.plan c.msrc c.a.firstRow f

/-- The model's gathered passes after the transpose, the scratch `z`. -/
def s2 (pool : Pool) (f z : Buf) : Source × (Buf × Buf) :=
  gatheredPasses pool (AdditiveNtt.standard c.a.N) c.plan c.a.firstRow c.a.windowRows c.plan.gathered (c.s1 f).1
    ((c.s1 f).2, z)

/-- The model's `replicate` after the gathered passes. -/
def s3 (pool : Pool) (f z : Buf) : Source × Buf :=
  replicateSource c.plan (c.s2 pool f z).1 c.a.firstRow c.a.windowRows (c.s2 pool f z).2.1

/-- The model's window after `transform` (`defer` and the sink set). -/
def s4 (pool : Pool) (f z : Buf) : Buf :=
  (transform pool c.a.N c.a.numNtts c.a.firstRow c.a.windowRows c.a.start c.msrc true true (f, z, [])).2.2.1

/-- **The message's words** in memory, as at the entry. -/
def MsgAt (d : DataMem) : Prop := KsAt d c.a.msgPtr c.a.msg

/-- **The read-only bytes the dispatches read** as at the entry: the jobs' vtables and the `tls_index`es
(`roRs`). -/
def RoAt (d : DataMem) : Prop := ∀ q, InRegions roRs q → d.get? q = c.m0.dmem.get? q

/-- **Between two dispatches, no sink called**: the dispatches' facts with no block handed to the sink, the job's
heap, `IN_TASK` clear, the window holding `f`, the read-only bytes the dispatches read as at the entry. -/
def Mid (f : Buf) (d : MachineData) : Prop :=
  ∃ σ' lines', c.DoneAt [] σ' lines' d ∧ c.HeapAt σ' lines' d ∧ WordAt d.dmem c.itA 1 0 ∧ c.WinAt f d.dmem ∧
    c.RoAt d.dmem

/-- The phase of cut `i`. -/
def phase (i : Nat) : Nat :=
  if i ≤ 291 then 0 else if i ≤ 439 then 1 else if i ≤ 820 then 2 else if i ≤ 1022 then 3
  else if i ≤ 1231 then 4 else 5

/-- **The memory of phase `n`.** -/
def PhN : Nat → MachineData → Prop
  | 0, d => (∃ f, c.Mid f d) ∧ c.MsgAt d.dmem
  | 1, d => (∃ f, c.Mid (c.s1 f).2 d) ∧ c.MsgAt d.dmem
  | 2, d => (∃ pool f z, pool.threads = c.T ∧ c.Mid (c.s2 pool f z).2.1 d) ∧ c.MsgAt d.dmem
  | 3, d => ∃ pool f z, pool.threads = c.T ∧ c.Mid (c.s3 pool f z).2 d
  | 4, d => (c.plan.fusesRows = true → c.Ends d ∧ c.RoAt d.dmem) ∧
      (c.plan.fusesRows = false → ∃ pool f z, pool.threads = c.T ∧ c.Mid (c.s4 pool f z) d)
  | _, d => c.Ends d

/-- The plan's passes before layer `L`. -/
def gpre (L : Nat) : List (Nat × Nat) := c.plan.gathered.filter fun x ↦ decide (x.1 < L)

/-- The model's state after the passes before layer `L`, from the transpose's on the window `f` and the
scratch `z`. -/
def gst (pool : Pool) (L : Nat) (f z : Buf) : Source × (Buf × Buf) :=
  gatheredPasses pool (AdditiveNtt.standard c.a.N) c.plan c.a.firstRow c.a.windowRows (c.gpre L) (c.s1 f).1
    ((c.s1 f).2, z)

/-- **Inside the gathered passes' loop**: between two dispatches, the window holding the passes before layer
`L`, the message in memory. -/
def GPh (L : Nat) (d : MachineData) : Prop :=
  (∃ pool f z, pool.threads = c.T ∧ c.Mid (c.gst pool L f z).2.1 d) ∧ c.MsgAt d.dmem

/-- **The memory at cut `i`**: inside the gathered passes' loop (`c461`, `c602`, `c457`) the window holds the
passes before the pass's first layer (ghost `80`), at `c457` before the next one's (ghost `80` plus the pass's
layers, ghost `83`); elsewhere the memory of the cut's phase. -/
def memAt (i : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  if i = 461 ∨ i = 602 then c.GPh (g 80).toNat d
  else if i = 457 then c.GPh ((g 80).toNat + (g 83).toNat) d
  else c.PhN (phase i) d

/-- **The phase-memory part**: `TransformPre`, the frame's base (ghost `17`) and the source (ghost `8`) the
entry's, and the memory at the cut. -/
def pm : PMem := fun i g d ↦
  Pre c ∧ g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz ∧ g 8 = reg c.m0 .r8 ∧ c.memAt i g d

end Call

/-- Off the gathered passes' loop the memory at a cut is its phase's. -/
theorem Call.memAt_eq [Kraken.Labels] (c : Call) {i : Nat} (hi : i ∉ segCuts) (g : Nat → BitVec 64) (d : MachineData) :
    c.memAt i g d = c.PhN (Call.phase i) d := by
  simp only [segCuts, List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
  unfold Call.memAt
  rw [ite_eq_right (by omega), ite_eq_right hi.2.2]

/-! ## The model's stages the plan skips -/

section
variable {c : Call}

/-- A plan that reads the lanes leaves the window to the gathered passes. -/
theorem Call.s1_reads (h : c.plan.readsLanes = true) (f : Buf) : (c.s1 f).2 = f := by
  simp [Call.s1, prepSource, h]

/-- No gathered pass: their window the transpose's. -/
theorem Call.s2_nil (h : ¬ c.a.start < c.plan.deepStart) (pool : Pool) (f z : Buf) :
    (c.s2 pool f z).2.1 = (c.s1 f).2 := by
  rw [Call.s2, gathered_nil h]
  rfl

/-- A gathered pass: `replicate` leaves its window. -/
theorem Call.s3_rep (h : c.a.start < c.plan.deepStart) (pool : Pool) (f z : Buf) :
    (c.s3 pool f z).2 = (c.s2 pool f z).2.1 := by
  have h1 : (c.s2 pool f z).1 = .replicas := by
    rw [Call.s2, gatheredPasses_fst]
    simp [gathered_ne_nil (p := c.plan) h]
  rw [Call.s3, h1]
  rfl

/-- No deep pass: `transform`'s window `replicate`'s. -/
theorem Call.s4_noDeep {pool : Pool} (hT : pool.threads = c.T) (h : c.plan.hasDeep = false) (f z : Buf) :
    c.s4 pool f z = (c.s3 pool f z).2 := by
  unfold Call.s4 transform
  simp only [hT]
  simp only [show (Plan.new c.T c.a.N c.a.numNtts c.a.start).hasDeep = false from h, Bool.false_eq_true,
    ↓reduceIte]
  split <;> rfl

/-- A plan that fuses rows has a deep pass. -/
theorem Call.hasDeep_of_fuses (h : c.plan.fusesRows = true) : c.plan.hasDeep = true := by
  simp only [Plan.fusesRows, Plan.hasDeep, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  exact h.2

variable [Kraken.Labels] in
/-- **Along an edge of the walks the plan takes**, the phase's memory gives the next cut's. -/
theorem Call.PhN.edge {i j : Nat} (hE : (i, j) ∈ pmEdges) (hok : c.EdgeOk i j) {d : MachineData}
    (hP : c.PhN (Call.phase i) d) : c.PhN (Call.phase j) d := by
  simp only [pmEdges, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hE
  rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hP
  · exact hP
  · exact hP
  · exact hP
  · -- the transpose skipped: the plan reads the lanes
    have h : c.plan.readsLanes = true := by simpa [Call.EdgeOk] using hok
    obtain ⟨⟨f, hm⟩, hg⟩ := hP
    exact ⟨⟨f, by rwa [Call.s1_reads h]⟩, hg⟩
  · exact hP
  · exact hP
  · -- the gathered passes skipped: none to run
    have h : ¬ c.a.start < c.plan.deepStart := by simpa [Call.EdgeOk] using hok
    obtain ⟨⟨f, hm⟩, hg⟩ := hP
    refine ⟨⟨⟨c.T, fun n ↦ [(0, n)], fun n ↦ by simp [IsChunking, List.range_eq_range']⟩, f, f, rfl, ?_⟩, hg⟩
    rwa [Call.s2_nil h]
  · exact hP
  · -- `replicate` skipped: a gathered pass built the replicas
    have h : c.a.start < c.plan.deepStart := by simpa [Call.EdgeOk] using hok
    obtain ⟨⟨pool, f, z, hT, hm⟩, -⟩ := hP
    exact ⟨pool, f, z, hT, by rwa [Call.s3_rep h]⟩
  · exact hP
  · -- the deep pass skipped: none to run, so no rows fused
    have h : c.plan.hasDeep = false := by simpa [Call.EdgeOk] using hok
    obtain ⟨pool, f, z, hT, hm⟩ := hP
    refine ⟨fun hf ↦ absurd (Call.hasDeep_of_fuses hf) (by rw [h]; decide), fun _ ↦ ⟨pool, f, z, hT, ?_⟩⟩
    rwa [Call.s4_noDeep hT h]
  · exact hP

end

/-! ## The walks' writes keep it -/

section
variable [Host] {c : Call}

/-- The frame's `624` bytes below the return address are `transform`'s stack. -/
theorem Pre.frame_scratch (h : Pre c) {q : BitVec 64}
    (hq : InRange (rspOf c.m0 - BitVec.ofNat 64 fsz) 624 q) : scratch c.m0 c.S q := by
  obtain ⟨-, -, hRt, -⟩ := h.pre
  have hS := h.stack
  have h1 := hRt.1.1
  have h2 := hRt.1.2.1
  unfold fsz at hS hq
  have ea := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf c.m0) (n := 624) (by omega)
  have eb := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf c.m0) (n := c.S) h1
  unfold scratch
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [ea]; omega), ea] at hq
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [eb]; omega), eb]
  omega

/-- The source's address is R8's at the entry. -/
theorem Pre.r8 (h : Pre c) : reg c.m0 .r8 = c.a.src := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, h8, -⟩ := h.pre
  exact h8

/-- A byte a walk writes is `transform`'s stack or one it writes. -/
theorem Pre.walkW {g : Nat → BitVec 64} (h : Pre c) (h17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz)
    (h8 : g 8 = reg c.m0 .r8) {q : BitVec 64} (hq : WalkW g q) : scratch c.m0 c.S q ∨ c.Wr q := by
  rcases hq with hq | hq
  · rw [h17] at hq
    exact .inl (h.frame_scratch hq)
  · rw [h8, h.r8] at hq
    exact .inr (.inr (.inr hq))

/-- The dispatcher's `IN_TASK` byte is off the source. -/
theorem Pre.it_src (h : Pre c) : ¬ InRange c.a.src 32 c.itA := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, hR, -⟩ := h.pre
  have mI : (c.sc.tbs 0 + addrOf inTaskDtpoffLabel, 1) ∈ trInl c.sc :=
    List.mem_append_left _ List.mem_cons_self
  have mR : (c.a.src, 32) ∈ c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb ++
      tableRegions transformTables := List.mem_append_left _ (by simp [TransformArgs.regions])
  have hI := (hR.1 _ (List.mem_cons_of_mem _ (List.mem_append_right _ mI))).1
  have hsrc := (hR.1 _ (List.mem_cons_of_mem _ (List.mem_append_left _ mR))).1
  have hap := (List.pairwise_append.mp (List.pairwise_cons.mp hR.2).2).2.2 _ mR _ mI
  exact fun hq ↦ not_both_of_apart hap hsrc.1 hI.1 hq (by unfold InRange; simp)

/-- The window's words are off the source. -/
theorem Pre.win_src (h : Pre c) {q : BitVec 64} (hq : InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q) :
    ¬ InRange c.a.src 32 q := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, hR, -⟩ := h.pre
  have hA := (List.pairwise_append.mp (List.pairwise_append.mp (List.pairwise_cons.mp hR.2).2).1).1
  have h2 : [(c.a.w, 8 * (c.a.windowRows * c.a.numNtts)), (c.a.src, 32)].Pairwise
      fun x y ↦ Apart x.1 x.2 y.1 y.2 :=
    hA.sublist (.cons _ (.cons _ (.cons_cons _ (.cons_cons _ (List.nil_sublist _)))))
  have hwr := (hR.1 _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))).1
  have hsrc := (hR.1 _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))))))).1
  have hap := (List.pairwise_cons.mp h2).1 _ List.mem_cons_self
  exact fun hs ↦ not_both_of_apart hap hwr.1 hsrc.1 hq hs

omit [Host] in
/-- A byte of word `l` of the window's row `r`. -/
theorem win_byte {r l i : Nat} (hr : r < c.a.windowRows) (hl : l < c.a.numNtts) (hi : i < 8) :
    InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) (off c.a.w (8 * (r * c.a.numNtts + l)) + BitVec.ofNat 64 i) := by
  have hrow : (r + 1) * c.a.numNtts ≤ c.a.windowRows * c.a.numNtts := Nat.mul_le_mul_right _ hr
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ProverAsm.Commit.X64.inRange_add _ ?_
  rw [Nat.succ_mul] at hrow
  omega

variable {g : Nat → BitVec 64} {d d' : MachineData}

/-- A byte off `transform`'s stack and the source is none a walk writes. -/
theorem Pre.not_walkW (h17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz) (h8 : g 8 = reg c.m0 .r8) (h : Pre c)
    {q : BitVec 64} (hs : ¬ scratch c.m0 c.S q) (hsrc : ¬ InRange c.a.src 32 q) : ¬ WalkW g q := by
  rintro (hq | hq)
  · rw [h17] at hq
    exact hs (h.frame_scratch hq)
  · rw [h8, h.r8] at hq
    exact hsrc hq

/-- The window's rows survive a walk's writes. -/
theorem Call.WinAt.walk (h : Pre c) (h17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz) (h8 : g 8 = reg c.m0 .r8)
    (hs : SameOutside d.dmem d'.dmem (WalkW g)) {f : Nat → Nat → LeanVM.Parameters.K} (hw : c.WinAt f d.dmem) :
    c.WinAt f d'.dmem := fun r hr l hl i hi ↦ by
  have hi8 : i < 8 := by simpa [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes] using hi
  have hin := win_byte (c := c) hr hl hi8
  rw [hs _ (Pre.not_walkW h17 h8 h (h.win_apart hin).1 (h.win_src hin))]
  exact hw r hr l hl i hi

/-- `IN_TASK` survives a walk's writes. -/
theorem Call.it_walk (h : Pre c) (h17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz) (h8 : g 8 = reg c.m0 .r8)
    (hs : SameOutside d.dmem d'.dmem (WalkW g)) (hit : WordAt d.dmem c.itA 1 0) : WordAt d'.dmem c.itA 1 0 :=
  hit.of_agree fun i hi ↦ by
    obtain rfl : i = 0 := by omega
    rw [show c.itA + BitVec.ofNat 64 0 = c.itA from BitVec.add_zero _]
    exact hs _ (Pre.not_walkW h17 h8 h h.it_apart.1 h.it_src)

/-- **The read-only bytes the dispatches read** are off `transform`'s stack and the source. -/
theorem Pre.ro_apart (h : Pre c) {q : BitVec 64} (hq : InRegions roRs q) :
    ¬ scratch c.m0 c.S q ∧ ¬ InRange c.a.src 32 q := by
  obtain ⟨r, hr, hin⟩ := hq
  obtain ⟨-, -, hRt, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, hR, -⟩ := h.pre
  have mI : r ∈ trInl c.sc := mem_ro hr
  have mR : (c.a.src, 32) ∈ c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb ++
      tableRegions transformTables := List.mem_append_left _ (by simp [TransformArgs.regions])
  have hI := (hR.1 _ (List.mem_cons_of_mem _ (List.mem_append_right _ mI))).1
  have hsrc := (hR.1 _ (List.mem_cons_of_mem _ (List.mem_append_left _ mR))).1
  have hap := (List.pairwise_append.mp (List.pairwise_cons.mp hR.2).2).2.2 _ mR _ mI
  have hnw : NoWrap (rspOf c.m0 - BitVec.ofNat 64 c.S) (c.S + 8) := by
    have := hRt.1.2.1
    have := hRt.1.1
    have := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf c.m0) (n := c.S) hRt.1.1
    unfold NoWrap
    omega
  exact ⟨fun hs ↦ not_both_of_apart hI.2 hI.1 hnw hin (scratch_ret hs),
    fun hs ↦ not_both_of_apart hap hsrc.1 hI.1 hs hin⟩

/-- The read-only bytes the dispatches read survive a walk's writes. -/
theorem Call.RoAt.walk (h : Pre c) (h17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz) (h8 : g 8 = reg c.m0 .r8)
    (hs : SameOutside d.dmem d'.dmem (WalkW g)) (hro : c.RoAt d.dmem) : c.RoAt d'.dmem := fun q hq ↦ by
  rw [hs _ (Pre.not_walkW h17 h8 h (h.ro_apart hq).1 (h.ro_apart hq).2)]
  exact hro q hq

/-- **Between dispatches**, the memory survives a walk's writes. -/
theorem Call.Mid.walk (h : Pre c) (h17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz) (h8 : g 8 = reg c.m0 .r8)
    (hs : SameOutside d.dmem d'.dmem (WalkW g)) (hk : Kept d.dmem d'.dmem) {f : Buf} (hm : c.Mid f d) :
    c.Mid f d' := by
  obtain ⟨σ', lines', hD, hH, hit, hw, hro⟩ := hm
  have hX := fun q ↦ h.walkW (q := q) h17 h8
  exact ⟨σ', lines', hD.keep h hk hs hX, hD.heap_keep h hH hk hs hX, Call.it_walk h h17 h8 hs hit,
    Call.WinAt.walk h h17 h8 hs hw, hro.walk h h17 h8 hs⟩

/-- **At a return**, the memory survives a walk's writes. -/
theorem Call.Ends.walk (h : Pre c) (h17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz) (h8 : g 8 = reg c.m0 .r8)
    (hs : SameOutside d.dmem d'.dmem (WalkW g)) (hk : Kept d.dmem d'.dmem) (he : c.Ends d) : c.Ends d' := by
  obtain ⟨bs, σ', lines', hD, hH, hB, hw, hit⟩ := he
  have hX := fun q ↦ h.walkW (q := q) h17 h8
  exact ⟨bs, σ', lines', hD.keep h hk hs hX, hD.heap_keep h hH hk hs hX, hB, Call.WinAt.walk h h17 h8 hs hw,
    Call.it_walk h h17 h8 hs hit⟩

/-- The message's words are off `transform`'s stack and the source. -/
theorem Pre.msg_apart (h : Pre c) {q : BitVec 64} (hq : InRange c.a.msgPtr (8 * c.a.msg.length) q) :
    ¬ scratch c.m0 c.S q ∧ ¬ InRange c.a.src 32 q := by
  obtain ⟨-, -, hRt, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, hR, -⟩ := h.pre
  have hA := (List.pairwise_append.mp (List.pairwise_append.mp (List.pairwise_cons.mp hR.2).2).1).1
  have h2 : [(c.a.src, 32), (c.a.msgPtr, 8 * c.a.msg.length)].Pairwise fun x y ↦ Apart x.1 x.2 y.1 y.2 :=
    hA.sublist (.cons _ (.cons _ (.cons _ (.cons_cons _ (.cons_cons _ (List.nil_sublist _))))))
  have hsrc := (hR.1 _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))))))).1
  have hms := (hR.1 _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self))))))))).1
  have hnw : NoWrap (rspOf c.m0 - BitVec.ofNat 64 c.S) (c.S + 8) := by
    have := hRt.1.2.1
    have := hRt.1.1
    have := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf c.m0) (n := c.S) hRt.1.1
    unfold NoWrap
    omega
  have hap := (List.pairwise_cons.mp h2).1 _ List.mem_cons_self
  exact ⟨fun hs ↦ not_both_of_apart hms.2 hms.1 hnw hq (scratch_ret hs),
    fun hs ↦ not_both_of_apart hap hsrc.1 hms.1 hs hq⟩

/-- The message survives a walk's writes. -/
theorem Call.MsgAt.walk (h : Pre c) (h17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz) (h8 : g 8 = reg c.m0 .r8)
    (hs : SameOutside d.dmem d'.dmem (WalkW g)) (hm : c.MsgAt d.dmem) : c.MsgAt d'.dmem :=
  ⟨hm.1, fun i hi ↦ by
    have hin := ProverAsm.Commit.X64.inRange_add c.a.msgPtr
      (by rwa [ProverAsm.Commit.X64.Twiddle.length_flatMap_toBytes] at hi)
    rw [hs _ (Pre.not_walkW h17 h8 h (h.msg_apart hin).1 (h.msg_apart hin).2)]
    exact hm.2 i hi⟩

/-- **Inside the loop**, the memory survives a walk's writes. -/
theorem Call.GPh.walk (h : Pre c) (h17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz) (h8 : g 8 = reg c.m0 .r8)
    (hs : SameOutside d.dmem d'.dmem (WalkW g)) (hk : Kept d.dmem d'.dmem) {L : Nat} (hP : c.GPh L d) :
    c.GPh L d' := by
  obtain ⟨⟨pool, f, z, hT, hm⟩, hg⟩ := hP
  exact ⟨⟨pool, f, z, hT, hm.walk h h17 h8 hs hk⟩, Call.MsgAt.walk h h17 h8 hs hg⟩

/-- **A phase's memory** survives a walk's writes. -/
theorem Call.PhN.walk (h : Pre c) (h17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz) (h8 : g 8 = reg c.m0 .r8)
    (hs : SameOutside d.dmem d'.dmem (WalkW g)) (hk : Kept d.dmem d'.dmem) :
    ∀ n, c.PhN n d → c.PhN n d'
  | 0, ⟨⟨f, hm⟩, hg⟩ => ⟨⟨f, hm.walk h h17 h8 hs hk⟩, Call.MsgAt.walk h h17 h8 hs hg⟩
  | 1, ⟨⟨f, hm⟩, hg⟩ => ⟨⟨f, hm.walk h h17 h8 hs hk⟩, Call.MsgAt.walk h h17 h8 hs hg⟩
  | 2, ⟨⟨pool, f, z, hT, hm⟩, hg⟩ => ⟨⟨pool, f, z, hT, hm.walk h h17 h8 hs hk⟩, Call.MsgAt.walk h h17 h8 hs hg⟩
  | 3, ⟨pool, f, z, hT, hm⟩ => ⟨pool, f, z, hT, hm.walk h h17 h8 hs hk⟩
  | 4, ⟨h1, h2⟩ => ⟨fun hf ↦ ⟨(h1 hf).1.walk h h17 h8 hs hk, (h1 hf).2.walk h h17 h8 hs⟩, fun hf ↦
      let ⟨pool, f, z, hT, hm⟩ := h2 hf
      ⟨pool, f, z, hT, hm.walk h h17 h8 hs hk⟩⟩
  | _ + 5, he => Call.Ends.walk (c := c) h h17 h8 hs hk he

end

/-! ## The instance -/

section
variable [Host] {c : Call}

/-- **At `c66`** nothing is done, and the window holds what it holds. -/
theorem Pre.mid_entry (h : Pre c) {d : MachineData} (hfr : c.Fr0 d) (hk : Kept c.m0.dmem d.dmem) :
    c.Mid (winBuf d.dmem c.a.w c.a.numNtts c.a.firstRow) d := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, hwin, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, hIDP, -, -, -, -⟩ := h.pre
  have hX : ∀ q, InRange (rspOf c.m0 - BitVec.ofNat 64 fsz) fsz q → scratch c.m0 c.S q ∨ c.Wr q :=
    fun q hq ↦ .inl (h.frame_scratch hq)
  have hD := h.doneAt_start.keep h hk hfr hX
  refine ⟨c.σ, c.sc.lines, hD, h.doneAt_start.heap_keep h h.heap_start hk hfr hX, ?_, fun r hr l hl i hi ↦ ?_,
    fun q hq ↦ hfr _ fun hs ↦ (h.ro_apart hq).1 (h.frame_scratch hs)⟩
  · refine hIDP.2.2.2.2.of_agree fun i hi ↦ ?_
    obtain rfl : i = 0 := by omega
    rw [show c.sc.tbs 0 + addrOf inTaskDtpoffLabel + BitVec.ofNat 64 0 = c.itA from BitVec.add_zero _]
    exact hfr _ fun hq ↦ h.it_apart.1 (h.frame_scratch hq)
  · have e : winBuf d.dmem c.a.w c.a.numNtts c.a.firstRow (c.a.firstRow + r) l =
        K.ofLane (UInt64.ofNat (wordOf d.dmem (off c.a.w (8 * (r * c.a.numNtts + l))) 8)) := by
      unfold winBuf winAddr
      rw [Nat.add_sub_cancel_left]
    have hi8 : i < 8 := by simpa [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes] using hi
    have hm : Mapped d.dmem (off c.a.w (8 * (r * c.a.numNtts + l))) 8 := fun u hu ↦ by
      have hin := win_byte (c := c) hr hl hu
      rw [← ProverAsm.Runtime.eq_add_off (a := c.a.w) (q := off c.a.w _ + _)]
      exact hk _ (hwin.2.2.2.2.2.2.2 _ hin)
    rw [HandOver.byte_of_wordOf hm hi8, ← List.getElem?_eq_getElem hi, e]

/-- The message's words at the entry. -/
theorem Pre.msgAt (h : Pre c) : c.MsgAt c.m0.dmem := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hk, -⟩ := h.pre
  exact hk

/-- **At `c66`** the message is as at the entry. -/
theorem Pre.msgAt_entry (h : Pre c) {d : MachineData} (hfr : c.Fr0 d) :
    c.MsgAt d.dmem :=
  ⟨h.msgAt.1, fun i hi ↦ by
    have hin := ProverAsm.Commit.X64.inRange_add c.a.msgPtr
      (by rwa [ProverAsm.Commit.X64.Twiddle.length_flatMap_toBytes] at hi)
    rw [hfr _ fun hq ↦ (h.msg_apart hin).1 (h.frame_scratch hq)]
    exact h.msgAt.2 i hi⟩

/-- **The phase-memory part meets what the walks need of it.** -/
theorem pm_ok : PMOk c c.pm where
  frame := by
    rintro i j g g' d d' hE hg hs hk ⟨h, h17, h8, hP⟩
    refine ⟨h, (hg 17 (.inl (by decide))).trans h17, (hg 8 (.inl (by decide))).trans h8, ?_⟩
    rcases hE with rfl | ⟨hE, hok⟩
    · have e80 := hg 80 (.inr ⟨rfl, by decide, by decide⟩)
      have e83 := hg 83 (.inr ⟨rfl, by decide, by decide⟩)
      unfold Call.memAt at hP ⊢
      rw [e80, e83]
      split
      · exact Call.GPh.walk h h17 h8 hs hk (by rwa [ite_eq_left ‹_›] at hP)
      · rw [ite_eq_right ‹_›] at hP
        split
        · exact Call.GPh.walk h h17 h8 hs hk (by rwa [ite_eq_left ‹_›] at hP)
        · rw [ite_eq_right ‹_›] at hP
          exact Call.PhN.walk h h17 h8 hs hk _ hP
    · have hn : ∀ {i j : Nat}, (i, j) ∈ pmEdges → i ∉ segCuts ∧ j ∉ segCuts := fun he ↦ by
        simp only [pmEdges, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at he
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      rw [c.memAt_eq (hn hE).1] at hP
      rw [c.memAt_eq (hn hE).2]
      exact Call.PhN.edge hE hok (Call.PhN.walk h h17 h8 hs hk _ hP)
  entry := fun h g d h17 h8 hfr hk ↦ ⟨h, h17, h8, by
    rw [c.memAt_eq (by decide)]; exact ⟨⟨_, h.mid_entry hfr hk⟩, h.msgAt_entry hfr⟩⟩

/-- **The returns get `Call.Ends`** from the phase-memory part. -/
theorem pm_exit : PMExit c c.pm where
  e1160 := fun g d ⟨_, _, _, hP⟩ hf ↦ by
    rw [c.memAt_eq (i := 1160) (by decide)] at hP
    exact (hP.1 hf).1
  e1417 := fun g d ⟨_, _, _, hP⟩ ↦ by
    rw [c.memAt_eq (i := 1417) (by decide)] at hP
    exact hP

end

end

end ProverX64V3Clmul.Ntt.Transform
