module

public import ProverX64V3Clmul.Ntt.HandOver.InlWalks
public import ProverX64V3Clmul.Ntt.HandOver.Loop
public import ProverX64V3Clmul.Ntt.Transform.SegKit
public import ProverX64V3Clmul.Ntt.Transform.KitHo
public import ProverAsm.Heavy

/-!
# `transform`'s copy of `hand_over`'s task loop: the inline path of the hand-over's dispatch

`transform` inlines `hand_over`'s closure on the hand-over's dispatch's inline path (`hoK`, from
directive 1356): with fewer than two tasks or threads it runs the tasks `[0, n)` itself, calling the
sink once a task, then clears `IN_TASK` (1414) and goes on at the dispatch's end (1417).

`ho_inl_spec` (`HoInlSpec`): from the inline path's head (`AtInl`), under the kit's facts at the
dispatch's head (`KitAt`) and the job's (`HoJobAt`, `HandOverSpec`'s hypotheses on the job
`a : HoArgs` and its facts at the head), the machine reaches a stop entry or the dispatch's end
(`AtDoneK`) with the site's facts `hoVal a n`: memory on the job's bytes the tasks' effects in order
up to the sink's `Same`, the job's heap in place. The tasks run as `HandOver.loop` (the same proof as
`handOver_spec`'s), on the loop's context `hoCtx` at the loop's head: the kit's frame from its `8`,
the loop's writes `Stk` the frame's lowest `16` bytes and the callees' stack.
-/

namespace ProverX64V3Clmul.Ntt.HandOver

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs LeanVM.Parameters
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Ntt.Transform (hoK hoRs KitAt sites_ok)
open ProverX64V3Clmul.Ntt.AdditiveNttF64Transform (code)

@[expose] public section

/-- **The hand-over's dispatch's facts** (`DispPost`'s `Val`) of a run of its `n` tasks from `m` to
`m'`: memory on the job's bytes (`Jc`), the heap's blocks at `m` and the blocks new and kept (`NewLive`, whose
contents are the tasks') the tasks' effects in order up to the sink's `Same`; the job's
heap in place with the runtime at `σ'` and the workers' scratches holding `lines'`, gaining only
blocks not live in `σ` or old lines given up (`HeapOld`, `JobSpecInLive`'s), each block newly live in the
heap or a line and the heap dropping none (`LiveInHeap`, as a claim of `HandOverSpec`). -/
def hoVal [Kraken.Labels] (a : HoArgs) (n : Nat) (σ : RtState) (lines : Nat → BitVec 64 × Nat) (σ' : RtState)
    (lines' : Nat → BitVec 64 × Nat) (m m' : MachineData) : Prop :=
  (∃ d, a.j.Same d (loopEff a.body ⟨0, n, 0⟩ m.dmem) ∧
    ∀ q, a.Jc q ∨ HeapAt a.H m.dmem q ∨ NewLive σ σ' a.T lines lines' q → m'.dmem.get? q = d.get? q) ∧
    JobHeap σ' a.T a.tbs a.off lines' a.H m'.dmem ∧ HeapOld a.H σ a.T lines lines' m m' ∧
    LiveInHeap a.T a.H σ lines σ' lines' m m'

/-- **The job's facts at the hand-over's dispatch's head** `d`, the context `c`, the runtime at `σc`
with the lines `lines`, `n` tasks, the output's bytes `Bf`: the job's runtime and workers `c`'s, its
environment's word the frame's at `hoK.data`; `n` its task count; `HandOverSpec`'s hypotheses on the
job (the sink's stack `Ss + 8 ≤ c.S` below the frame); the job's invariant and its tasks' readiness
at `d`; the job's heap in place and its bytes off the runtime's state; the sink's bytes and its heap's
blocks among `Bf`; the job's regions but the environment's word none of the dispatch's writes and off
the kit's lowest `24` frame bytes (the captures lie in `transform`'s frame, so they cannot be among
`Bf`, which is off the call's stack); the workers' `SCRATCH` cells none of the dispatch's writes. -/
structure HoJobAt [Host] (a : HoArgs) (c : DispCtx) (σc : RtState) (lines : Nat → BitVec 64 × Nat)
    (n : Nat) (Bf : BitVec 64 → Prop) (d : MachineData) : Prop where
  rt : a.rt = c.rt
  T : a.T = c.X.T
  tbs : a.tbs = c.X.tbs
  off : a.off = c.X.off
  env : a.env = hoK.e c
  tasks : n = a.held / 2 ^ a.lr
  lr : a.lr ≤ 63
  dvdHeld : 2 ^ a.lr ∣ a.held
  dvdFirst : 2 ^ a.lr ∣ a.firstRow
  fh : a.firstRow + a.held < 2 ^ 64
  ss : a.Ss + 8 ≤ c.S
  nw : ∀ r ∈ a.rs, NoWrap r.1 r.2
  rsJ : ∀ p, InRegions a.rs p → ¬ a.J p
  sink : SinkSpec a.rt a.Ss a.s a.j a.J a.H
  steps : a.j.Steps
  seq : SinkSeq a.j a.J a.H (InRange a.w (8 * (a.held * a.numNtts)))
  heapReads : HeapReads a.J a.H
  inv : a.Inv d.dmem
  ready : a.Ready ⟨0, n, 0⟩ d.dmem
  heap : JobHeap σc a.T a.tbs a.off lines a.H d.dmem
  offRt : ∀ p, a.Jc p → OffRt σc a.T a.tbs a.off lines p
  fresh : ∀ p, RtMem σc a.T lines d.dmem p → a.j.Fresh p
  bf : ∀ q, a.J q ∨ HeapAt a.H d.dmem q → Bf q
  rsOff : ∀ q, InRegions a.rs.tail q → ¬ DispW hoK c d q ∧ ¬ InRange c.base 24 q
  cells : ∀ i < c.X.T, ∀ q, InRange (scratchCell (c.X.tbs i) c.X.off) scratchCellBytes q →
    ¬ DispW hoK c d q

/-- **The hand-over's dispatch's inline path**: from its head (`AtInl`), the kit's facts at the
dispatch's head (`KitAt`, for any site facts `Val`: the path reads only the kit's context facts and the output's
bytes, not `drain`'s contract) and the job's (`HoJobAt`), to a stop entry or the dispatch's end with `hoVal a n`. -/
def HoInlSpec [Host] (k : Nat) (rt : Runtime) (X : DispPool) (Out Bf : BitVec 64 → Prop) (a : HoArgs)
    (PreD : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop) : Prop :=
  ∀ (Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) → MachineData → MachineData →
      Prop) (g : Nat → BitVec 64) (c : DispCtx) (σc : RtState) (lines : Nat → BitVec 64 × Nat) (n Sd Sw : Nat)
    (sh st : MachineState),
    KitAt hoK k Out Bf Val PreD g (g 8) rt X c σc lines n Sd Sw sh.data →
    HoJobAt a c σc lines n Bf sh.data → AtHeadK hoK k c σc lines n sh → AtInl hoK k c hoRs sh.data st →
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ σ' lines', AtDoneK hoK k c σc lines Bf (hoVal a n) sh.data σ' lines' st') st

/-- **The loop's context** at its head `m1`: the job `a` with `c`'s runtime and workers, the tasks
`[0, n)`, the frame from the kit's `8` (`632` bytes), the loop's writes the frame's lowest `16` bytes
and the callees' stack. -/
def hoCtx (a : HoArgs) (c : DispCtx) (σc : RtState) (lines : Nat → BitVec 64 × Nat) (n : Nat)
    (m1 : MachineData) : Ctx :=
  { toHoArgs := { a with rt := c.rt, T := c.X.T, tbs := c.X.tbs, off := c.X.off }, L := inlSite,
    c := ⟨0, n, 0⟩, σ0 := σc, lines := lines, m0 := m1, F := c.base + 8#64,
    Stk := fun q ↦ InRange c.base 16 q ∨ InRange c.lo (c.S - 8) q, mf := m1.dmem, r0 := reg m1 }

end

/-! ## The dispatch's writes and the job's bytes -/

public section

theorem inRange_of_sub {a q : BitVec 64} {o n m : Nat} (ho : o + n ≤ m) (hnw : a.toNat + m ≤ 2 ^ 64)
    (h : InRange (a + BitVec.ofNat 64 o) n q) : InRange a m q := by
  unfold InRange at *
  have e : q - a = q - (a + BitVec.ofNat 64 o) + BitVec.ofNat 64 o := by
    bv_omega
  rw [e, toNat_add_ofNat _ _ (by omega)]
  omega

variable [Host] {c : DispCtx} {σc : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData}

/-- A byte the dispatch writes is the call's stack or a shared byte. -/
theorem dispW_stk (hI : HeadInv hoK c σc lines d) {q : BitVec 64} (h : DispW hoK c d q) :
    hoK.Stk c q ∨ c.X.Shared lines d.dmem q := by
  have hf := hI.fr
  have := hf.top
  have hfsz : hoK.fsz = 640 := rfl
  rcases h with h | h | ⟨s, hs, hin⟩ | h | h
  · exact .inr (shared_it h)
  · exact .inl (hf.frame_stk (low_frame hf h))
  · refine .inl (hf.frame_stk (inRange_of_sub (o := s.1) (n := s.2.1) ?_ hf.top hin))
    have := of_decide_eq_true (List.all_eq_true.mp (show slotsOk hoK = true by decide) s hs)
    omega
  · exact .inr (.inl (.inl h))
  · exact .inl (hf.out_stack h).1

/-- The call's stack and the shared bytes hold no byte of the runtime's GOT slots. -/
theorem got_of_stk (hI : HeadInv hoK c σc lines d) {q : BitVec 64}
    (h : hoK.Stk c q ∨ c.X.Shared lines d.dmem q) : GotApart q 1 := by
  rcases h with h | h
  · exact fun l hl i hi hin ↦ hI.stkGot l hl i hi (by rw [inRange_one.mp hin]; exact h)
  · exact (hI.own q h).2

/-- The environment's word: a frame word off the slots. -/
theorem env_not_dispW (hI : HeadInv hoK c σc lines d) {q : BitVec 64} (h : InRange (hoK.e c) 8 q) :
    ¬ DispW hoK c d q := by
  have hf := hI.fr
  rw [show hoK.e c = c.base + BitVec.ofNat 64 184 from rfl] at h
  obtain ⟨e, hi⟩ := inRange_base h
  rw [← e, add_add_ofNat]
  refine notDispW_frame hI (by omega) (show _ < 640 by omega) fun s hs ↦ ?_
  have hs' : s = (16, 8, .it) ∨ s = (112, 8, .lock) ∨ s = (32, 4, .zero) := by
    simpa [hoK] using hs
  rcases hs' with rfl | rfl | rfl <;> exact offSlot_of hf (by show _ < 640; omega) (by decide) (by dsimp only; omega)

/-- **A frame byte of the job's captures meets `HoJobAt.rsOff`**: a byte of the kit's frame from its `96` (in
`transform`'s frame, where the hand-over's captures lie: `e` at the kit's `96` to `112`, `first_row`, `log_rows`,
the view, the captures' word and the captures from its `136` to `368`), off the lock's slot (`112` to `120`), is
none of the dispatch's writes and off the kit's lowest `24` bytes. These bytes are the call's stack (`hoK.Stk`), so
`HoJobAt` cannot put them among the output's bytes. -/
theorem frame_rsOff (hI : HeadInv hoK c σc lines d) {o : Nat} (h1 : 96 ≤ o) (h2 : o < 640)
    (h3 : o < 112 ∨ 120 ≤ o) :
    ¬ DispW hoK c d (c.base + BitVec.ofNat 64 o) ∧ ¬ InRange c.base 24 (c.base + BitVec.ofNat 64 o) := by
  have hf := hI.fr
  have := hf.top
  have hfsz : hoK.fsz = 640 := rfl
  refine ⟨notDispW_frame hI (by omega) (show o < 640 from h2) fun s hs ↦ ?_, fun hin ↦ ?_⟩
  · have hs' : s = (16, 8, .it) ∨ s = (112, 8, .lock) ∨ s = (32, 4, .zero) := by
      simpa [hoK] using hs
    rcases hs' with rfl | rfl | rfl <;>
      exact offSlot_of hf (by show _ < 640; omega) (by decide) (by dsimp only; omega)
  · rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega),
      hf.base_add (show o < hoK.fsz by rw [hfsz]; exact h2)] at hin
    omega

section
variable {a : HoArgs} {n : Nat} {Bf : BitVec 64 → Prop}

/-- The job's regions are none of the dispatch's writes. -/
theorem rs_not_dispW (hI : HeadInv hoK c σc lines d) (hj : HoJobAt a c σc lines n Bf d) {q : BitVec 64}
    (hq : InRegions a.rs q) : ¬ DispW hoK c d q := by
  obtain ⟨r, hr, hin⟩ := hq
  change r ∈ (a.env, 8) :: a.rs.tail at hr
  rcases List.mem_cons.mp hr with rfl | hr
  · rw [hj.env] at hin
    exact env_not_dispW hI hin
  · exact (hj.rsOff q ⟨r, hr, hin⟩).1

/-- The sink's bytes and its heap's blocks are none of the dispatch's writes. -/
theorem jh_not_dispW (hI : HeadInv hoK c σc lines d) (hj : HoJobAt a c σc lines n Bf d)
    (hbf : ∀ q, Bf q → ¬ hoK.Stk c q ∧ ¬ c.X.Shared lines d.dmem q) {q : BitVec 64}
    (hq : a.J q ∨ HeapAt a.H d.dmem q) : ¬ DispW hoK c d q := fun hw ↦ by
  have := hbf q (hj.bf q hq)
  rcases dispW_stk hI hw with h | h
  · exact this.1 h
  · exact this.2 h

/-- **The loop's hypotheses** at its head `m1`, which keeps the head's memory but the dispatch's
writes. -/
theorem hoCtx_ok {k : Nat} {Out : BitVec 64 → Prop} {PreD : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop}
    {g : Nat → BitVec 64} {Sd Sw : Nat} {sh : MachineState} {rt : Runtime} {X : DispPool}
    {Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) → MachineData → MachineData → Prop}
    (hK : KitAt hoK k Out Bf Val PreD g (g 8) rt X c σc lines n Sd Sw sh.data)
    (hj : HoJobAt a c σc lines n Bf sh.data) {m1 : MachineData} (hk1 : Kept sh.data.dmem m1.dmem)
    (hs1 : SameOutside sh.data.dmem m1.dmem (DispW hoK c sh.data)) :
    (hoCtx a c σc lines n m1).Ok := by
  have hI := hK.inv
  have hf := hI.fr
  have hbf := hK.bf
  have := hf.top; have := hf.lo; have := hf.S8; have := hf.al; have hss := hj.ss
  have hfsz : hoK.fsz = 640 := rfl
  have hseq := hj.seq
  have hag : ∀ p, a.Jc p ∨ HeapAt a.H sh.data.dmem p → m1.dmem.get? p = sh.data.dmem.get? p := fun p hp ↦
    hs1 p (by
      rcases hp with (hr | hJ) | hH
      · exact rs_not_dispW hI hj hr
      · exact jh_not_dispW hI hj hbf (.inl hJ)
      · exact jh_not_dispW hI hj hbf (.inr hH))
  have hH : a.H sh.data.dmem = a.H m1.dmem :=
    hj.heapReads _ _ fun p hp ↦ (hag p (hp.imp .inr id)).symm
  have hbase : (c.base + 8#64).toNat = c.base.toNat + 8 := toNat_add_ofNat _ _ (by omega)
  have hlow : ∀ q, InRange c.base 16 q ∨ InRange c.lo (c.S - 8) q → hoK.Stk c q := fun q hq ↦
    hq.elim (fun h ↦ hf.frame_stk (low_frame hf h)) fun h ↦ (hf.out_stack h).1
  -- The call's stack and the shared bytes are `Safe` at `m1`.
  have hsafe : ∀ q, hoK.Stk c q → Safe σc c.X.T lines m1 a.J a.H q := by
    intro q hq
    have hb : ¬ Bf q := fun hb ↦ (hbf q hb).1 hq
    refine ⟨fun hJ ↦ hb (hj.bf q (.inl hJ)), hI.stkOwn q hq, hk1 q (hI.stkMapped q hq),
      fun b hb' hin ↦ hb (hj.bf q (.inr ⟨b, ?_, hin⟩)),
      fun i hi hin ↦ hI.stackX q hq (.inl (.inr (.inr ⟨i, hi, hin⟩)))⟩
    rw [hH]; exact hb'
  have hframe : ∀ {i : Nat}, i < 632 → c.base + 8#64 + BitVec.ofNat 64 i = c.base + BitVec.ofNat 64 (8 + i) :=
    fun _ ↦ add_add_ofNat _ 8 _
  exact {
    lr := hj.lr
    dvdHeld := hj.dvdHeld
    dvdFirst := hj.dvdFirst
    fh := hj.fh
    nw := hj.nw
    rsJ := hj.rsJ
    sink := by
      have h' := hj.sink
      rw [hj.rt] at h'
      exact sinkSpecR_of_sinkSpec h'
    steps := hj.steps
    seq := hseq
    heapReads := hj.heapReads
    stop_le := le_of_eq hj.tasks
    inv := HoArgs.Inv.of_agree hseq hj.heapReads hj.inv hag
    ready := HoArgs.Ready.of_agree hseq hj.heapReads hj.dvdHeld (le_of_eq hj.tasks) hj.ready hag
    rtAt := RtAt.frame hI.rt hk1 hs1 (fun p hp ↦ (dispW_stk hI hp).elim (fun h ↦ (hsafe p h).2.1) fun h ↦ (hI.own p h).1)
      fun p hp ↦ got_of_stk hI (dispW_stk hI hp)
    tls := fun i hi ↦ ⟨(hI.tls i hi).1.of_sameOutside hk1 hs1 fun u hu _ ↦ hj.cells i hi _ (inRange_add' hu),
      (hI.tls i hi).2.1, (hI.tls i hi).2.2.1, (hI.tls i hi).2.2.2⟩
    heap := fun b hb ↦ by
      have hb : b ∈ a.H sh.data.dmem := by rw [hH]; exact hb
      have h' := hj.heap b hb
      rw [hj.T, hj.tbs, hj.off] at h'
      exact h'
    offRt := fun p hp ↦ by
      have h' := hj.offRt p hp
      rw [hj.T, hj.tbs, hj.off] at h'
      exact h'
    fresh := fun p hp ↦ by
      refine hj.fresh p ?_
      rw [hj.T]
      rcases hp with h1 | h1 | h1
      · exact .inl h1
      · exact .inr (.inl (isNone_of_kept hk1 h1))
      · exact .inr (.inr h1)
    fsz8 := (by decide : 8 ≤ 16)
    frNw := show (c.base + 8#64).toNat + 16 ≤ 2 ^ 64 by omega
    f16 := show (c.base + 8#64).toNat % 16 = 8 by omega
    ssF := show a.Ss ≤ (c.base + 8#64).toNat by omega
    frSafe := fun i hi ↦ by
      have hi : i < 16 := hi
      show Safe σc c.X.T lines m1 a.J a.H (c.base + 8#64 + BitVec.ofNat 64 i)
      rw [hframe (by omega)]
      exact hsafe _ (hf.frame_stack (show 8 + i < hoK.fsz by rw [hfsz]; omega))
    frRs := fun i hi hr ↦ by
      have hi : i < 16 := hi
      refine (hj.rsOff _ hr).2 ?_
      show InRange c.base 24 (c.base + 8#64 + BitVec.ofNat 64 i)
      rw [hframe (by omega)]
      exact inRange_add' (by omega)
    stkSafe := fun p hp ↦ hsafe p (hlow p hp)
    stkGot := fun p hp ↦ got_of_stk hI (.inl (hlow p hp))
    stkRs := fun p hp hr ↦ rs_not_dispW hI hj hr (hp.elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr (.inr (.inr h))))
    stkCell := fun p hp i hi hin ↦ hj.cells i hi p hin
      (hp.elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr (.inr (.inr h))))
    slotStk := fun i hi ↦ by
      refine .inl ?_
      show InRange c.base 16 (c.base + 8#64 + BitVec.ofNat 64 i)
      rw [hframe (by omega)]
      exact inRange_add' (by omega)
    sinkStk := fun p h1 h2 ↦ by
      change (c.base + 8#64).toNat - a.Ss ≤ p.toNat at h1
      change p.toNat < (c.base + 8#64).toNat at h2
      by_cases hp : c.base.toNat ≤ p.toNat
      · exact .inl (by rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]; omega)
      · exact .inr (by rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]; omega) }

end

end

/-! ## The inline path -/

public section

variable [Host] {k : Nat}

/-- The site's facts with no task: the head's memory, the job's heap there. -/
theorem hoVal_zero {a : HoArgs} {c : DispCtx} {σc : RtState} {lines : Nat → BitVec 64 × Nat}
    {Bf : BitVec 64 → Prop} {d : MachineData} (hj : HoJobAt a c σc lines 0 Bf d) :
    hoVal a 0 σc lines σc lines d d := by
  exact ⟨⟨d.dmem, hj.seq.refl _, fun _ _ ↦ rfl⟩, hj.heap, fun _ hb ↦ .inl hb,
    fun b hb hn ↦ .inr (hn.resolve_left fun h ↦ h hb), fun _ hb ↦ hb⟩

/-- **The hand-over's dispatch's inline path meets `HoInlSpec`.** -/
theorem ho_inl_spec (hp : Placed code k) {Out Bf : BitVec 64 → Prop} {a : HoArgs}
    {PreD : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop} {rt : Runtime} {X : DispPool} :
    HoInlSpec k rt X Out Bf a PreD := by
  intro Val g c σc lines n Sd Sw sh st hK hj hh hi
  have hI := hh.inv
  have hf := hI.fr
  have hsl : slotsOk hoK = true := by decide
  have := hf.lo; have := hf.top; have := hf.f16; have := hf.S8; have := hf.al
  have hfsz : hoK.fsz = 640 := rfl
  have hS0 : ∀ q, hoK.Stk c q → ¬ c.X.Shared lines sh.data.dmem q := hI.stackX
  have hhs : ∀ s ∈ hoK.hslots, s ∈ hoK.slots := fun s hs ↦
    of_decide_eq_true (List.all_eq_true.mp (show hslotsOk hoK = true by decide) s hs)
  have hsl8 : ∀ s ∈ hoK.slots, 16 ≤ s.1 ∧ s.1 + s.2.1 ≤ (hoK.fsz - 8) ∧ 0 < s.2.1 ∧ s.2.1 ≤ 8 := fun s hs ↦
    of_decide_eq_true (List.all_eq_true.mp hsl s hs)
  have hfrIt : ∀ {o : Nat}, o < hoK.fsz → c.base + BitVec.ofNat 64 o ≠ c.X.it := fun ho e ↦
    hS0 _ (hf.frame_stack ho) (shared_it e)
  have hstat : ∀ {d : DataMem} {sl : List (Nat × Nat × DVal)}, PubKeep hoK c sl sh.data d →
      ∀ {q : BitVec 64}, 2 ≤ c.X.T → ProverX64V3Clmul.Runtime.Statics q →
        d.get? q = sh.data.dmem.get? q := fun hk _ hT hq ↦ by
    obtain ⟨a, b, e⟩ := statics_shared hI hT hq
    exact hk.shared hI a b e
  have hitR : itROk hoK [(.rbp, .kept .rbp)] [] = true := rfl
  have hwC : run code Transform.jt clrCuts hoK.clear (clrS hoK []) =
      some ((run code Transform.jt clrCuts 1414 (clrS hoK [])).getD []) :=
    hiClr.trans (by rw [hiClr]; rfl)
  -- The inline path's head.
  let env0 : Env := Env.ofMachine st.data [(c.base, hoK.fsz)]
  have hwf0 : env0.WF :=
    Env.wf_of ⟨⟨fun i hi' ↦ hi.keep.kept _ (hI.stkMapped _ (hf.frame_stack hi')), hf.frame_nw⟩, trivial⟩
      (List.pairwise_singleton _ _)
  have hm0 : Match env0 (inlS 640) st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨by
      show rspOf st.data = c.base + BitVec.ofInt 64 16
      rw [hi.rsp]; rfl, trivial⟩ trivial trivial trivial
  have hr14 : reg st.data .r14 = BitVec.ofNat 64 n :=
    (hi.regs (.r14, .reg .r14) (by simp [hoRs])).trans hh.cnt
  have hrbp : reg st.data .rbp = reg sh.data .rbp := hi.regs (.rbp, .reg .rbp) (by simp [hoRs])
  obtain ⟨hmem0, hrsp0, hmem1, hrsp1, hrbx1, hr151, hr141, hrbp0, hrbp1⟩ := inlEntry_ok
  refine walk_then hp hiEntry hwf0.toWFRo ⟨trivial, trivial, trivial⟩ hi.pc hm0
    ⟨fun s1 ⟨hm1, hc1, hpc1⟩ ↦ ?_, fun s1 ⟨hm1, hc1, hpc1⟩ ↦ ?_, trivial⟩
  · -- No task: the clear.
    have hn0 : n = 0 := by
      have h1 : hoK.cI.eval env0 = true := hc1.1
      change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg st.data .r14) (reg st.data .r14))
        (BitVec.ofNat 64 0) = true at h1
      rw [hr14] at h1
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self] at h1
      rw [ProverX64V3Clmul.Calib.eq_ofNat hh.nLt (by decide)] at h1
      simpa using h1
    subst hn0
    have hd1 : s1.data.dmem = st.data.dmem := hm1.dmem_eq hwf0 hmem0
    have hkd1 : Kept sh.data.dmem s1.data.dmem := fun q hq ↦ by rw [hd1]; exact hi.keep.kept q hq
    have hsl1 : ∀ s ∈ hoK.hslots, WordAt s1.data.dmem (c.base + BitVec.ofNat 64 s.1) s.2.1
        (s.2.2.eval c sh.data).toNat := fun s hs ↦ by rw [hd1]; exact hi.keep.slots s hs
    have hff1 : ∀ o, frameFree hoK o 8 = true → ∀ i < 8,
        s1.data.dmem.get? (c.base + BitVec.ofNat 64 (o + i)) =
          sh.data.dmem.get? (c.base + BitVec.ofNat 64 (o + i)) := fun o hfr i hi' ↦ by
      have hf' := hfr
      simp only [frameFree, Bool.and_eq_true, decide_eq_true_eq] at hf'
      rw [hd1]
      exact frame_same hI hi.keep (by omega) (by omega) (offSlots_of_free hI.fr hsl hfr hi')
    have hsl1' : ∀ s ∈ hoK.hslots, s.2.1 = 8 → WordAt s1.data.dmem (c.base + BitVec.ofNat 64 s.1) 8
        (s.2.2.eval c sh.data).toNat := fun s hs h8 ↦ by rw [← h8]; exact hsl1 s hs
    have hregs1 : ∀ r ∈ [((.rbp : Reg64), DVal.kept .rbp)], reg s1.data r.1 = r.2.eval c sh.data := by
      intro r hr
      rw [List.mem_singleton.mp hr]
      exact (hm1.regs _ _ hrbp0).trans hrbp
    have hrsp1' : rspOf s1.data = c.base + 16#64 := (hm1.regs _ _ hrsp0).trans rfl
    refine Eventually.bind (clear_step hp hh hitR hwC clr_ok hpc1 hrsp1' hkd1
      (fun h ↦ itW_of hh h hsl1' hff1) hregs1 hsl1' hff1) fun s3 h3 ↦ .done _ (.inr ⟨σc, lines, ?_⟩)
    obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := h3
    have hpa : 2 ≤ c.X.T → PoolAt c.X.p c.X.wp c.X.T s3.data.dmem ∧
        ∀ q, InRange c.X.wp (workerBytes * c.X.T) q → s3.data.dmem.get? q = sh.data.dmem.get? q :=
      fun hT ↦ pool_of_agree hh hT fun q hq ↦ by
        have PP := hI.pool hT
        rcases hq with hq | hq
        · rw [e6 q fun e ↦ PP.itApart (e ▸ hq), hd1]
          exact hi.pool q hT hq
        · rw [e6 q fun e ↦ hI.pub.itStatics (e ▸ hq), hd1]
          exact hstat hi.keep hT hq
    exact done_of (m := sh.data) (m' := sh.data) (S := 0) (X := fun _ ↦ False) (Bf := Bf) (sh := sh)
      (fun _ h ↦ h) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (rtStep_refl hI) (fun _ h ↦ h)
      (fun _ _ ↦ rfl) (fun q hq ↦ absurd (show _ < 0 from hq) (Nat.not_lt_zero _))
      (fun _ hq ↦ hq.elim) (hoVal_zero hj) (fun q hq ↦ e5 q (hkd1 q hq)) (W3 := PubSet hoK c sh.data)
      (fun q hq ↦ (e6 q fun e ↦ hq (.inl e)).trans (by rw [hd1]; exact hi.keep.same q hq))
      (fun _ h ↦ h)
      (fun q hq hin ↦ (e6 q fun e ↦ hq (.inl e)).trans (by rw [hd1]; exact hi.keep.frame q hq hin))
      (fun s hs ↦ (hsl1 s hs).of_agree fun i hi' ↦ by
        have := hsl8 s (hhs s hs)
        rw [add_add_ofNat]
        exact e6 _ (hfrIt (by omega)))
      e7 (fun hT ↦ (hpa hT).1) (fun hT ↦ (hpa hT).2) e1 e2 (e3.trans (hm1.df.trans hi.df)) e4
  · -- The tasks, then the clear.
    have hn0 : n ≠ 0 := by
      have h1 : hoK.cI.eval env0 = false := hc1.1
      change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg st.data .r14) (reg st.data .r14))
        (BitVec.ofNat 64 0) = false at h1
      rw [hr14] at h1
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self] at h1
      rw [ProverX64V3Clmul.Calib.eq_ofNat hh.nLt (by decide)] at h1
      simpa using h1
    have hd1 : s1.data.dmem = st.data.dmem := hm1.dmem_eq hwf0 hmem1
    have hk1 : Kept sh.data.dmem s1.data.dmem := fun q hq ↦ by rw [hd1]; exact hi.keep.kept q hq
    have hs1 : SameOutside sh.data.dmem s1.data.dmem (DispW hoK c sh.data) := fun q hq ↦ by
      rw [hd1]
      by_cases hin : InRange c.base hoK.fsz q
      · exact hi.keep.frame q hq hin
      · refine hi.keep.same q fun h' ↦ ?_
        rcases h' with h' | h' | h' | h'
        · exact hq (.inl h')
        · exact hin h'
        · exact hq (.inr (.inr (.inr (.inl h'))))
        · exact hq (.inr (.inr (.inr (.inr h'))))
    have hok := hoCtx_ok hK hj hk1 hs1
    set x := hoCtx a c σc lines n s1.data with hx
    have hseq := hok.seq
    -- The loop's head.
    have hd : Head x (fun _ ↦ False) σc 0 s1.data := by
      refine ⟨Nat.le_refl _, Nat.pos_of_ne_zero hn0, (hm1.regs _ _ hr151).trans rfl, ?_, ?_, ?_,
        fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
        acc_start hseq.refl hok.rtAt hok.heapLive fun i hi hpos ↦ (hok.tls i hi).2.1 hpos, hm1.df.trans hi.df⟩
      · exact (hm1.regs _ _ hr141).trans hr14
      · refine (hm1.regs _ _ hrbx1).trans ?_
        have hu : UsizeAt s1.data.dmem x.env x.e.toNat := hok.inv.1.1
        rw [show x.env = c.base + BitVec.ofNat 64 184 from hj.env, hd1] at hu
        show env0.load 0 184 8 = x.e
        rw [load_usize hu, ofNat_toNat']
      · refine (hm1.regs _ _ hrsp1).trans ?_
        show c.base + BitVec.ofInt 64 16 = c.base + 8#64 + 8#64
        rw [BitVec.add_assoc]; rfl
    refine (loop hok inlCode hp n 0 _ _ s1 (show n - 0 ≤ n by omega) hd hpc1 hok.readyE_start).bind fun s2 h2 ↦ ?_
    rcases h2 with hs2 | ⟨hpc2, hex⟩
    · exact .done _ (.inl hs2)
    obtain ⟨⟨G, σ', acc⟩, hrsp2, hsv2, hfr2, hkeep2, hwr2, hdf2⟩ := hex
    obtain ⟨⟨dd, hdd, hso⟩, hst, hheap, hold, hnl, hmono⟩ := hok.exit_post acc hkeep2
    have hk2 : Kept s1.data.dmem s2.data.dmem := acc.kept
    have hH1 : a.H sh.data.dmem = a.H s1.data.dmem := hj.heapReads _ _ fun p hp ↦ by
      rw [hd1]
      refine (hi.keep.same p fun hx ↦ ?_).symm
      have hnd : ¬ DispW hoK c sh.data p := jh_not_dispW hI hj hK.bf hp
      rcases hx with hx | hx | hx | hx
      · exact hnd (.inl hx)
      · exact (hK.bf p (hj.bf p hp)).1 (hf.frame_stk hx)
      · exact hnd (.inr (.inr (.inr (.inl hx))))
      · exact hnd (.inr (.inr (.inr (.inr hx))))
    -- The frame from the kit's `16` is the loop head's: none of the loop's writes (`Wr`), with the sink's calls.
    have frame2 : ∀ {o : Nat}, 16 ≤ o → o < 640 →
        s2.data.dmem.get? (c.base + BitVec.ofNat 64 o) = st.data.dmem.get? (c.base + BitVec.ofNat 64 o) :=
      fun {o} h16 ho ↦ by
        have ho' : o < hoK.fsz := by rw [hfsz]; exact ho
        have hst : hoK.Stk c (c.base + BitVec.ofNat 64 o) := hf.frame_stack ho'
        have hb : ¬ Bf (c.base + BitVec.ofNat 64 o) := fun hb ↦ (hK.bf _ hb).1 hst
        have hbo := hf.base_add ho'
        rw [← hd1]
        refine hwr2 _ fun hw ↦ ?_
        rcases hw with h | h | ⟨b, hb', hin⟩ | h | h | ⟨i, hi', h⟩
        · rcases h with h | h
          · rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hbo] at h
            omega
          · rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hbo] at h
            omega
        · exact hb (hj.bf _ (.inl h))
        · refine hb (hj.bf _ (.inr ⟨b, ?_, hin⟩))
          rw [hH1]; exact hb'
        · exact hI.stkOwn _ hst h
        · exact not_isNone_of_isSome (hk1 _ (hI.stkMapped _ hst)) h
        · exact hI.stackX _ hst (.inl (.inr (.inr ⟨i, hi', h⟩)))
    have hsl2 : ∀ s ∈ hoK.hslots, WordAt s2.data.dmem (c.base + BitVec.ofNat 64 s.1) s.2.1
        (s.2.2.eval c sh.data).toNat := fun s hs ↦ (hi.keep.slots s hs).of_agree fun i hi' ↦ by
      have := hsl8 s (hhs s hs)
      rw [add_add_ofNat]
      exact frame2 (by omega) (by omega)
    have hff2 : ∀ o, frameFree hoK o 8 = true → ∀ i < 8,
        s2.data.dmem.get? (c.base + BitVec.ofNat 64 (o + i)) =
          sh.data.dmem.get? (c.base + BitVec.ofNat 64 (o + i)) := fun o hfr i hi' ↦ by
      have hf' := hfr
      simp only [frameFree, Bool.and_eq_true, decide_eq_true_eq] at hf'
      rw [frame2 (by omega) (by omega)]
      exact frame_same hI hi.keep (by omega) (by omega) (offSlots_of_free hI.fr hsl hfr hi')
    have hsl2' : ∀ s ∈ hoK.hslots, s.2.1 = 8 → WordAt s2.data.dmem (c.base + BitVec.ofNat 64 s.1) 8
        (s.2.2.eval c sh.data).toNat := fun s hs h8 ↦ by rw [← h8]; exact hsl2 s hs
    have hregs2 : ∀ r ∈ [((.rbp : Reg64), DVal.kept .rbp)], reg s2.data r.1 = r.2.eval c sh.data := by
      intro r hr
      rw [List.mem_singleton.mp hr]
      exact (hsv2 .rbp (by simp)).trans ((hm1.regs _ _ hrbp1).trans hrbp)
    have hrsp2' : rspOf s2.data = c.base + 16#64 := by
      show reg s2.data .rsp = _
      rw [hrsp2]
      show c.base + 8#64 + 8#64 = _
      rw [BitVec.add_assoc]; rfl
    have hkd2 : Kept sh.data.dmem s2.data.dmem := fun q hq ↦ hk2 q (hk1 q hq)
    -- The loop keeps the shared bytes.
    have hshared : ∀ q, c.X.Fixed sh.data.dmem q → s2.data.dmem.get? q = s1.data.dmem.get? q :=
      fun q hqf ↦ hwr2 q fun hw ↦ by
        have hq := DispPool.shared_of_fixed (lines := lines) hqf
        have hb : ¬ Bf q := fun hb ↦ (hK.bf q hb).2 hq
        rcases hw with h | h | h | h | h | ⟨i, hi', h⟩
        · exact hS0 q (h.elim (fun h ↦ hf.frame_stk (low_frame hf h)) fun h ↦ (hf.out_stack h).1) hq
        · exact hb (hj.bf q (.inl h))
        · obtain ⟨b, hb', hin⟩ := h
          refine hb (hj.bf q (.inr ⟨b, ?_, hin⟩))
          rw [hH1]; exact hb'
        · exact (hI.own q hq).1 h
        · exact not_isNone_of_isSome (hk1 q (hI.mapped q hq)) h
        · exact hI.linesApart i hi' q h hqf
    refine Eventually.bind (clear_step hp hh hitR hwC clr_ok hpc2 hrsp2' hkd2
      (fun h ↦ itW_of hh h hsl2' hff2) hregs2 hsl2' hff2) fun s3 h3 ↦ .done _ (.inr ⟨σ', lines, ?_⟩)
    obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := h3
    have hrsp1' : rspOf s1.data = c.base + 16#64 := (hm1.regs _ _ hrsp1).trans rfl
    have hb16 : (c.base + 16#64).toNat = c.base.toNat + 16 := toNat_add_ofNat _ _ (by omega)
    have hscr : ∀ q, scratch s1.data (c.S + 8) q ↔ InRange c.base 16 q ∨ InRange c.lo (c.S - 8) q := by
      intro q
      rw [scratch_iff' (by rw [hrsp1', hb16]; omega) (by rw [hrsp1', hb16]; omega), hrsp1', hb16,
        ProverX64V3Clmul.Runtime.inRange_iff (by omega), ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
      omega
    have hpa : 2 ≤ c.X.T → PoolAt c.X.p c.X.wp c.X.T s3.data.dmem ∧
        ∀ q, InRange c.X.wp (workerBytes * c.X.T) q → s3.data.dmem.get? q = sh.data.dmem.get? q :=
      fun hT ↦ pool_of_agree hh hT fun q hq ↦ by
        have PP := hI.pool hT
        rcases hq with hq | hq
        · rw [e6 q fun e ↦ PP.itApart (e ▸ hq), hshared q (.inl ⟨hT, hq⟩), hd1]
          exact hi.pool q hT hq
        · rw [e6 q fun e ↦ hI.pub.itStatics (e ▸ hq), hshared q (.inr (.inr (.inl hq))), hd1]
          exact hstat hi.keep hT hq
    have hval : hoVal a n σc lines σ' lines s1.data s2.data := by
      refine ⟨⟨dd, hdd, fun q hq ↦ hso q fun h' ↦ ?_⟩, ?_⟩
      · rcases hq with hq | ⟨b, hb, hin⟩ | hN
        rotate_left
        · -- a byte of the heap's blocks at the call: off the stack, none the runtime could change
          rcases h' with h' | ⟨hrm, -⟩
          · exact (hok.stkSafe q h').2.2.2.1 b hb hin
          · obtain ⟨hlive, hoff⟩ := hok.heap b hb
            rcases hrm with h1 | h1 | ⟨i, hi', h1⟩
            · exact (hoff q hin).1 h1
            · have hmap := (hok.rtAt.2.1.2.2 b hlive).1 _ hin
              rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at hmap
              exact not_isNone_of_isSome hmap h1
            · exact (hoff q hin).2.2 i hi' (.inr h1)
        · -- a byte of a block new and kept: memory the runtime could change, off the stack
          have hN' : NewLive x.σ0 σ' x.T x.lines x.lines q := by rw [hj.T] at hN; exact hN
          rcases h' with h' | ⟨-, h'⟩
          · obtain ⟨-, hown, hmap, -, hline⟩ := hok.stkSafe q h'
            obtain ⟨b, hb, hnew, -, hin⟩ := hN'
            rcases hnew with hn | ⟨i, hi', rfl⟩
            · rcases hst.2.2.2.2.2 b hb hn q hin with h1 | h1 | ⟨i, hi', h1⟩
              · exact hown h1
              · exact not_isNone_of_isSome hmap h1
              · exact hline i hi' h1
            · exact hline i hi' hin
          · exact h' hN'
        rcases h' with h' | ⟨hrm, -⟩
        · rcases hq with hr | hJ
          · exact hok.stkRs q h' hr
          · exact (hok.stkSafe q h').1 hJ
        · have hoff := hj.offRt q hq
          rw [hj.T, hj.tbs, hj.off] at hoff
          rcases hrm with h1 | h1 | ⟨i, hi', hin⟩
          · exact hoff.1 h1
          · have hmap : (s1.data.dmem.get? q).isSome := by
              rcases hq with hr | hJ
              · exact Ctx.Ok.rs_mapped hok.inv hr
              · exact hseq.mapped _ q hok.inv.2.2.2.2.2.2.1 hJ
            exact not_isNone_of_isSome hmap h1
          · exact hoff.2.2 i hi' (.inr hin)
      · rw [hj.T, hj.tbs, hj.off]
        exact ⟨hheap, fun b hb ↦ (hold b hb).imp_right .inl, hnl, hmono⟩
    exact done_of (m := s1.data) (m' := s2.data) (S := c.S + 8) (X := fun _ ↦ False) (Bf := Bf) (sh := sh)
      hk1 (fun q hq ↦ by rw [hd1]; exact hi.keep.same q hq) (fun q hq hin ↦ by rw [hd1]; exact hi.keep.frame q hq hin)
      hst hk2
      (fun q hq ↦ hwr2 q fun hw ↦ hq (by
        rcases hw with h | h | h | h | h | h
        · exact .inl ((hscr q).mpr h)
        · exact .inr (.inr (.inl (hj.bf q (.inl h))))
        · obtain ⟨b, hb', hin⟩ := h
          refine .inr (.inr (.inl (hj.bf q (.inr ⟨b, ?_, hin⟩))))
          rw [hH1]; exact hb'
        · exact .inr (.inr (.inr (.inl h)))
        · exact .inr (.inr (.inr (.inr (.inl h))))
        · exact .inr (.inr (.inr (.inr (.inr h))))))
      (fun q hq ↦ (hscr q).mp hq) (fun _ hq ↦ hq.elim) hval e5 (W3 := (· = c.X.it)) e6 (fun q hq ↦ .inl hq)
      (fun q hq _ ↦ e6 q fun e ↦ hq (.inl e))
      (fun s hs ↦ (hsl2 s hs).of_agree fun i hi' ↦ by
        have := hsl8 s (hhs s hs)
        rw [add_add_ofNat]
        exact e6 _ (hfrIt (by omega)))
      e7 (fun hT ↦ (hpa hT).1) (fun hT ↦ (hpa hT).2) e1 e2 (e3.trans hdf2) e4

end

#guard_axioms ho_inl_spec

end ProverX64V3Clmul.Ntt.HandOver
