module

public import ProverAsm.Runtime.DrainAt
public import ProverX64V3Clmul.Pool.Leaves.Mem
public import ProverAsm.Runtime.Drain
public import ProverAsm.Runtime.Footprint
public import Elf.X64.Sym.Run
import ProverAsm.Heavy

/-!
# `build_leaves`' dispatch: the pool's obligations and the site

`build_leaves` publishes its job (`leavesJob`) and calls `drain`. A claim's effect (`leavesEff`)
runs its tasks in order; task `t` writes the slots of the model's `runTask` into the nine level
buffers (`leavesTask`, `lvWrite`). What the pool's contract for race-free jobs asks of the job:

- `leavesW y c`: the claim's footprint, the bytes of the slots its tasks write (`taskW`); it reads
  no memory, the values being the model's (`leaves_confined`);
- `leaves_raceFree`: concurrent claims write apart, the tasks' written slots being disjoint
  (`LeavesTasksApart`, which `Model.Bus.Leaves.buildLeaves_tasksApart` gives for `build_leaves`'
  tasks) and the buffers apart (`LeavesInv`);
- `leaves_invFrame`: the invariant reads no byte a claim writes, the output apart from the inputs;
- `leaves_commute`: concurrent claims commute.

`leaves_site`: under `drain`'s return on the job (`DrainReturnAt`) and the trampoline's contract (`JobSpec`, which
`BuildLeavesJobSpec` gives), `drain`, entered with the job published, the counter at `0`, the
invariant and the runtime in place, leaves memory the tasks' run in order (`LeavesPost`) outside the
scratch stack, the counter and the memory the runtime may change.
-/

namespace ProverX64V3Clmul.Pool.Leaves

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.Runtime ProverAsm.Model.Bus.Leaves
open ProverAsm.Contract.Bus.BalanceCallees

@[expose] public section

/-- Task `t` writes the byte `p`: one of the nine buffers' slots it writes holds `p`. -/
def taskW (y : LeavesJob) (t : Nat) (p : BitVec 64) : Prop :=
  ∃ l < 3, ∃ s < 3, slotByte (y.bases l s) ((taskLv y t).get l s) p ≠ none

/-- A claim's footprint: the bytes its tasks write. -/
def leavesW (y : LeavesJob) (c : Claim) (p : BitVec 64) : Prop :=
  ∃ t, c.start ≤ t ∧ t < c.stop ∧ taskW y t p

/-- **The tasks write apart**: no slot of any level is written by two distinct tasks
(`Model.Bus.Leaves.buildLeaves_tasksApart`'s shape). -/
def LeavesTasksApart (y : LeavesJob) : Prop :=
  ∀ t t' (ht : t < y.tasks.length) (ht' : t' < y.tasks.length), t ≠ t' → ∀ {l s i : Nat} {v v' : E},
    l < 3 →
    ((runTask (y.cols.map List.toArray).toArray y.groups (noLevels y.lens) y.tasks[t]).get l s)[i]? =
      some (some v) →
    ((runTask (y.cols.map List.toArray).toArray y.groups (noLevels y.lens) y.tasks[t']).get l s)[i]? =
      some (some v') → False

/-- The buffers do not wrap around: every level's bytes fit. -/
def LevelsFit (y : LeavesJob) : Prop := ∀ l < 3, ∀ s < 3, NoWrap (y.bases l s) (24 * y.levelLen l s)

/-- The tasks of the whole job, run in order. -/
def leavesAll (y : LeavesJob) (d : DataMem) : DataMem :=
  (List.range y.tasks.length).foldl (fun d t ↦ leavesTask y t d) d

/-- **The memory after the dispatch**: the tasks run in order, outside `drain`'s unstated bytes
(`DrainFrame`); the callee-saved registers kept, the direction flag clear. -/
def LeavesPost (y : LeavesJob) (S : Nat) (σ : RtState) (T : Nat) (lines : Nat → BitVec 64 × Nat)
    (m m' : MachineData) : Prop :=
  (∀ p, ¬ DrainFrame S σ T lines m p → m'.dmem.get? p = (leavesAll y m.dmem).get? p) ∧ SavedOff (RtMem σ T lines m.dmem) m m' ∧
    m'.df = false

end

public section

variable {y : LeavesJob}

theorem levelsFit_of [Kraken.Labels] {d : DataMem} (h : LeavesInv y d) : LevelsFit y :=
  fun l hl s hs ↦ (h.2.2.2.2.2.2.2.2.2 l hl s hs).2.1

theorem LevelsFit.size (h : LevelsFit y) (t : Nat) : ∀ l < 3, ∀ s < 3, 24 * ((taskLv y t).get l s).size ≤ 2 ^ 64 :=
  fun l hl s hs ↦ by
    rw [size_taskLv y t hl]
    have := h l hl s hs
    unfold NoWrap at this
    omega

/-! ## One task -/

/-- **A task's byte**: written if the task writes it, else as it was. -/
theorem get?_leavesTask (hf : LevelsFit y) (t : Nat) (d : DataMem) (p : BitVec 64) :
    (leavesTask y t d).get? p = (lvSlots y.bases (taskLv y t) p).foldr Option.or (d.get? p) := by
  rw [leavesTask_eq, get?_lvWrite _ _ _ _ (hf.size t)]

theorem leavesTask_out (hf : LevelsFit y) {t : Nat} {d : DataMem} {p : BitVec 64} (hp : ¬ taskW y t p) :
    (leavesTask y t d).get? p = d.get? p := by
  rw [get?_leavesTask hf]
  refine foldr_or_none fun a ha ↦ ?_
  obtain ⟨l, hl, s, hs, rfl⟩ := mem_lvSlots.mp ha
  by_contra hne
  exact hp ⟨l, hl, s, hs, hne⟩

theorem leavesTask_in (hf : LevelsFit y) {t : Nat} (d d' : DataMem) {p : BitVec 64} (hp : taskW y t p) :
    (leavesTask y t d).get? p = (leavesTask y t d').get? p := by
  rw [get?_leavesTask hf, get?_leavesTask hf]
  obtain ⟨l, hl, s, hs, hne⟩ := hp
  exact foldr_or_indep _ _ ⟨_, mem_lvSlots.mpr ⟨l, hl, s, hs, rfl⟩, hne⟩

/-- A byte a task writes is in its buffer. -/
theorem taskW_buf {t : Nat} {p : BitVec 64} (h : taskW y t p) :
    ∃ l < 3, ∃ s < 3, (p - y.bases l s).toNat < 24 * y.levelLen l s ∧
      ∃ v, ((taskLv y t).get l s)[(p - y.bases l s).toNat / 24]? = some (some v) := by
  obtain ⟨l, hl, s, hs, hne⟩ := h
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hne
  obtain ⟨h1, h2⟩ := slotByte_some hx
  rw [size_taskLv y t hl] at h1
  exact ⟨l, hl, s, hs, h1, h2⟩

/-- A task past the job's tasks writes nothing. -/
theorem taskW_lt {t : Nat} {p : BitVec 64} (h : taskW y t p) : t < y.tasks.length := by
  by_contra ht
  obtain ⟨l, hl, s, hs, hne⟩ := h
  rw [taskLv_out y (by omega), slotByte_noLevels _ hl] at hne
  exact hne rfl

theorem taskW_out {t : Nat} {p : BitVec 64} (h : taskW y t p) : y.Out p := by
  obtain ⟨l, hl, s, hs, h1, -⟩ := taskW_buf h
  exact ⟨l, hl, s, hs, h1⟩

/-! ## A run of tasks -/

theorem foldl_out (hf : LevelsFit y) {p : BitVec 64} :
    ∀ (ts : List Nat) (d : DataMem), (∀ t ∈ ts, ¬ taskW y t p) →
      (ts.foldl (fun d t ↦ leavesTask y t d) d).get? p = d.get? p
  | [], _, _ => rfl
  | t :: ts, d, h => by
    rw [List.foldl_cons, foldl_out hf ts _ fun t' ht' ↦ h t' (List.mem_cons_of_mem _ ht'),
      leavesTask_out hf (h t List.mem_cons_self)]

theorem foldl_in (hf : LevelsFit y) {p : BitVec 64} :
    ∀ (ts : List Nat) (d d' : DataMem), (∃ t ∈ ts, taskW y t p) →
      (ts.foldl (fun d t ↦ leavesTask y t d) d).get? p = (ts.foldl (fun d t ↦ leavesTask y t d) d').get? p
  | [], _, _, ⟨_, h, _⟩ => absurd h List.not_mem_nil
  | t :: ts, d, d', h => by
    rw [List.foldl_cons, List.foldl_cons]
    by_cases hr : ∃ t' ∈ ts, taskW y t' p
    · exact foldl_in hf ts _ _ hr
    · have hn : ∀ t' ∈ ts, ¬ taskW y t' p := fun t' ht' h' ↦ hr ⟨t', ht', h'⟩
      rw [foldl_out hf ts _ hn, foldl_out hf ts _ hn]
      obtain ⟨t0, ht0, hw⟩ := h
      rcases List.mem_cons.mp ht0 with rfl | ht0
      · exact leavesTask_in hf _ _ hw
      · exact absurd hw (hn t0 ht0)

theorem mem_claim {c : Claim} {t : Nat} : t ∈ List.range' c.start (c.stop - c.start) ↔ c.start ≤ t ∧ t < c.stop := by
  rw [List.mem_range'_1]; omega

/-! ## The pool's obligations -/

/-- **The claims are confined to the slots they write**, read nothing, and leave the dispatcher's
`WORKER_ID` word, outside the output. -/
theorem leaves_confined (hf : LevelsFit y) {cell : BitVec 64} (hcell : ∀ i < 8, ¬ y.Out (cell + BitVec.ofNat 64 i)) :
    Confined (leavesEff y) (leavesW y) (fun _ _ ↦ False) cell := by
  refine ⟨fun c d p hp ↦ ?_, fun c d d' _ p hp ↦ ?_, fun c i hi ↦ ⟨fun ⟨t, _, _, hw⟩ ↦ hcell i hi (taskW_out hw), id⟩⟩
  · unfold leavesEff loopEff
    exact foldl_out hf _ d fun t ht hw ↦ hp ⟨t, (mem_claim.mp ht).1, (mem_claim.mp ht).2, hw⟩
  · unfold leavesEff loopEff
    obtain ⟨t, h1, h2, hw⟩ := hp
    exact foldl_in hf _ d d' ⟨t, mem_claim.mpr ⟨h1, h2⟩, hw⟩

/-- **Concurrent claims do not race**: the tasks write apart and the buffers are apart. -/
theorem leaves_raceFree (hf : LevelsFit y) (ha : LeavesTasksApart y)
    (hap : ∀ l < 3, ∀ s < 3, ∀ l' < 3, ∀ s' < 3, (l, s) ≠ (l', s') →
      Apart (y.bases l s) (24 * y.levelLen l s) (y.bases l' s') (24 * y.levelLen l' s')) :
    RaceFree (leavesW y) (fun _ _ ↦ False) (fun _ ↦ False) := by
  intro c c' hc p ⟨t, h1, h2, hw⟩ hw'
  rcases hw' with h | ⟨t', h1', h2', hw'⟩
  · exact h
  have htt : t ≠ t' := by rcases hc.2 with h | h <;> omega
  have ht := taskW_lt hw
  have ht' := taskW_lt hw'
  obtain ⟨l, hl, s, hs, hi, v, hv⟩ := taskW_buf hw
  obtain ⟨l', hl', s', hs', hi', v', hv'⟩ := taskW_buf hw'
  have hls : (l, s) = (l', s') := by
    by_contra hne
    have := hap l hl s hs l' hl' s' hs' hne
    have n1 := hf l hl s hs
    have n2 := hf l' hl' s' hs'
    have e1 := (inRange_iff n1).mp hi
    have e2 := (inRange_iff n2).mp hi'
    unfold Apart at this
    omega
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hls
  rw [taskLv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some] at hv
  rw [taskLv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht', Option.getD_some] at hv'
  exact ha t t' ht ht' htt hl hv hv'

/-- **The invariant reads no byte a claim writes**: a claim writes only the output, apart from the
inputs. -/
theorem leaves_invFrame [Kraken.Labels] : InvFrame (LeavesInv y) (leavesW y) := by
  intro d d' h hk hs
  obtain ⟨hr, hcl, hins, hout, r5⟩ := h
  have hag : ∀ p, y.inputs p → d'.get? p = d.get? p := fun p hp ↦
    hs p fun ⟨c, t, _, _, hw⟩ ↦ hout p (taskW_out hw) hp
  refine ⟨hcl d' hag, fun d'' h'' ↦ hcl d'' fun p hp ↦ (h'' p hp).trans (hag p hp),
    fun r hr' ↦ ⟨fun i hi ↦ hk _ ((hins r hr').1 i hi), (hins r hr').2⟩, hout,
    r5.1, r5.2.1, r5.2.2.1, r5.2.2.2.1, r5.2.2.2.2.1, fun l hl s hs' ↦ ?_⟩
  obtain ⟨hm, hn, h8, hap⟩ := r5.2.2.2.2.2 l hl s hs'
  exact ⟨fun i hi ↦ hk _ (hm i hi), hn, h8, hap⟩

theorem leaves_commute (hf : LevelsFit y) (ha : LeavesTasksApart y)
    (hap : ∀ l < 3, ∀ s < 3, ∀ l' < 3, ∀ s' < 3, (l, s) ≠ (l', s') →
      Apart (y.bases l s) (24 * y.levelLen l s) (y.bases l' s') (24 * y.levelLen l' s'))
    {cell : BitVec 64} (hcell : ∀ i < 8, ¬ y.Out (cell + BitVec.ofNat 64 i)) :
    Commute (leavesEff y) :=
  commute_of_raceFree (leaves_confined hf hcell) (leaves_raceFree hf ha hap)

/-! ## The site -/

/-- **`build_leaves`' dispatch**: under `drain`'s return on the job (`DrainReturnAt`) and the trampoline's
contract, `drain`, entered with the job published, the counter at `0`, the invariant, the runtime's
state and the workers' scratches in place, the job's bytes and its stack off them (`OffRt`), and its
stack and return address apart from the job's bytes, leaves memory the job's tasks run in order
(`LeavesPost`). The tasks write apart (`LeavesTasksApart`), and `WORKER_ID` is no byte of the
output. -/
theorem leaves_site [Host] {rt : Runtime} {S off : Nat} {cell : BitVec 64}
    {σ : RtState} {tbs : Nat → BitVec 64}
    {lines : Nat → BitVec 64 × Nat} {T w0 : Nat} {vt : BitVec 64}
    (ha : LeavesTasksApart y) (hcell : ∀ i < 8, ¬ y.Out (cell + BitVec.ofNat 64 i))
    (hjob : JobSpec rt S T tbs off (leavesJob y vt) cell (LeavesInv y) (LeavesJ y) (fun _ _ ↦ True)
      (leavesEff y) Eq (fun _ ↦ []))
    (hcg : CellsGot T tbs off)
    (hd : DrainReturnAt rt S cell off T (leavesJob y vt) 0 w0 σ tbs lines) :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre S T (leavesJob y vt) cell 0 w0 m ∧ LeavesInv y m.dmem ∧ RtAt rt σ m.dmem ∧
        TlsScratch σ T tbs off lines m.dmem ∧
        (∀ p, LeavesJ y p ∨ scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p) ∧
        ∀ p, scratchRet m (S + drainFrame) p → ¬ LeavesJ y p)
      (LeavesPost y S σ T lines) := by
  intro m hP
  have hf : LevelsFit y := levelsFit_of hP.2.1
  have hap := fun l hl s hs ↦ (hP.2.1.2.2.2.2.2.2.2.2.2 l hl s hs).2.2.2
  have he := leaves_commute hf ha hap hcell
  refine (hd _ Eq _ _ _ _ _ _ _ _ _ _ (fun _ ↦ True) (upToBlocks_eq _)
    (hjob.in (fun _ ↦ rfl) _) (fun _ _ _ ↦ rfl)
    (leaves_confined hf hcell) leaves_invFrame (readyFrame_true _)
    (invSame_eq _) (readySame_eq _) (freeFrame_none _ _ _)
    (leaves_raceFree hf ha hap)
    (fun _ h ↦ h.elim) he.upTo hcg m
    ⟨hP.1, hP.2.1, allReady_true _ _ _ _, heapPre_nil,
      hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1, hP.2.2.2.2.2, fun _ _ ↦ trivial⟩).mono ?_
  refine fun _ hpo ↦ hpo.imp_left ?_
  rintro ⟨hpc, hsp, hpost⟩
  refine ⟨hpc, hsp, ?_⟩
  obtain ⟨⟨cs, d, ht, rfl, hso⟩, hsv⟩ := hpost.inOrder (upToBlocks_eq _) he.upTo
  refine ⟨fun p hp ↦ ?_, hsv⟩
  rw [hso p fun h ↦ hp (show DrainFrame S σ T lines m p from
      h.imp_right (·.imp_right (·.resolve_left id))), leavesEff, ht.runClaims_loop, Nat.sub_zero,
    leavesAll, leavesJob, List.range_eq_range']

end

#guard_axioms leaves_site
#guard_axioms leaves_commute
#guard_axioms leaves_invFrame

end ProverX64V3Clmul.Pool.Leaves
