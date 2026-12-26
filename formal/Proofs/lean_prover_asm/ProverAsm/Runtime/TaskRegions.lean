module

public import ProverAsm.Runtime.DrainAt
public import ProverAsm.Runtime.Bytes
public import ProverAsm.Runtime.Footprint
public import ProverAsm.Runtime.Sites.Common

/-!
# Tasks on disjoint regions

The shape of the dispatch sites whose tasks each read and write their own region of memory: task
`t < n` is an effect `f t` that writes only its region `Reg t`, writes there what depends only on
`Reg t`, and the regions of different tasks are disjoint (`TaskRegions`). A claim runs its tasks
in order (`regionsEff`). Its footprint is its tasks' regions (`regionsW`), and it reads nothing
else: the claims are confined (`regions_confined`), concurrent claims do not race
(`regions_raceFree`) and commute (`regions_commute`). The tasks at or past `n`, which no tiling of
the job runs, do nothing.

`regions_site`: under the pool's contract for race-free jobs, `drain` leaves memory as the tasks
`0` to `n` run in order leave it (`tasksRun`), outside the scratch stack and the pool's counter.
-/

namespace ProverAsm.Runtime

open NativeRustcX64
open Classical

@[expose] public section

/-- Task `t`'s effect below `n`, none at or past it. -/
def taskAt (f : Nat → DataMem → DataMem) (n t : Nat) : DataMem → DataMem :=
  if t < n then f t else id

/-- Task `t`'s region below `n`, none at or past it. -/
def regionAt (Reg : Nat → BitVec 64 → Prop) (n t : Nat) (p : BitVec 64) : Prop :=
  t < n ∧ Reg t p

/-- The tasks below `n` write their own regions, which are disjoint, and write there what depends
only on their region; no region holds a byte of the word at `cell`. -/
structure TaskRegions (f : Nat → DataMem → DataMem) (Reg : Nat → BitVec 64 → Prop) (n : Nat)
    (cell : BitVec 64) : Prop where
  writes : ∀ t < n, ∀ d, SameOutside d (f t d) (Reg t)
  reads : ∀ t < n, ∀ d d', (∀ p, Reg t p → d.get? p = d'.get? p) →
    ∀ p, Reg t p → (f t d).get? p = (f t d').get? p
  disjoint : ∀ t t', t < n → t' < n → t ≠ t' → ∀ p, Reg t p → ¬ Reg t' p
  cell : ∀ t < n, ∀ i < 8, ¬ Reg t (cell + BitVec.ofNat 64 i)

/-- A claim: its tasks in order. -/
def regionsEff (f : Nat → DataMem → DataMem) (n : Nat) : Claim → DataMem → DataMem :=
  loopEff fun t ↦ taskAt f n t

/-- A claim's footprint: its tasks' regions. -/
def regionsW (Reg : Nat → BitVec 64 → Prop) (n : Nat) (c : Claim) (p : BitVec 64) : Prop :=
  ∃ t, c.start ≤ t ∧ t < c.stop ∧ regionAt Reg n t p

/-- The tasks `0` to `n` in order. -/
def tasksRun (f : Nat → DataMem → DataMem) (n : Nat) (d : DataMem) : DataMem :=
  (List.range n).foldl (fun d t ↦ f t d) d

/-! ### Tasks over ranges of elements -/

/-- Task `t` over the elements `[lo t, hi t)`, element `e` an effect `g e` below `L`. -/
def rangeTask (g : Nat → DataMem → DataMem) (L : Nat) (lo hi : Nat → Nat) (t : Nat)
    (d : DataMem) : DataMem :=
  (List.range' (lo t) (hi t - lo t)).foldl (fun d e ↦ taskAt g L e d) d

/-- Task `t`'s region: its elements'. -/
def rangeReg (ER : Nat → BitVec 64 → Prop) (L : Nat) (lo hi : Nat → Nat) (t : Nat)
    (p : BitVec 64) : Prop :=
  ∃ e, lo t ≤ e ∧ e < hi t ∧ regionAt ER L e p

theorem rangeReg_iff {ER : Nat → BitVec 64 → Prop} {L : Nat} {lo hi : Nat → Nat} (t : Nat)
    (p : BitVec 64) : rangeReg ER L lo hi t p ↔
      ∃ e, lo t ≤ e ∧ e < lo t + (hi t - lo t) ∧ regionAt ER L e p := by
  simp only [rangeReg]
  constructor
  · rintro ⟨e, h1, h2, h⟩; exact ⟨e, h1, by omega, h⟩
  · rintro ⟨e, h1, h2, h⟩; exact ⟨e, h1, by omega, h⟩

namespace TaskRegions

variable {f : Nat → DataMem → DataMem} {Reg : Nat → BitVec 64 → Prop} {n : Nat} {cell : BitVec 64}

theorem taskAt_writes (h : TaskRegions f Reg n cell) (t : Nat) (d : DataMem) :
    SameOutside d (taskAt f n t d) (regionAt Reg n t) := by
  intro p hp
  unfold taskAt
  split
  · exact h.writes t (by assumption) d p fun hr ↦ hp ⟨by assumption, hr⟩
  · rfl

theorem taskAt_reads (h : TaskRegions f Reg n cell) (t : Nat) (d d' : DataMem)
    (hdd : ∀ p, regionAt Reg n t p → d.get? p = d'.get? p) (p : BitVec 64)
    (hp : regionAt Reg n t p) : (taskAt f n t d).get? p = (taskAt f n t d').get? p := by
  obtain ⟨ht, hr⟩ := hp
  simp only [taskAt, ite_eq_left ht]
  exact h.reads t ht d d' (fun q hq ↦ hdd q ⟨ht, hq⟩) p hr

/-- Tasks `s` to `s + m`, in order, write only their regions. -/
theorem foldl_writes (h : TaskRegions f Reg n cell) (s : Nat) :
    ∀ (m : Nat) (d : DataMem), SameOutside d
      ((List.range' s m).foldl (fun d t ↦ taskAt f n t d) d)
      (fun p ↦ ∃ t, s ≤ t ∧ t < s + m ∧ regionAt Reg n t p)
  | 0, d => fun _ _ ↦ rfl
  | m + 1, d => by
    intro p hp
    rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.one_mul]
    rw [h.taskAt_writes (s + m) _ p fun hr ↦ hp ⟨s + m, by omega, by omega, hr⟩]
    exact foldl_writes h s m d p fun ⟨t, h1, h2, hr⟩ ↦ hp ⟨t, h1, by omega, hr⟩

/-- Tasks `s` to `s + m`, in order, from states that agree on their regions, agree there. -/
theorem foldl_reads (h : TaskRegions f Reg n cell) (s : Nat) :
    ∀ (m : Nat) (d d' : DataMem),
      (∀ p, (∃ t, s ≤ t ∧ t < s + m ∧ regionAt Reg n t p) → d.get? p = d'.get? p) →
      ∀ p, (∃ t, s ≤ t ∧ t < s + m ∧ regionAt Reg n t p) →
        ((List.range' s m).foldl (fun d t ↦ taskAt f n t d) d).get? p =
          ((List.range' s m).foldl (fun d t ↦ taskAt f n t d) d').get? p
  | 0, _, _, _, _, ⟨t, h1, h2, _⟩ => absurd h2 (by omega)
  | m + 1, d, d', hdd, p, hp => by
    rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.one_mul]
    have ih := foldl_reads h s m d d' (fun q ⟨t, h1, h2, hr⟩ ↦ hdd q ⟨t, h1, by omega, hr⟩)
    by_cases hl : regionAt Reg n (s + m) p
    · refine h.taskAt_reads (s + m) _ _ (fun q hq ↦ ?_) p hl
      by_cases hq' : ∃ t, s ≤ t ∧ t < s + m ∧ regionAt Reg n t q
      · exact ih q hq'
      · rw [foldl_writes h s m d q hq', foldl_writes h s m d' q hq']
        exact hdd q ⟨s + m, by omega, by omega, hq⟩
    · rw [h.taskAt_writes (s + m) _ p hl, h.taskAt_writes (s + m) _ p hl]
      obtain ⟨t, h1, h2, hr⟩ := hp
      have ht : t < s + m := by
        rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h2 | h2
        · exact h2
        · subst h2; exact absurd hr hl
      exact ih p ⟨t, h1, ht, hr⟩

/-- **A task's region after the tasks `s` to `s + m`** (task `t` among them): as task `t` alone
leaves it, since no other task writes it and the tasks before it do not write what it reads. -/
theorem foldl_get?_of_mem (h : TaskRegions f Reg n cell) (s : Nat) :
    ∀ (m : Nat) (d : DataMem) {t : Nat} {p : BitVec 64}, regionAt Reg n t p →
      ((List.range' s m).foldl (fun d t ↦ taskAt f n t d) d).get? p =
        if s ≤ t ∧ t < s + m then (taskAt f n t d).get? p else d.get? p
  | 0, d, t, p, _ => by rw [ite_eq_right (by omega)]; rfl
  | m + 1, d, t, p, hp => by
    rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.one_mul]
    by_cases ht : t = s + m
    · subst ht
      rw [ite_eq_left ⟨by omega, by omega⟩]
      refine h.taskAt_reads (s + m) _ _ (fun q hq ↦ ?_) p hp
      refine h.foldl_writes s m d q fun ⟨t', h1, h2, hr⟩ ↦ ?_
      exact h.disjoint t' (s + m) hr.1 hq.1 (by omega) q hr.2 hq.2
    · have hn : ¬ regionAt Reg n (s + m) p := fun hr ↦
        h.disjoint t (s + m) hp.1 hr.1 ht p hp.2 hr.2
      rw [h.taskAt_writes (s + m) _ p hn, foldl_get?_of_mem h s m d hp]
      by_cases h1 : s ≤ t ∧ t < s + m
      · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, by omega⟩]
      · rw [ite_eq_right h1, ite_eq_right (fun h2 ↦ h1 ⟨h2.1, by omega⟩)]

/-- The tasks in order are the tasks below `n` folded with their guards. -/
theorem tasksRun_eq (f : Nat → DataMem → DataMem) (n : Nat) (d : DataMem) :
    tasksRun f n d = (List.range' 0 n).foldl (fun d t ↦ taskAt f n t d) d := by
  rw [tasksRun, ← List.range_eq_range']
  have key : ∀ (l : List Nat) (d : DataMem), (∀ t ∈ l, t < n) →
      l.foldl (fun d t ↦ taskAt f n t d) d = l.foldl (fun d t ↦ f t d) d := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons t l ih =>
      intro d hl
      simp only [List.foldl_cons, taskAt, ite_eq_left (hl t (List.mem_cons_self ..))]
      exact ih _ fun t' ht' ↦ hl t' (List.mem_cons_of_mem _ ht')
  exact (key _ d fun t ht ↦ List.mem_range.mp ht).symm

/-- **The tasks in order**: a byte of task `t`'s region is as task `t` alone leaves it, and a byte
of no region is as it was. -/
theorem tasksRun_get? (h : TaskRegions f Reg n cell) (d : DataMem) (p : BitVec 64) :
    (∀ t < n, Reg t p → (tasksRun f n d).get? p = (f t d).get? p) ∧
      ((∀ t < n, ¬ Reg t p) → (tasksRun f n d).get? p = d.get? p) := by
  rw [tasksRun_eq]
  refine ⟨fun t ht hr ↦ ?_, fun hn ↦ ?_⟩
  · rw [h.foldl_get?_of_mem 0 n d ⟨ht, hr⟩, ite_eq_left ⟨Nat.zero_le _, by omega⟩, taskAt,
      ite_eq_left ht]
  · exact h.foldl_writes 0 n d p fun ⟨t, _, h2, hr⟩ ↦ hn t (by omega) hr.2

/-- **Tasks over disjoint ranges of elements on disjoint regions** are tasks on disjoint
regions. -/
theorem ranges (h : TaskRegions f Reg n cell) {lo hi : Nat → Nat} (hd : RangesDisjoint lo hi)
    (T : Nat) : TaskRegions (rangeTask f n lo hi) (rangeReg Reg n lo hi) T cell where
  writes t _ d p hp := h.foldl_writes (lo t) (hi t - lo t) d p fun h' ↦
    hp ((rangeReg_iff t p).mpr h')
  reads t _ d d' hdd p hp := h.foldl_reads (lo t) (hi t - lo t) d d'
    (fun q hq ↦ hdd q ((rangeReg_iff t q).mpr hq)) p ((rangeReg_iff t p).mp hp)
  disjoint t t' _ _ htt p := by
    rintro ⟨e, h1, h2, he, hr⟩ ⟨e', h1', h2', he', hr'⟩
    have hee : e ≠ e' := fun hee ↦ hd t t' htt e h1 h2 (hee ▸ ⟨h1', h2'⟩)
    exact h.disjoint e e' he he' hee p hr hr'
  cell t _ i hi := by
    rintro ⟨e, -, -, he, hr⟩
    exact h.cell e he i hi hr

/-- **Tasks over ranges, in order**: a byte of element `e`'s region, `e` in task `t`'s range, is
as element `e` alone leaves it; a byte of no element's region among the tasks' is as it was. -/
theorem rangeTasks_get? (h : TaskRegions f Reg n cell) {lo hi : Nat → Nat}
    (hd : RangesDisjoint lo hi) (T : Nat) (d : DataMem) (p : BitVec 64) :
    (∀ t < T, ∀ e, lo t ≤ e → e < hi t → e < n → Reg e p →
      (tasksRun (rangeTask f n lo hi) T d).get? p = (f e d).get? p) ∧
      ((∀ t < T, ∀ e, lo t ≤ e → e < hi t → e < n → ¬ Reg e p) →
        (tasksRun (rangeTask f n lo hi) T d).get? p = d.get? p) := by
  have hr := h.ranges hd T
  obtain ⟨h1, h2⟩ := hr.tasksRun_get? d p
  refine ⟨fun t ht e he1 he2 hen hpe ↦ ?_, fun hn ↦ h2 fun t ht ⟨e, he1, he2, hen, hpe⟩ ↦
    hn t ht e he1 he2 hen hpe⟩
  rw [h1 t ht ⟨e, he1, he2, hen, hpe⟩, rangeTask, h.foldl_get?_of_mem _ _ d ⟨hen, hpe⟩,
    ite_eq_left ⟨he1, by omega⟩, taskAt, ite_eq_left hen]

end TaskRegions

theorem regionsW_iff {Reg : Nat → BitVec 64 → Prop} {n : Nat} (c : Claim) (p : BitVec 64) :
    regionsW Reg n c p ↔
      ∃ t, c.start ≤ t ∧ t < c.start + (c.stop - c.start) ∧ regionAt Reg n t p := by
  simp only [regionsW]
  constructor
  · rintro ⟨t, h1, h2, h⟩; exact ⟨t, h1, by omega, h⟩
  · rintro ⟨t, h1, h2, h⟩; exact ⟨t, h1, by omega, h⟩

/-- **The claims are confined to their tasks' regions**, read nothing else, and leave the word at
`cell`. -/
theorem regions_confined {f : Nat → DataMem → DataMem} {Reg : Nat → BitVec 64 → Prop} {n : Nat}
    {cell : BitVec 64} (h : TaskRegions f Reg n cell) :
    Confined (regionsEff f n) (regionsW Reg n) (fun _ _ ↦ False) cell := by
  refine ⟨fun c d p hp ↦ ?_, fun c d d' hdd p hp ↦ ?_, fun c i hi ↦ ⟨?_, id⟩⟩
  · exact h.foldl_writes c.start (c.stop - c.start) d p fun h' ↦ hp ((regionsW_iff c p).mpr h')
  · exact h.foldl_reads c.start (c.stop - c.start) d d'
      (fun q hq ↦ hdd q (.inr ((regionsW_iff c q).mpr hq))) p ((regionsW_iff c p).mp hp)
  · rintro ⟨t, -, -, ht, hr⟩
    exact h.cell t ht i hi hr

/-- **Concurrent claims do not race**: their tasks' regions are disjoint. -/
theorem regions_raceFree {f : Nat → DataMem → DataMem} {Reg : Nat → BitVec 64 → Prop} {n : Nat}
    {cell : BitVec 64} (h : TaskRegions f Reg n cell) :
    RaceFree (regionsW Reg n) (fun _ _ ↦ False) (fun _ ↦ False) := by
  intro c c' hc p hw hw'
  rcases hw' with hf | ⟨t', h1', h2', ht', hr'⟩
  · exact hf
  · obtain ⟨t, h1, h2, ht, hr⟩ := hw
    have htt : t ≠ t' := by rcases hc.2 with hc | hc <;> omega
    exact h.disjoint t t' ht ht' htt p hr hr'

theorem regions_commute {f : Nat → DataMem → DataMem} {Reg : Nat → BitVec 64 → Prop} {n : Nat}
    {cell : BitVec 64} (h : TaskRegions f Reg n cell) : Commute (regionsEff f n) :=
  commute_of_raceFree (regions_confined h) (regions_raceFree h)

/-- The claims of a tiling of the tasks `0` to `n` run the tasks in order. -/
theorem runClaims_regions {f : Nat → DataMem → DataMem} {n T : Nat} {cs : List Claim}
    (ht : Tiles T 0 n cs) (d : DataMem) :
    runClaims (regionsEff f n) cs d = tasksRun f n d := by
  rw [regionsEff, ht.runClaims_loop, Nat.sub_zero, tasksRun, ← List.range_eq_range']
  have key : ∀ (l : List Nat) (d : DataMem), (∀ t ∈ l, t < n) →
      l.foldl (fun d t ↦ taskAt f n t d) d = l.foldl (fun d t ↦ f t d) d := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons t l ih =>
      intro d hl
      simp only [List.foldl_cons, taskAt, ite_eq_left (hl t (List.mem_cons_self ..))]
      exact ih _ fun t' ht' ↦ hl t' (List.mem_cons_of_mem _ ht')
  exact key _ d fun t ht ↦ List.mem_range.mp ht

/-! ### Writes of fixed bytes -/

/-- Element `e`: the bytes `B e` written to the `sz e` addresses from `A e`. -/
def bytesWrite (A : Nat → BitVec 64) (B : Nat → Nat → UInt8) (sz : Nat → Nat) (e : Nat)
    (d : DataMem) : DataMem :=
  writeBytes d (A e) (B e) (sz e)

/-- Element `e`'s bytes. -/
def bytesReg (A : Nat → BitVec 64) (sz : Nat → Nat) (e : Nat) (p : BitVec 64) : Prop :=
  InRange (A e) (sz e) p

theorem get?_bytesWrite (A : Nat → BitVec 64) (B : Nat → Nat → UInt8) {sz : Nat → Nat}
    (e : Nat) (hsz : sz e ≤ 2 ^ 64) (d : DataMem) (p : BitVec 64) :
    (bytesWrite A B sz e d).get? p =
      if bytesReg A sz e p then some (B e (p - A e).toNat) else d.get? p := by
  rw [bytesWrite, get?_writeBytes _ _ _ _ _ hsz]
  by_cases h : bytesReg A sz e p
  · rw [ite_eq_left h, ite_eq_left (by exact h)]
  · rw [ite_eq_right h, ite_eq_right (by exact h)]

/-- **Writes of fixed bytes to apart ranges are tasks on disjoint regions**: the ranges below `M`
are apart, none holds a byte of the word at `cell`, and none wraps. -/
theorem bytes_taskRegions {A : Nat → BitVec 64} (B : Nat → Nat → UInt8) {sz : Nat → Nat}
    {M : Nat} {cell : BitVec 64} (hsz : ∀ e < M, sz e ≤ 2 ^ 64)
    (hap : ∀ e e', e < M → e' < M → e ≠ e' → ∀ p, bytesReg A sz e p → ¬ bytesReg A sz e' p)
    (hcell : ∀ e < M, ∀ i < 8, ¬ bytesReg A sz e (cell + BitVec.ofNat 64 i)) :
    TaskRegions (bytesWrite A B sz) (bytesReg A sz) M cell where
  writes e he d p hp := by rw [get?_bytesWrite A B e (hsz e he), ite_eq_right hp]
  reads e he d d' _ p hp := by
    rw [get?_bytesWrite A B e (hsz e he), get?_bytesWrite A B e (hsz e he), ite_eq_left hp,
      ite_eq_left hp]
  disjoint := hap
  cell := hcell

/-- One claim over all the tasks runs them in order. -/
theorem regionsEff_whole (f : Nat → DataMem → DataMem) (n w : Nat) (d : DataMem) :
    regionsEff f n ⟨0, n, w⟩ d = tasksRun f n d := by
  rw [regionsEff, loopEff, TaskRegions.tasksRun_eq, Nat.sub_zero]

/-- Memory after a dispatch: the tasks run in order, outside `DrainFrame`; the callee-saved
registers are kept. -/
def RegionsPost (f : Nat → DataMem → DataMem) (n S : Nat) (σ : RtState) (T : Nat)
    (lines : Nat → BitVec 64 × Nat) (m m' : MachineData) : Prop :=
  (∀ p, ¬ DrainFrame S σ T lines m p → m'.dmem.get? p = (tasksRun f n m.dmem).get? p) ∧
    SavedOff (RtMem σ T lines m.dmem) m m' ∧ m'.df = false

/-- **An invariant that reads only bytes apart from the tasks' regions** reads no byte that a
claim writes: it holds of every memory that agrees with one where it holds on the bytes `U` and
keeps mapped memory mapped, and, where it holds, no byte of `U` is in a task's region. -/
theorem invFrame_of_apart {Inv : DataMem → Prop} {U : BitVec 64 → Prop}
    {Reg : Nat → BitVec 64 → Prop} {n : Nat}
    (hu : ∀ d d', Inv d → Kept d d' → (∀ p, U p → d'.get? p = d.get? p) → Inv d')
    (hap : ∀ d, Inv d → ∀ t < n, ∀ p, U p → ¬ Reg t p) : InvFrame Inv (regionsW Reg n) :=
  fun d d' h hk hs ↦ hu d d' h hk fun p hp ↦ hs p fun ⟨_, t, _, _, ht, hr⟩ ↦ hap d h t ht p hp hr

/-- **A dispatch of tasks on disjoint regions**: from `drain`'s return on the job (`DrainReturnAt`, a hypothesis) and
the trampoline's contract (`JobSpec`, from the job's invariant `Inv`, which reads none of the tasks'
regions, and a stack apart from the job's bytes `J`), `drain`, entered with the job of `n` tasks
published, the counter at `0`, the invariant holding, the runtime's state and the workers' scratches
in place, the job's bytes and its stack off them (`OffRt`), and its stack apart from `J`, leaves
memory as the tasks run in order leave it (`RegionsPost`). -/
theorem regions_site [Host] {rt : Runtime} {S off : Nat} {cell : BitVec 64}
    {σ : RtState} {tbs : Nat → BitVec 64}
    {lines : Nat → BitVec 64 × Nat}
    {T w0 n : Nat} {job : Job} (hn : job.tasks = n) {f : Nat → DataMem → DataMem}
    {Reg : Nat → BitVec 64 → Prop} (h : TaskRegions f Reg n cell) {Inv : DataMem → Prop}
    {J : BitVec 64 → Prop} (hinv : InvFrame Inv (regionsW Reg n))
    (hjob : JobSpec rt S T tbs off job cell Inv J (fun _ _ ↦ True) (regionsEff f n) Eq
      (fun _ ↦ []))
    (hcg : CellsGot T tbs off)
    (hd : DrainReturnAt rt S cell off T job 0 w0 σ tbs lines) :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre S T job cell 0 w0 m ∧ Inv m.dmem ∧ RtAt rt σ m.dmem ∧
        TlsScratch σ T tbs off lines m.dmem ∧
        (∀ p, J p ∨ scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p) ∧
        ∀ p, scratchRet m (S + drainFrame) p → ¬ J p)
      (RegionsPost f n S σ T lines) := by
  have he := regions_commute h
  intro m hP
  refine (hd _ Eq _ _ _ _ _ _ _ _ _ _ (fun _ ↦ True) (upToBlocks_eq _) (hjob.in (fun _ ↦ rfl) _)
    (fun _ _ _ ↦ rfl)
    (regions_confined h) hinv (readyFrame_true _) (invSame_eq _) (readySame_eq _)
    (freeFrame_none _ _ _) (regions_raceFree h) (fun _ hp ↦ hp.elim) he.upTo hcg m
    ⟨hP.1, hP.2.1, allReady_true _ _ _ _, heapPre_nil, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1, hP.2.2.2.2.2,
      fun _ _ ↦ trivial⟩).mono ?_
  refine fun _ hpo ↦ hpo.imp_left ?_
  rintro ⟨hpc, hsp, hpost⟩
  refine ⟨hpc, hsp, ?_⟩
  obtain ⟨⟨cs, d, ht, rfl, hso⟩, hsv⟩ := hpost.inOrder (upToBlocks_eq _) he.upTo
  refine ⟨fun p hp ↦ ?_, hsv⟩
  rw [hso p fun h ↦ hp (show DrainFrame S σ T lines m p from
      h.imp_right (·.imp_right (·.resolve_left id))), runClaims_regions (hn ▸ ht)]

end

end ProverAsm.Runtime
