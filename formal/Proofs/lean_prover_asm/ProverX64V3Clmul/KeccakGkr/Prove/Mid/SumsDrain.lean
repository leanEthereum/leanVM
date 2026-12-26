module

public import ProverAsm.Runtime.DrainAt
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.SumsTasks
public import ProverAsm.Runtime.Drain
public import ProverAsm.Model.KeccakGkr.Open.StepSumsGroups
public import ProverAsm.Model.KeccakGkr.Open.Prove
public import ProverAsm.Runtime.LibcWitness.Alloc
public import ProverAsm.Heavy

/-!
# `step_sums`' sums dispatch: the site's contracts from the trampoline's (x86-64)

The trampoline's contract (`SumsTrampSpec`: a `JobSpec` from the job's invariant `SumsInv`, with the
effect `SumsLayout.eff`, the chunks' tasks on the buffer's entries, `Same` equality, no heap) gives
the site's two contracts:

- `sumsDrainSpec`: `SumsDrainSpec`, from `drain`'s return on the job (`DrainReturnAt`): the tasks are on disjoint
  regions (`SumsLayout.taskRegions`), so the claims are confined, race-free and commute
  (`regions_confined`, `regions_raceFree`, `regions_commute`), and the invariant reads none of their
  bytes (`sumsInv_frame`); the claims of the tiling, in `drain`'s order, run the tasks in order;
- `sumsInlineSpec`: `SumsInlineSpec`, the one claim `[0, ⌈n / w⌉)` (`regionsEff_whole`).

Both leave the tasks run in order on the zero buffer (`tasksRun`), which holds the model's sums
(`SumsLayout.pairsAt`): entry `x`'s half `k` is the folds at step `x` of the table `k`'s groups
(`SumsLayout.newE_zero`, from `ProverAsm.Model.KeccakGkr.stepSums_getD_groups`), each entry in a
chunk's whole blocks (`SumsLayout.covered`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime

/-! ## An element from its bytes -/

public section

/-- A word's 8 little-endian bytes, as `leBytes` and as `wordBytes`. -/
theorem leBytes_wordBytes (w : UInt64) :
    ProverAsm.Statement.leBytes 8 w.toNat = LeanVM.Protocol.KeccakHash.wordBytes w := by
  apply List.ext_getElem
    (by simp [ProverAsm.Statement.leBytes, LeanVM.Protocol.KeccakHash.wordBytes])
  intro i h1 h2
  simp only [ProverAsm.Statement.leBytes, LeanVM.Protocol.KeccakHash.wordBytes, List.getElem_map,
    List.getElem_range]
  simp only [ProverAsm.Statement.leBytes, List.length_map, List.length_range] at h1
  apply UInt8.toNat.inj
  rw [UInt8.toNat_ofNat', UInt64.toNat_toUInt8, UInt64.toNat_shiftRight]
  have : (8 * i).toUInt64.toNat % 64 = 8 * i := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
  rw [this, Nat.shiftRight_eq_div_pow, show (256 : Nat) ^ i = 2 ^ (8 * i) by rw [Nat.pow_mul]]
  omega

theorem bytesAt_take {d : DataMem} {a : BitVec 64} {l : List UInt8} (h : BytesAt d a l) (n : Nat) :
    BytesAt d a (l.take n) := fun i hi ↦ by
  rw [List.getElem_take]
  exact h i (by simp at hi; omega)

theorem bytesAt_drop {d : DataMem} {a : BitVec 64} {l : List UInt8} (h : BytesAt d a l) (o : Nat) :
    BytesAt d (a + BitVec.ofNat 64 o) (l.drop o) := fun i hi ↦ by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, List.getElem_drop]
  exact h (o + i) (by simp at hi; omega)

/-- A `K` word from its 8 bytes. -/
theorem kAt_of_bytes {d : DataMem} {a : BitVec 64} {y : LeanVM.Parameters.K}
    (h : BytesAt d a y.toBytes) : ProverAsm.Statement.KAt (fun _ ↦ True) d a y :=
  ⟨UInt64.toNat_lt _, by rw [leBytes_wordBytes]; exact h, fun _ _ ↦ trivial⟩

/-- **An `F192` from its 24 bytes** (`E.toBytes`). -/
theorem f192At_of_bytes {d : DataMem} {a : BitVec 64} {x : LeanVM.Parameters.E}
    (h : BytesAt d a x.toBytes) : ProverAsm.Statement.F192At (fun _ ↦ True) d a x := by
  have hl : ∀ y : LeanVM.Parameters.K, y.toBytes.length = 8 := fun y ↦ by
    simp [LeanVM.Parameters.K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]
  have e2 : x.toBytes = (x.c0.toBytes ++ x.c1.toBytes) ++ x.c2.toBytes := rfl
  have e : x.toBytes = x.c0.toBytes ++ (x.c1.toBytes ++ x.c2.toBytes) := by
    rw [e2, List.append_assoc]
  have h0 := bytesAt_take h 8
  have h1 := bytesAt_take (bytesAt_drop h 8) 8
  have h2 := bytesAt_drop h 16
  rw [e, List.take_left' (hl _)] at h0
  rw [e, List.drop_left' (hl _), List.take_left' (hl _)] at h1
  rw [e2, List.drop_left' (by rw [List.length_append, hl, hl])] at h2
  exact ⟨kAt_of_bytes h0, kAt_of_bytes h1, kAt_of_bytes h2⟩

/-- An `E` of zero bytes is `0`. -/
theorem eOf_zero {d : DataMem} {a : BitVec 64}
    (h : ∀ i < 24, d.get? (a + BitVec.ofNat 64 i) = some 0) : eOf d a = 0 := by
  have hw : ∀ o, o + 8 ≤ 24 → wordOf d (a + BitVec.ofNat 64 o) 8 = 0 := fun o ho ↦
    List.sum_eq_zero fun v hv ↦ by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, h (o + i) (by simp at hi; omega)]
      simp
  have h0 := hw 0 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
  unfold eOf
  rw [h0, hw 8 (by decide), hw 16 (by decide)]
  rfl

theorem foldl_add_eq {α : Type} (f : α → LeanVM.Parameters.E) :
    ∀ (l : List α) (a : LeanVM.Parameters.E), l.foldl (fun a g ↦ a + f g) a = a + (l.map f).sum
  | [], a => by simp
  | g :: l, a => by rw [List.foldl_cons, foldl_add_eq f l, List.map_cons, List.sum_cons, add_assoc]

end

/-! ## The job's invariant and the trampoline's contract -/

@[expose] public section

variable [Kraken.Labels]

/-- **The job's invariant**: the job's memory (`SumsMem`) up to the buffer's bytes, which stay
mapped, and the buffer apart from what the job reads. The claims change only the buffer, so it holds
before each claim, whatever the claims before it wrote there. -/
def SumsInv (y : SumsLayout) (d : DataMem) : Prop :=
  (∃ d0, SumsMem y d0 ∧ Kept d0 d ∧ SameOutside d0 d (InRange y.buf (48 * y.n))) ∧
    ∀ p, InRange y.buf (48 * y.n) p → ¬ SumsR y p

end

@[expose] public section

variable [Host]

/-- **The trampoline's contract**: on every sums job, from the invariant `SumsInv`, a stack apart
from the job's bytes `SumsJ`, the effect `SumsLayout.eff` (chunk `t`'s whole blocks' entries, each
added its step's folds), exactly: it allocates nothing, keeping no heap. To be proved from the pinned
assembly (`STrampCuts`, `STrampWalks`). -/
def SumsTrampSpec (rt : Runtime) (S T : Nat) (tbs : Nat → BitVec 64) (off : Nat)
    (cell : BitVec 64) : Prop :=
  ∀ y : SumsLayout, JobSpec rt S T tbs off (sumsJob y) cell (SumsInv y) (SumsJ y)
    (fun _ _ ↦ True) y.eff Eq fun _ ↦ []

end

/-! ## The model's sums from the tasks -/

public section

variable [Kraken.Labels]

namespace SumsLayout

variable (y : SumsLayout)

theorem buf_get {d : DataMem} (hm : SumsMem y d) {x : Nat} (hx : x < 48 * y.n) :
    d.get? (y.buf + BitVec.ofNat 64 x) = some 0 := by
  have := hm.buf.1 x (by simpa using hx)
  simpa using this

theorem buf_isSome {d : DataMem} (hm : SumsMem y d) {p : BitVec 64}
    (hp : InRange y.buf (48 * y.n) p) : (d.get? p).isSome := by
  obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hp
  rw [y.buf_get hm hj]
  rfl

omit [Kraken.Labels] in
/-- An entry's byte is a byte of the buffer. -/
theorem entryReg_buf {x : Nat} (hx : x < y.n) {p : BitVec 64} (hp : y.entryReg x p) :
    InRange y.buf (48 * y.n) p := by
  obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hp
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inRange_of_lt _ (by omega)

omit [Kraken.Labels] in
/-- A byte a claim writes is a byte of the buffer. -/
theorem regionsW_buf {c : Claim} {p : BitVec 64} (h : regionsW y.reg y.tasks c p) :
    InRange y.buf (48 * y.n) p := by
  obtain ⟨_, -, -, -, e, -, -, hen, hr⟩ := h
  exact y.entryReg_buf hen hr

omit [Kraken.Labels] in
/-- `512` divides the `2 ^ n_log ≥ 2 ^ 9` entries. -/
theorem dvd512 (h9 : 9 ≤ y.sh.nLog) : 512 ∣ y.n :=
  (Nat.pow_dvd_pow 2 h9 : 2 ^ 9 ∣ 2 ^ y.sh.nLog)

omit [Kraken.Labels] in
/-- The task count, `n / 512`. -/
theorem tasks_eq (h9 : 9 ≤ y.sh.nLog) (hn : 0 < y.n) : y.tasks = y.n / 512 := by
  obtain ⟨q, hq⟩ := y.dvd512 h9
  simp only [SumsLayout.tasks, SumsLayout.w]
  rw [hq] at hn ⊢
  rw [Nat.min_eq_left (by omega)]
  omega

omit [Kraken.Labels] in
/-- **Each entry is in a chunk's whole blocks**: entry `x < n` is in task `x / 512`'s range. -/
theorem covered (h9 : 9 ≤ y.sh.nLog) (hn : 0 < y.n) {x : Nat} (hx : x < y.n) :
    x / 512 < y.tasks ∧ y.sLo (x / 512) ≤ x ∧ x < y.sHi (x / 512) := by
  obtain ⟨q, hq⟩ := y.dvd512 h9
  rw [y.tasks_eq h9 hn]
  simp only [SumsLayout.sLo, SumsLayout.sHi, SumsLayout.w]
  rw [hq] at hn hx ⊢
  rw [Nat.min_eq_left (by omega)]
  have : 512 * (x / 512) + 512 ≤ 512 * q := by omega
  rw [Nat.min_eq_right (by omega)]
  omega

/-- **Entry `x`'s half `k` on the zero buffer** is the model's sum `2 x + k`: the folds at step `x`
of the table `k`'s groups. -/
theorem newE_zero {d : DataMem} (hm : SumsMem y d) {x k : Nat} (hx : x < y.n) (hk : k < 2) :
    y.newE d x k = y.sums.getD (2 * x + k) 0 := by
  have hz : eOf d (y.buf + BitVec.ofNat 64 (48 * x + 24 * k)) = 0 := eOf_zero fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact y.buf_get hm (by omega)
  have hs := ProverAsm.Model.KeccakGkr.stepSums_getD_groups y.sh hm.nLog9 y.committed y.wts hx
    (by rw [hm.wts]; exact hk)
  rw [hm.wts] at hs
  rw [newE, hz, foldl_add_eq, zero_add, ProverAsm.Model.KeccakGkr.sum_map_filter, sums, hs,
    ← hm.gs]
  refine congrArg List.sum (List.map_congr_left fun a _ ↦ ?_)
  simp only [decide_eq_true_eq]
  rfl

omit [Kraken.Labels] in
/-- **Entry `x`'s bytes after the tasks**: as entry `x` alone leaves them. -/
theorem tasksRun_entry {cell : BitVec 64} (hT : TaskRegions y.entryEff y.entryReg y.n cell)
    (h9 : 9 ≤ y.sh.nLog) (hn : 0 < y.n) (d : DataMem) {x o : Nat} (hx : x < y.n) (ho : o < 48) :
    (tasksRun y.task y.tasks d).get? (y.buf + BitVec.ofNat 64 (48 * x) + BitVec.ofNat 64 o) =
      some (((y.newE d x 0).toBytes ++ (y.newE d x 1).toBytes).getD o 0) := by
  obtain ⟨ht, hlo, hhi⟩ := y.covered h9 hn hx
  have hsub : (y.buf + BitVec.ofNat 64 (48 * x) + BitVec.ofNat 64 o -
      (y.buf + BitVec.ofNat 64 (48 * x))).toNat = o := by
    rw [BitVec.add_comm (y.buf + BitVec.ofNat 64 (48 * x)), BitVec.add_sub_cancel,
      BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  rw [SumsLayout.task, (hT.rangeTasks_get? y.sRanges y.tasks d _).1 (x / 512) ht x hlo hhi hx
    (y.entryReg_of_lt ho), entryEff, get?_writeBytes _ _ _ _ _ (by decide), hsub,
    ite_eq_left ho]

omit [Kraken.Labels] in
theorem toBytes_length (e : LeanVM.Parameters.E) : e.toBytes.length = 24 := by
  simp [LeanVM.Parameters.E.toBytes, LeanVM.Parameters.K.toBytes,
    LeanVM.Protocol.KeccakHash.wordBytes]

omit [Kraken.Labels] in
/-- Byte `24 k + j` of two elements' bytes is byte `j` of element `k`. -/
theorem getD_pair (a b : LeanVM.Parameters.E) {j : Nat} (hj : j < 24) :
    (a.toBytes ++ b.toBytes).getD j 0 = a.toBytes.getD j 0 ∧
      (a.toBytes ++ b.toBytes).getD (24 + j) 0 = b.toBytes.getD j 0 := by
  have ha := toBytes_length a
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by omega), List.getElem?_append_right (by omega), ha,
    Nat.add_sub_cancel_left]
  exact ⟨rfl, rfl⟩

omit [Kraken.Labels] in
/-- An `F192` from its 24 bytes, byte by byte. -/
theorem f192At_of_getD {d : DataMem} {a : BitVec 64} {e : LeanVM.Parameters.E}
    (h : ∀ j < 24, d.get? (a + BitVec.ofNat 64 j) = some (e.toBytes.getD j 0)) :
    ProverAsm.Statement.F192At (fun _ ↦ True) d a e :=
  f192At_of_bytes fun j hj ↦ by
    rw [h j (by rw [toBytes_length] at hj; exact hj), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hj, Option.getD_some]

/-- **The tasks in order on the zero buffer leave the model's sums**: memory `d'` that holds the
bytes of the buffer as the tasks run in order on `d` leave them, `d` the job's memory, holds
`stepSums` (entry `t`'s two `F192`s at `48 t` and `48 t + 24`). -/
theorem pairsAt {cell : BitVec 64} (hT : TaskRegions y.entryEff y.entryReg y.n cell)
    {d d' : DataMem} (hm : SumsMem y d)
    (h : ∀ p, InRange y.buf (48 * y.n) p → d'.get? p = (tasksRun y.task y.tasks d).get? p) :
    PairsAt (fun _ ↦ True) d' y.buf.toNat y.sums := by
  have hsz : y.sums.size = y.n * 2 := by
    rw [sums, ProverAsm.Model.KeccakGkr.size_stepSums, hm.wts]
  refine ⟨by rw [hsz, show 24 * (y.n * 2) = 48 * y.n by ring]; exact hm.buf.2, fun i hi ↦ ?_⟩
  rw [hsz] at hi
  obtain ⟨x, k, hk, rfl⟩ : ∃ x k, k < 2 ∧ i = 2 * x + k := ⟨i / 2, i % 2, by omega, by omega⟩
  have hx : x < y.n := by omega
  refine f192At_of_getD fun j hj ↦ ?_
  have ep : BitVec.ofNat 64 (y.buf.toNat + 24 * (2 * x + k)) + BitVec.ofNat 64 j =
      y.buf + BitVec.ofNat 64 (48 * x) + BitVec.ofNat 64 (24 * k + j) := by
    rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_assoc,
      BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
      show 24 * (2 * x + k) + j = 48 * x + (24 * k + j) by ring]
  have hin : InRange y.buf (48 * y.n) (y.buf + BitVec.ofNat 64 (48 * x) +
      BitVec.ofNat 64 (24 * k + j)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_of_lt _ (by omega)
  rw [ep, h _ hin, y.tasksRun_entry hT hm.nLog9 hm.n_pos d hx (by omega), ← y.newE_zero hm hx hk]
  obtain ⟨h0, h1⟩ := getD_pair (y.newE d x 0) (y.newE d x 1) hj
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · rw [show 24 * 0 + j = j by omega, h0]
  · rw [show 24 * 1 + j = 24 + j by omega, h1]

end SumsLayout

/-! ## The invariant's frame -/

/-- **The invariant reads none of the claims' bytes**: they are the buffer's. -/
theorem sumsInv_frame (y : SumsLayout) : InvFrame (SumsInv y) (regionsW y.reg y.tasks) := by
  rintro d d' ⟨⟨d0, hm, hk0, hs0⟩, hap⟩ hk hs
  refine ⟨⟨d0, hm, fun p h ↦ hk p (hk0 p h), fun p hp ↦ ?_⟩, hap⟩
  rw [hs p fun ⟨_, hw⟩ ↦ hp (y.regionsW_buf hw), hs0 p hp]

/-- A byte off the runtime's state and mapped is none the runtime may change. -/
theorem not_rtMem {σ : RtState} {T : Nat} {tbs : Nat → BitVec 64} {off : Nat}
    {lines : Nat → BitVec 64 × Nat} {d : DataMem} {p : BitVec 64}
    (ho : OffRt σ T tbs off lines p) (hs : (d.get? p).isSome) : ¬ RtMem σ T lines d p := by
  rintro (h | h | ⟨i, hi, h⟩)
  · exact ho.1 h
  · cases hp : d.get? p <;> simp_all
  · exact ho.2.2 i hi (.inr h)

omit [Kraken.Labels] in
/-- Memory outside the buffer is as the tasks found it. -/
theorem tasksRun_out {y : SumsLayout} {cell : BitVec 64} (hT : TaskRegions y.task y.reg y.tasks cell)
    (d : DataMem) {p : BitVec 64} (hp : ¬ InRange y.buf (48 * y.n) p) :
    (tasksRun y.task y.tasks d).get? p = d.get? p := by
  rw [← regionsEff_whole y.task y.tasks 0 d]
  exact (regions_confined hT).1 ⟨0, y.tasks, 0⟩ d p fun h ↦ hp (y.regionsW_buf h)

end

/-! ## The site's contracts -/

public section

variable [Host] {rt : Runtime} {S T : Nat} {tbs : Nat → BitVec 64} {off : Nat} {cell : BitVec 64}

/-- **`drain` on the published sums job**: `SumsDrainSpec` from `drain`'s return on the job and the trampoline's. -/
theorem sumsDrainSpec (hd : ∀ y w0 σ lines, DrainReturnAt rt S cell off T (sumsJob y) 0 w0 σ tbs lines) (ht : SumsTrampSpec rt S T tbs off cell)
    (hcg : CellsGot T tbs off) :
    SumsDrainSpec rt S T tbs off cell := by
  intro σ lines y w0 m ⟨hdp, ⟨hm, hrt, htls, hoff, hstk, hbuf⟩, hap⟩
  have hT := y.taskRegions hm.buf.2 (fun i hi h ↦ (hap _ h).1 (inRange_of_lt _ hi)) y.tasks
  have he := regions_commute hT
  have hu := upToBlocks_eq y.eff
  refine (hd y w0 σ lines y.eff Eq _ _ (regionsW y.reg y.tasks) (fun _ _ ↦ False)
    (fun _ ↦ False) (SumsInv y) (SumsJ y) (fun _ _ ↦ True) (fun _ ↦ False)
    (fun _ ↦ []) (fun _ ↦ True) hu ((ht y).in (fun _ ↦ rfl) _) (fun _ _ _ ↦ rfl) (regions_confined hT)
    (sumsInv_frame y)
    (readyFrame_true _) (invSame_eq _) (readySame_eq _) (freeFrame_none _ _ _)
    (regions_raceFree hT) (fun _ hp ↦ hp.elim) he.upTo hcg m
    ⟨hdp, ⟨⟨m.dmem, hm, fun _ h ↦ h, fun _ _ ↦ rfl⟩, hbuf⟩, allReady_true _ _ _ _, heapPre_nil,
      hrt, htls, hoff, hstk, fun _ _ ↦ trivial⟩).mono ?_
  refine fun _ hpo ↦ hpo.imp_left ?_
  rintro ⟨hpc, hsp, ⟨cs, π, d, σ', lines', hti, hr, hs, hso, hst, -, -, -⟩, hsv, hdf⟩
  have hd' : d = tasksRun y.task y.tasks m.dmem :=
    hs.trans ((runClaims_reorder_upTo hu.refl hu.trans hu.congr he.upTo hti.pairwise hr
      m.dmem).trans (runClaims_regions (f := y.task) (n := y.tasks) hti m.dmem))
  -- A byte of the buffer is none that `drain` leaves unstated.
  have hframe : ∀ p, InRange y.buf (48 * y.n) p → ¬ (scratch m (S + drainFrame) p ∨
      (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 p ∨ Counts (reg m .rdi) p) ∨ False ∨
      (RtMem σ T lines m.dmem p ∧ ¬ NewLive σ σ' T lines lines' p)) := fun p hp ↦ by
    rintro (h | h | h | ⟨h, -⟩)
    · exact hstk p (LibcWitness.scratch_scratchRet h) (.inr hp)
    · exact (hap p hp).2 h
    · exact h
    · exact not_rtMem (hoff p (.inl (.inr hp))) (y.buf_isSome hm hp) h
  refine ⟨hpc, hsp, hsv, hdf, σ', lines', hst,
    y.pairsAt (y.entry_taskRegions hm.buf.2 fun i hi h ↦ (hap _ h).1 (inRange_of_lt _ hi)) hm
      fun p hp ↦ by rw [hso p (hframe p hp), hd'], fun p hp ↦ ?_⟩
  have hb : ¬ InRange y.buf (48 * y.n) p := fun h ↦ hp (.inr (.inr (.inl h)))
  rw [hso p fun h ↦ hp (by
    rcases h with h | h | h | ⟨h, -⟩
    exacts [.inl h, .inr (.inl h), h.elim, .inr (.inr (.inr h))]), hd', tasksRun_out hT _ hb]

/-- **The trampoline on all the tasks**: `SumsInlineSpec` from the trampoline's contract on the one
claim `[0, ⌈n / w⌉)`. -/
theorem sumsInlineSpec (ht : SumsTrampSpec rt S T tbs off cell)
    (hcg : CellsGot T tbs off) :
    SumsInlineSpec rt S T tbs off cell := by
  intro σ lines y w0 m ⟨hdi, hsi, hdx, hstk, h16, hdf, hcw, hw0, hm, hrt, htls, hoff, hsj, hbuf⟩
  have htn := y.tasks_eq hm.nLog9 hm.n_pos
  have htp : 0 < y.tasks := by
    have := y.dvd512 hm.nLog9
    have := Nat.le_of_dvd hm.n_pos this
    rw [htn]; omega
  have hlt : y.tasks < 2 ^ 64 := by
    have h1 : y.tasks ≤ y.n := by rw [htn]; exact Nat.div_le_self _ _
    have h2 : y.n < 48 * y.n := by have := hm.n_pos; omega
    exact lt_of_lt_of_le (lt_of_le_of_lt h1 h2) (le_trans (Nat.le_add_left _ _) hm.buf.2)
  have hc : ClaimOf T (sumsJob y).tasks ⟨0, y.tasks, w0⟩ := ⟨htp, le_refl _, hw0⟩
  have hcell : ∀ i < 8, ¬ InRange y.buf (48 * y.n) (rspOf m + BitVec.ofNat 64 i) := fun i hi h ↦
    hsj _ (LibcWitness.slot_scratchRet hstk hi) (.inr h)
  have hT := y.taskRegions hm.buf.2 hcell y.tasks
  refine (ht y hcg ⟨0, y.tasks, w0⟩ hc σ lines m
    ⟨⟨hdi, by rw [hsi]; rfl, by rw [hdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt], hstk, h16,
      hsj, hcw, ⟨⟨m.dmem, hm, fun _ h ↦ h, fun _ _ ↦ rfl⟩, hbuf⟩, trivial, hdf⟩,
      heapPre_nil, hrt, htls, hoff⟩).mono ?_
  refine fun _ hpo ↦ hpo.imp_left ?_
  rintro ⟨hpc, hsp, σ', lines', ⟨⟨d, hd, hso⟩, hsv, hdf', -⟩, hst, -⟩
  have hd' : d = tasksRun y.task y.tasks m.dmem := hd.trans (regionsEff_whole _ _ _ _)
  have hframe : ∀ p, InRange y.buf (48 * y.n) p → ¬ RtFrame S σ σ' T lines lines' m p :=
    fun p hp ↦ by
      rintro (h | ⟨h, -⟩)
      · exact hsj p (LibcWitness.scratch_scratchRet h) (.inr hp)
      · exact not_rtMem (hoff p (.inl (.inr hp))) (y.buf_isSome hm hp) h
  refine ⟨hpc, hsp, hsv, hdf', σ', lines', hst,
    y.pairsAt (y.entry_taskRegions hm.buf.2 hcell) hm
      fun p hp ↦ by rw [hso p (hframe p hp), hd'], fun p hp ↦ ?_⟩
  have hb : ¬ InRange y.buf (48 * y.n) p := fun h ↦ hp (.inr (.inr (.inl h)))
  rw [hso p fun h ↦ hp (by
    rcases h with h | ⟨h, -⟩
    exacts [.inl h, .inr (.inr (.inr h))]), hd', tasksRun_out hT _ hb]

end

#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.sumsDrainSpec
#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.sumsInlineSpec

end ProverX64V3Clmul.KeccakGkr.Prove
