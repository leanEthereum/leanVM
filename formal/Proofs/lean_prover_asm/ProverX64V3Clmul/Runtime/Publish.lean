module

public import ProverX64V3Clmul.Runtime.Common
public import ProverX64V3Clmul.Trace.Common
public import Bridge.ProverAsm.Statement.Runtime.Pool

/-!
# A dispatch's publication of its job

Every parallel dispatch of the pinned prover inlines the pool's dispatch, the same sequence at every
site, each with its own registers and frame:

1. `IN_TASK`, a thread-local byte, is checked clear (else `panic_fmt`), then set.
2. `TOPOLOGY`'s `Once` word (offset 16) is checked `0` (else `OnceLock::initialize`), and
   `num_threads()` is the sum of its two counts (offsets 0 and 8). With fewer than two tasks or
   threads the closure runs inline.
3. `POOL`'s `Once` word (offset 8) is checked `0` (else the pool's setup), the pool is `POOL`'s
   word `p`.
4. The dispatch lock: `lock cmpxchg` from `0` to `1` at `p + 536` (else `lock_contended`), then
   `GLOBAL_PANIC_COUNT` (else `is_zero_slow_path`) and the poison byte at `p + 540` (else
   `unwrap_failed`).
5. The job's three words at `p + 512`, the counters at `p + 128`, `p + 384` and `p + 256` zeroed,
   `lock inc` of the word at `p`.
6. The workers' count at `p + 584` (`0`: `slice_index_fail`) and, for each worker `1 ≤ i < T`
   that is parked (its byte at `16`) and started (its `Once` word at `8` is `0`), its thread's
   parker word (`threadParker`, `parkerOf`) exchanged with `1`, and a futex wake where it was `-1`.
7. `drain(p)`.

A site's proof walks its own code; this module holds what the walks share. `PubPre` and `PoolPre` (the statement's, `Runtime/Pool`)
state the shared memory a dispatch starts from, with `T` threads and, for `T ≥ 2`, the pool `p`:
under them every slow path above is infeasible and the walk reaches `drain`'s call. The values
the walks read are `TopologyAt.once`, `PoolAt.once`, `PoolAt.lock`, `PoolAt.poison`, `NoPanic`'s
word, `PoolAt.workers`, `PoolAt.count`. The wake loop writes only the started workers' parker words
(`Parkers`), which `PoolMem` holds, so a dispatch writes only `PoolMem`, `IN_TASK` and its own
stack (`RtAt.of_pub` keeps the runtime's state).

The walks' helpers that every site shares are at the end: the checks on a walk's writes
(`keepsOff`, `wroteAt`, `untouched`), the bytes a walk left in a frame (`frame_same`), and the wake
loop's worker addresses (`wAddr`) and end test (`end_eval`).
-/

namespace ProverX64V3Clmul.Runtime

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-! ## The shared memory -/

section
variable [Kraken.Labels]

/-- The statics a dispatch reads, apart from `WORKER_ID`: `TOPOLOGY`'s and `POOL`'s bytes it reads (`topoBytes`,
`poolStaticBytes`, as in the statement's `DispatchStatics`) and `GLOBAL_PANIC_COUNT`'s. -/
def Statics (q : BitVec 64) : Prop :=
  InRange (addrOf topologyLabel) topoBytes q ∨ InRange (addrOf poolLabel) poolStaticBytes q ∨
    InRange (addrOf globalPanicCountLabel) 8 q

/-- Worker `i`'s parked byte. -/
def parkedAddr (wp : BitVec 64) (i : Nat) : BitVec 64 :=
  wp + BitVec.ofNat 64 (workerBytes * i + workerParked)

/-- The parker words of the started workers below `T`: what the wake loop may write. -/
def Parkers (wp : BitVec 64) (T : Nat) (d : DataMem) (q : BitVec 64) : Prop :=
  ∃ i < T, WordAt d (onceAddr wp i) 4 0 ∧ InRange (parkerOf d wp i) 4 q

/-- **A dispatch's thread**: `num_threads()` is `T`; the thread's `IN_TASK` byte at `it` is clear,
its `WORKER_ID` at `cell` is `w0 < T`; the statics do not wrap around; `it` is apart from the
statics and the cell, and is neither the runtime's nor a GOT slot's. -/
structure PubPre (T : Nat) (it cell : BitVec 64) (w0 : Nat) (σ : RtState) (d : DataMem) : Prop where
  topo : TopologyAt T d
  inTask : WordAt d it 1 0
  cellW : WordAt d cell 8 w0
  w0 : w0 < T
  topoNw : NoWrap (addrOf topologyLabel) topoBytes
  poolNw : NoWrap (addrOf poolLabel) poolStaticBytes
  panicNw : NoWrap (addrOf globalPanicCountLabel) 8
  itStatics : ¬ Statics it
  itCell : ¬ InRange cell 8 it
  itOwn : ¬ σ.own it
  itGot : GotApart it 1

end

/-! ## The words a dispatch reads -/

theorem sum_eq_zero_mem : ∀ {l : List Nat}, l.sum = 0 → ∀ x ∈ l, x = 0
  | [], _, _, hx => by cases hx
  | a :: l, h, x, hx => by
    rw [List.sum_cons] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact sum_eq_zero_mem (by omega) x hx

/-- An address is its base plus its offset. -/
theorem addr_of_sub' (a q : BitVec 64) : a + BitVec.ofNat 64 (q - a).toNat = q := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

theorem wordOf_zero_byte {d : DataMem} {a : BitVec 64} {n : Nat} (h : wordOf d a n = 0) {i : Nat}
    (hi : i < n) : (d.get? (a + BitVec.ofNat 64 i)).getD 0 = 0 := by
  unfold wordOf at h
  have hx := sum_eq_zero_mem h _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
  have hp : 0 < 256 ^ i := Nat.pow_pos (by decide)
  have h0 : ((d.get? (a + BitVec.ofNat 64 i)).getD 0).toNat = 0 :=
    (Nat.mul_eq_zero.mp hx).resolve_right (Nat.pos_iff_ne_zero.mp hp)
  exact UInt8.toNat_inj.mp (by simpa using h0)

/-- **A zero word's sub-word is zero**: the `m` bytes at `o` of a zero word of `n ≥ o + m` bytes. -/
theorem WordAt.zero_sub {d : DataMem} {a : BitVec 64} {n o m : Nat} (h : WordAt d a n 0)
    (hm : o + m ≤ n) : WordAt d (a + BitVec.ofNat 64 o) m 0 := by
  refine wordAt_of_digits (Nat.pow_pos (by decide)) fun i hi ↦ ?_
  have hs := h.1 (o + i) (by omega)
  have hz := wordOf_zero_byte h.2 (i := o + i) (by omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hs
  rw [hb] at hz ⊢
  simp only [Option.getD_some] at hz
  simp [hz]

section
variable [Kraken.Labels]

/-- `TOPOLOGY` is initialized: its `Once` word is `0`. -/
theorem TopologyAt.once {T : Nat} {d : DataMem} (h : TopologyAt T d) :
    WordAt d (addrOf topologyLabel + 16#64) 4 0 := h.choose_spec.choose_spec.2.2.1

/-- `num_threads()`: `TOPOLOGY`'s two counts sum to `T ≥ 1`. -/
theorem TopologyAt.counts {T : Nat} {d : DataMem} (h : TopologyAt T d) :
    ∃ perf eff, WordAt d (addrOf topologyLabel) 8 perf ∧ WordAt d (addrOf topologyLabel + 8#64) 8 eff ∧
      T = perf + eff ∧ 1 ≤ T :=
  let ⟨perf, eff, h1, h2, _, h4, h5⟩ := h
  ⟨perf, eff, h1, h2, h4, h5⟩

/-- `TOPOLOGY`'s bytes that a dispatch reads are data memory. -/
theorem TopologyAt.mapped {T : Nat} {d : DataMem} (h : TopologyAt T d) :
    Mapped d (addrOf topologyLabel) topoBytes := by
  obtain ⟨perf, eff, h1, h2, h3, -⟩ := h
  intro i hi
  unfold topoBytes at hi
  by_cases h8 : i < 8
  · exact h1.1 i h8
  by_cases h16 : i < 16
  · have := h2.1 (i - 8) (by omega)
    rwa [BitVec.add_assoc, show (8#64 : BitVec 64) + BitVec.ofNat 64 (i - 8) = BitVec.ofNat 64 i by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]; congr 1; omega] at this
  · have := h3.1 (i - 16) (by omega)
    rwa [BitVec.add_assoc, show (16#64 : BitVec 64) + BitVec.ofNat 64 (i - 16) = BitVec.ofNat 64 i by
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]; congr 1; omega] at this

/-- `TOPOLOGY` survives a change of memory that keeps its bytes. -/
theorem TopologyAt.of_agree {T : Nat} {d d' : DataMem} (h : TopologyAt T d)
    (hag : ∀ i < topoBytes, d'.get? (addrOf topologyLabel + BitVec.ofNat 64 i) =
      d.get? (addrOf topologyLabel + BitVec.ofNat 64 i)) : TopologyAt T d' := by
  obtain ⟨perf, eff, h1, h2, h3, h4, h5⟩ := h
  have hw : ∀ {o n v : Nat}, o + n ≤ topoBytes → WordAt d (addrOf topologyLabel + BitVec.ofNat 64 o) n v →
      WordAt d' (addrOf topologyLabel + BitVec.ofNat 64 o) n v := fun hon hw ↦ hw.of_agree fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hag _ (by omega)
  refine ⟨perf, eff, ?_, hw (o := 8) (by decide) h2, hw (o := 16) (by decide) h3, h4, h5⟩
  have := hw (o := 0) (n := 8) (by decide) (by rw [BitVec.add_zero]; exact h1)
  rwa [BitVec.add_zero] at this

/-- `POOL` holds `p` and is initialized. -/
theorem PoolAt.static {p wp : BitVec 64} {T : Nat} {d : DataMem} (h : PoolAt p wp T d) :
    WordAt d (addrOf poolLabel) 8 p.toNat ∧ WordAt d (addrOf poolLabel + 8#64) 4 0 :=
  ⟨h.1, h.2.1⟩

/-- `POOL`'s bytes that a dispatch reads are data memory. -/
theorem PoolAt.staticMapped {p wp : BitVec 64} {T : Nat} {d : DataMem} (h : PoolAt p wp T d) :
    Mapped d (addrOf poolLabel) poolStaticBytes := by
  intro i hi
  unfold poolStaticBytes at hi
  by_cases h8 : i < 8
  · exact h.1.1 i h8
  · have := h.2.1.1 (i - 8) (by omega)
    rwa [BitVec.add_assoc, show (8#64 : BitVec 64) + BitVec.ofNat 64 (i - 8) = BitVec.ofNat 64 i by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]; congr 1; omega] at this

/-- The dispatch lock's futex word is free. -/
theorem PoolAt.lock {p wp : BitVec 64} {T : Nat} {d : DataMem} (h : PoolAt p wp T d) :
    WordAt d (p + BitVec.ofNat 64 poolDispatchLock) 4 0 := by
  have := WordAt.zero_sub (show WordAt d _ 5 0 from h.2.2.2.2.1) (o := 0) (m := 4) (by decide)
  rwa [BitVec.add_zero] at this

/-- The dispatch lock is not poisoned: its poison byte, at `p + 540`, is `0`. -/
theorem PoolAt.poison {p wp : BitVec 64} {T : Nat} {d : DataMem} (h : PoolAt p wp T d) :
    WordAt d (p + BitVec.ofNat 64 (poolDispatchLock + 4)) 1 0 := by
  have := WordAt.zero_sub (show WordAt d _ 5 0 from h.2.2.2.2.1) (o := 4) (m := 1) (by decide)
  rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at this

/-- The workers' array and its length `T`. -/
theorem PoolAt.workers {p wp : BitVec 64} {T : Nat} {d : DataMem} (h : PoolAt p wp T d) :
    WordAt d (p + BitVec.ofNat 64 poolWorkers) 8 wp.toNat ∧
      WordAt d (p + BitVec.ofNat 64 poolWorkersLen) 8 T :=
  ⟨h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩

/-- The `Pool` is data memory that does not wrap around. -/
theorem PoolAt.bytes {p wp : BitVec 64} {T : Nat} {d : DataMem} (h : PoolAt p wp T d) :
    Mapped d p poolBytes ∧ NoWrap p poolBytes :=
  ⟨h.2.2.1, h.2.2.2.1⟩

/-- The workers' array is data memory that does not wrap around. -/
theorem PoolAt.array {p wp : BitVec 64} {T : Nat} {d : DataMem} (h : PoolAt p wp T d) :
    Mapped d wp (workerBytes * T) ∧ NoWrap wp (workerBytes * T) :=
  ⟨h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1⟩

/-- No thread is panicking. -/
theorem PoolAt.noPanic {p wp : BitVec 64} {T : Nat} {d : DataMem} (h : PoolAt p wp T d) : NoPanic d :=
  h.2.2.2.2.2.2.2.2.2.2.2.2

/-- A started worker's parker word is data memory. -/
theorem PoolAt.parkerMapped {p wp : BitVec 64} {T : Nat} {d : DataMem} (hT : 2 ≤ T) (h : PoolAt p wp T d) {i : Nat}
    (hi : i < T) (ho : WordAt d (onceAddr wp i) 4 0) : Mapped d (parkerOf d wp i) 4 := fun j hj ↦
  h.2.2.2.2.2.2.2.2.2.2.2.1 _ ⟨hT, .inr (.inr ⟨i, hi, ho, by
    simp only [InRange]
    unfold parkerOf
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    omega⟩)⟩

omit [Kraken.Labels] in
/-- The wake loop's bytes are the pool's. -/
theorem Parkers.poolMem {p wp : BitVec 64} {T : Nat} {d : DataMem} {q : BitVec 64} (hT : 2 ≤ T)
    (h : Parkers wp T d q) : PoolMem p wp T d q := ⟨hT, .inr (.inr h)⟩

omit [Kraken.Labels] in
/-- `PoolMem` reads only the workers' array: it is the same in memory that agrees there. -/
theorem poolMem_congr {p wp : BitVec 64} {T : Nat} {d d' : DataMem}
    (h : ∀ q, InRange wp (workerBytes * T) q → d'.get? q = d.get? q) (q : BitVec 64) :
    PoolMem p wp T d' q ↔ PoolMem p wp T d q := by
  -- Byte `o + j` of worker `i`, in the array.
  have hb : ∀ i < T, ∀ o j, o + j < workerBytes →
      d'.get? (wp + BitVec.ofNat 64 (workerBytes * i + o) + BitVec.ofNat 64 j) =
        d.get? (wp + BitVec.ofNat 64 (workerBytes * i + o) + BitVec.ofNat 64 j) := by
    intro i hi o j hoj
    refine h _ ?_
    simp only [InRange]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    have : workerBytes * (i + 1) ≤ workerBytes * T := Nat.mul_le_mul_left _ hi
    rw [Nat.mul_succ] at this
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  have hw : ∀ i < T, wordOf d' (wp + BitVec.ofNat 64 (workerBytes * i)) 8 =
      wordOf d (wp + BitVec.ofNat 64 (workerBytes * i)) 8 := fun i hi ↦ wordOf_congr fun j hj ↦ by
    have := hb i hi 0 j (by unfold workerBytes; omega)
    rwa [Nat.add_zero] at this
  have ho : ∀ i < T, WordAt d' (onceAddr wp i) 4 0 ↔ WordAt d (onceAddr wp i) 4 0 := fun i hi ↦
    ⟨fun h' ↦ h'.of_agree fun j hj ↦
      (hb i hi _ j (by unfold workerBytes workerOnce; omega)).symm,
     fun h' ↦ h'.of_agree fun j hj ↦ hb i hi _ j (by unfold workerBytes workerOnce; omega)⟩
  unfold PoolMem
  constructor
  · rintro ⟨hT, h1 | h1 | ⟨i, hi, h2, h3⟩⟩
    · exact ⟨hT, .inl h1⟩
    · exact ⟨hT, .inr (.inl h1)⟩
    · exact ⟨hT, .inr (.inr ⟨i, hi, (ho i hi).mp h2, by rwa [← hw i hi]⟩)⟩
  · rintro ⟨hT, h1 | h1 | ⟨i, hi, h2, h3⟩⟩
    · exact ⟨hT, .inl h1⟩
    · exact ⟨hT, .inr (.inl h1)⟩
    · exact ⟨hT, .inr (.inr ⟨i, hi, (ho i hi).mpr h2, by rwa [hw i hi]⟩)⟩

omit [Kraken.Labels] in
/-- `poolMem_congr` where the agreement on the workers' array is known with two threads or more: with one
there is no pool memory. -/
theorem poolMem_congr_of {p wp : BitVec 64} {T : Nat} {d d' : DataMem}
    (h : 2 ≤ T → ∀ q, InRange wp (workerBytes * T) q → d'.get? q = d.get? q) (q : BitVec 64) :
    PoolMem p wp T d' q ↔ PoolMem p wp T d q :=
  ⟨fun hq ↦ (poolMem_congr (h hq.1) q).mp hq, fun hq ↦ (poolMem_congr (h hq.1) q).mpr hq⟩

/-- The bytes of a dispatch's thread that the publication reads or writes, besides the pool's: the
statics, `IN_TASK` at `it`, `WORKER_ID` at `cell`. -/
def PubBytes (it cell : BitVec 64) (q : BitVec 64) : Prop :=
  Statics q ∨ InRange it 1 q ∨ InRange cell 8 q

/-! ## The wake loop -/

/-- **The wake loop's progress** from `d0`: data memory kept, and changed only at the started
workers' parker words (as `d0` places them) and the bytes `St` (the futex wake's stack). -/
def Woken (wp : BitVec 64) (T : Nat) (St : BitVec 64 → Prop) (d0 d : DataMem) : Prop :=
  Kept d0 d ∧ SameOutside d0 d (fun q ↦ Parkers wp T d0 q ∨ St q)

omit [Kraken.Labels] in
theorem Woken.refl (wp : BitVec 64) (T : Nat) (St : BitVec 64 → Prop) (d : DataMem) :
    Woken wp T St d d :=
  ⟨fun _ h ↦ h, fun _ _ ↦ rfl⟩

/-- What the wake loop needs of the pool at `p`, in memory `d`: the workers' array does not wrap
around, and each started worker's parker word does not wrap around and is apart from the `Pool` and
the array. -/
structure WakeOk (p wp : BitVec 64) (T : Nat) (d : DataMem) : Prop where
  array : NoWrap wp (workerBytes * T)
  parker : ∀ i < T, WordAt d (onceAddr wp i) 4 0 → NoWrap (parkerOf d wp i) 4 ∧
    ∀ j < 4, ¬ InRange p poolBytes (parkerOf d wp i + BitVec.ofNat 64 j) ∧
      ¬ InRange wp (workerBytes * T) (parkerOf d wp i + BitVec.ofNat 64 j)

/-- The pool's memory is apart from the statics a dispatch reads. -/
theorem _root_.ProverAsm.Runtime.PoolPre.not_statics {p wp : BitVec 64} {T : Nat} {it cell : BitVec 64}
    {σ : RtState} {d : DataMem} (h : PoolPre p wp T it cell σ d) {q : BitVec 64}
    (hq : PoolMem p wp T d q) : ¬ Statics q := by
  have ⟨hd, hg⟩ := h.statics q hq
  rintro (h1 | h1 | h1)
  · exact hd (.inl h1)
  · exact hd (.inr (.inl h1))
  · exact hg h1

theorem _root_.ProverAsm.Runtime.PoolPre.wakeOk {p wp : BitVec 64} {T : Nat} {it cell : BitVec 64} {σ : RtState} {d : DataMem}
    (h : PoolPre p wp T it cell σ d) : WakeOk p wp T d :=
  ⟨(PoolAt.array h.pool).2, h.parker⟩

omit [Kraken.Labels] in
/-- Byte `o + i` of worker `j < T` is the array's. -/
theorem worker_inRange {wp : BitVec 64} {T j : Nat} (hj : j < T) {o i : Nat} (hoi : o + i < workerBytes) :
    InRange wp (workerBytes * T) (wp + BitVec.ofNat 64 (workerBytes * j + o) + BitVec.ofNat 64 i) := by
  simp only [InRange]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  have : workerBytes * (j + 1) ≤ workerBytes * T := Nat.mul_le_mul_left _ hj
  rw [Nat.mul_succ] at this
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)

omit [Kraken.Labels] in
/-- Worker `j`'s thread's parker word depends only on the array. -/
theorem parkerOf_congr {wp : BitVec 64} {T j : Nat} (hj : j < T) {d d' : DataMem}
    (h : ∀ q, InRange wp (workerBytes * T) q → d'.get? q = d.get? q) :
    parkerOf d' wp j = parkerOf d wp j := by
  unfold parkerOf
  rw [wordOf_congr (d' := d) fun i hi ↦ by
    have := h _ (worker_inRange (o := 0) (i := i) hj (by unfold workerBytes; omega))
    rw [Nat.add_zero] at this
    exact this]

omit [Kraken.Labels] in
/-- Worker `j`'s thread handle depends only on the array. -/
theorem threadOf_congr {wp : BitVec 64} {T j : Nat} (hj : j < T) {d d' : DataMem}
    (h : ∀ q, InRange wp (workerBytes * T) q → d'.get? q = d.get? q) :
    threadOf d' wp j = threadOf d wp j := by
  unfold threadOf
  rw [wordOf_congr (d' := d) fun i hi ↦ by
    have := h _ (worker_inRange (o := 0) (i := i) hj (by unfold workerBytes; omega))
    rw [Nat.add_zero] at this
    exact this]

omit [Kraken.Labels] in
/-- A started worker's `Once` word depends only on the array. -/
theorem once_congr {wp : BitVec 64} {T j : Nat} (hj : j < T) {d d' : DataMem}
    (h : ∀ q, InRange wp (workerBytes * T) q → d'.get? q = d.get? q) (ho : WordAt d (onceAddr wp j) 4 0) :
    WordAt d' (onceAddr wp j) 4 0 :=
  ho.of_agree fun i hi ↦ h _ (worker_inRange hj (by unfold workerOnce workerBytes; omega))

omit [Kraken.Labels] in
/-- `WakeOk` depends only on the array. -/
theorem WakeOk.of_agree {p wp : BitVec 64} {T : Nat} {d d' : DataMem} (hw : WakeOk p wp T d)
    (h : ∀ q, InRange wp (workerBytes * T) q → d'.get? q = d.get? q) : WakeOk p wp T d' :=
  ⟨hw.array, fun i hi ho ↦ by
    have ho' := once_congr hi (fun q hq ↦ (h q hq).symm) ho
    rw [parkerOf_congr hi h]
    exact hw.parker i hi ho'⟩

omit [Kraken.Labels] in
/-- The workers' array is as at the loop's start. -/
theorem Woken.array {p wp : BitVec 64} {T : Nat} {St : BitVec 64 → Prop} {d0 d : DataMem}
    (h : Woken wp T St d0 d) (hw : WakeOk p wp T d0) (hst : ∀ q, St q → ¬ InRange wp (workerBytes * T) q)
    (q : BitVec 64) (hq : InRange wp (workerBytes * T) q) : d.get? q = d0.get? q :=
  h.2 q fun h' ↦ h'.elim (fun ⟨i, hi, ho, hin⟩ ↦ by
    have := (hw.parker i hi ho).2 (q - parkerOf d0 wp i).toNat hin
    rw [addr_of_sub'] at this
    exact this.2 hq) (fun hs ↦ hst q hs hq)

omit [Kraken.Labels] in
/-- The `Pool` is as at the loop's start. -/
theorem Woken.pool {p wp : BitVec 64} {T : Nat} {St : BitVec 64 → Prop} {d0 d : DataMem}
    (h : Woken wp T St d0 d) (hw : WakeOk p wp T d0) (hst : ∀ q, St q → ¬ InRange p poolBytes q)
    (q : BitVec 64) (hq : InRange p poolBytes q) : d.get? q = d0.get? q :=
  h.2 q fun h' ↦ h'.elim (fun ⟨i, hi, ho, hin⟩ ↦ by
    have := (hw.parker i hi ho).2 (q - parkerOf d0 wp i).toNat hin
    rw [addr_of_sub'] at this
    exact this.1 hq) (fun hs ↦ hst q hs hq)

omit [Kraken.Labels] in
/-- **A step of the wake loop**: a change of memory at worker `j`'s thread's parker word (a started
worker's) and `St` keeps the progress. -/
theorem Woken.step {p wp : BitVec 64} {T : Nat} {St : BitVec 64 → Prop} {d0 d d' : DataMem}
    (h : Woken wp T St d0 d) (hw : WakeOk p wp T d0) (hst : ∀ q, St q → ¬ InRange wp (workerBytes * T) q)
    {j : Nat} (hj : j < T) (ho : WordAt d (onceAddr wp j) 4 0) (hk : Kept d d')
    (hs : SameOutside d d' (fun q ↦ InRange (parkerOf d wp j) 4 q ∨ St q)) : Woken wp T St d0 d' := by
  have harr := h.array hw hst
  have ho0 : WordAt d0 (onceAddr wp j) 4 0 := once_congr hj (fun q hq ↦ (harr q hq).symm) ho
  have hpk : parkerOf d wp j = parkerOf d0 wp j := parkerOf_congr hj harr
  refine ⟨fun q hq ↦ hk q (h.1 q hq), fun q hq ↦ ?_⟩
  rw [hs q fun h' ↦ h'.elim (fun hin ↦ hq (.inl ⟨j, hj, ho0, hpk ▸ hin⟩)) (fun h' ↦ hq (.inr h'))]
  exact h.2 q hq

omit [Kraken.Labels] in
/-- A change of memory in `St` (the futex wake's stack) keeps the progress. -/
theorem Woken.of_st {wp : BitVec 64} {T : Nat} {St : BitVec 64 → Prop} {d0 d d' : DataMem}
    (h : Woken wp T St d0 d) (hk : Kept d d') (hs : SameOutside d d' St) : Woken wp T St d0 d' :=
  ⟨fun q hq ↦ hk q (h.1 q hq), fun q hq ↦ (hs q fun h' ↦ hq (.inr h')).trans (h.2 q hq)⟩

end
section
variable [Kraken.Labels]

/-! ## The preconditions survive a change of memory -/

/-- **The dispatching thread's facts survive** a change of memory that keeps its bytes, for a runtime
that does not own `IN_TASK`. -/
theorem PubPre.of_agree {T : Nat} {it cell : BitVec 64} {w0 : Nat} {σ σ' : RtState} {d d' : DataMem}
    (h : PubPre T it cell w0 σ d) (hag : ∀ q, PubBytes it cell q → d'.get? q = d.get? q)
    (hown : ¬ σ'.own it) : PubPre T it cell w0 σ' d' :=
  { h with
    topo := TopologyAt.of_agree h.topo fun i hi ↦ hag _ (.inl (.inl (inRange_add (by decide) hi)))
    inTask := h.inTask.of_agree fun i hi ↦ hag _ (.inr (.inl (inRange_add (by decide) hi)))
    cellW := h.cellW.of_agree fun i hi ↦ hag _ (.inr (.inr (inRange_add (by decide) hi)))
    itOwn := hown }

/-- **The pool's facts in new memory** where the pool is between two dispatches (`PoolAt`) with the
same workers' array and `Pool::entry` closed (`hen`: after a dispatch, by the end of its wait), for a runtime that does not own the pool's memory. -/
theorem _root_.ProverAsm.Runtime.PoolPre.of_pool {p wp : BitVec 64} {T : Nat} {it cell : BitVec 64} {σ σ' : RtState}
    {d d' : DataMem} (h : PoolPre p wp T it cell σ d) (hpool : PoolAt p wp T d')
    (harr : ∀ q, InRange wp (workerBytes * T) q → d'.get? q = d.get? q)
    (hown : ∀ q, PoolMem p wp T d q → ¬ σ'.own q)
    (hen : ∃ v, entryClosed ≤ v ∧ WordAt d' (p + BitVec.ofNat 64 poolEntry) 8 v) : PoolPre p wp T it cell σ' d' := by
  have hpm : ∀ q, PoolMem p wp T d' q ↔ PoolMem p wp T d q := poolMem_congr harr
  exact ⟨h.align, hen, hpool, h.workers, fun q hq ↦ h.statics q ((hpm q).mp hq), fun hq ↦ h.itApart ((hpm it).mp hq),
    fun i hi hq ↦ h.cellApart i hi ((hpm _).mp hq), fun q hq ↦ hown q ((hpm q).mp hq),
    fun l hl i hi hq ↦ h.got l hl i hi ((hpm _).mp hq), fun i hi ho ↦ by
      rw [parkerOf_congr hi harr]
      exact h.parker i hi (once_congr hi (fun q hq ↦ (harr q hq).symm) ho)⟩

/-- **The pool's facts survive** a change of memory that keeps the pool's memory and the statics,
for a runtime that does not own the pool's memory. -/
theorem _root_.ProverAsm.Runtime.PoolPre.of_agree {p wp : BitVec 64} {T : Nat} {it cell : BitVec 64} {σ σ' : RtState}
    {d d' : DataMem} (hT : 2 ≤ T) (h : PoolPre p wp T it cell σ d)
    (hag : ∀ q, PoolMem p wp T d q ∨ Statics q → d'.get? q = d.get? q)
    (hown : ∀ q, PoolMem p wp T d q → ¬ σ'.own q) : PoolPre p wp T it cell σ' d' := by
  have harr : ∀ q, InRange wp (workerBytes * T) q → d'.get? q = d.get? q := fun q hq ↦
    hag q (.inl ⟨hT, .inr (.inl hq)⟩)
  have hpm : ∀ q, PoolMem p wp T d' q ↔ PoolMem p wp T d q := poolMem_congr harr
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h.pool
  have hP : ∀ {o n v : Nat}, o + n ≤ poolBytes → WordAt d (p + BitVec.ofNat 64 o) n v →
      WordAt d' (p + BitVec.ofNat 64 o) n v := fun hon hw ↦ hw.of_agree fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hag _ (.inl ⟨hT, .inl (inRange_add (by unfold poolBytes at *; omega) (by omega))⟩)
  have hS : ∀ {a : BitVec 64} {n v : Nat}, (∀ i < n, Statics (a + BitVec.ofNat 64 i)) → WordAt d a n v →
      WordAt d' a n v := fun ha hw ↦ hw.of_agree fun i hi ↦ hag _ (.inr (ha i hi))
  have hpool : PoolAt p wp T d' := by
    refine ⟨hS (fun i hi ↦ .inr (.inl (inRange_add (by decide) (by unfold poolStaticBytes; omega)))) h1,
      hS (fun i hi ↦ .inr (.inl (by
        rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
        exact inRange_add (by decide) (by unfold poolStaticBytes; omega)))) h2,
      fun i hi ↦ by rw [hag _ (.inl ⟨hT, .inl (inRange_add (by decide) hi)⟩)]; exact h3 i hi, h4,
      hP (by decide) h5, hP (by decide) h6, hP (by decide) h7, hP (by decide) h8, hP (by decide) h9,
      fun i hi ↦ by
        rw [harr _ (by
          unfold InRange
          rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by unfold NoWrap at h11; omega)]
          exact hi)]
        exact h10 i hi,
      h11, fun q hq ↦ by rw [hag q (.inl ((hpm q).mp hq))]; exact h12 q ((hpm q).mp hq),
      hS (fun i hi ↦ .inr (.inr (inRange_add (by decide) hi))) h13⟩
  exact h.of_pool hpool harr hown (h.closed.imp fun _ hv ↦ ⟨hv.1, hP (by decide) hv.2⟩)

/-- **The runtime's state survives a dispatch's writes** for a run that states what it keeps with `rtRel R`:
no byte of a live block is in `R`. -/
theorem RtAt.of_same_rt {rt : Runtime} {σ : RtState} {d d' : DataMem} {W R : BitVec 64 → Prop}
    (h : RtAt rt σ d) (hk : KeptRel (NativeRustcX64.Sym.Cfg.rtRel R) d d')
    (hR : ∀ b ∈ σ.live, ∀ i < b.2, ¬R (b.1 + BitVec.ofNat 64 i))
    (hw : SameOutside d d' W) (hown : ∀ q, W q → ¬ σ.own q)
    (hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ W (gotAddr l + BitVec.ofNat 64 i)) : RtAt rt σ d' :=
  ⟨rt.inv_frame σ _ _ h.1 fun q hq ↦ hw q fun hW ↦ hown q hW hq, LiveApart.of_kept_rt h.2.1 hk hR,
    GotSlots.of_sameOutside h.2.2 hw hgot⟩

/-- **The runtime's state survives a dispatch's writes**: memory kept mapped, and changed only at
bytes `W` that are neither the runtime's nor a GOT slot's. -/
theorem RtAt.of_same {rt : Runtime} {σ : RtState} {d d' : DataMem} {W : BitVec 64 → Prop}
    (h : RtAt rt σ d) (hk : Kept d d') (hw : SameOutside d d' W) (hown : ∀ q, W q → ¬ σ.own q)
    (hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ W (gotAddr l + BitVec.ofNat 64 i)) : RtAt rt σ d' :=
  RtAt.of_same_rt h (R := fun _ ↦ False) (Kept.toRel hk) (fun _ _ _ _ h ↦ h) hw hown hgot

end

/-! ## The walks' helpers -/

section
open NativeRustcX64.Sym
open ProverX64V3Clmul.Trace (writesIn get?_of_unwritten eq_apply add_ofNat_apply)

theorem eq_of_inRange_one {a x : BitVec 64} (h : InRange a 1 x) : x = a := by
  unfold InRange at h
  have h0 : x - a = 0#64 := BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega)
  rw [← BitVec.sub_add_cancel x a, h0, BitVec.zero_add]

/-- Two runs of bytes apart share no byte. -/
theorem not_inRange_of_apart {a b q : BitVec 64} {n m : Nat} (h : Apart a n b m) (ha : NoWrap a n)
    (hb : NoWrap b m) (hq : InRange b m q) : ¬ InRange a n q := fun hq' ↦ by
  unfold NoWrap at ha hb
  rw [ProverX64V3Clmul.Runtime.inRange_iff ha] at hq'
  rw [ProverX64V3Clmul.Runtime.inRange_iff hb] at hq
  unfold Apart at h
  omega

/-- **The bytes a walk left**: a byte of the frame's region (region 0, `N` bytes from `F - 8`) whose
offset no write covers (`P` the offsets written), or of no other region a write goes to, is as
before. -/
theorem frame_same [Kraken.Labels] {env : Env} {S' : SState} {d' : MachineData} (hm : Match env S' d')
    (hwf : env.WFRo) {F : BitVec 64} {N : Nat} (hb0 : env.regions[0]? = some (F - 8#64, N))
    {rs : List Nat} (hwi : writesIn (0 :: rs) S' = true) {P : Nat → Prop}
    (hf : ∀ i < N, ¬ P i → findWrite 0 i S'.mem = none) {q : BitVec 64}
    (hq0 : InRange (F - 8#64) N q → ¬ P (q - (F - 8#64)).toNat)
    (hqr : ∀ r ∈ rs, ∀ b sz, env.regions[r]? = some (b, sz) → ¬ InRange b sz q) :
    d'.dmem.get? q = env.mem0.get? q := by
  by_cases hin : InRange (F - 8#64) N q
  · have := hm.mem 0 _ N hb0 _ hin
    unfold memByte at this
    rw [hf _ hin (hq0 hin), addr_of_sub'] at this
    exact this
  · refine get?_of_unwritten hm hwf hwi fun r hr b sz hb hin' ↦ ?_
    rcases List.mem_cons.mp hr with rfl | hr
    · rw [hb0] at hb; cases hb; exact hin hin'
    · exact hqr r hr b sz hb hin'

/-- **No write covers region `r`'s offsets below `n` outside the ranges `ws`**, a check. -/
def keepsOff (r n : Nat) (ws : List (Nat × Nat)) (mem : List Write) : Bool :=
  (List.range n).all fun i ↦ ws.any (fun ab ↦ decide (ab.1 ≤ i ∧ i < ab.2)) || (findWrite r i mem).isNone

theorem keepsOff_none {r n : Nat} {ws : List (Nat × Nat)} {mem : List Write} (h : keepsOff r n ws mem = true)
    {i : Nat} (hi : i < n) (hw : ∀ ab ∈ ws, ¬ (ab.1 ≤ i ∧ i < ab.2)) : findWrite r i mem = none := by
  unfold keepsOff at h
  have := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at this
  rcases this with ⟨ab, hab, h'⟩ | h'
  · exact absurd h' (hw ab hab)
  · exact h'

/-- **The `n` bytes at `o` of region `r` are `v`'s**, a check. -/
def wroteAt (r o n : Nat) (v : Sym) (mem : List Write) : Bool :=
  (List.range n).all fun i ↦ findWrite r (o + i) mem == some (v, i)

theorem wroteAt_get {r o n : Nat} {v : Sym} {mem : List Write} (h : wroteAt r o n v mem = true) :
    ∀ i < n, findWrite r (o + i) mem = some (v, i) := fun i hi ↦ by
  have := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  simpa using this

/-- `24 T` fits a word where `24 T` bytes do not wrap around. -/
theorem mul24_lt {T : Nat} (h : 24 * T ≤ 2 ^ 64) : 24 * T < 2 ^ 64 :=
  Nat.lt_of_le_of_ne h fun e ↦ by
    have h3 : (24 * T) % 3 = 0 := by rw [show 24 * T = 3 * (8 * T) by omega]; exact Nat.mul_mod_right _ _
    rw [e] at h3
    exact absurd h3 (by decide)

/-- **No write covers the `n` bytes at `o` of region `r`**, a check. -/
def untouched (r o n : Nat) (mem : List Write) : Bool :=
  (List.range n).all fun i ↦ (findWrite r (o + i) mem).isNone

/-- A word no write covers is as before. -/
theorem wordAt_untouched [Kraken.Labels] {env : Env} {S' : SState} {d' : MachineData} (hm : Match env S' d')
    {r : Nat} {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz)) {o n v : Nat}
    (hon : o + n ≤ sz) (hu : untouched r o n S'.mem = true) (hw : WordAt env.mem0 (b + BitVec.ofNat 64 o) n v) :
    WordAt d'.dmem (b + BitVec.ofNat 64 o) n v :=
  hw.of_agree fun i hi ↦ by
    have hn := List.all_eq_true.mp hu i (List.mem_range.mpr hi)
    simp only [Option.isNone_iff_eq_none] at hn
    have := hm.mem r b sz hb (o + i) (by omega)
    unfold memByte at this
    rw [hn, ← add_ofNat_add_ofNat] at this
    exact this

theorem and32_self_apply {v : Nat} (hv : v < 2 ^ 32) :
    BinOp.apply .and .W32 (BitVec.ofNat 64 v) (BitVec.ofNat 64 v) = BitVec.ofNat 64 v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, NativeRustcX64.Sym.ext, NativeRustcX64.Sym.low, BitVec.toNat_setWidth,
    BitVec.toNat_and, BitVec.toNat_ofNat, Width.bits, Nat.and_self]
  omega

/-- Worker `j`'s address. -/
abbrev wAddr (wp : BitVec 64) (j : Nat) : BitVec 64 := wp + BitVec.ofNat 64 (workerBytes * j)

theorem wAddr_inRange {wp : BitVec 64} {T j : Nat} (hj : j < T) {i : Nat} (hi : i < 24) :
    InRange wp (workerBytes * T) (wAddr wp j + BitVec.ofNat 64 i) := by
  have := worker_inRange (wp := wp) hj (o := 0) (i := i) (by unfold workerBytes; omega)
  rwa [Nat.add_zero] at this

theorem wAddr_alias {wp : BitVec 64} {t : Nat} :
    wp + BitVec.ofNat 64 (24 * t) = wAddr wp (t + 1) + BitVec.ofInt 64 (-24) := by
  rw [wAddr, show workerBytes * (t + 1) = 24 * t + 24 by unfold workerBytes; omega, BitVec.ofNat_add,
    BitVec.add_assoc, BitVec.add_assoc, show BitVec.ofNat 64 24 + BitVec.ofInt 64 (-24) = 0#64 by decide,
    BitVec.add_zero]

theorem wAddr_noWrap {wp : BitVec 64} {T j : Nat} (hj : j < T) (hw : NoWrap wp (workerBytes * T)) :
    NoWrap (wAddr wp j) 24 := by
  unfold NoWrap at *
  have : workerBytes * (j + 1) ≤ workerBytes * T := Nat.mul_le_mul_left _ hj
  rw [Nat.mul_succ] at this
  rw [wAddr, toNat_add_ofNat _ _ (by unfold workerBytes at *; omega)]
  unfold workerBytes at *
  omega

/-- The wake loop's next worker: the counter `r` (`24 t`, worker `t + 1`'s offset less `24`) plus `24`. -/
theorem cnt_next [Kraken.Labels] {env : Env} {r : Reg64} {t : Nat} (h : env.regs r = BitVec.ofNat 64 (24 * t)) :
    (Sym.bin .add .W64 (.lit 24) (.reg r)).eval env = BitVec.ofNat 64 (24 * (t + 1)) := by
  show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (env.regs r) = _
  rw [h, add_ofNat_apply]
  congr 1
  omega

/-- The wake loop's end test, the limit `l` (`24 (T - 1)`) against the next counter: past the last
worker. -/
theorem end_eval [Kraken.Labels] {env : Env} {l r : Reg64} {t T : Nat} (h24 : 24 * T < 2 ^ 64) (ht : t + 1 < T)
    (hrbx : env.regs l = BitVec.ofNat 64 (24 * (T - 1))) (hr : env.regs r = BitVec.ofNat 64 (24 * t)) :
    (SBool.cmp .eq .W64 (.reg l) (.bin .add .W64 (.lit 24) (.reg r))).eval env = decide (t + 2 = T) := by
  show CmpOp.apply .eq .W64 (env.regs l) ((Sym.bin .add .W64 (.lit 24) (.reg r)).eval env) = _
  rw [cnt_next hr, hrbx, eq_apply (by omega) (by omega)]
  simp only [decide_eq_decide]
  omega

end

end

end ProverX64V3Clmul.Runtime
