module

public import ProverX64V3Clmul.Runtime.Publish
public import ProverAsm.Runtime.Drain
public import ProverAsm.Runtime.Footprint

/-!
# A dispatch's join, after `drain` returns

After `drain(p)` the inlined dispatch (`parallel::for_each_chunk`) runs the same sequence at every
site, each with its own registers and frame:

1. `AwaitWorkers`' drop: `Pool::entry` (offset 256) gets its top bit `CLOSED` set by a
   `lock cmpxchg` loop (`fetch_or`), the joined count is its old value without that bit (`bzhi`),
   and the dispatcher spins (`pause`) until `Pool::exited` (offset 384) equals it.
2. `pool.panic.lock()`: `lock cmpxchg` from `0` to `1` at `p + 544` (else `lock_contended`),
   `GLOBAL_PANIC_COUNT` (else `is_zero_slow_path`) and the poison byte at `p + 548` (else
   `unwrap_failed`).
3. `take()`: the payload's two words at `p + 552` read, the first set to `0`; the guard's drop
   reads `GLOBAL_PANIC_COUNT` (to poison the lock if a panic began), then unlocks: `xchg` of `0`
   at `p + 544`, a futex wake where it was `2`.
4. The dispatch guard's drop: the same for the dispatch lock at `p + 536` (its "was panicking"
   flag the one the lock saved, `0`).
5. A payload (not `0`) goes to `resume_unwind`; then `InTask`'s drop clears `IN_TASK`.

In a sequential run the publication zeroed `entry` and `exited` and took the dispatch lock, and
`drain`'s contract changes neither the `Pool` past the counter nor `GLOBAL_PANIC_COUNT`. So at
`drain`'s return the `Pool` is as `JoinAt` states (`JoinAt.of_lock`, then `JoinAt.of_agree` across
`drain`, `DrainPost.get?_eq` for the bytes of a job that does not write them): the loop's first
`cmpxchg` succeeds, the spin does not run, both locks are taken and released without a wake, and
there is no payload. A site's proof walks its own tail; this module holds what the walks share.

After the tail the pool is between two dispatches again (`PoolAt.of_join`), and the dispatching
thread's `IN_TASK` is clear (`PubPre.of_join`).

The inline path (fewer than two tasks or threads, `PInline` at a site) calls the trampoline itself
on the tasks `[0, n)` as worker `w0`, when `n > 0`. `inline_spec` gives what that call leaves in
the shape `drain`'s does (`RanInOrder`, `DrainPost.ranInOrder`), so a site's model applies to
both paths; with no task nothing runs (`ranInOrder_nil`).
-/

namespace ProverX64V3Clmul.Runtime

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-! ## The `Pool`'s words the join reads and writes -/

/-- `CLOSED`, the top bit of `Pool::entry`. -/
def closedBit : Nat := 2 ^ 63

/-- The `Pool`'s offsets that a publication writes: the generation (`lock inc`), the counter,
`entry`, `exited`, the job's three words and the dispatch lock's futex word. -/
def PubOff (i : Nat) : Prop :=
  i < 8 ∨ (128 ≤ i ∧ i < 136) ∨ (256 ≤ i ∧ i < 264) ∨ (384 ≤ i ∧ i < 392) ∨ (512 ≤ i ∧ i < 540)

/-- The `Pool`'s offsets that the join writes: `entry`, the dispatch lock's futex word, the panic
lock's futex word and the payload's first word. -/
def JoinOff (i : Nat) : Prop :=
  (256 ≤ i ∧ i < 264) ∨ (536 ≤ i ∧ i < 540) ∨ (544 ≤ i ∧ i < 548) ∨ (552 ≤ i ∧ i < 560)

section
variable [Kraken.Labels]

/-- **The `Pool` at `drain`'s return**: `entry` and `exited` `0`, the dispatch lock taken (`1`) and
not poisoned, the panic lock free and not poisoned, no payload, the `Pool` data memory that does not
wrap around, and no thread panicking. -/
structure JoinAt (p : BitVec 64) (d : DataMem) : Prop where
  entry : WordAt d (p + BitVec.ofNat 64 poolEntry) 8 0
  exited : WordAt d (p + BitVec.ofNat 64 poolExited) 8 0
  lock : WordAt d (p + BitVec.ofNat 64 poolDispatchLock) 4 1
  poison : WordAt d (p + BitVec.ofNat 64 (poolDispatchLock + 4)) 1 0
  panicLock : WordAt d (p + BitVec.ofNat 64 poolPanicLock) 5 0
  payload : WordAt d (p + BitVec.ofNat 64 poolPanicPayload) 8 0
  mapped : Mapped d p poolBytes
  nw : NoWrap p poolBytes
  noPanic : NoPanic d
  panicNw : NoWrap (addrOf globalPanicCountLabel) 8

end

/-! ## Zero words -/

/-- `a + o + j` is `a + (o + j)`. -/
theorem add_off (a : BitVec 64) (o j : Nat) :
    a + BitVec.ofNat 64 o + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (o + j) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **A zero word is zero bytes.** -/
theorem wordAt_zero_iff {d : DataMem} {a : BitVec 64} {n : Nat} :
    WordAt d a n 0 ↔ ∀ i < n, d.get? (a + BitVec.ofNat 64 i) = some 0 := by
  constructor
  · intro h i hi
    have hz := wordOf_zero_byte h.2 hi
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h.1 i hi)
    rw [hb] at hz ⊢
    simp only [Option.getD_some] at hz
    rw [hz]
  · intro h
    refine wordAt_of_digits (Nat.pow_pos (by decide)) fun i hi ↦ ?_
    rw [h i hi, Nat.zero_div]
    rfl

/-- Two zero words that follow each other are one. -/
theorem WordAt.zero_append {d : DataMem} {a : BitVec 64} {n m : Nat} (h1 : WordAt d a n 0)
    (h2 : WordAt d (a + BitVec.ofNat 64 n) m 0) : WordAt d a (n + m) 0 :=
  wordAt_zero_iff.mpr fun i hi ↦ by
    by_cases hn : i < n
    · exact wordAt_zero_iff.mp h1 i hn
    · have := wordAt_zero_iff.mp h2 (i - n) (by omega)
      rwa [add_off, Nat.add_sub_cancel' (by omega)] at this

section
variable [Kraken.Labels]

/-! ## Reading the join's words -/

/-- The panic lock's futex word is free. -/
theorem JoinAt.panicFutex {p : BitVec 64} {d : DataMem} (h : JoinAt p d) :
    WordAt d (p + BitVec.ofNat 64 poolPanicLock) 4 0 := by
  have := WordAt.zero_sub h.panicLock (o := 0) (m := 4) (by decide)
  rwa [BitVec.add_zero] at this

/-- The panic lock is not poisoned: its poison byte, at `p + 548`, is `0`. -/
theorem JoinAt.panicPoison {p : BitVec 64} {d : DataMem} (h : JoinAt p d) :
    WordAt d (p + BitVec.ofNat 64 (poolPanicLock + 4)) 1 0 := by
  have := WordAt.zero_sub h.panicLock (o := 4) (m := 1) (by decide)
  rwa [add_off] at this

/-! ## From the publication to `drain`'s return -/

omit [Kraken.Labels] in
/-- A `Pool` word that a change of memory keeps, at offsets it does not write. -/
theorem wordAt_pool {p : BitVec 64} {d0 d : DataMem} {X : Nat → Prop}
    (hag : ∀ i < poolBytes, ¬ X i → d.get? (p + BitVec.ofNat 64 i) = d0.get? (p + BitVec.ofNat 64 i))
    {o n v : Nat} (hon : o + n ≤ poolBytes) (hx : ∀ j < n, ¬ X (o + j))
    (hw : WordAt d0 (p + BitVec.ofNat 64 o) n v) : WordAt d (p + BitVec.ofNat 64 o) n v :=
  hw.of_agree fun j hj ↦ by rw [add_off]; exact hag _ (by omega) (hx j hj)

/-- `NoPanic` survives a change of memory that keeps `GLOBAL_PANIC_COUNT`. -/
theorem NoPanic.of_agree {d d' : DataMem} (h : NoPanic d)
    (hag : ∀ i < 8, d'.get? (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) =
      d.get? (addrOf globalPanicCountLabel + BitVec.ofNat 64 i)) : NoPanic d' :=
  WordAt.of_agree h hag

/-- **The `Pool` at `drain`'s call**: from the pool between two dispatches in `d0`, a publication
that kept the `Pool`'s bytes but at its own offsets (`PubOff`) and `GLOBAL_PANIC_COUNT`, zeroed
`entry` and `exited` and took the dispatch lock leaves the `Pool` as `JoinAt` states. -/
theorem JoinAt.of_lock {p wp : BitVec 64} {T : Nat} {d0 d : DataMem} (hp : PoolAt p wp T d0)
    (hk : Kept d0 d)
    (hag : ∀ i < poolBytes, ¬ PubOff i → d.get? (p + BitVec.ofNat 64 i) = d0.get? (p + BitVec.ofNat 64 i))
    (hgpc : ∀ i < 8, d.get? (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) =
      d0.get? (addrOf globalPanicCountLabel + BitVec.ofNat 64 i))
    (hpnw : NoWrap (addrOf globalPanicCountLabel) 8)
    (he : WordAt d (p + BitVec.ofNat 64 poolEntry) 8 0) (hx : WordAt d (p + BitVec.ofNat 64 poolExited) 8 0)
    (hl : WordAt d (p + BitVec.ofNat 64 poolDispatchLock) 4 1) : JoinAt p d where
  entry := he
  exited := hx
  lock := hl
  poison := wordAt_pool hag (by decide) (fun j hj ↦ by unfold PubOff poolDispatchLock; omega)
    (PoolAt.poison hp)
  panicLock := wordAt_pool hag (by decide) (fun j hj ↦ by unfold PubOff poolPanicLock; omega)
    hp.2.2.2.2.2.1
  payload := wordAt_pool hag (by decide) (fun j hj ↦ by unfold PubOff poolPanicPayload; omega)
    hp.2.2.2.2.2.2.1
  mapped := fun i hi ↦ hk _ ((PoolAt.bytes hp).1 i hi)
  nw := (PoolAt.bytes hp).2
  noPanic := (PoolAt.noPanic hp).of_agree hgpc
  panicNw := hpnw

/-- **The join's facts survive** a change of memory that keeps data memory mapped, the `Pool`'s
bytes from `entry` on, and `GLOBAL_PANIC_COUNT`: what `drain`'s contract allows. -/
theorem JoinAt.of_agree {p : BitVec 64} {d d' : DataMem} (h : JoinAt p d)
    (hmap : ∀ i < poolBytes, (d'.get? (p + BitVec.ofNat 64 i)).isSome)
    (hag : ∀ i, poolEntry ≤ i → i < poolBytes →
      d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i))
    (hgpc : ∀ i < 8, d'.get? (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) =
      d.get? (addrOf globalPanicCountLabel + BitVec.ofNat 64 i)) : JoinAt p d' := by
  have hw : ∀ {o n v : Nat}, poolEntry ≤ o → o + n ≤ poolBytes →
      WordAt d (p + BitVec.ofNat 64 o) n v → WordAt d' (p + BitVec.ofNat 64 o) n v :=
    fun ho hon hw ↦ wordAt_pool (X := fun i ↦ i < poolEntry) (fun i hi hx ↦ hag i (by omega) hi)
      hon (fun j _ ↦ by omega) hw
  exact ⟨hw (by decide) (by decide) h.entry, hw (by decide) (by decide) h.exited,
    hw (by decide) (by decide) h.lock, hw (by decide) (by decide) h.poison,
    hw (by decide) (by decide) h.panicLock, hw (by decide) (by decide) h.payload,
    hmap, h.nw, h.noPanic.of_agree hgpc, h.panicNw⟩

end

/-! ## Across `drain` -/

/-- **A byte no claim writes** is the same after the claims, in any order. -/
theorem runClaims_get?_of {eff : Claim → DataMem → DataMem} {W : Claim → BitVec 64 → Prop}
    (hw : ∀ c d, SameOutside d (eff c d) (W c)) {q : BitVec 64} (hq : ∀ c, ¬ W c q) :
    ∀ (cs : List Claim) (d : DataMem), (runClaims eff cs d).get? q = d.get? q
  | [], _ => rfl
  | c :: cs, d => (runClaims_get?_of hw hq cs (eff c d)).trans (hw c d q (hq c))

/-- **A byte that `drain` leaves**: off the scratch stack, the counter, `Free` and the runtime's
memory, in no claim's footprint, and neither a block that the renaming moves nor a pointer word
that it renames. -/
theorem DrainPost.get?_eq [Kraken.Labels] {S T : Nat} {job : Job} {c : Nat}
    {eff : Claim → DataMem → DataMem} {Same : DataMem → DataMem → Prop}
    {B : DataMem → BitVec 64 → Prop} {P : BitVec 64 → Prop} {W : Claim → BitVec 64 → Prop}
    {Free : BitVec 64 → Prop} {rt : Runtime} {σ : RtState} {tbs : Nat → BitVec 64} {off : Nat}
    {lines : Nat → BitVec 64 × Nat} {H : DataMem → List (BitVec 64 × Nat)} {Keep : Prop} {m m' : MachineData}
    (hu : UpToBlocks eff Same B P) (hw : ∀ c d, SameOutside d (eff c d) (W c))
    (h : DrainPost S T job c eff Same Free rt σ tbs off lines H Keep m m') {q : BitVec 64}
    (hf : ¬ DrainFrame S σ T lines m q) (hfree : ¬ Free q) (hW : ∀ c, ¬ W c q) (hB : ∀ d, ¬ B d q)
    (hP : ¬ P q) : m'.dmem.get? q = m.dmem.get? q := by
  obtain ⟨⟨cs, π, d, σ', lines', -, -, hs, hso, -⟩, -⟩ := h
  rw [hso q fun h' ↦ by
      rcases h' with h' | h' | h' | h'
      · exact hf (.inl h')
      · exact hf (.inr (.inl h'))
      · exact hfree h'
      · exact hf (.inr (.inr h'.1)),
    hu.agree _ _ hs q (hB _) (hB _) hP]
  exact runClaims_get?_of hw hW π m.dmem

/-! ## After the join -/

section
variable [Kraken.Labels]

/-- **The pool is between two dispatches again** after the join: from the pool in `d0`, before the
publication, memory that keeps data memory mapped, the `Pool`'s bytes but at the publication's and
the join's offsets, the workers' array and the statics, with both locks' futex words and the
payload back to `0`. -/
theorem PoolAt.of_join {p wp : BitVec 64} {T : Nat} {d0 d : DataMem} (hp : PoolAt p wp T d0)
    (hk : ∀ q, InRange p poolBytes q ∨ InRange wp (workerBytes * T) q ∨ PoolMem p wp T d0 q →
      (d0.get? q).isSome → (d.get? q).isSome)
    (hag : ∀ i < poolBytes, ¬ PubOff i → ¬ JoinOff i →
      d.get? (p + BitVec.ofNat 64 i) = d0.get? (p + BitVec.ofNat 64 i))
    (harr : ∀ q, InRange wp (workerBytes * T) q → d.get? q = d0.get? q)
    (hst : ∀ q, Statics q → d.get? q = d0.get? q)
    (hl : WordAt d (p + BitVec.ofNat 64 poolDispatchLock) 4 0)
    (hpl : WordAt d (p + BitVec.ofNat 64 poolPanicLock) 4 0)
    (hpay : WordAt d (p + BitVec.ofNat 64 poolPanicPayload) 8 0) : PoolAt p wp T d := by
  obtain ⟨h1, h2, h3, h4, h5, h6, _, h8, h9, h10, h11, h12, h13⟩ := hp
  have hag' : ∀ i < poolBytes, ¬ (PubOff i ∨ JoinOff i) →
      d.get? (p + BitVec.ofNat 64 i) = d0.get? (p + BitVec.ofNat 64 i) :=
    fun i hi hx ↦ hag i hi (fun h ↦ hx (.inl h)) (fun h ↦ hx (.inr h))
  have hP : ∀ {o n v : Nat}, o + n ≤ poolBytes → (∀ j < n, ¬ (PubOff (o + j) ∨ JoinOff (o + j))) →
      WordAt d0 (p + BitVec.ofNat 64 o) n v → WordAt d (p + BitVec.ofNat 64 o) n v :=
    fun hon hx hw ↦ wordAt_pool hag' hon hx hw
  have hS : ∀ {a : BitVec 64} {n v : Nat}, (∀ i < n, Statics (a + BitVec.ofNat 64 i)) →
      WordAt d0 a n v → WordAt d a n v := fun ha hw ↦ hw.of_agree fun i hi ↦ hst _ (ha i hi)
  -- The fifth byte of each lock, its poison byte, is kept.
  have hpo : ∀ {o : Nat}, o + 5 ≤ poolBytes → ¬ (PubOff (o + 4) ∨ JoinOff (o + 4)) →
      WordAt d0 (p + BitVec.ofNat 64 o) 5 0 → WordAt d (p + BitVec.ofNat 64 o) 4 0 →
      WordAt d (p + BitVec.ofNat 64 o) 5 0 := fun ho hx h5 h4 ↦ by
    have hb := WordAt.zero_sub h5 (o := 4) (m := 1) (by decide)
    rw [add_off] at hb
    have := WordAt.zero_append h4 (by
      rw [add_off]
      exact wordAt_pool hag' (by omega) (fun j hj ↦ by
        obtain rfl : j = 0 := by omega
        exact hx) hb)
    exact this
  refine ⟨hS (fun i hi ↦ .inr (.inl (inRange_add (by decide) (by unfold poolStaticBytes; omega)))) h1,
    hS (fun i hi ↦ .inr (.inl (by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_off]
      exact inRange_add (by decide) (by unfold poolStaticBytes; omega)))) h2,
    fun i hi ↦ hk _ (.inl (inRange_add (by decide) hi)) (h3 i hi), h4,
    hpo (by decide) (by unfold PubOff JoinOff poolDispatchLock; omega) h5 hl,
    hpo (by decide) (by unfold PubOff JoinOff poolPanicLock; omega) h6 hpl, hpay,
    hP (by decide) (fun j _ ↦ by unfold PubOff JoinOff poolWorkers; omega) h8,
    hP (by decide) (fun j _ ↦ by unfold PubOff JoinOff poolWorkersLen; omega) h9,
    fun i hi ↦ hk _ (.inr (.inl (by
      unfold InRange
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      exact lt_of_le_of_lt (Nat.mod_le _ _) hi))) (h10 i hi), h11,
    fun q hq ↦ hk _ (.inr (.inr ((poolMem_congr harr q).mp hq))) (h12 q ((poolMem_congr harr q).mp hq)),
    hS (fun i hi ↦ .inr (.inr (inRange_add (by decide) hi))) h13⟩

/-- **The dispatching thread's facts after the join**: `IN_TASK` cleared, the statics and the
`WORKER_ID` cell kept, for a runtime that does not own `IN_TASK`. -/
theorem PubPre.of_join {T : Nat} {it cell : BitVec 64} {w0 : Nat} {σ σ' : RtState} {d0 d : DataMem}
    (h : PubPre T it cell w0 σ d0) (hag : ∀ q, Statics q ∨ InRange cell 8 q → d.get? q = d0.get? q)
    (hit : WordAt d it 1 0) (hown : ¬ σ'.own it) : PubPre T it cell w0 σ' d :=
  { h with
    topo := TopologyAt.of_agree h.topo fun i hi ↦ hag _ (.inl (.inl (inRange_add (by decide) hi)))
    inTask := hit
    cellW := h.cellW.of_agree fun i hi ↦ hag _ (.inr (inRange_add (by decide) hi))
    itOwn := hown }

end

/-! ## Both paths: the claims run in index order -/

/-- **What a dispatch leaves**, whether `drain` ran the claims or the dispatcher ran them inline:
memory is, up to `Same`, the claims of a tiling of the `n` tasks among `T` workers run in index
order from `d0`, outside `X`. -/
def RanInOrder (T n : Nat) (eff : Claim → DataMem → DataMem) (Same : DataMem → DataMem → Prop)
    (d0 : DataMem) (X : BitVec 64 → Prop) (d : DataMem) : Prop :=
  ∃ cs d', Tiles T 0 n cs ∧ Same d' (runClaims eff cs d0) ∧ SameOutside d' d X

theorem RanInOrder.mono {T n : Nat} {eff : Claim → DataMem → DataMem}
    {Same : DataMem → DataMem → Prop} {d0 d : DataMem} {X Y : BitVec 64 → Prop}
    (h : RanInOrder T n eff Same d0 X d) (hXY : ∀ q, X q → Y q) : RanInOrder T n eff Same d0 Y d :=
  let ⟨cs, d', ht, hs, hso⟩ := h
  ⟨cs, d', ht, hs, fun q hq ↦ hso q fun hx ↦ hq (hXY q hx)⟩

/-- With no task, nothing runs. -/
theorem ranInOrder_nil {T : Nat} {eff : Claim → DataMem → DataMem}
    {Same : DataMem → DataMem → Prop} (hrefl : ∀ d, Same d d) (d0 : DataMem) (X : BitVec 64 → Prop) :
    RanInOrder T 0 eff Same d0 X d0 :=
  ⟨[], d0, Nat.le_refl 0, hrefl d0, fun _ _ ↦ rfl⟩

/-- **`drain`'s run, in index order**: from the counter at `0`, for claims that commute up to the
renaming. -/
theorem DrainPost.ranInOrder [Kraken.Labels] {S T : Nat} {job : Job}
    {eff : Claim → DataMem → DataMem} {Same : DataMem → DataMem → Prop}
    {B : DataMem → BitVec 64 → Prop} {P : BitVec 64 → Prop} {Free : BitVec 64 → Prop}
    {rt : Runtime} {σ : RtState} {tbs : Nat → BitVec 64} {off : Nat}
    {lines : Nat → BitVec 64 × Nat} {H : DataMem → List (BitVec 64 × Nat)} {Keep : Prop} {m m' : MachineData}
    (hu : UpToBlocks eff Same B P) (he : CommuteUpTo Same eff)
    (h : DrainPost S T job 0 eff Same Free rt σ tbs off lines H Keep m m') :
    RanInOrder T job.tasks eff Same m.dmem (fun q ↦ DrainFrame S σ T lines m q ∨ Free q) m'.dmem ∧
      SavedOff (RtMem σ T lines m.dmem) m m' ∧ m'.df = false := by
  obtain ⟨⟨cs, d, ht, hs, hso⟩, hsv⟩ := h.inOrder hu he
  refine ⟨⟨cs, d, ht, hs, fun q hq ↦ hso q fun h' ↦ hq ?_⟩, hsv⟩
  rcases h' with h' | h' | h' | h'
  · exact .inl (.inl h')
  · exact .inl (.inr (.inl h'))
  · exact .inr h'
  · exact .inl (.inr (.inr h'))

/-- **The inline path**: with fewer than two tasks or threads the dispatcher calls the trampoline
itself, on the tasks `[0, n)` as its worker `w0`. Under the trampoline's contract that call leaves
the claims run in index order (`RanInOrder`, one claim), outside the scratch stack and the runtime's
memory, the runtime stepped (`RtStep`) with no block newly live but the scratches' lines (the claim
keeps the live blocks, `KeepsLiveJob`), the callee-saved registers and data memory kept, the hole
left alone (`HoleKept`), or reaches a stop entry. -/
theorem inline_spec [Host] {rt : Runtime} {S T : Nat} {tbs : Nat → BitVec 64} {off : Nat}
    {job : Job} {cell : BitVec 64} {Inv : DataMem → Prop} {J : BitVec 64 → Prop}
    {Ready : Claim → DataMem → Prop} {eff : Claim → DataMem → DataMem}
    {Same : DataMem → DataMem → Prop} {H : DataMem → List (BitVec 64 × Nat)}
    (hjob : KeepsLiveJob rt S T tbs off job cell Inv J Ready eff Same H) {w0 : Nat} (hw0 : w0 < T)
    (hn : 0 < job.tasks) (σ : RtState) (lines : Nat → BitVec 64 × Nat)
    (hcg : CellsGot T tbs off) :
    SpecOrStop job.entry
      (fun m ↦ ClaimPre S job cell Inv J Ready ⟨0, job.tasks, w0⟩ m ∧
        HeapPre S σ T tbs off lines H m ∧ RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
        ∀ p, J p ∨ scratchRet m S p → OffRt σ T tbs off lines p)
      (fun m m' ↦ RanInOrder T job.tasks eff Same m.dmem
          (fun q ↦ scratch m S q ∨ RtMem σ T lines m.dmem q) m'.dmem ∧
        (∃ σ' lines', RtStep rt T tbs off σ lines σ' lines' m m' ∧ NewLiveIn σ σ' T lines lines' []) ∧
        SavedOff (RtMem σ T lines m.dmem) m m' ∧ m'.df = false ∧ HoleKept m m') := by
  intro m hP
  refine (hjob hcg ⟨0, job.tasks, w0⟩ ⟨hn, Nat.le_refl _, hw0⟩ σ lines m hP).mono fun _ hpo ↦
    hpo.imp_left ?_
  rintro ⟨hpc, hsp, σ', lines', ⟨⟨d, hs, hso⟩, hsv, hdf, hhk⟩, hst, -, hnew⟩
  exact ⟨hpc, hsp, ⟨[⟨0, job.tasks, w0⟩], d, ⟨rfl, hn, Nat.le_refl _, hw0, Nat.le_refl _⟩, hs,
    fun q hq ↦ hso q fun h' ↦ hq (h'.imp_right And.left)⟩, ⟨σ', lines', hst, hnew⟩, hsv, hdf, hhk⟩

end

end ProverX64V3Clmul.Runtime
