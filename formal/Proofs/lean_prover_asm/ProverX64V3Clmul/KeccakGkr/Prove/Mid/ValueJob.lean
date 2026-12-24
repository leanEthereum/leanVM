module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueSlots
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.WorkerTls
public import ProverAsm.Runtime.Footprint
public import ProverAsm.Runtime.Drain
public import ProverAsm.Heavy

/-!
# `AtInstance::value`'s job and its trampoline's contract (x86-64)

`fold_reduce` publishes `drain_into_slots`' claim closure (the vtable `.Lanon…12`, its `call` slot
the closure `vTramp`) on the environment `[&view, &run]` (code `192`, `1401`–`1404`). The closure
(the pinned assembly's `.Lfunc_begin270`) reads, per claim: the worker (`WORKER_ID`, through
`__tls_get_addr` on `WORKER_ID@TLSLD`); `view` (`Chunks`, code `1032`: `[buf, 1, T]`,
`1397`–`1400`); `run` (code `240`: `[&init, &state_init, &fold]`, `1263`–`1271`), whose third word
points to the word at code `176`, `&fold` (`1265`, `1266`); `fold` (code `576`: `[&chunk, eq.ptr,
eq.len, &at_instance]`, `1257`–`1262`); `chunk` (code `168`, `1244`); the `AtInstance` (code `344`:
`sums`' buffer at `+8`, its length at `+16`); `eq`'s entries (24 bytes each) and `sums`' (48 bytes
each, the first `F192` at `0`). It writes only its worker's accumulator (`vEff`).

- `VEnv`, `VModel`: the addresses and the model's inputs; `VRd`, `VJ`: the bytes the job reads,
  and those with the accumulators;
- `VInv`: the job's invariant;
- `ValueTrampSpec`: **the trampoline's contract**, a `JobSpec` with the effect `vEff` (no block
  allocated, `Same` equality, no heap), a hypothesis of the site's proof, for `WORKER_ID`'s cell
  apart from the job's bytes;
- `vRaceFree`: **what `DrainSpecRaceFree` asks of the job**, for the accumulators apart from what
  the job reads and the cell apart from its bytes: the footprints (`vW`, `vR`, `vConfined`), the
  invariant's frame (`vInvFrame`), no race (`vNoRace`) and the claims' commutation (`vCommute`);
- `vDrain`: `drain`'s contract on the job, from `DrainSpecRaceFree` and `ValueTrampSpec`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.FieldE (F192 F192Unreduced mulUnreduced pair pair_lanes)

@[expose] public section

/-! ## The job's bytes -/

/-- **The closure's pointer chain**: `env` (`[view, run]`), `view` (`[slots, 1, T]`), `run` (its
third word `foldRef`), `foldRef` (`[fold]`), `fold` (`[chunkP, eq, eq.len, ai]`), `chunkP`
(`[chunk]`), `ai` (`AtInstance`: `sums` at `+8`, its length at `+16`), the accumulators `slots`,
`eq`'s and `sums`' buffers. -/
structure VEnv where
  env : BitVec 64
  view : BitVec 64
  run : BitVec 64
  foldRef : BitVec 64
  fold : BitVec 64
  chunkP : BitVec 64
  ai : BitVec 64
  slots : BitVec 64
  eq : BitVec 64
  sums : BitVec 64

/-- **The model's inputs**: `T` workers, `tasks` tasks of `chunk` steps, `eq`'s `eqLen` entries
`eqv`, `sums`' `sumsLen` entries (the first of each pair `sumv`). -/
structure VModel where
  T : Nat
  tasks : Nat
  chunk : Nat
  eqLen : Nat
  sumsLen : Nat
  eqv : Nat → F192
  sumv : Nat → F192

/-- Task `i`'s value: `eq[t].mul_unreduced(sums[t][0])` over its `chunk` steps, XORed. -/
def VModel.tv (M : VModel) (i : Nat) : F192Unreduced :=
  fold uxor uzero
    ((List.range' (i * M.chunk) M.chunk).map fun t ↦ mulUnreduced (M.eqv t) (M.sumv t))

/-- `n` words `f j` at `a`, each `8` bytes. -/
def WordsAt (d : DataMem) (a : BitVec 64) (n : Nat) (f : Nat → BitVec 64) : Prop :=
  ∀ j < n, WordAt d (a + BitVec.ofNat 64 (8 * j)) 8 (f j).toNat

/-- An `F192`'s three limbs at `a`. -/
def F192W (d : DataMem) (a : BitVec 64) (x : F192) : Prop :=
  WordsAt d a 3 fun j ↦ [x.c0, x.c1, x.c2].getD j 0

/-- **The bytes the job reads**: the pointer chain's words, `WORKER_ID`'s `tls_index`
(`WORKER_ID@TLSLD`, the closure's `leaq`), `eq`'s and `sums`' entries. -/
def VRd [Kraken.Labels] (E : VEnv) (M : VModel) (p : BitVec 64) : Prop :=
  InRange E.env 16 p ∨ InRange E.view 24 p ∨ InRange E.run 24 p ∨ InRange E.foldRef 8 p ∨
    InRange E.fold 32 p ∨ InRange E.chunkP 8 p ∨ InRange E.ai 24 p ∨
    InRange (addrOf workerIdTlsIndex) 16 p ∨ InRange E.eq (24 * M.eqLen) p ∨
    InRange E.sums (48 * M.sumsLen) p

/-- **The job's bytes**: those it reads and the accumulators. -/
def VJ [Kraken.Labels] (E : VEnv) (M : VModel) (p : BitVec 64) : Prop :=
  VRd E M p ∨ InRange E.slots (128 * M.T) p

/-- The job's bytes and `WORKER_ID`'s cell, which the trampoline also reads: the bytes its contract
keeps off its stack and the runtime. -/
def VJc [Kraken.Labels] (E : VEnv) (M : VModel) (cell : BitVec 64) (p : BitVec 64) : Prop :=
  VJ E M p ∨ InRange cell 8 p

/-- **The job's invariant**, the `tls_index`'s offset word `dtp`: memory holds the pointer chain,
the `tls_index`, `eq`'s and `sums`' entries; the regions do not wrap around; the accumulators are
data memory apart from the bytes the job reads; the tasks' steps do not overflow a word. -/
structure VInv [Kraken.Labels] (dtp : Nat) (E : VEnv) (M : VModel) (d : DataMem) : Prop where
  env : WordsAt d E.env 2 fun j ↦ [E.view, E.run].getD j 0
  view : WordsAt d E.view 3 fun j ↦ [E.slots, 1#64, BitVec.ofNat 64 M.T].getD j 0
  run : WordAt d (E.run + 16#64) 8 E.foldRef.toNat ∧ Mapped d E.run 24
  foldRef : WordAt d E.foldRef 8 E.fold.toNat
  fold : WordsAt d E.fold 4
    fun j ↦ [E.chunkP, E.eq, BitVec.ofNat 64 M.eqLen, E.ai].getD j 0
  chunk : WordAt d E.chunkP 8 M.chunk
  ai : WordAt d (E.ai + 8#64) 8 E.sums.toNat ∧ WordAt d (E.ai + 16#64) 8 M.sumsLen ∧
    Mapped d E.ai 24
  tls : Mapped d (addrOf workerIdTlsIndex) 16 ∧ WordAt d (addrOf workerIdTlsIndex + 8#64) 8 dtp
  eq : ∀ t < M.eqLen, F192W d (E.eq + BitVec.ofNat 64 (24 * t)) (M.eqv t)
  sums : ∀ t < M.sumsLen, F192W d (E.sums + BitVec.ofNat 64 (48 * t)) (M.sumv t)
  noWrap : NoWrap E.env 16 ∧ NoWrap E.view 24 ∧ NoWrap E.run 24 ∧ NoWrap E.foldRef 8 ∧
    NoWrap E.fold 32 ∧ NoWrap E.chunkP 8 ∧ NoWrap E.ai 24 ∧ NoWrap (addrOf workerIdTlsIndex) 16 ∧
    NoWrap E.eq (24 * M.eqLen) ∧ NoWrap E.sums (48 * M.sumsLen) ∧ NoWrap E.slots (128 * M.T)
  slotsMapped : Mapped d E.slots (128 * M.T)
  slotsApart : ∀ p, InRange E.slots (128 * M.T) p → ¬ VRd E M p
  steps : M.tasks * M.chunk < 2 ^ 64

/-- The invariant states `WORKER_ID`'s `tls_index` as `WorkerTls` has it, for the dispatch's offset
word. -/
theorem VInv.workerTls [Kraken.Labels] {X : ProverX64V3Clmul.Mle.FillTab.Disp} {E : VEnv}
    {M : VModel} {d : DataMem} (h : VInv X.dtp E M d) : WorkerTls (VJ E M) d X :=
  ⟨h.tls.1, h.noWrap.2.2.2.2.2.2.2.1, h.tls.2, fun _ hi ↦
    .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (inRange_of_lt _ hi))))))))) ⟩

/-! ## The contract -/

/-- `drain_into_slots`' claim closure for `AtInstance::value`: the vtable `.Lanon…12`'s `call`. -/
def vTramp : Label :=
  "_RNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTuNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x313F192UnreducedENCINvB4_21map_reduce_with_stateuBL_NCINvB4_11fold_reduceBL_NCNvMs_NtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul4openNtB31_10AtInstance5value0NCB2W_s_0NCB2W_s0_0E0RB2U_NCB2y_s_0B4h_E0Es_0B33_"

/-- Its vtable. -/
def vVt : Label := ".Lanon.1c3fde9392cb6b7d548c96c127253740.12"

/-- The job: the closure on the environment, `tasks` tasks. -/
def vJob [Kraken.Labels] (E : VEnv) (M : VModel) : Job :=
  ⟨E.env, addrOf vVt, M.tasks, Kraken.label! vTramp⟩

/-- The job's effect: `vEff` on the `T` accumulators with the tasks' values. -/
abbrev vEffJ (E : VEnv) (M : VModel) : Claim → DataMem → DataMem := vEff E.slots M.T M.tv

/-- **The trampoline's contract** on every environment and model whose bytes `WORKER_ID`'s cell
`cell` is apart from, `WORKER_ID`'s `tls_index` holding the offset `dtp`, with `S` bytes of stack,
`T` workers: from the invariant, the effect `vEff` on
the accumulators (exactly: it allocates nothing), for any readiness, keeping no heap; the cell is
among the bytes kept off the stack and the runtime (`VJc`). -/
def ValueTrampSpec [Host] (rt : Runtime) (S : Nat) (tbs : Nat → BitVec 64) (off : Nat)
    (cell : BitVec 64) (dtp : Nat) : Prop :=
  ∀ (E : VEnv) (M : VModel) (Ready : Claim → DataMem → Prop),
    (∀ i < 8, ¬ VJ E M (cell + BitVec.ofNat 64 i)) →
    JobSpec rt S M.T tbs off (vJob E M) cell (VInv dtp E M) (VJc E M cell) Ready (vEffJ E M) Eq
      fun _ ↦ []

/-! ## What `drain` asks of the job -/

/-- A claim of a worker below `T` writes its worker's accumulator. -/
def vW (E : VEnv) (M : VModel) (c : Claim) (p : BitVec 64) : Prop :=
  c.worker < M.T ∧ SlotByte (slotA E.slots c.worker) p

/-- A claim reads the bytes the job reads (besides its accumulator, which it writes). -/
def vR [Kraken.Labels] (E : VEnv) (M : VModel) (_ : Claim) (p : BitVec 64) : Prop := VRd E M p

theorem vEff_writes (E : VEnv) (M : VModel) (c : Claim) (d : DataMem) :
    SameOutside d (vEffJ E M c d) (vW E M c) := fun p hp ↦ by
  by_cases hc : c.worker < M.T
  · exact vEff_out _ _ _ _ _ fun hs ↦ hp (And.intro hc hs)
  · simp only [vEffJ, vEff, ite_eq_right hc]

theorem vEff_kept (E : VEnv) (M : VModel) (c : Claim) (d : DataMem) :
    Kept d (vEffJ E M c d) := kept_vEff _ _ _ _ _

/-- What a claim writes depends only on its accumulator's bytes. -/
theorem vEff_reads [Kraken.Labels] (E : VEnv) (M : VModel) (c : Claim) {d d' : DataMem}
    (h : ∀ p, vR E M c p ∨ vW E M c p → d.get? p = d'.get? p) {p : BitVec 64} (hp : vW E M c p) :
    (vEffJ E M c d).get? p = (vEffJ E M c d').get? p := by
  obtain ⟨hc, hp⟩ := hp
  have hs : ∀ i < 56, d.get? (slotA E.slots c.worker + BitVec.ofNat 64 i) =
      d'.get? (slotA E.slots c.worker + BitVec.ofNat 64 i) := fun i hi ↦
    h _ (.inr (And.intro hc (inRange_of_lt _ hi)))
  have h4 : wordOf d (slotA E.slots c.worker) 4 = wordOf d' (slotA E.slots c.worker) 4 :=
    wordOf_congr fun i hi ↦ hs i (by omega)
  have h8 : slotTag d (slotA E.slots c.worker) = slotTag d' (slotA E.slots c.worker) :=
    wordOf_congr fun i hi ↦ hs i (by omega)
  have hq : ∀ j < 6, slotQ d (slotA E.slots c.worker) j = slotQ d' (slotA E.slots c.worker) j :=
    fun j hj ↦ by
      unfold slotQ
      rw [wordOf_congr (d' := d') fun i hi ↦ by
        rw [add_add]; exact hs (8 + 8 * j + i) (by omega)]
  simp only [vEffJ, vEff, ite_eq_left hc, h4, h8, ofQ_congr hq]
  obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hp
  rw [get?_slotWrite_in _ _ _ _ hi, get?_slotWrite_in _ _ _ _ hi]

/-- **The claims' footprints**, for `WORKER_ID`'s cell apart from the job's bytes. -/
theorem vConfined [Kraken.Labels] {E : VEnv} {M : VModel} {cell : BitVec 64}
    (hnw : NoWrap E.slots (128 * M.T))
    (hcell : ∀ i < 8, ¬ VJ E M (cell + BitVec.ofNat 64 i)) :
    Confined (vEffJ E M) (vW E M) (vR E M) cell :=
  ⟨vEff_writes E M, fun c _ _ h _ hp ↦ vEff_reads E M c h hp, fun _ i hi ↦
    ⟨fun ⟨hc, hs⟩ ↦ hcell i hi (.inr (slotByte_inRange hnw hc hs)), fun h ↦ hcell i hi (Or.inl h)⟩⟩

/-- **No race**: concurrent claims write their own workers' accumulators, apart from each other and
from the bytes the job reads. -/
theorem vNoRace [Kraken.Labels] {E : VEnv} {M : VModel} (hnw : NoWrap E.slots (128 * M.T))
    (hap : ∀ p, InRange E.slots (128 * M.T) p → ¬ VRd E M p) :
    RaceFree (vW E M) (vR E M) (fun _ ↦ False) := fun _ _ hcc p ⟨hc, hs⟩ h' ↦
  h'.elim (fun hr ↦ hap p (slotByte_inRange hnw hc hs) hr)
    fun ⟨hc', hs'⟩ ↦ slot_apart hnw hc hc' hcc.1 hs hs'

/-- **The invariant reads no accumulator.** -/
theorem vInvFrame [Kraken.Labels] (dtp : Nat) (E : VEnv) (M : VModel) :
    InvFrame (VInv dtp E M) (vW E M) := by
  intro d d' hI hk hs
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11⟩ := hI.noWrap
  have hag : ∀ p, VRd E M p → d'.get? p = d.get? p := fun p hp ↦
    hs p fun ⟨_, hc, hsl⟩ ↦ hI.slotsApart p (slotByte_inRange n11 hc hsl) hp
  -- A word inside a region of read bytes reads the same.
  have hW : ∀ {a : BitVec 64} {n o v : Nat}, (∀ i < n, VRd E M (a + BitVec.ofNat 64 i)) →
      o + 8 ≤ n → WordAt d (a + BitVec.ofNat 64 o) 8 v → WordAt d' (a + BitVec.ofNat 64 o) 8 v :=
    fun hR ho hw ↦ hw.of_agree fun i hi ↦ by rw [add_add]; exact hag _ (hR _ (by omega))
  have hW0 : ∀ {a : BitVec 64} {n v : Nat}, (∀ i < n, VRd E M (a + BitVec.ofNat 64 i)) →
      8 ≤ n → WordAt d a 8 v → WordAt d' a 8 v := fun hR ho hw ↦
    hw.of_agree fun i hi ↦ hag _ (hR _ (by omega))
  have hM : ∀ {a : BitVec 64} {n : Nat}, Mapped d a n → Mapped d' a n := fun h i hi ↦ hk _ (h i hi)
  have rEnv : ∀ i < 16, VRd E M (E.env + BitVec.ofNat 64 i) := fun i hi ↦ .inl (inRange_of_lt _ hi)
  have rView : ∀ i < 24, VRd E M (E.view + BitVec.ofNat 64 i) := fun i hi ↦
    .inr (.inl (inRange_of_lt _ hi))
  have rRun : ∀ i < 24, VRd E M (E.run + BitVec.ofNat 64 i) := fun i hi ↦
    .inr (.inr (.inl (inRange_of_lt _ hi)))
  have rRef : ∀ i < 8, VRd E M (E.foldRef + BitVec.ofNat 64 i) := fun i hi ↦
    .inr (.inr (.inr (.inl (inRange_of_lt _ hi))))
  have rFold : ∀ i < 32, VRd E M (E.fold + BitVec.ofNat 64 i) := fun i hi ↦
    .inr (.inr (.inr (.inr (.inl (inRange_of_lt _ hi)))))
  have rChunk : ∀ i < 8, VRd E M (E.chunkP + BitVec.ofNat 64 i) := fun i hi ↦
    .inr (.inr (.inr (.inr (.inr (.inl (inRange_of_lt _ hi))))))
  have rAi : ∀ i < 24, VRd E M (E.ai + BitVec.ofNat 64 i) := fun i hi ↦
    .inr (.inr (.inr (.inr (.inr (.inr (.inl (inRange_of_lt _ hi)))))))
  have rTls : ∀ i < 16, VRd E M (addrOf workerIdTlsIndex + BitVec.ofNat 64 i) := fun i hi ↦
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (inRange_of_lt _ hi))))))))
  have rEq : ∀ i < 24 * M.eqLen, VRd E M (E.eq + BitVec.ofNat 64 i) := fun i hi ↦
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (inRange_of_lt _ hi)))))))))
  have rSums : ∀ i < 48 * M.sumsLen, VRd E M (E.sums + BitVec.ofNat 64 i) := fun i hi ↦
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (inRange_of_lt _ hi)))))))))
  refine ⟨fun j hj ↦ hW rEnv (by omega) (hI.env j hj),
    fun j hj ↦ hW rView (by omega) (hI.view j hj),
    ⟨hW rRun (o := 16) (by decide) hI.run.1, hM hI.run.2⟩, hW0 rRef (by decide) hI.foldRef,
    fun j hj ↦ hW rFold (by omega) (hI.fold j hj), hW0 rChunk (by decide) hI.chunk,
    ⟨hW rAi (o := 8) (by decide) hI.ai.1, hW rAi (o := 16) (by decide) hI.ai.2.1, hM hI.ai.2.2⟩,
    ⟨hM hI.tls.1, hW rTls (o := 8) (by decide) hI.tls.2⟩, fun t ht j hj ↦ ?_, fun t ht j hj ↦ ?_,
    hI.noWrap, hM hI.slotsMapped, hI.slotsApart, hI.steps⟩
  · have h := hI.eq t ht j hj
    rw [add_add] at h ⊢
    exact hW rEq (by omega) h
  · have h := hI.sums t ht j hj
    rw [add_add] at h ⊢
    exact hW rSums (by omega) h

/-- **Concurrent claims commute.** -/
theorem vCommute [Kraken.Labels] {E : VEnv} {M : VModel} {cell : BitVec 64}
    (hnw : NoWrap E.slots (128 * M.T))
    (hap : ∀ p, InRange E.slots (128 * M.T) p → ¬ VRd E M p)
    (hcell : ∀ i < 8, ¬ VJ E M (cell + BitVec.ofNat 64 i)) : CommuteUpTo Eq (vEffJ E M) :=
  Commute.upTo (commute_of_raceFree (vConfined hnw hcell) (vNoRace hnw hap))

/-- **What `DrainSpecRaceFree` asks of the job**, for accumulators that do not wrap around and are
apart from the bytes the job reads (as the invariant has them), and `WORKER_ID`'s cell apart from
the job's bytes: equality as the renaming (no block allocated), no heap, the footprints `vW`, `vR`,
the invariant's frame, no readiness (`True`), no thread-local memory, no race and no atomic word,
the claims' commutation. -/
theorem vRaceFree [Kraken.Labels] {E : VEnv} {M : VModel} {cell : BitVec 64} (dtp : Nat)
    (hnw : NoWrap E.slots (128 * M.T)) (hap : ∀ p, InRange E.slots (128 * M.T) p → ¬ VRd E M p)
    (hcell : ∀ i < 8, ¬ VJ E M (cell + BitVec.ofNat 64 i)) :
    UpToBlocks (vEffJ E M) Eq (fun _ _ ↦ False) (fun _ ↦ False) ∧
      HeapReads (VJc E M cell) (fun _ ↦ []) ∧
      Confined (vEffJ E M) (vW E M) (vR E M) cell ∧ InvFrame (VInv dtp E M) (vW E M) ∧
      ReadyFrame (fun _ _ ↦ True) (vW E M) ∧ InvSame Eq (VInv dtp E M) ∧
      ReadySame Eq (fun _ _ ↦ True) ∧
      FreeFrame (vEffJ E M) (VInv dtp E M) (fun _ _ ↦ True) (fun _ ↦ False) ∧
      RaceFree (vW E M) (vR E M) (fun _ ↦ False) ∧ AtomicWords (fun _ ↦ False) ∧
      CommuteUpTo Eq (vEffJ E M) :=
  ⟨upToBlocks_eq _, fun _ _ _ ↦ rfl, vConfined hnw hcell, vInvFrame dtp E M, readyFrame_true _,
    invSame_eq _, readySame_eq _, freeFrame_none _ _ _, vNoRace hnw hap, fun _ h ↦ h.elim,
    vCommute hnw hap hcell⟩

/-- **The value job's dispatch**: `drain`'s contract for race-free jobs, with the trampoline's
contract, on the job published on `E` and `M`, its accumulators not wrapping around and apart from
the bytes it reads, `WORKER_ID`'s cell apart from its bytes: from the counter's value `c`, the
effect `vEff` of the claims of some tiling run in an order that keeps each worker's claims in
order, with no heap and no thread-local memory. -/
theorem vDrain [Host] {rt : Runtime} {S : Nat} {cell : BitVec 64} {off : Nat}
    {tbs : Nat → BitVec 64} {dtp : Nat} (hd : DrainSpecRaceFree rt S cell off)
    (ht : ValueTrampSpec rt S tbs off cell dtp) {E : VEnv} {M : VModel}
    (hnw : NoWrap E.slots (128 * M.T)) (hap : ∀ p, InRange E.slots (128 * M.T) p → ¬ VRd E M p)
    (hcell : ∀ i < 8, ¬ VJ E M (cell + BitVec.ofNat 64 i)) (c w0 : Nat) (σ : RtState)
    (lines : Nat → BitVec 64 × Nat) :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre S M.T (vJob E M) cell c w0 m ∧ VInv dtp E M m.dmem ∧
        AllReady M.T (vJob E M) c (fun _ _ ↦ True) m.dmem ∧
        HeapPre (S + drainFrame) σ M.T tbs off lines (fun _ ↦ []) m ∧
        RtAt rt σ m.dmem ∧ TlsScratch σ M.T tbs off lines m.dmem ∧
        (∀ p, VJc E M cell p ∨ scratchRet m (S + drainFrame) p → OffRt σ M.T tbs off lines p) ∧
        ∀ p, scratchRet m (S + drainFrame) p → ¬ VJc E M cell p)
      (DrainPost S M.T (vJob E M) c (vEffJ E M) Eq (fun _ ↦ False) rt σ tbs off lines
        (fun _ ↦ []) (KeepsLiveJob rt S M.T tbs off (vJob E M) cell (VInv dtp E M) (VJc E M cell)
          (fun _ _ ↦ True) (vEffJ E M) Eq fun _ ↦ [])) :=
  have h := vRaceFree (cell := cell) dtp hnw hap hcell
  fun m ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ ↦
    hd M.T (vJob E M) c w0 (vEffJ E M) Eq _ _ (vW E M) (vR E M) _ (VInv dtp E M) (VJc E M cell)
      (fun _ _ ↦ True) (fun _ ↦ False) σ tbs lines (fun _ ↦ []) (fun _ ↦ True) h.1
      ((ht E M _ hcell).in _) h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1
      h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2 m
      ⟨a1, a2, a3, a4, a5, a6, a7, a8, fun _ _ ↦ trivial⟩

end

#guard_axioms vRaceFree
#guard_axioms vDrain
#guard_axioms VInv.workerTls

end ProverX64V3Clmul.KeccakGkr.Prove
