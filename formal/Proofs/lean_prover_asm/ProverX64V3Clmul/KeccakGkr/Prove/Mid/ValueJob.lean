module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueSlots
public import ProverAsm.Runtime.Footprint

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
  allocated, `Same` equality, no heap), a hypothesis of the site's proof;
- `vConfined`, `vInvFrame`, `vRaceFree`, `vCommute`: what `DrainSpecRaceFree` asks of the job.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.FieldE (F192 F192Unreduced mulUnreduced pair pair_lanes)

@[expose] public section

/-! ## The job's bytes -/

/-- **The closure's pointer chain**: `env` (`[view, run]`), `view` (`[slots, 1, T]`), `run` (its
third word `foldRef`), `foldRef` (`[fold]`), `fold` (`[chunkP, eq, eq.len, ai]`), `chunkP`
(`[chunk]`), `ai` (`AtInstance`: `sums` at `+8`, its length at `+16`), the accumulators `slots`,
`eq`'s and `sums`' buffers, and `WORKER_ID@TLSLD`'s `tls_index`. -/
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
  tlsIndex : BitVec 64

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
  fold uxor uzero ((List.range' (i * M.chunk) M.chunk).map fun t ↦ mulUnreduced (M.eqv t) (M.sumv t))

/-- **The bytes the job reads**: the pointer chain's words, the `tls_index`, `eq`'s and `sums`'
entries. -/
def VRd (E : VEnv) (M : VModel) (p : BitVec 64) : Prop :=
  InRange E.env 16 p ∨ InRange E.view 24 p ∨ InRange E.run 24 p ∨ InRange E.foldRef 8 p ∨
    InRange E.fold 32 p ∨ InRange E.chunkP 8 p ∨ InRange E.ai 24 p ∨ InRange E.tlsIndex 16 p ∨
    InRange E.eq (24 * M.eqLen) p ∨ InRange E.sums (48 * M.sumsLen) p

/-- **The job's bytes**: those it reads and the accumulators. -/
def VJ (E : VEnv) (M : VModel) (p : BitVec 64) : Prop :=
  VRd E M p ∨ InRange E.slots (128 * M.T) p

/-- `n` words `f j` at `a`, each `8` bytes. -/
def WordsAt (d : DataMem) (a : BitVec 64) (n : Nat) (f : Nat → BitVec 64) : Prop :=
  ∀ j < n, WordAt d (a + BitVec.ofNat 64 (8 * j)) 8 (f j).toNat

/-- An `F192`'s three limbs at `a`. -/
def F192W (d : DataMem) (a : BitVec 64) (x : F192) : Prop :=
  WordsAt d a 3 fun j ↦ [x.c0, x.c1, x.c2].getD j 0

/-- **The job's invariant**: memory holds the pointer chain, the `tls_index` (offset word `0`,
local-dynamic), `eq`'s and `sums`' entries; the regions do not wrap around; the accumulators are
data memory apart from the bytes the job reads; the tasks' steps do not overflow a word. -/
structure VInv (E : VEnv) (M : VModel) (d : DataMem) : Prop where
  env : WordsAt d E.env 2 fun j ↦ [E.view, E.run].getD j 0
  view : WordsAt d E.view 3 fun j ↦ [E.slots, 1#64, BitVec.ofNat 64 M.T].getD j 0
  run : WordAt d (E.run + 16#64) 8 E.foldRef.toNat ∧ Mapped d E.run 24
  foldRef : WordAt d E.foldRef 8 E.fold.toNat
  fold : WordsAt d E.fold 4
    fun j ↦ [E.chunkP, E.eq, BitVec.ofNat 64 M.eqLen, E.ai].getD j 0
  chunk : WordAt d E.chunkP 8 M.chunk
  ai : WordAt d (E.ai + 8#64) 8 E.sums.toNat ∧ WordAt d (E.ai + 16#64) 8 M.sumsLen ∧
    Mapped d E.ai 24
  tls : Mapped d E.tlsIndex 16 ∧ WordAt d (E.tlsIndex + 8#64) 8 0
  eq : ∀ t < M.eqLen, F192W d (E.eq + BitVec.ofNat 64 (24 * t)) (M.eqv t)
  sums : ∀ t < M.sumsLen, F192W d (E.sums + BitVec.ofNat 64 (48 * t)) (M.sumv t)
  noWrap : NoWrap E.env 16 ∧ NoWrap E.view 24 ∧ NoWrap E.run 24 ∧ NoWrap E.foldRef 8 ∧
    NoWrap E.fold 32 ∧ NoWrap E.chunkP 8 ∧ NoWrap E.ai 24 ∧ NoWrap E.tlsIndex 16 ∧
    NoWrap E.eq (24 * M.eqLen) ∧ NoWrap E.sums (48 * M.sumsLen) ∧ NoWrap E.slots (128 * M.T)
  slotsMapped : Mapped d E.slots (128 * M.T)
  slotsApart : ∀ p, InRange E.slots (128 * M.T) p → ¬ VRd E M p
  steps : M.tasks * M.chunk < 2 ^ 64

/-! ## The contract -/

/-- `drain_into_slots`' claim closure for `AtInstance::value`: the vtable `.Lanon…12`'s `call`. -/
def vTramp : Label :=
  "_RNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTuNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x313F192UnreducedENCINvB4_21map_reduce_with_stateuBL_NCINvB4_11fold_reduceBL_NCNvMs_NtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul4openNtB31_10AtInstance5value0NCB2W_s_0NCB2W_s0_0E0RB2U_NCB2y_s_0B4h_E0Es_0B33_"

/-- Its vtable. -/
def vVt : Label := ".Lanon.1c3fde9392cb6b7d548c96c127253740.12"

/-- The job: the closure on the environment, `tasks` tasks. -/
def vJob [Kraken.Labels] (E : VEnv) (M : VModel) : Job :=
  ⟨E.env, addrOf vVt, M.tasks, Kraken.label! vTramp⟩

/-- **The trampoline's contract** on every environment and model, with `S` bytes of stack, `T`
workers: from the invariant, the effect `vEff` on the accumulators (exactly: it allocates nothing),
for any readiness, keeping no heap. -/
def ValueTrampSpec [Host] (rt : Runtime) (S : Nat) (tbs : Nat → BitVec 64) (off : Nat)
    (cell : BitVec 64) : Prop :=
  ∀ (E : VEnv) (M : VModel) (Ready : Claim → DataMem → Prop),
    JobSpec rt S M.T tbs off (vJob E M) cell (VInv E M) (VJ E M) Ready (vEff E.slots M.tv) Eq
      fun _ ↦ []

/-! ## What `drain` asks of the job -/

/-- A claim writes its worker's accumulator. -/
def vW (E : VEnv) (c : Claim) (p : BitVec 64) : Prop := SlotByte (slotA E.slots c.worker) p

/-- A claim reads the job's bytes and its worker's accumulator. -/
def vR (E : VEnv) (M : VModel) (c : Claim) (p : BitVec 64) : Prop :=
  VRd E M p ∨ SlotByte (slotA E.slots c.worker) p

theorem vEff_writes (E : VEnv) (M : VModel) (c : Claim) (d : DataMem) :
    SameOutside d (vEff E.slots M.tv c d) (vW E c) := fun _ hp ↦
  (vEff_out _ _ _ _ hp)

theorem vEff_kept (E : VEnv) (M : VModel) (c : Claim) (d : DataMem) :
    Kept d (vEff E.slots M.tv c d) := kept_slotWrite _ _ _ _

/-- What a claim writes depends only on its accumulator's bytes. -/
theorem vEff_reads (E : VEnv) (M : VModel) (c : Claim) {d d' : DataMem}
    (h : ∀ p, vR E M c p ∨ vW E c p → d.get? p = d'.get? p) {p : BitVec 64} (hp : vW E c p) :
    (vEff E.slots M.tv c d).get? p = (vEff E.slots M.tv c d').get? p := by
  have hs : ∀ i < 56, d.get? (slotA E.slots c.worker + BitVec.ofNat 64 i) =
      d'.get? (slotA E.slots c.worker + BitVec.ofNat 64 i) := fun i hi ↦
    h _ (.inr (inRange_of_lt _ hi))
  have h4 : wordOf d (slotA E.slots c.worker) 4 = wordOf d' (slotA E.slots c.worker) 4 :=
    wordOf_congr fun i hi ↦ hs i (by omega)
  have h8 : slotTag d (slotA E.slots c.worker) = slotTag d' (slotA E.slots c.worker) :=
    wordOf_congr fun i hi ↦ hs i (by omega)
  have hq : ∀ j < 6, slotQ d (slotA E.slots c.worker) j = slotQ d' (slotA E.slots c.worker) j :=
    fun j hj ↦ by
      unfold slotQ
      rw [wordOf_congr (d' := d') fun i hi ↦ by
        rw [add_add]; exact hs (8 + 8 * j + i) (by omega)]
  simp only [vEff, h4, h8, ofQ_congr hq]
  obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hp
  rw [get?_slotWrite_in _ _ _ _ hi, get?_slotWrite_in _ _ _ _ hi]

end

end ProverX64V3Clmul.KeccakGkr.Prove
