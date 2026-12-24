module

public import ProverAsm.Heavy
public import ProverAsm.Runtime.Bytes
public import ProverAsm.Runtime.Footprint
public import ProverAsm.Runtime.GPowers

/-!
# `g_powers`'s dispatch on the machine

`primitives::field::g_powers(n)`, inlined into `cpu::prove_execution` in the pinned prover, fills
an `n`-word buffer at `base` by `parallel::chunks_mut(v, 4096, …)`. The inlined dispatch publishes
this job (`gPowersJob`) and calls `drain`:

- the environment `data` points to a word `e`, and the word at `e + 8` to the chunk view: the
  buffer's address `base`, the width `4096` and the length `n` (`GPowersEnvAt`);
- the vtable (a `.rodata` object of the pinned assembly, `.Lanon.b200fe83cd96b2f76967ecd9681daf6d.7`)
  holds the closure's drop (none), size and alignment (`8`, `8`), and its `call_once`, `call_mut`
  and `call` methods (`GPowersVtableAt`); `call`, at offset `40`, is the trampoline
  `gPowersTrampoline`;
- the task count is `⌈n / 4096⌉`.

Task `t` writes the words `gw j` of its chunk `[min n (4096·t), min n (4096·(t + 1)))`, little-endian
at `base + 8·j` (`gPowersTask'`); a claim runs its tasks in order (`gPowersEff`). Its footprint is
its chunks' bytes (`gPowersW`): it reads nothing of memory (its values do not depend on memory), so
concurrent claims do not race and commute (`gPowers_confined`, `gPowers_raceFree`,
`gPowers_commute`).

The trampoline's contract assumes the job's invariant (`GPowersInv`: the environment's chain to
the view through the explicit words `e + 8` and `v`, the buffer mapped, the constant `.LCPI766_0`
holding its pinned bytes, all apart and not wrapping) and a stack and return address apart from the
job's bytes (`GPowersJ`); the invariant reads no byte that a claim writes (`gPowers_invFrame`).

`gPowers_site`: under `DrainSpecRaceFree` and the trampoline's contract (`JobSpec`, the one
hypothesis left: the machine proof of the trampoline), `drain` leaves every word of the buffer as
`gw j`, and every other byte as it was, outside the scratch stack and the pool's counter.
`gPowers_site_model`: those words are the model's (`gPowers_deterministic`) when `gw` encodes the
model's `gPow`.
-/

namespace ProverAsm.Runtime

open NativeRustcX64
open Classical

@[expose] public section

/-- The trampoline: the `call` method of `g_powers`'s dispatch closure. -/
def gPowersTrampoline : Label :=
  "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_19for_each_chunks_mutINtNtNtCskADBYZwJmSU_4core3mem12maybe_uninit11MaybeUninitNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field6gf2_643F64EKj1_NCINvB4_10chunks_mutB13_NCNCNvB22_8g_powers00E0E0E0B24_"

/-- The closure's `call_once` vtable shim. -/
def gPowersCallOnce : Label :=
  "_RNSNvYNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB9_19for_each_chunks_mutINtNtNtCskADBYZwJmSU_4core3mem12maybe_uninit11MaybeUninitNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field6gf2_643F64EKj1_NCINvB9_10chunks_mutB18_NCNCNvB27_8g_powers00E0E0E0INtNtNtB1f_3ops8function6FnOnceTjjEE9call_once6vtableB29_"

/-- The vtable at `vt`, as the pinned assembly's `.rodata` holds it: no drop, size `8`, alignment
`8`, then `call_once`, `call_mut` and `call`. -/
def GPowersVtableAt [Kraken.Labels] (d : DataMem) (vt : BitVec 64) : Prop :=
  WordAt d vt 8 0 ∧ WordAt d (vt + 8#64) 8 8 ∧ WordAt d (vt + 16#64) 8 8 ∧
    WordAt d (vt + 24#64) 8 (Kraken.label! gPowersCallOnce).toBitVec.toNat ∧
    WordAt d (vt + 32#64) 8 (Kraken.label! gPowersTrampoline).toBitVec.toNat ∧
    WordAt d (vt + 40#64) 8 (Kraken.label! gPowersTrampoline).toBitVec.toNat

/-- The environment at `data`: a word `e`, and at `e + 8` the chunk view of the `n` words at
`base`, `4096` per chunk. -/
def GPowersEnvAt (d : DataMem) (data base : BitVec 64) (n : Nat) : Prop :=
  ∃ e v : BitVec 64, WordAt d data 8 e.toNat ∧ WordAt d (e + 8#64) 8 v.toNat ∧
    WordAt d v 8 base.toNat ∧ WordAt d (v + 8#64) 8 4096 ∧ WordAt d (v + 16#64) 8 n

/-- The words the trampoline reads: the environment's word at `data`, the view's address at `e + 8`,
and the view's three words at `v`. -/
def gPowersWords (data e v : BitVec 64) : List (BitVec 64) := [data, e + 8#64, v, v + 8#64, v + 16#64]

/-- The trampoline's 16-byte constant (`.rodata.cst16`), which it reads by `vmovdqa`. -/
def gPowersConst : Label := ".LCPI766_0"

/-- The constant's contents in the pinned assembly, little-endian: the bytes `0, 27, 54, 45, 108,
119, 90, 65, 216, 195, 238, 245, 180, 175, 130, 153`, byte `i` the carry-less product of `i` and
`27`, the table of the seed loop's `vpshufb` reduction. -/
def gPowersConstWord : Nat := 0x99_82_af_b4_f5_ee_c3_d8_41_5a_77_6c_2d_36_1b_00

/-- The job's invariant: the environment's chain through `e` to the view `v` of the `n` words at
`base`, the view's 24 bytes not wrapping around (the trampoline reads them as one region); the
buffer mapped and not wrapping around; the constant holding its pinned contents and
16-aligned; and the words, which do not wrap around, and the constant apart from the buffer. -/
def GPowersInv [Kraken.Labels] (data e v base : BitVec 64) (n : Nat) (d : DataMem) : Prop :=
  WordAt d data 8 e.toNat ∧ WordAt d (e + 8#64) 8 v.toNat ∧ WordAt d v 8 base.toNat ∧
    WordAt d (v + 8#64) 8 4096 ∧ WordAt d (v + 16#64) 8 n ∧ v.toNat + 24 ≤ 2 ^ 64 ∧
    Mapped d base (8 * n) ∧
    base.toNat + 8 * n < 2 ^ 64 ∧ WordAt d (addrOf gPowersConst) 16 gPowersConstWord ∧
    (addrOf gPowersConst).toNat % 16 = 0 ∧
    (∀ a ∈ gPowersWords data e v, a.toNat + 8 ≤ 2 ^ 64 ∧
      ∀ i < 8, ¬ InRange base (8 * n) (a + BitVec.ofNat 64 i)) ∧
    ∀ i < 16, ¬ InRange base (8 * n) (addrOf gPowersConst + BitVec.ofNat 64 i)

/-- The job's bytes, which the trampoline's stack must not hold: the buffer, the words it reads and
the constant. -/
def GPowersJ [Kraken.Labels] (data e v base : BitVec 64) (n : Nat) (p : BitVec 64) : Prop :=
  InRange base (8 * n) p ∨ (∃ a ∈ gPowersWords data e v, InRange a 8 p) ∨
    InRange (addrOf gPowersConst) 16 p

theorem GPowersInv.envAt [Kraken.Labels] {data e v base : BitVec 64} {n : Nat} {d : DataMem}
    (h : GPowersInv data e v base n d) : GPowersEnvAt d data base n :=
  ⟨e, v, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

/-- The job that the dispatch publishes. -/
def gPowersJob [Kraken.Labels] (data vt : BitVec 64) (n : Nat) : Job :=
  ⟨data, vt, (n + 4096 - 1) / 4096, Kraken.label! gPowersTrampoline⟩

/-- The vtable gives the job's trampoline: with the pool's job words, `JobAt`. -/
theorem gPowers_jobAt [Kraken.Labels] {d : DataMem} {p data vt : BitVec 64} {n : Nat} (h0 : data ≠ 0)
    (hd : WordAt d (p + BitVec.ofNat 64 poolJob) 8 data.toNat)
    (hv : WordAt d (p + BitVec.ofNat 64 (poolJob + 8)) 8 vt.toNat)
    (hn : WordAt d (p + BitVec.ofNat 64 (poolJob + 16)) 8 ((n + 4096 - 1) / 4096))
    (hvt : GPowersVtableAt d vt) (hnw : NoWrap vt (vtableCall + 8)) :
    JobAt p (gPowersJob data vt n) d :=
  ⟨h0, hd, hv, hn, hvt.2.2.2.2.2, hnw⟩

/-! ## The claims' effect -/

/-- Byte `i` of the word `w`, little-endian. -/
def byteOf (w : BitVec 64) (i : Nat) : UInt8 := UInt8.ofNat (w.toNat / 256 ^ i)

/-- The first slot of task `t`'s chunk. -/
def gLo (n t : Nat) : Nat := min n (4096 * t)

/-- Task `t`: the words `gw j` of its chunk, little-endian at `base + 8·j`. -/
def gPowersTask' (gw : Nat → BitVec 64) (base : BitVec 64) (n t : Nat) (d : DataMem) : DataMem :=
  writeBytes d (base + BitVec.ofNat 64 (8 * gLo n t))
    (fun i ↦ byteOf (gw (gLo n t + i / 8)) (i % 8)) (8 * (gLo n (t + 1) - gLo n t))

/-- A claim: its tasks in order. -/
def gPowersEff (gw : Nat → BitVec 64) (base : BitVec 64) (n : Nat) : Claim → DataMem → DataMem :=
  loopEff (gPowersTask' gw base n)

/-- What the claims write: the buffer's byte `p` holds byte `k % 8` of `gw (k / 8)`, `k` its offset
from `base`. -/
def gByte (gw : Nat → BitVec 64) (base p : BitVec 64) : UInt8 :=
  byteOf (gw ((p - base).toNat / 8)) ((p - base).toNat % 8)

/-- The bytes of the tasks `s` to `s + m`: offsets from `8·gLo n s` to `8·gLo n (s + m)`. -/
def InTasks (base : BitVec 64) (n s e : Nat) (p : BitVec 64) : Prop :=
  8 * gLo n s ≤ (p - base).toNat ∧ (p - base).toNat < 8 * gLo n e

theorem get?_gPowersTask' (gw : Nat → BitVec 64) {base : BitVec 64} {n : Nat}
    (hb : base.toNat + 8 * n < 2 ^ 64) (t : Nat) (d : DataMem) (p : BitVec 64) :
    (gPowersTask' gw base n t d).get? p =
      if InTasks base n t (t + 1) p then some (gByte gw base p) else d.get? p := by
  have hlo : gLo n t ≤ gLo n (t + 1) := by simp only [gLo]; omega
  have hhi : gLo n (t + 1) ≤ n := Nat.min_le_left _ _
  have hlt : gLo n t ≤ n := Nat.min_le_left _ _
  rw [gPowersTask', get?_writeBytes _ _ _ _ _ (by omega)]
  have hx : (BitVec.ofNat 64 (8 * gLo n t)).toNat = 8 * gLo n t := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have key : (p - (base + BitVec.ofNat 64 (8 * gLo n t))).toNat < 8 * (gLo n (t + 1) - gLo n t) ↔
      InTasks base n t (t + 1) p := by
    simp only [InTasks]
    constructor <;> intro h <;> bv_omega
  by_cases h : InTasks base n t (t + 1) p
  · have h' := h
    simp only [InTasks] at h'
    have he : (p - (base + BitVec.ofNat 64 (8 * gLo n t))).toNat =
        (p - base).toNat - 8 * gLo n t := by bv_omega
    rw [ite_eq_left (key.mpr h), ite_eq_left h, he, gByte]
    congr 2
    · congr 1; omega
    · omega
  · rw [ite_eq_right (fun h' ↦ h (key.mp h')), ite_eq_right h]

/-- The tasks `s` to `s + m`, in order, write their chunks' bytes. -/
theorem get?_gPowersTasks (gw : Nat → BitVec 64) {base : BitVec 64} {n : Nat}
    (hb : base.toNat + 8 * n < 2 ^ 64) (s : Nat) :
    ∀ (m : Nat) (d : DataMem) (p : BitVec 64),
      ((List.range' s m).foldl (fun d i ↦ gPowersTask' gw base n i d) d).get? p =
        if InTasks base n s (s + m) p then some (gByte gw base p) else d.get? p
  | 0, d, p => by
    rw [List.range'_zero, List.foldl_nil, ite_eq_right]
    simp only [InTasks, Nat.add_zero]
    omega
  | m + 1, d, p => by
    rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil,
      get?_gPowersTask' gw hb, get?_gPowersTasks gw hb s m]
    have hmono : ∀ a b, a ≤ b → gLo n a ≤ gLo n b := fun a b h ↦ by simp only [gLo]; omega
    have h1 := hmono s (s + m) (by omega)
    have h2 := hmono (s + m) (s + m + 1) (by omega)
    simp only [Nat.one_mul, Nat.add_assoc] at *
    by_cases ha : InTasks base n (s + m) (s + (m + 1)) p
    · rw [ite_eq_left ha, ite_eq_left]
      simp only [InTasks] at ha ⊢; omega
    · rw [ite_eq_right ha]
      by_cases hb : InTasks base n s (s + m) p
      · rw [ite_eq_left hb, ite_eq_left]
        simp only [InTasks] at hb ⊢; omega
      · rw [ite_eq_right hb, ite_eq_right]
        simp only [InTasks] at ha hb ⊢; omega

/-- A claim writes its chunks' bytes. -/
theorem get?_gPowersEff (gw : Nat → BitVec 64) {base : BitVec 64} {n : Nat}
    (hb : base.toNat + 8 * n < 2 ^ 64) (c : Claim) (d : DataMem) (p : BitVec 64) :
    (gPowersEff gw base n c d).get? p =
      if InTasks base n c.start c.stop p then some (gByte gw base p) else d.get? p := by
  rw [gPowersEff, loopEff, get?_gPowersTasks gw hb]
  by_cases h : c.start ≤ c.stop
  · rw [Nat.add_sub_cancel' h]
  · have : c.stop - c.start = 0 := by omega
    rw [this, Nat.add_zero]
    have e1 : ¬ InTasks base n c.start c.start p := by simp only [InTasks]; omega
    have e2 : ¬ InTasks base n c.start c.stop p := by
      simp only [InTasks, gLo] at *; omega
    rw [ite_eq_right e1, ite_eq_right e2]

/-! ## Footprints -/

/-- A claim's footprint: its chunks' bytes. -/
def gPowersW (base : BitVec 64) (n : Nat) (c : Claim) (p : BitVec 64) : Prop :=
  InTasks base n c.start c.stop p

/-- **The claims are confined to their chunks**, read nothing, and leave the dispatcher's
`WORKER_ID` word, apart from the buffer. -/
theorem gPowers_confined (gw : Nat → BitVec 64) {base cell : BitVec 64} {n : Nat}
    (hb : base.toNat + 8 * n < 2 ^ 64) (hcell : ∀ i < 8, ¬ InRange base (8 * n) (cell + BitVec.ofNat 64 i)) :
    Confined (gPowersEff gw base n) (gPowersW base n) (fun _ _ ↦ False) cell := by
  refine ⟨fun c d p hp ↦ ?_, fun c d d' _ p hp ↦ ?_, fun c i hi ↦ ⟨fun hw ↦ ?_, id⟩⟩
  · simp only [gPowersW] at hp
    rw [get?_gPowersEff gw hb, ite_eq_right hp]
  · simp only [gPowersW] at hp
    rw [get?_gPowersEff gw hb, get?_gPowersEff gw hb, ite_eq_left hp, ite_eq_left hp]
  · apply hcell i hi
    simp only [gPowersW, InTasks, InRange, gLo] at hw ⊢
    omega

/-- **Concurrent claims do not race**: their chunks are disjoint, and they read nothing. -/
theorem gPowers_raceFree (base : BitVec 64) (n : Nat) :
    RaceFree (gPowersW base n) (fun _ _ ↦ False) (fun _ ↦ False) := by
  intro c c' hc p hw hw'
  rcases hw' with h | hw'
  · exact h
  · simp only [gPowersW, InTasks, gLo] at hw hw'
    rcases hc.2 with h | h <;> omega

/-- A claim keeps mapped memory mapped. -/
theorem gPowers_kept (gw : Nat → BitVec 64) (base : BitVec 64) (n : Nat) (c : Claim) (d : DataMem) :
    Kept d (gPowersEff gw base n c d) := by
  rw [gPowersEff, loopEff]
  generalize List.range' c.start (c.stop - c.start) = l
  induction l generalizing d with
  | nil => exact fun _ h ↦ h
  | cons i l ih =>
    exact fun p h ↦ ih _ p (kept_writeBytes _ _ _ _ p h)

/-- **The invariant reads no byte that a claim writes**: the words it reads lie outside the
buffer. -/
theorem gPowers_invFrame [Kraken.Labels] (data e v base : BitVec 64) (n : Nat) :
    InvFrame (GPowersInv data e v base n) (gPowersW base n) := by
  intro d d' h hk hs
  obtain ⟨h0, h1, h2, h3, h4, hv, hm, hb, hcm, hca, hwords, hc⟩ := h
  have hw : ∀ a ∈ gPowersWords data e v, ∀ i < 8,
      d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i) := fun a ha i hi ↦
    hs _ fun ⟨c, hc⟩ ↦ (hwords a ha).2 i hi (by
      simp only [gPowersW, InTasks, gLo, InRange] at hc ⊢; omega)
  simp only [gPowersWords, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hw
  have hcw : ∀ i < 16, d'.get? (addrOf gPowersConst + BitVec.ofNat 64 i) =
      d.get? (addrOf gPowersConst + BitVec.ofNat 64 i) := fun i hi ↦
    hs _ fun ⟨c, hc'⟩ ↦ hc i hi (by
      simp only [gPowersW, InTasks, gLo, InRange] at hc' ⊢; omega)
  exact ⟨h0.of_agree hw.1, h1.of_agree hw.2.1, h2.of_agree hw.2.2.1, h3.of_agree hw.2.2.2.1,
    h4.of_agree hw.2.2.2.2, hv, fun i hi ↦ hk _ (hm i hi), hb, hcm.of_agree hcw, hca, hwords, hc⟩

theorem gPowers_commute (gw : Nat → BitVec 64) {base cell : BitVec 64} {n : Nat}
    (hb : base.toNat + 8 * n < 2 ^ 64) (hcell : ∀ i < 8, ¬ InRange base (8 * n) (cell + BitVec.ofNat 64 i)) :
    Commute (gPowersEff gw base n) :=
  commute_of_raceFree (gPowers_confined gw hb hcell) (gPowers_raceFree base n)

/-! ## The site -/

/-- The buffer after the dispatch: every byte of the `n` words at `base` is the word's, every other
byte as it was, outside `drain`'s unstated bytes (`DrainFrame`: the scratch stack, the counter and
the memory the runtime may change); the callee-saved registers are kept, and the direction flag is
clear; the runtime goes to some `σ'` and the scratches' lines to some `lines'` (`DrainPost`'s `RtStep`). -/
def GPowersPost [Kraken.Labels] (gw : Nat → BitVec 64) (base : BitVec 64) (n S : Nat)
    (σ : RtState) (T : Nat) (lines : Nat → BitVec 64 × Nat) (rt : Runtime) (tbs : Nat → BitVec 64)
    (off : Nat) (m m' : MachineData) : Prop :=
  (∀ p, ¬ DrainFrame S σ T lines m p → m'.dmem.get? p =
    if InRange base (8 * n) p then some (gByte gw base p) else m.dmem.get? p) ∧ Saved m m' ∧
    m'.df = false ∧ ∃ σ' lines', RtStep rt T tbs off σ lines σ' lines' m m'

/-- **`g_powers`'s dispatch**: under the pool's contract for race-free jobs and the trampoline's
contract, `drain`, entered with the job published, the counter at `0`, the environment's chain in
place (`GPowersInv`), the runtime's state and the workers' scratches in place, the job's bytes and
its stack off them (`OffRt`), and its stack and return address apart from the job's bytes, leaves
the buffer's words `gw j` and the runtime's next state (`GPowersPost`). -/
theorem gPowers_site [Host] {rt : Runtime} {S off : Nat} {cell : BitVec 64}
    (hd : DrainSpecRaceFree rt S cell off) {σ : RtState} {tbs : Nat → BitVec 64}
    {lines : Nat → BitVec 64 × Nat}
    {T w0 n : Nat} {data vt e v base : BitVec 64} (gw : Nat → BitVec 64)
    (hb : base.toNat + 8 * n < 2 ^ 64)
    (hcell : ∀ i < 8, ¬ InRange base (8 * n) (cell + BitVec.ofNat 64 i))
    (hjob : JobSpec rt S T tbs off (gPowersJob data vt n) cell (GPowersInv data e v base n)
      (GPowersJ data e v base n) (fun _ _ ↦ True) (gPowersEff gw base n) Eq (fun _ ↦ [])) :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre S T (gPowersJob data vt n) cell 0 w0 m ∧
        GPowersInv data e v base n m.dmem ∧ RtAt rt σ m.dmem ∧
        TlsScratch σ T tbs off lines m.dmem ∧
        (∀ p, GPowersJ data e v base n p ∨ scratchRet m (S + drainFrame) p →
          OffRt σ T tbs off lines p) ∧
        ∀ p, scratchRet m (S + drainFrame) p → ¬ GPowersJ data e v base n p)
      (GPowersPost gw base n S σ T lines rt tbs off) := by
  have he := gPowers_commute gw hb hcell
  intro m hP
  refine (hd T _ 0 w0 _ Eq _ _ _ _ _ _ _ _ _ σ tbs lines _ (fun _ ↦ True) (upToBlocks_eq _) (hjob.in (fun _ ↦ rfl) _)
    (fun _ _ _ ↦ rfl)
    (gPowers_confined gw hb hcell) (gPowers_invFrame data e v base n) (readyFrame_true _)
    (invSame_eq _) (readySame_eq _) (freeFrame_none _ _ _)
    (gPowers_raceFree base n)
    (fun _ h ↦ h.elim) he.upTo m
    ⟨hP.1, hP.2.1, allReady_true _ _ _ _, heapPre_nil,
      hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1, hP.2.2.2.2.2, fun _ _ ↦ trivial⟩).mono ?_
  refine fun _ hpo ↦ hpo.imp_left ?_
  rintro ⟨hpc, hsp, hpost⟩
  refine ⟨hpc, hsp, ?_⟩
  obtain ⟨⟨-, -, -, σ', lines', -, -, -, -, hst, -⟩, -⟩ := id hpost
  obtain ⟨⟨cs, d, ht, rfl, hso⟩, hsv, hdf⟩ := hpost.inOrder (upToBlocks_eq _) he.upTo
  refine ⟨fun p hp ↦ ?_, hsv, hdf, σ', lines', hst⟩
  rw [hso p fun h ↦ hp (show DrainFrame S σ T lines m p from
      h.imp_right (·.imp_right (·.resolve_left id))), gPowersEff, ht.runClaims_loop,
    Nat.sub_zero, get?_gPowersTasks gw hb]
  have hc : gLo n ((n + 4096 - 1) / 4096) = n := by
    simp only [gLo]
    have h1 := Nat.div_add_mod (n + 4096 - 1) 4096
    have h2 := Nat.mod_lt (n + 4096 - 1) (by decide : 0 < 4096)
    omega
  have hiff : InTasks base n 0 (0 + (gPowersJob data vt n).tasks) p ↔ InRange base (8 * n) p := by
    simp only [InTasks, InRange, Nat.zero_add, gPowersJob]
    rw [hc]
    simp [gLo]
  by_cases h : InRange base (8 * n) p
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' ↦ h (hiff.mp h')), ite_eq_right h]

/-- **Word `j` of the buffer is `gw j`**, when its bytes are outside `DrainFrame`. -/
theorem GPowersPost.word [Kraken.Labels] {gw : Nat → BitVec 64} {base : BitVec 64} {n S T : Nat}
    {σ : RtState} {lines : Nat → BitVec 64 × Nat} {rt : Runtime} {tbs : Nat → BitVec 64} {off : Nat}
    {m m' : MachineData} (hb : base.toNat + 8 * n < 2 ^ 64)
    (h : GPowersPost gw base n S σ T lines rt tbs off m m') {j : Nat} (hj : j < n)
    (hf : ∀ i < 8, ¬ DrainFrame S σ T lines m (base + BitVec.ofNat 64 (8 * j + i))) :
    WordAt m'.dmem (base + BitVec.ofNat 64 (8 * j)) 8 (gw j).toNat := by
  refine wordAt_of_digits (BitVec.isLt (gw j)) fun i hi ↦ ?_
  have ha : base + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 i = base + BitVec.ofNat 64 (8 * j + i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hk : (base + BitVec.ofNat 64 (8 * j + i) - base).toNat = 8 * j + i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  rw [ha, h.1 _ (hf i hi), ite_eq_left (by simp only [InRange]; rw [hk]; omega), gByte, hk]
  congr 2
  · congr 1; omega
  · omega

/-- **The buffer is the model's**: with `gw` the encoding `enc` of the model's `gPow` (where
`mulG (gPow k) = gPow (k + 1)`), word `j < n` of the buffer is the encoding of slot `j` of
`g_powers`'s model run over any tiling, in any order that keeps each worker's claims in order
(`gPowers_deterministic`). -/
theorem gPowers_site_model [Kraken.Labels] {F : Type} {gPow : Nat → F} {mulG : F → F}
    (enc : F → BitVec 64) (hg : ∀ k, mulG (gPow k) = gPow (k + 1)) {base : BitVec 64} {n S T : Nat}
    {σ : RtState} {lines : Nat → BitVec 64 × Nat} {rt : Runtime} {tbs : Nat → BitVec 64} {off : Nat}
    {m m' : MachineData}
    (hb : base.toNat + 8 * n < 2 ^ 64)
    (h : GPowersPost (fun j ↦ enc (gPow j)) base n S σ T lines rt tbs off m m')
    {cs π : List Claim}
    (ht : Tiles T 0 ((n + 4096 - 1) / 4096) cs) (hr : Reorder cs π) (v : Nat → F) {j : Nat}
    (hj : j < n) (hf : ∀ i < 8, ¬ DrainFrame S σ T lines m (base + BitVec.ofNat 64 (8 * j + i))) :
    WordAt m'.dmem (base + BitVec.ofNat 64 (8 * j)) 8
      (enc (runClaims (loopEff (gPowersTask gPow mulG n)) π v j)).toNat := by
  rw [gPowers_deterministic hg ht hr]
  dsimp only
  rw [ite_eq_left hj]
  exact h.word hb hj hf

end

#guard_axioms gPowers_site

end ProverAsm.Runtime
