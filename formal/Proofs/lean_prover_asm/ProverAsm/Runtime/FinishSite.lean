module

public import ProverAsm.Runtime.TraceAppendSite
public import ProverAsm.Runtime.Sites.Cpu

/-!
# `segments::finish`'s dispatches on the machine

`cpu::segments::finish` makes two dispatches, which the pinned prover inlines into `finish`:

- **the fixups** (`for_each_mut(outs, …)`, vtable `.Lanon.fa7bb112913a791c48da4d7d7df50f96.21`):
  the environment's word at `data` is `e`, and `e + 8` holds the chunk view of the `L` segments'
  outputs at `base` (584 bytes each), `w` to a chunk; task `t` runs the segments of its chunk
  `[w·t, min (w·(t + 1)) L)`. Segment `k` adds to each count its fixups name the delta its overlay
  holds, a `u32` read-modify-write (`segFix`; the trampoline looks the delta up in the overlay's hash
  table, which is the fixup's address and delta here, `fx k`);
- **the count pass** (`chunks_mut(run.bytecode_count, 4096, …)`, vtable
  `.Lanon.fa7bb112913a791c48da4d7d7df50f96.22`): the environment's word at `data` is `e`, `e`
  points to the closure's reference to the `Vec` of the `K` segments' count arrays (`seg k`), and
  `e + 8` holds the chunk view of the run's `P` counts at `tot`, `4096` to a chunk; task `t` makes
  the counts of the pcs `j` of its chunk serial (`slotScan`): `(c, total) = (total, total + c)` over
  the segments in order, the `u32` sums wrapping, as `scanCounts` on the words (`slotNew`).

In both, each element (a segment, a pc's `K + 1` counts) writes and reads only its own words, the
elements' words are apart (`FixupsApart`, `CountsApart`), and the tasks are chunks of elements
(`rangeTask`, `chunkLo`, `chunkHi`): the claims are confined, race-free and commute
(`TaskRegions`).

`finishFixups_site`, `finishCounts_site`: under `DrainSpecRaceFree` and the trampoline's contract
(`JobSpec`), `drain` leaves each element's words as the element alone leaves them, and every other
byte as it was, outside the scratch stack and the counter. `finishCounts_site_model` and
`finishFixups_site_model`: those words are the model's of `ProverAsm.Runtime.Sites.Cpu`, on the
memory's values (`finishCounts_deterministic`, `finishFixups_deterministic`).
-/

namespace ProverAsm.Runtime

open NativeRustcX64
open Classical

@[expose] public section

/-! ## The jobs -/

/-- The fixups' trampoline. -/
def finishFixupsTrampoline : Label :=
  "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_19for_each_chunks_mutTNtNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu7execute3RunNtNtB18_8segments7SegmentINtNtCsgFX3jaOk65H_5alloc3vec3VecAyj19_EEKj1_NCINvB4_10chunks_mutB13_NCINvB4_12for_each_mutB13_NCNvB25_6finish0E0E0E0E0B1a_"

/-- The fixups' `call_once` vtable shim. -/
def finishFixupsCallOnce : Label :=
  "_RNSNvYNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB9_19for_each_chunks_mutTNtNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu7execute3RunNtNtB1d_8segments7SegmentINtNtCsgFX3jaOk65H_5alloc3vec3VecAyj19_EEKj1_NCINvB9_10chunks_mutB18_NCINvB9_12for_each_mutB18_NCNvB2a_6finish0E0E0E0E0INtNtNtCskADBYZwJmSU_4core3ops8function6FnOnceTjjEE9call_once6vtableB1f_"

/-- The count pass's trampoline. -/
def finishCountsTrampoline : Label :=
  "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_19for_each_chunks_mutmKj1_NCINvB4_10chunks_mutmNCNvNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu8segments6finishs0_0E0E0E0B1B_"

/-- The count pass's `call_once` vtable shim. -/
def finishCountsCallOnce : Label :=
  "_RNSNvYNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB9_19for_each_chunks_mutmKj1_NCINvB9_10chunks_mutmNCNvNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu8segments6finishs0_0E0E0E0INtNtNtCskADBYZwJmSU_4core3ops8function6FnOnceTjjEE9call_once6vtableB1G_"

/-- The fixups' environment at `data`: a word `e`, and at `e + 8` the chunk view of the `L`
outputs at `base`, `w` per chunk. -/
def FinishFixupsEnvAt (d : DataMem) (data base : BitVec 64) (w L : Nat) : Prop :=
  ∃ e v : BitVec 64, WordAt d data 8 e.toNat ∧ WordAt d (e + 8#64) 8 v.toNat ∧
    WordAt d v 8 base.toNat ∧ WordAt d (v + 8#64) 8 w ∧ WordAt d (v + 16#64) 8 L

/-- The count pass's environment at `data`: a word `e`; at `e` the address of the closure's
reference to the `Vec` of the `K` segments' count arrays `seg`; at `e + 8` the chunk view of the
run's `P` counts at `tot`, `4096` per chunk. -/
def FinishCountsEnvAt (d : DataMem) (data tot : BitVec 64) (seg : Nat → BitVec 64) (K P : Nat) :
    Prop :=
  ∃ e r cv sp v : BitVec 64, WordAt d data 8 e.toNat ∧ WordAt d e 8 r.toNat ∧
    WordAt d r 8 cv.toNat ∧ WordAt d (cv + 8#64) 8 sp.toNat ∧ WordAt d (cv + 16#64) 8 K ∧
    (∀ k < K, WordAt d (sp + BitVec.ofNat 64 (8 * k)) 8 (seg k).toNat) ∧
    WordAt d (e + 8#64) 8 v.toNat ∧ WordAt d v 8 tot.toNat ∧ WordAt d (v + 8#64) 8 4096 ∧
    WordAt d (v + 16#64) 8 P

/-- The fixups' job: `⌈L / w⌉` tasks. -/
def finishFixupsJob [Labels] (data vt : BitVec 64) (w L : Nat) : Job :=
  ⟨data, vt, (L + w - 1) / w, label finishFixupsTrampoline⟩

/-- The count pass's job: `⌈P / 4096⌉` tasks. -/
def finishCountsJob [Labels] (data vt : BitVec 64) (P : Nat) : Job :=
  ⟨data, vt, (P + 4096 - 1) / 4096, label finishCountsTrampoline⟩

/-! ## `u32` words -/

/-- The `u32` at `a` plus `δ`, written back (wrapping). -/
def rmw32 (a : BitVec 64) (δ : Nat) (d : DataMem) : DataMem :=
  writeBytes d a (u32Byte (wordOf d a 4 + δ)) 4

theorem get?_rmw32 (a : BitVec 64) (δ : Nat) (d : DataMem) (p : BitVec 64) :
    (rmw32 a δ d).get? p =
      if InRange a 4 p then some (u32Byte (wordOf d a 4 + δ) (p - a).toNat) else d.get? p := by
  rw [rmw32, get?_writeBytes _ _ _ _ _ (by decide)]
  by_cases h : InRange a 4 p
  · rw [ite_eq_left h, ite_eq_left (by exact h)]
  · rw [ite_eq_right h, ite_eq_right (by exact h)]

/-- The bytes of a `u32` written little-endian read back as the value modulo `2^32`. -/
theorem u32Byte_mod (v i : Nat) (hi : i < 4) :
    u32Byte v i = UInt8.ofNat ((v % 2 ^ 32) / 256 ^ i) := by
  have h : 2 ^ 32 = 256 ^ i * 256 ^ (4 - i) := by
    rw [show (2 : Nat) ^ 32 = 256 ^ 4 by decide, ← Nat.pow_add, show i + (4 - i) = 4 by omega]
  have hd : 2 ^ 8 ∣ 256 ^ (4 - i) := by
    simpa using Nat.pow_dvd_pow 256 (show 1 ≤ 4 - i by omega)
  rw [u32Byte, h, Nat.mod_mul_right_div_self]
  apply UInt8.toNat.inj
  simp only [UInt8.toNat_ofNat']
  rw [Nat.mod_mod_of_dvd _ hd]

/-! ## The fixups -/

/-- Segment `k`'s fixups, in order. -/
def segFix (fx : Nat → List (BitVec 64 × Nat)) (k : Nat) (d : DataMem) : DataMem :=
  (fx k).foldl (fun d x ↦ rmw32 x.1 x.2 d) d

/-- Segment `k`'s words: its fixups' counts. -/
def segReg (fx : Nat → List (BitVec 64 × Nat)) (k : Nat) (p : BitVec 64) : Prop :=
  ∃ x ∈ fx k, InRange x.1 4 p

/-- Read-modify-writes of words inside `U` write only `U` and, from states that agree on `U`,
agree on `U`. -/
theorem rmws_confined (U : BitVec 64 → Prop) :
    ∀ (l : List (BitVec 64 × Nat)), (∀ x ∈ l, ∀ p, InRange x.1 4 p → U p) →
      (∀ d, SameOutside d (l.foldl (fun d x ↦ rmw32 x.1 x.2 d) d) U) ∧
      (∀ d d', (∀ p, U p → d.get? p = d'.get? p) →
        ∀ p, U p → (l.foldl (fun d x ↦ rmw32 x.1 x.2 d) d).get? p =
          (l.foldl (fun d x ↦ rmw32 x.1 x.2 d) d').get? p)
  | [], _ => ⟨fun _ _ _ ↦ rfl, fun _ _ h p hp ↦ h p hp⟩
  | x :: l, hl => by
    obtain ⟨ihw, ihr⟩ := rmws_confined U l fun y hy ↦ hl y (List.mem_cons_of_mem _ hy)
    have hx := hl x (List.mem_cons_self ..)
    refine ⟨fun d p hp ↦ ?_, fun d d' hdd p hp ↦ ?_⟩
    · simp only [List.foldl_cons]
      rw [ihw _ p hp, get?_rmw32, ite_eq_right fun h ↦ hp (hx p h)]
    · simp only [List.foldl_cons]
      refine ihr _ _ (fun q hq ↦ ?_) p hp
      have hw : wordOf d x.1 4 = wordOf d' x.1 4 :=
        wordOf_congr fun i _ ↦ hdd _ (hx _ (by
          simp only [InRange]; rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
          omega))
      rw [get?_rmw32, get?_rmw32, hw]
      split
      · rfl
      · exact hdd q hq

/-- The segments' words below `L` are apart, and none holds a byte of the word at `cell`. -/
structure FixupsApart (fx : Nat → List (BitVec 64 × Nat)) (L : Nat) (cell : BitVec 64) : Prop where
  apart : ∀ k k', k < L → k' < L → k ≠ k' → ∀ p, segReg fx k p → ¬ segReg fx k' p
  cell : ∀ k < L, ∀ i < 8, ¬ segReg fx k (cell + BitVec.ofNat 64 i)

/-- **The segments write their own words.** -/
theorem segs_taskRegions {fx : Nat → List (BitVec 64 × Nat)} {L : Nat} {cell : BitVec 64}
    (h : FixupsApart fx L cell) : TaskRegions (segFix fx) (segReg fx) L cell where
  writes k _ d := (rmws_confined (segReg fx k) (fx k) fun x hx _ hp ↦ ⟨x, hx, hp⟩).1 d
  reads k _ := (rmws_confined (segReg fx k) (fx k) fun x hx _ hp ↦ ⟨x, hx, hp⟩).2
  disjoint := h.apart
  cell := h.cell

/-- Task `t`: the segments of its chunk of `w`. -/
def fixupsTask (fx : Nat → List (BitVec 64 × Nat)) (w L : Nat) : Nat → DataMem → DataMem :=
  rangeTask (segFix fx) L (chunkLo w) (chunkHi w L)

/-- A claim's footprint: its tasks' segments' words. -/
def fixupsW (fx : Nat → List (BitVec 64 × Nat)) (w L : Nat) : Claim → BitVec 64 → Prop :=
  regionsW (rangeReg (segReg fx) L (chunkLo w) (chunkHi w L)) ((L + w - 1) / w)

/-- Memory after the fixups: each segment's words as it alone leaves them, every other byte as it
was, outside the scratch stack and the counter; the callee-saved registers are kept. -/
def FinishFixupsPost (fx : Nat → List (BitVec 64 × Nat)) (L S : Nat) (m m' : MachineData) : Prop :=
  (∀ p, ¬ DrainFrame S m p →
    (∀ k < L, segReg fx k p → m'.dmem.get? p = (segFix fx k m.dmem).get? p) ∧
    ((∀ k < L, ¬ segReg fx k p) → m'.dmem.get? p = m.dmem.get? p)) ∧ Saved m m'

/-- **`finish`'s fixups**: under the pool's contract for race-free jobs and the trampoline's
contract (from the job's invariant `Inv`, which reads no segment's words, and a stack apart from the
job's bytes `J`), `drain`, entered with the job published, the counter at `0`, the invariant holding
and its stack apart from `J`, leaves each segment's words as its fixups leave them
(`FinishFixupsPost`). The environment (`FinishFixupsEnvAt`), with the segments' overlays, is the
invariant the trampoline needs. -/
theorem finishFixups_site [Host] {S : Nat} {cell : BitVec 64} (hd : DrainSpecRaceFree S cell)
    {T w0 w L : Nat} (hw : 0 < w) {data vt : BitVec 64} {fx : Nat → List (BitVec 64 × Nat)}
    (hf : FixupsApart fx L cell) {Inv : DataMem → Prop} {J : BitVec 64 → Prop}
    (hinv : InvFrame Inv (fixupsW fx w L))
    (hjob : JobSpec S T (finishFixupsJob data vt w L) cell Inv J
      (regionsEff (fixupsTask fx w L) ((L + w - 1) / w)) Eq) :
    Spec (label drainLabel)
      (fun m ↦ DrainPre S T (finishFixupsJob data vt w L) cell 0 w0 m ∧ Inv m.dmem ∧
        ∀ p, scratch m (S + drainFrame) p → ¬ J p)
      (FinishFixupsPost fx L S) := by
  have ht := (segs_taskRegions hf).ranges (chunks_disjoint w L) ((L + w - 1) / w)
  intro m hP
  refine (regions_site hd rfl ht hinv hjob m hP).mono ?_
  rintro st ⟨hpc, hsp, hpost, hsv⟩
  refine ⟨hpc, hsp, fun p hp ↦ ?_, hsv⟩
  rw [hpost p hp, show (finishFixupsJob data vt w L).tasks = (L + w - 1) / w from rfl,
    fixupsTask]
  obtain ⟨h1, h2⟩ := (segs_taskRegions hf).rangeTasks_get? (chunks_disjoint w L)
    ((L + w - 1) / w) m.dmem p
  refine ⟨fun k hk hr ↦ ?_, fun hn ↦ h2 fun t _ e _ _ he ↦ hn e he⟩
  obtain ⟨t, htn, ht1, ht2⟩ := (chunks_covered hw k).mpr hk
  exact h1 t htn k ht1 ht2 hk hr

/-- **The fixups are the model's**: a segment's word after the dispatch is its value after the
model of `finish`'s fixups (`finishFixups_deterministic`) on any tiling of the chunks, in any
order that keeps each worker's claims in order, each segment's state the memory and its fix its
fixups. -/
theorem finishFixups_site_model {fx : Nat → List (BitVec 64 × Nat)} {w L S T : Nat} (hw : 0 < w)
    {m m' : MachineData} (h : FinishFixupsPost fx L S m m') {cs π : List Claim}
    (ht : Tiles T 0 ((L + w - 1) / w) cs) (hr : Reorder cs π) {k : Nat} (hk : k < L)
    {p : BitVec 64} (hp : segReg fx k p) (hf : ¬ DrainFrame S m p) :
    m'.dmem.get? p =
      (runClaims (loopEff (mapRange (chunkLo w) (chunkHi w L) (fun k d ↦ segFix fx k d))) π
        (fun _ ↦ m.dmem) k).get? p := by
  rw [finishFixups_deterministic (fun k d ↦ segFix fx k d) hw ht hr]
  simp only [ite_eq_left hk]
  exact (h.1 p hf).1 k hk hp

/-! ## The count pass -/

/-- Word `q` of pc `j`'s counts: the run's total at `q = 0`, segment `q - 1`'s count past it. -/
def countAddr (tot : BitVec 64) (seg : Nat → BitVec 64) (j q : Nat) : BitVec 64 :=
  (if q = 0 then tot else seg (q - 1)) + BitVec.ofNat 64 (4 * j)

/-- Pc `j`'s counts: the run's total, then the `K` segments'. -/
def slotVals (tot : BitVec 64) (seg : Nat → BitVec 64) (K j : Nat) (d : DataMem) :
    Nat × List Nat :=
  (wordOf d (countAddr tot seg j 0) 4, (List.range K).map fun k ↦ wordOf d (countAddr tot seg j (k + 1)) 4)

/-- Pc `j`'s counts made serial: the total, then each segment's count the total before it. -/
def slotNew (tot : BitVec 64) (seg : Nat → BitVec 64) (K j : Nat) (d : DataMem) : List Nat :=
  let r := scanCounts (slotVals tot seg K j d).1 (slotVals tot seg K j d).2
  r.1 :: r.2

/-- Pc `j`'s pass: its `K + 1` words written with their serial values, from the values they held. -/
def slotScan (tot : BitVec 64) (seg : Nat → BitVec 64) (K j : Nat) (d : DataMem) : DataMem :=
  (List.range' 0 (K + 1)).foldl (fun d' q ↦ taskAt (bytesWrite (countAddr tot seg j)
    (fun q ↦ u32Byte ((slotNew tot seg K j d).getD q 0)) (fun _ ↦ 4)) (K + 1) q d') d

/-- Pc `j`'s words. -/
def slotReg (tot : BitVec 64) (seg : Nat → BitVec 64) (K j : Nat) (p : BitVec 64) : Prop :=
  ∃ q, 0 ≤ q ∧ q < 0 + (K + 1) ∧ regionAt (bytesReg (countAddr tot seg j) fun _ ↦ 4) (K + 1) q p

/-- The counts' words of the pcs below `P` are apart, and none holds a byte of the word at
`cell`. -/
structure CountsApart (tot : BitVec 64) (seg : Nat → BitVec 64) (K P : Nat) (cell : BitVec 64) :
    Prop where
  apart : ∀ j j' q q', j < P → j' < P → q < K + 1 → q' < K + 1 → (j, q) ≠ (j', q') → ∀ p,
    InRange (countAddr tot seg j q) 4 p → ¬ InRange (countAddr tot seg j' q') 4 p
  cell : ∀ j < P, ∀ q < K + 1, ∀ i < 8, ¬ InRange (countAddr tot seg j q) 4 (cell + BitVec.ofNat 64 i)

theorem CountsApart.words {tot : BitVec 64} {seg : Nat → BitVec 64} {K P : Nat} {cell : BitVec 64}
    (h : CountsApart tot seg K P cell) {j : Nat} (hj : j < P) (B : Nat → Nat → UInt8) :
    TaskRegions (bytesWrite (countAddr tot seg j) B fun _ ↦ 4)
      (bytesReg (countAddr tot seg j) fun _ ↦ 4) (K + 1) cell :=
  bytes_taskRegions B (fun _ _ ↦ by decide)
    (fun q q' hq hq' hqq p ↦ h.apart j j q q' hj hj hq hq' (by simp [hqq]) p)
    (fun q hq i hi ↦ h.cell j hj q hq i hi)

/-- A byte of pc `j`'s word `q` after its pass: the serial value's. -/
theorem get?_slotScan {tot : BitVec 64} {seg : Nat → BitVec 64} {K P : Nat} {cell : BitVec 64}
    (h : CountsApart tot seg K P cell) {j : Nat} (hj : j < P) (d : DataMem) {q : Nat}
    (hq : q < K + 1) {p : BitVec 64} (hp : InRange (countAddr tot seg j q) 4 p) :
    (slotScan tot seg K j d).get? p =
      some (u32Byte ((slotNew tot seg K j d).getD q 0) (p - countAddr tot seg j q).toNat) := by
  rw [slotScan, (h.words hj _).foldl_get?_of_mem 0 (K + 1) d ⟨hq, hp⟩,
    ite_eq_left ⟨Nat.zero_le _, by omega⟩, taskAt, ite_eq_left hq,
    get?_bytesWrite _ _ _ (by decide), ite_eq_left (by exact hp)]

/-- **The pcs' passes write their own words.** -/
theorem slots_taskRegions {tot : BitVec 64} {seg : Nat → BitVec 64} {K P : Nat} {cell : BitVec 64}
    (h : CountsApart tot seg K P cell) :
    TaskRegions (slotScan tot seg K) (slotReg tot seg K) P cell where
  writes j hj d := (h.words hj _).foldl_writes 0 (K + 1) d
  reads j hj d d' hdd p hp := by
    obtain ⟨q, -, hq, -, hpq⟩ := hp
    have hv : slotNew tot seg K j d = slotNew tot seg K j d' := by
      have hw : ∀ q < K + 1, wordOf d (countAddr tot seg j q) 4 =
          wordOf d' (countAddr tot seg j q) 4 := fun q hq ↦ wordOf_congr fun i hi ↦
        hdd _ ⟨q, Nat.zero_le _, by omega, hq, by
          simp only [bytesReg, InRange]; rw [BitVec.add_comm, BitVec.add_sub_cancel,
            BitVec.toNat_ofNat]; omega⟩
      have hl : (List.range K).map (fun k ↦ wordOf d (countAddr tot seg j (k + 1)) 4) =
          (List.range K).map (fun k ↦ wordOf d' (countAddr tot seg j (k + 1)) 4) :=
        List.map_congr_left fun k hk ↦ hw (k + 1) (by simp only [List.mem_range] at hk; omega)
      simp only [slotNew, slotVals, hw 0 (by omega), hl]
    rw [get?_slotScan h hj d (by omega) hpq, get?_slotScan h hj d' (by omega) hpq, hv]
  disjoint j j' hj hj' hjj p := by
    rintro ⟨q, -, hq, -, hpq⟩ ⟨q', -, hq', -, hpq'⟩
    exact h.apart j j' q q' hj hj' (by omega) (by omega) (by simp [hjj]) p hpq hpq'
  cell j hj i hi := by
    rintro ⟨q, -, hq, -, hpq⟩
    exact h.cell j hj q (by omega) i hi hpq

/-- Task `t`: the pcs of its chunk of `4096`. -/
def countsTask (tot : BitVec 64) (seg : Nat → BitVec 64) (K P : Nat) : Nat → DataMem → DataMem :=
  rangeTask (slotScan tot seg K) P (chunkLo 4096) (chunkHi 4096 P)

/-- A claim's footprint: its tasks' pcs' words. -/
def countsW (tot : BitVec 64) (seg : Nat → BitVec 64) (K P : Nat) : Claim → BitVec 64 → Prop :=
  regionsW (rangeReg (slotReg tot seg K) P (chunkLo 4096) (chunkHi 4096 P)) ((P + 4096 - 1) / 4096)

/-- Memory after the count pass: each pc's words the serial counts of the values they held, every
other byte as it was, outside the scratch stack and the counter; the callee-saved registers are
kept. -/
def FinishCountsPost (tot : BitVec 64) (seg : Nat → BitVec 64) (K P S : Nat) (m m' : MachineData) :
    Prop :=
  (∀ p, ¬ DrainFrame S m p →
    (∀ j < P, ∀ q < K + 1, InRange (countAddr tot seg j q) 4 p →
      m'.dmem.get? p =
        some (u32Byte ((slotNew tot seg K j m.dmem).getD q 0) (p - countAddr tot seg j q).toNat)) ∧
    ((∀ j < P, ¬ slotReg tot seg K j p) → m'.dmem.get? p = m.dmem.get? p)) ∧ Saved m m'

/-- **`finish`'s count pass**: under the pool's contract for race-free jobs and the trampoline's
contract (from the job's invariant `Inv`, which reads no count, and a stack apart from the job's
bytes `J`), `drain`, entered with the job published, the counter at `0`, the invariant holding and
its stack apart from `J`, makes every pc's counts serial (`FinishCountsPost`). The environment
(`FinishCountsEnvAt`) is the invariant the trampoline needs. -/
theorem finishCounts_site [Host] {S : Nat} {cell : BitVec 64} (hd : DrainSpecRaceFree S cell)
    {T w0 K P : Nat} {data vt tot : BitVec 64} {seg : Nat → BitVec 64}
    (hc : CountsApart tot seg K P cell) {Inv : DataMem → Prop} {J : BitVec 64 → Prop}
    (hinv : InvFrame Inv (countsW tot seg K P))
    (hjob : JobSpec S T (finishCountsJob data vt P) cell Inv J
      (regionsEff (countsTask tot seg K P) ((P + 4096 - 1) / 4096)) Eq) :
    Spec (label drainLabel)
      (fun m ↦ DrainPre S T (finishCountsJob data vt P) cell 0 w0 m ∧ Inv m.dmem ∧
        ∀ p, scratch m (S + drainFrame) p → ¬ J p)
      (FinishCountsPost tot seg K P S) := by
  have ht := (slots_taskRegions hc).ranges (chunks_disjoint 4096 P) ((P + 4096 - 1) / 4096)
  intro m hP
  refine (regions_site hd rfl ht hinv hjob m hP).mono ?_
  rintro st ⟨hpc, hsp, hpost, hsv⟩
  refine ⟨hpc, hsp, fun p hp ↦ ?_, hsv⟩
  rw [hpost p hp, show (finishCountsJob data vt P).tasks = (P + 4096 - 1) / 4096 from rfl,
    countsTask]
  obtain ⟨h1, h2⟩ := (slots_taskRegions hc).rangeTasks_get? (chunks_disjoint 4096 P)
    ((P + 4096 - 1) / 4096) m.dmem p
  refine ⟨fun j hj q hq hr ↦ ?_, fun hn ↦ h2 fun t _ e _ _ he ↦ hn e he⟩
  obtain ⟨t, htn, ht1, ht2⟩ := (chunks_covered (w := 4096) (by decide) j).mpr hj
  rw [h1 t htn j ht1 ht2 hj ⟨q, Nat.zero_le _, by omega, hq, hr⟩, get?_slotScan hc hj _ hq hr]

/-- **A count after the pass**: word `q` of pc `j` holds its serial value modulo `2^32`, where its
bytes are outside the scratch stack and the counter. -/
theorem FinishCountsPost.word {tot : BitVec 64} {seg : Nat → BitVec 64} {K P S : Nat}
    {m m' : MachineData} (h : FinishCountsPost tot seg K P S m m') {j q : Nat} (hj : j < P)
    (hq : q < K + 1)
    (hf : ∀ i < 4, ¬ DrainFrame S m (countAddr tot seg j q + BitVec.ofNat 64 i)) :
    WordAt m'.dmem (countAddr tot seg j q) 4 ((slotNew tot seg K j m.dmem).getD q 0 % 2 ^ 32) := by
  refine wordAt_of_digits (Nat.mod_lt _ (by decide)) fun i hi ↦ ?_
  have hk : (countAddr tot seg j q + BitVec.ofNat 64 i - countAddr tot seg j q).toNat = i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega
  rw [(h.1 _ (hf i hi)).1 j hj q hq (by simp only [InRange]; rw [hk]; exact hi), hk,
    u32Byte_mod _ _ hi]

/-- **The counts are the model's**: word `q` of pc `j` after the pass is entry `q` of the model of
`finish`'s count pass (`finishCounts_deterministic`), on any tiling of the chunks, in any order that
keeps each worker's claims in order, from the counts the memory held, modulo `2^32`. -/
theorem finishCounts_site_model {tot : BitVec 64} {seg : Nat → BitVec 64} {K P S T : Nat}
    {m m' : MachineData} (h : FinishCountsPost tot seg K P S m m') {cs π : List Claim}
    (ht : Tiles T 0 ((P + 4096 - 1) / 4096) cs) (hr : Reorder cs π) {j q : Nat} (hj : j < P)
    (hq : q < K + 1)
    (hf : ∀ i < 4, ¬ DrainFrame S m (countAddr tot seg j q + BitVec.ofNat 64 i)) :
    let r := runClaims (loopEff (mapRange (chunkLo 4096) (chunkHi 4096 P)
      (fun _ x ↦ scanCounts x.1 x.2))) π (fun j ↦ slotVals tot seg K j m.dmem) j
    WordAt m'.dmem (countAddr tot seg j q) 4 ((r.1 :: r.2).getD q 0 % 2 ^ 32) := by
  intro r
  have hr' : r = scanCounts (slotVals tot seg K j m.dmem).1 (slotVals tot seg K j m.dmem).2 := by
    simp only [r, finishCounts_deterministic ht hr, ite_eq_left hj]
  rw [hr']
  exact h.word hj hq hf

end

end ProverAsm.Runtime
