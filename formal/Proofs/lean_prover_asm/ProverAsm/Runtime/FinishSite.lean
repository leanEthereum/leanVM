module

public import ProverAsm.Runtime.FixupsTable
public import ProverAsm.Runtime.Sites.Cpu

/-!
# `segments::finish`'s dispatches on the machine

`cpu::segments::finish` makes two dispatches, which the pinned prover inlines into `finish`:

- **the fixups** (`for_each_mut(outs, …)`, vtable `.Lanon.fa7bb112913a791c48da4d7d7df50f96.21`):
  the environment's word at `data` is `e`, and `e + 8` holds the chunk view of the `L` segments'
  outputs at `base` (584 bytes each), `w` to a chunk; task `t` runs the segments of its chunk
  `[w·t, min (w·(t + 1)) L)`. Segment `k` adds to each count its fixups name the delta its overlay
  holds, a `u32` read-modify-write (`segFix`): `fx k` is each fixup's count's address and the
  delta the overlay's hash table holds for its cell, which the invariant ties to the segment's
  bytes (`FixupsInv.segs`, `SegFixupsAt`: the fixups, the rows, and a table holding the overlay,
  where hashbrown's lookup finds each cell, `RawTable.find_of_mem`);
- **the count pass** (`chunks_mut(run.bytecode_count, 4096, …)`, vtable
  `.Lanon.fa7bb112913a791c48da4d7d7df50f96.22`): the environment's word at `data` is `e`, `e`
  points to the closure's reference to its reference to the `Vec` of the `K` segments' count arrays
  (`seg k`), and
  `e + 8` holds the chunk view of the run's `P` counts at `tot`, `4096` to a chunk; task `t` makes
  the counts of the pcs `j` of its chunk serial (`slotScan`): `(c, total) = (total, total + c)` over
  the segments in order, the `u32` sums wrapping, as `scanCounts` on the words (`slotNew`).

In both, each element (a segment, a pc's `K + 1` counts) writes and reads only its own words, the
elements' words are apart (`FixupsApart`, `CountsApart`), and the tasks are chunks of elements
(`rangeTask`, `chunkLo`, `chunkHi`): the claims are confined, race-free and commute
(`TaskRegions`).

`finishFixups_site`, `finishCounts_site`: from `drain`'s return on the job (`DrainReturnAt`, a hypothesis) and the trampoline's contract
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

/-- What the fixups' dispatch hands its tasks: the environment's chain (`data` to `e`, `e + 8` to
the chunk view `v` of the `L` outputs at `base`, `w` per chunk), and the further bytes `segBytes`
the trampoline reads from the outputs (each segment's fixups' buffer and its overlay's table). -/
structure FixupsLayout where
  data : BitVec 64
  e : BitVec 64
  v : BitVec 64
  base : BitVec 64
  w : Nat
  L : Nat
  segBytes : BitVec 64 → Prop

/-- The fixups' environment: the chain of words. -/
structure FinishFixupsEnvAt (F : FixupsLayout) (d : DataMem) : Prop where
  data : WordAt d F.data 8 F.e.toNat
  view : WordAt d (F.e + 8#64) 8 F.v.toNat
  base : WordAt d F.v 8 F.base.toNat
  width : WordAt d (F.v + 8#64) 8 F.w
  len : WordAt d (F.v + 16#64) 8 F.L

/-- The fixups' trampoline's jump table (`.LJTI506_0`), its `match` on a fixup's table. -/
def fixupsJT : Label := ".LJTI506_0"

/-- The jump table's targets, by the table's discriminant (`Xor`, `Mul`, `Set`, `Deref`, `Jump`,
`Keccak`): the arms of `Row::count` in the trampoline. -/
def fixupsArm (i : Nat) : Label :=
  [".LExecuteRunClosure02_19", ".LExecuteRunClosure02_25", ".LExecuteRunClosure02_29",
    ".LExecuteRunClosure02_36", ".LExecuteRunClosure02_40", ".LExecuteRunClosure02_44"].getD i ""

/-- Entry `i` of the jump table: a `u32` whose sign extension is its target's offset from the
table (`.long .LBB506_19-.LJTI506_0`). -/
def JTEntryAt [Kraken.Labels] (d : DataMem) (i : Nat) : Prop :=
  ∃ v, WordAt d (addrOf fixupsJT + BitVec.ofNat 64 (4 * i)) 4 v ∧
    (BitVec.ofNat 32 v).signExtend 64 + addrOf fixupsJT = addrOf (fixupsArm i)

/-- What the fixups' trampoline reads: the chain's words, the outputs (584 bytes each),
`segBytes`, and its jump table's six entries. -/
def FixupsLayout.Reads [Kraken.Labels] (F : FixupsLayout) (p : BitVec 64) : Prop :=
  (∃ a, (a = F.data ∨ a = F.e + 8#64 ∨ a = F.v ∨ a = F.v + 8#64 ∨ a = F.v + 16#64) ∧
    InRange a 8 p) ∨ InRange F.base (584 * F.L) p ∨ F.segBytes p ∨ InRange (addrOf fixupsJT) 24 p

/-- What the count pass hands its tasks: the environment's chain (`data` to `e`, `e` to the
closure's reference `r` to its reference `cv` to the `Vec` at `vp` of the `K` segments' count
arrays, its buffer `sp`;
`e + 8` to the chunk view `v` of the run's `P` counts at `tot`, `4096` per chunk), and the arrays
`seg`. -/
structure CountsLayout where
  data : BitVec 64
  e : BitVec 64
  r : BitVec 64
  cv : BitVec 64
  vp : BitVec 64
  sp : BitVec 64
  v : BitVec 64
  tot : BitVec 64
  seg : Nat → BitVec 64
  K : Nat
  P : Nat

/-- The count pass's environment: the chain of words and the segments' arrays' addresses. -/
structure FinishCountsEnvAt (C : CountsLayout) (d : DataMem) : Prop where
  data : WordAt d C.data 8 C.e.toNat
  ref : WordAt d C.e 8 C.r.toNat
  ref2 : WordAt d C.r 8 C.cv.toNat
  vec : WordAt d C.cv 8 C.vp.toNat
  buf : WordAt d (C.vp + 8#64) 8 C.sp.toNat
  len : WordAt d (C.vp + 16#64) 8 C.K
  seg : ∀ k < C.K, WordAt d (C.sp + BitVec.ofNat 64 (8 * k)) 8 (C.seg k).toNat
  view : WordAt d (C.e + 8#64) 8 C.v.toNat
  tot : WordAt d C.v 8 C.tot.toNat
  width : WordAt d (C.v + 8#64) 8 4096
  count : WordAt d (C.v + 16#64) 8 C.P

/-- The 8-byte words the count pass's trampoline reads. -/
def CountsLayout.words (C : CountsLayout) (a : BitVec 64) : Prop :=
  a = C.data ∨ a = C.e ∨ a = C.r ∨ a = C.cv ∨ a = C.vp + 8#64 ∨ a = C.vp + 16#64 ∨
    (∃ k < C.K, a = C.sp + BitVec.ofNat 64 (8 * k)) ∨ a = C.e + 8#64 ∨ a = C.v ∨
    a = C.v + 8#64 ∨ a = C.v + 16#64

/-- What the count pass's trampoline reads besides the counts: its words. -/
def CountsLayout.Reads (C : CountsLayout) (p : BitVec 64) : Prop :=
  ∃ a, C.words a ∧ InRange a 8 p

/-- The fixups' job: `⌈L / w⌉` tasks. -/
def finishFixupsJob [Kraken.Labels] (data vt : BitVec 64) (w L : Nat) : Job :=
  ⟨data, vt, (L + w - 1) / w, Kraken.label! finishFixupsTrampoline⟩

/-- The count pass's job: `⌈P / 4096⌉` tasks. -/
def finishCountsJob [Kraken.Labels] (data vt : BitVec 64) (P : Nat) : Job :=
  ⟨data, vt, (P + 4096 - 1) / 4096, Kraken.label! finishCountsTrampoline⟩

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

/-- Each segment's words in `d'` as it alone leaves them from `d`, every other byte as in `d`,
outside `G`. -/
def FixupsBytes (fx : Nat → List (BitVec 64 × Nat)) (L : Nat) (G : BitVec 64 → Prop)
    (d d' : DataMem) : Prop :=
  ∀ p, ¬ G p →
    (∀ k < L, segReg fx k p → d'.get? p = (segFix fx k d).get? p) ∧
    ((∀ k < L, ¬ segReg fx k p) → d'.get? p = d.get? p)

/-- Memory after the fixups: each segment's words as it alone leaves them, outside the scratch
stack, the counter and the memory the runtime may change (`DrainFrame`); the callee-saved registers
are kept. -/
def FinishFixupsPost (fx : Nat → List (BitVec 64 × Nat)) (L S : Nat) (σ : RtState) (T : Nat)
    (lines : Nat → BitVec 64 × Nat) (m m' : MachineData) : Prop :=
  FixupsBytes fx L (DrainFrame S σ T lines m) m.dmem m'.dmem ∧ SavedOff (RtMem σ T lines m.dmem) m m' ∧ m'.df = false

/-- Memory that is the tasks in order outside `G` holds the segments' words there. -/
theorem fixupsBytes_of_tasksRun {w L : Nat} (hw : 0 < w) {fx : Nat → List (BitVec 64 × Nat)}
    {cell : BitVec 64} (hf : FixupsApart fx L cell) {G : BitVec 64 → Prop} {d d' : DataMem}
    (h : ∀ p, ¬ G p → d'.get? p = (tasksRun (fixupsTask fx w L) ((L + w - 1) / w) d).get? p) :
    FixupsBytes fx L G d d' := by
  intro p hp
  rw [h p hp, fixupsTask]
  obtain ⟨h1, h2⟩ := (segs_taskRegions hf).rangeTasks_get? (chunks_disjoint w L)
    ((L + w - 1) / w) d p
  refine ⟨fun k hk hr ↦ ?_, fun hn ↦ h2 fun t _ e _ _ he ↦ hn e he⟩
  obtain ⟨t, htn, ht1, ht2⟩ := (chunks_covered hw k).mpr hk
  exact h1 t htn k ht1 ht2 hk hr

/-- **`finish`'s fixups**: under the pool's contract for race-free jobs and the trampoline's
contract (from the job's invariant `Inv`, which reads no segment's words, and a stack apart from the
job's bytes `J`), `drain`, entered with the job published, the counter at `0`, the invariant
holding, the runtime's state and the workers' scratches in place, the job's bytes and its stack off
them (`OffRt`), and its stack apart from `J`, leaves each segment's words as its fixups leave them
(`FinishFixupsPost`). `finishFixups_site_env` instantiates the invariant. -/
theorem finishFixups_site [Host] {rt : Runtime} {S off : Nat} {cell : BitVec 64}
    {σ : RtState} {tbs : Nat → BitVec 64}
    {lines : Nat → BitVec 64 × Nat}
    {T w0 w L : Nat} (hw : 0 < w) {data vt : BitVec 64} {fx : Nat → List (BitVec 64 × Nat)}
    (hf : FixupsApart fx L cell) {Inv : DataMem → Prop} {J : BitVec 64 → Prop}
    (hinv : InvFrame Inv (fixupsW fx w L))
    (hjob : JobSpec rt S T tbs off (finishFixupsJob data vt w L) cell Inv J
      (fun _ _ ↦ True) (regionsEff (fixupsTask fx w L) ((L + w - 1) / w)) Eq (fun _ ↦ []))
    (hcg : CellsGot T tbs off)
    (hd : DrainReturnAt rt S cell off T (finishFixupsJob data vt w L) 0 w0 σ tbs lines) :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre S T (finishFixupsJob data vt w L) cell 0 w0 m ∧ Inv m.dmem ∧
        RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
        (∀ p, J p ∨ scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p) ∧
        ∀ p, scratchRet m (S + drainFrame) p → ¬ J p)
      (FinishFixupsPost fx L S σ T lines) := by
  have ht := (segs_taskRegions hf).ranges (chunks_disjoint w L) ((L + w - 1) / w)
  intro m hP
  refine (regions_site rfl ht hinv hjob hcg hd m hP).mono ?_
  refine fun _ hpo ↦ hpo.imp_left ?_
  rintro ⟨hpc, hsp, hpost, hsv⟩
  exact ⟨hpc, hsp, fixupsBytes_of_tasksRun hw hf hpost, hsv⟩

/-- **The fixups' inline path**: with fewer than two tasks or threads, `for_each_mut` runs the
closure in the dispatcher; where that run meets the closure's contract on all the tasks, it leaves
the segments' words as the dispatch does, outside the scratch stack and the memory the runtime may
change. -/
theorem finishFixups_inline {S w L ww : Nat} (hw : 0 < w) {fx : Nat → List (BitVec 64 × Nat)}
    {cell : BitVec 64} (hf : FixupsApart fx L cell) {σ σ' : RtState} {T : Nat}
    {lines lines' : Nat → BitVec 64 × Nat} {m m' : MachineData}
    (h : ClaimPost S (regionsEff (fixupsTask fx w L) ((L + w - 1) / w)) Eq σ σ' T lines lines'
      ⟨0, (L + w - 1) / w, ww⟩ m m') :
    FixupsBytes fx L (RtFrame S σ σ' T lines lines' m) m.dmem m'.dmem ∧
      SavedOff (RtMem σ T lines m.dmem) m m' ∧ m'.df = false := by
  obtain ⟨⟨d, rfl, hso⟩, hsv, hdf, -⟩ := h
  exact ⟨fixupsBytes_of_tasksRun hw hf fun p hp ↦ by rw [hso p hp, regionsEff_whole], hsv, hdf⟩

/-- Segment `k`'s output: `584·k` past the outputs' base. -/
def FixupsLayout.out (F : FixupsLayout) (k : Nat) : BitVec 64 := F.base + BitVec.ofNat 64 (584 * k)

/-- The fixups' bytes, which the trampoline's stack must not hold: what it reads and the segments'
words. -/
def FixupsLayout.J [Kraken.Labels] (fx : Nat → List (BitVec 64 × Nat)) (F : FixupsLayout)
    (p : BitVec 64) : Prop :=
  F.Reads p ∨ ∃ k < F.L, segReg fx k p

/-- The fixups' bytes but the jump table's: the chain's words, the outputs, `segBytes` and the
segments' words. None is the last address (`FixupsInv.low`); the table, one object of 24 bytes, only does
not wrap around. -/
def FixupsLayout.Low (fx : Nat → List (BitVec 64 × Nat)) (F : FixupsLayout) (p : BitVec 64) : Prop :=
  (∃ a, (a = F.data ∨ a = F.e + 8#64 ∨ a = F.v ∨ a = F.v + 8#64 ∨ a = F.v + 16#64) ∧
    InRange a 8 p) ∨ InRange F.base (584 * F.L) p ∨ F.segBytes p ∨ ∃ k < F.L, segReg fx k p

/-- The fixups' invariant: the environment in place; each segment's output holding a segment's
fixups and overlay of which `fx k` is each fixup's count's address and delta (`SegFixupsAt`), the
bytes the trampoline reads for it among `F.segBytes`; the segments' words mapped and apart from what
the trampoline reads; the outputs mapped and ending below `2 ^ 64`; the jump table in place, not wrapping
around; no other byte of the job (`F.Low`) the last address `2 ^ 64 - 1`, so that none of its words wraps
around. -/
structure FixupsInv [Kraken.Labels] (fx : Nat → List (BitVec 64 × Nat)) (F : FixupsLayout)
    (d : DataMem) : Prop where
  env : FinishFixupsEnvAt F d
  segs : ∀ k < F.L, ∃ s fp ctrl t cp nch addr,
    SegFixupsAt d (F.out k) s fp ctrl t cp nch addr (fx k) ∧
      ∀ p, SegFixupsReads (F.out k) fp ctrl s.fixups.size t.mask cp nch p → F.segBytes p
  mapped : ∀ k < F.L, ∀ x ∈ fx k, Mapped d x.1 4
  apart : ∀ p, F.Reads p → ∀ k < F.L, ¬ segReg fx k p
  outs : Mapped d F.base (584 * F.L)
  outLow : F.base.toNat + 584 * F.L < 2 ^ 64
  jt : ∀ i < 6, JTEntryAt d i
  jtNw : NoWrap (addrOf fixupsJT) 24
  low : ∀ p, F.Low fx p → p.toNat + 1 < 2 ^ 64

theorem reads8 {R : BitVec 64 → Prop} {a : BitVec 64} (hR : ∀ i < 8, R (a + BitVec.ofNat 64 i))
    {d d' : DataMem} {v : Nat} (hag : ∀ p, R p → d'.get? p = d.get? p) (h : WordAt d a 8 v) :
    WordAt d' a 8 v :=
  h.of_agree fun i hi ↦ hag _ (hR i hi)

/-- The fixups' invariant survives a change of memory that keeps what the trampoline reads and keeps
mapped memory mapped. -/
theorem FixupsInv.of_reads [Kraken.Labels] {fx : Nat → List (BitVec 64 × Nat)} {F : FixupsLayout}
    {d d' : DataMem} (h : FixupsInv fx F d) (hk : Kept d d')
    (hag : ∀ p, F.Reads p → d'.get? p = d.get? p) : FixupsInv fx F d' := by
  have hw : ∀ {a v}, (a = F.data ∨ a = F.e + 8#64 ∨ a = F.v ∨ a = F.v + 8#64 ∨
      a = F.v + 16#64) → WordAt d a 8 v → WordAt d' a 8 v := fun ha ↦
    reads8 (fun i hi ↦ .inl ⟨_, ha, inRange_add_ofNat _ hi (by decide)⟩) hag
  exact ⟨⟨hw (.inl rfl) h.env.data, hw (.inr (.inl rfl)) h.env.view,
    hw (.inr (.inr (.inl rfl))) h.env.base, hw (.inr (.inr (.inr (.inl rfl)))) h.env.width,
    hw (.inr (.inr (.inr (.inr rfl)))) h.env.len⟩,
    fun k hk' ↦ by
      obtain ⟨s, fp, ctrl, t, cp, nch, addr, hs, hr⟩ := h.segs k hk'
      exact ⟨s, fp, ctrl, t, cp, nch, addr, hs.of_agree fun p hp ↦ hag p (.inr (.inr (.inl (hr p hp)))), hr⟩,
    fun k hk' x hx i hi ↦ hk _ (h.mapped k hk' x hx i hi), h.apart,
    fun i hi ↦ hk _ (h.outs i hi), h.outLow,
    fun i hi ↦ by
      obtain ⟨v, hv, he⟩ := h.jt i hi
      refine ⟨v, hv.of_agree fun j hj ↦ hag _ (.inr (.inr (.inr ?_))), he⟩
      rw [add_ofNat_ofNat _ rfl]
      exact inRange_add_ofNat _ (by omega) (by decide), h.jtNw, h.low⟩

/-- **The fixups' invariant reads no segment's word.** -/
theorem fixupsInv_frame [Kraken.Labels] (fx : Nat → List (BitVec 64 × Nat)) (F : FixupsLayout) :
    InvFrame (FixupsInv fx F) (fixupsW fx F.w F.L) := by
  refine invFrame_of_apart (U := F.Reads) (fun d d' h hk hag ↦ h.of_reads hk hag)
    (fun d h t _ p hp ↦ ?_)
  rintro ⟨e, -, -, he, hr⟩
  exact h.apart p hp e he hr

/-- **`finish`'s fixups, from their environment**: `finishFixups_site` with the job's invariant
`FixupsInv` and the job's bytes `FixupsLayout.J`. -/
theorem finishFixups_site_env [Host] {rt : Runtime} {S off : Nat} {cell : BitVec 64}
    {σ : RtState} {tbs : Nat → BitVec 64}
    {lines : Nat → BitVec 64 × Nat}
    {T w0 : Nat} {F : FixupsLayout} (hw : 0 < F.w) {vt : BitVec 64}
    {fx : Nat → List (BitVec 64 × Nat)} (hf : FixupsApart fx F.L cell)
    (hjob : JobSpec rt S T tbs off (finishFixupsJob F.data vt F.w F.L) cell (FixupsInv fx F) (F.J fx)
      (fun _ _ ↦ True) (regionsEff (fixupsTask fx F.w F.L) ((F.L + F.w - 1) / F.w)) Eq
      (fun _ ↦ []))
    (hcg : CellsGot T tbs off)
    (hd : DrainReturnAt rt S cell off T (finishFixupsJob F.data vt F.w F.L) 0 w0 σ tbs lines) :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre S T (finishFixupsJob F.data vt F.w F.L) cell 0 w0 m ∧
        FixupsInv fx F m.dmem ∧ RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
        (∀ p, F.J fx p ∨ scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p) ∧
        ∀ p, scratchRet m (S + drainFrame) p → ¬ F.J fx p)
      (FinishFixupsPost fx F.L S σ T lines) :=
  finishFixups_site hw hf (fixupsInv_frame fx F) hjob hcg hd

/-- **The fixups are the model's**: a segment's word after the dispatch is its value after the
model of `finish`'s fixups (`finishFixups_deterministic`) on any tiling of the chunks, in any
order that keeps each worker's claims in order, each segment's state the memory and its fix its
fixups. -/
theorem finishFixups_site_model {fx : Nat → List (BitVec 64 × Nat)} {w L S T : Nat} (hw : 0 < w)
    {σ : RtState} {lines : Nat → BitVec 64 × Nat} {m m' : MachineData}
    (h : FinishFixupsPost fx L S σ T lines m m') {cs π : List Claim}
    (ht : Tiles T 0 ((L + w - 1) / w) cs) (hr : Reorder cs π) {k : Nat} (hk : k < L)
    {p : BitVec 64} (hp : segReg fx k p) (hf : ¬ DrainFrame S σ T lines m p) :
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
def countSlotVals (tot : BitVec 64) (seg : Nat → BitVec 64) (K j : Nat) (d : DataMem) :
    Nat × List Nat :=
  (wordOf d (countAddr tot seg j 0) 4, (List.range K).map fun k ↦ wordOf d (countAddr tot seg j (k + 1)) 4)

/-- Pc `j`'s counts made serial: the total, then each segment's count the total before it. -/
def slotNew (tot : BitVec 64) (seg : Nat → BitVec 64) (K j : Nat) (d : DataMem) : List Nat :=
  let r := scanCounts (countSlotVals tot seg K j d).1 (countSlotVals tot seg K j d).2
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
      simp only [slotNew, countSlotVals, hw 0 (by omega), hl]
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

/-- Each pc's words in `d'` the serial counts of the values they held in `d`, every other byte as
in `d`, outside `G`. -/
def CountsBytes (tot : BitVec 64) (seg : Nat → BitVec 64) (K P : Nat) (G : BitVec 64 → Prop)
    (d d' : DataMem) : Prop :=
  ∀ p, ¬ G p →
    (∀ j < P, ∀ q < K + 1, InRange (countAddr tot seg j q) 4 p →
      d'.get? p = some (u32Byte ((slotNew tot seg K j d).getD q 0) (p - countAddr tot seg j q).toNat)) ∧
    ((∀ j < P, ¬ slotReg tot seg K j p) → d'.get? p = d.get? p)

/-- Memory after the count pass: each pc's counts serial, outside `DrainFrame`;
the callee-saved registers are kept. -/
def FinishCountsPost (tot : BitVec 64) (seg : Nat → BitVec 64) (K P S : Nat) (σ : RtState)
    (T : Nat) (lines : Nat → BitVec 64 × Nat) (m m' : MachineData) : Prop :=
  CountsBytes tot seg K P (DrainFrame S σ T lines m) m.dmem m'.dmem ∧ SavedOff (RtMem σ T lines m.dmem) m m' ∧ m'.df = false

/-- Memory that is the tasks in order outside `G` holds the serial counts there. -/
theorem countsBytes_of_tasksRun {tot : BitVec 64} {seg : Nat → BitVec 64} {K P : Nat}
    {cell : BitVec 64} (hc : CountsApart tot seg K P cell) {G : BitVec 64 → Prop} {d d' : DataMem}
    (h : ∀ p, ¬ G p →
      d'.get? p = (tasksRun (countsTask tot seg K P) ((P + 4096 - 1) / 4096) d).get? p) :
    CountsBytes tot seg K P G d d' := by
  intro p hp
  rw [h p hp, countsTask]
  obtain ⟨h1, h2⟩ := (slots_taskRegions hc).rangeTasks_get? (chunks_disjoint 4096 P)
    ((P + 4096 - 1) / 4096) d p
  refine ⟨fun j hj q hq hr ↦ ?_, fun hn ↦ h2 fun t _ e _ _ he ↦ hn e he⟩
  obtain ⟨t, htn, ht1, ht2⟩ := (chunks_covered (w := 4096) (by decide) j).mpr hj
  rw [h1 t htn j ht1 ht2 hj ⟨q, Nat.zero_le _, by omega, hq, hr⟩, get?_slotScan hc hj _ hq hr]

/-- **`finish`'s count pass**: under the pool's contract for race-free jobs and the trampoline's
contract (from the job's invariant `Inv`, which reads no count, and a stack apart from the job's
bytes `J`), `drain`, entered with the job published, the counter at `0`, the invariant holding, the
runtime's state and the workers' scratches in place, the job's bytes and its stack off them
(`OffRt`), and its stack apart from `J`, makes every pc's counts serial (`FinishCountsPost`).
`finishCounts_site_env` instantiates the invariant. -/
theorem finishCounts_site [Host] {rt : Runtime} {S off : Nat} {cell : BitVec 64}
    {σ : RtState} {tbs : Nat → BitVec 64}
    {lines : Nat → BitVec 64 × Nat}
    {T w0 K P : Nat} {data vt tot : BitVec 64} {seg : Nat → BitVec 64}
    (hc : CountsApart tot seg K P cell) {Inv : DataMem → Prop} {J : BitVec 64 → Prop}
    (hinv : InvFrame Inv (countsW tot seg K P))
    (hjob : JobSpec rt S T tbs off (finishCountsJob data vt P) cell Inv J
      (fun _ _ ↦ True) (regionsEff (countsTask tot seg K P) ((P + 4096 - 1) / 4096)) Eq
      (fun _ ↦ []))
    (hcg : CellsGot T tbs off)
    (hd : DrainReturnAt rt S cell off T (finishCountsJob data vt P) 0 w0 σ tbs lines) :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre S T (finishCountsJob data vt P) cell 0 w0 m ∧ Inv m.dmem ∧
        RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
        (∀ p, J p ∨ scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p) ∧
        ∀ p, scratchRet m (S + drainFrame) p → ¬ J p)
      (FinishCountsPost tot seg K P S σ T lines) := by
  have ht := (slots_taskRegions hc).ranges (chunks_disjoint 4096 P) ((P + 4096 - 1) / 4096)
  intro m hP
  refine (regions_site rfl ht hinv hjob hcg hd m hP).mono ?_
  refine fun _ hpo ↦ hpo.imp_left ?_
  rintro ⟨hpc, hsp, hpost, hsv⟩
  exact ⟨hpc, hsp, countsBytes_of_tasksRun hc hpost, hsv⟩

/-- **The count pass's inline path**: with fewer than two tasks or threads, `chunks_mut` runs the
closure in the dispatcher; where that run meets the closure's contract on all the tasks, it makes
the counts serial as the dispatch does, outside the scratch stack and the memory the runtime may
change. -/
theorem finishCounts_inline {S K P ww : Nat} {tot : BitVec 64} {seg : Nat → BitVec 64}
    {cell : BitVec 64} (hc : CountsApart tot seg K P cell) {σ σ' : RtState} {T : Nat}
    {lines lines' : Nat → BitVec 64 × Nat} {m m' : MachineData}
    (h : ClaimPost S (regionsEff (countsTask tot seg K P) ((P + 4096 - 1) / 4096)) Eq σ σ' T
      lines lines' ⟨0, (P + 4096 - 1) / 4096, ww⟩ m m') :
    CountsBytes tot seg K P (RtFrame S σ σ' T lines lines' m) m.dmem m'.dmem ∧
      SavedOff (RtMem σ T lines m.dmem) m m' ∧ m'.df = false := by
  obtain ⟨⟨d, rfl, hso⟩, hsv, hdf, -⟩ := h
  exact ⟨countsBytes_of_tasksRun hc fun p hp ↦ by rw [hso p hp, regionsEff_whole], hsv, hdf⟩

/-- The count pass's invariant: the environment in place; the counts mapped and apart from the
words the trampoline reads. -/
structure CountsInv (C : CountsLayout) (d : DataMem) : Prop where
  env : FinishCountsEnvAt C d
  mapped : ∀ j < C.P, ∀ q < C.K + 1, Mapped d (countAddr C.tot C.seg j q) 4
  apart : ∀ p, C.Reads p → ∀ j < C.P, ¬ slotReg C.tot C.seg C.K j p

/-- The count pass's words do not wrap around: the environment's word at `data`, the closure's two
words at `e`, the references at `r` and `cv`, the `Vec`'s buffer and length, the view's three
words, the segments' arrays' addresses, the run's counts and each count. -/
structure CountsNoWrap (C : CountsLayout) : Prop where
  data : C.data.toNat + 8 ≤ 2 ^ 64
  e : C.e.toNat + 16 ≤ 2 ^ 64
  r : C.r.toNat + 8 ≤ 2 ^ 64
  cv : C.cv.toNat + 8 ≤ 2 ^ 64
  vec : (C.vp + 8#64).toNat + 16 ≤ 2 ^ 64
  view : C.v.toNat + 24 ≤ 2 ^ 64
  sp : C.sp.toNat + 8 * C.K < 2 ^ 64
  tot : C.tot.toNat + 4 * C.P < 2 ^ 64
  count : ∀ j < C.P, ∀ q < C.K + 1, (countAddr C.tot C.seg j q).toNat + 4 ≤ 2 ^ 64

/-- The count pass's bytes, which the trampoline's stack must not hold: its words and the
counts. -/
def CountsLayout.J (C : CountsLayout) (p : BitVec 64) : Prop :=
  C.Reads p ∨ ∃ j < C.P, slotReg C.tot C.seg C.K j p

/-- The count pass's invariant survives a change of memory that keeps what the trampoline reads
and keeps mapped memory mapped. -/
theorem CountsInv.of_reads {C : CountsLayout} {d d' : DataMem} (h : CountsInv C d) (hk : Kept d d')
    (hag : ∀ p, C.Reads p → d'.get? p = d.get? p) : CountsInv C d' := by
  have hw : ∀ {a v}, C.words a → WordAt d a 8 v → WordAt d' a 8 v := fun ha ↦
    reads8 (fun i hi ↦ ⟨_, ha, inRange_add_ofNat _ hi (by decide)⟩) hag
  exact ⟨⟨hw (.inl rfl) h.env.data, hw (.inr (.inl rfl)) h.env.ref,
    hw (.inr (.inr (.inl rfl))) h.env.ref2, hw (.inr (.inr (.inr (.inl rfl)))) h.env.vec,
    hw (.inr (.inr (.inr (.inr (.inl rfl))))) h.env.buf,
    hw (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) h.env.len,
    fun k hk ↦ hw (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨k, hk, rfl⟩))))))) (h.env.seg k hk),
    hw (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) h.env.view,
    hw (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) h.env.tot,
    hw (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) h.env.width,
    hw (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))) h.env.count⟩,
    fun j hj q hq i hi ↦ hk _ (h.mapped j hj q hq i hi), h.apart⟩

/-- **The count pass's invariant reads no count.** -/
theorem countsInv_frame (C : CountsLayout) :
    InvFrame (CountsInv C) (countsW C.tot C.seg C.K C.P) := by
  refine invFrame_of_apart (U := C.Reads) (fun d d' h hk hag ↦ h.of_reads hk hag)
    (fun d h t _ p hp ↦ ?_)
  rintro ⟨e, -, -, he, hr⟩
  exact h.apart p hp e he hr

/-- **`finish`'s count pass, from its environment**: `finishCounts_site` with the job's invariant
`CountsInv` and the job's bytes `CountsLayout.J`. -/
theorem finishCounts_site_env [Host] {rt : Runtime} {S off : Nat} {cell : BitVec 64}
    {σ : RtState} {tbs : Nat → BitVec 64}
    {lines : Nat → BitVec 64 × Nat}
    {T w0 : Nat} {vt : BitVec 64} {C : CountsLayout} (hc : CountsApart C.tot C.seg C.K C.P cell)
    (hjob : JobSpec rt S T tbs off (finishCountsJob C.data vt C.P) cell (CountsInv C) C.J
      (fun _ _ ↦ True) (regionsEff (countsTask C.tot C.seg C.K C.P) ((C.P + 4096 - 1) / 4096)) Eq
      (fun _ ↦ []))
    (hcg : CellsGot T tbs off)
    (hd : DrainReturnAt rt S cell off T (finishCountsJob C.data vt C.P) 0 w0 σ tbs lines) :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre S T (finishCountsJob C.data vt C.P) cell 0 w0 m ∧ CountsInv C m.dmem ∧
        RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
        (∀ p, C.J p ∨ scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p) ∧
        ∀ p, scratchRet m (S + drainFrame) p → ¬ C.J p)
      (FinishCountsPost C.tot C.seg C.K C.P S σ T lines) :=
  finishCounts_site hc (countsInv_frame C) hjob hcg hd

/-- **A count after the pass**: word `q` of pc `j` holds its serial value modulo `2^32`, where its
bytes are outside the scratch stack and the counter. -/
theorem FinishCountsPost.word {tot : BitVec 64} {seg : Nat → BitVec 64} {K P S T : Nat}
    {σ : RtState} {lines : Nat → BitVec 64 × Nat} {m m' : MachineData}
    (h : FinishCountsPost tot seg K P S σ T lines m m') {j q : Nat} (hj : j < P)
    (hq : q < K + 1)
    (hf : ∀ i < 4, ¬ DrainFrame S σ T lines m (countAddr tot seg j q + BitVec.ofNat 64 i)) :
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
    {σ : RtState} {lines : Nat → BitVec 64 × Nat} {m m' : MachineData}
    (h : FinishCountsPost tot seg K P S σ T lines m m') {cs π : List Claim}
    (ht : Tiles T 0 ((P + 4096 - 1) / 4096) cs) (hr : Reorder cs π) {j q : Nat} (hj : j < P)
    (hq : q < K + 1)
    (hf : ∀ i < 4, ¬ DrainFrame S σ T lines m (countAddr tot seg j q + BitVec.ofNat 64 i)) :
    let r := runClaims (loopEff (mapRange (chunkLo 4096) (chunkHi 4096 P)
      (fun _ x ↦ scanCounts x.1 x.2))) π (fun j ↦ countSlotVals tot seg K j m.dmem) j
    WordAt m'.dmem (countAddr tot seg j q) 4 ((r.1 :: r.2).getD q 0 % 2 ^ 32) := by
  intro r
  have hr' : r = scanCounts (countSlotVals tot seg K j m.dmem).1 (countSlotVals tot seg K j m.dmem).2 := by
    simp only [r, finishCounts_deterministic ht hr, ite_eq_left hj]
  rw [hr']
  exact h.word hj hq hf

end

end ProverAsm.Runtime
