module

public import ProverAsm.Runtime.Bytes
public import ProverAsm.Runtime.Footprint
public import ProverAsm.Runtime.GPowersSite

/-!
# The Keccak GKR witness's block dispatches on the machine

`witness::run` and `Witness::from_committed` (`crates/prover/keccak_gkr/src/witness.rs`) run
`parallel::for_each` over the blocks. Task `g` writes, through raw pointers (`SendPtr`), its own
bytes of shared buffers:

- `run` writes block `g`'s instances of every committed slot, `512` words per slot at word
  `slot·n + 512·g` of the column, and, with an extent, block `g` of every round, `12800` words at
  word `(round·written + g)·12800` of the extent;
- `from_committed` writes block `g` of every round of its extent.

Both trampolines allocate per task (`calloc` for the block's state and its `u`, and in
`from_committed` the block's inputs) and free what they allocate before the task ends.

The generic part says what such a dispatch does, as the pool's contract sees it:

- `blocksEff`: a claim's effect. With `x := decode d`, the inputs that the claim reads from
  memory, each task `g` of the claim writes byte `p` of its ranges `rg g` as `val x p`. `decode`
  reads only the bytes `Rd` (`hdec`), which no task writes;
- the claims are confined to their tasks' ranges (`blocks_confined`). Concurrent claims do not
  race, because different tasks' ranges are disjoint and none meets `Rd` (`blocks_raceFree`). So
  the claims commute (`blocks_commute`);
- the trampoline's allocations are stated up to a scratch region `H` of the heap: `sameOff H`
  relates memories that agree outside `H` (`blocks_upToBlocks`), and the claims' blocks are there;
- `blocks_site`: under `DrainSpecRaceFree` and the trampoline's contract (`JobSpec`, left as a
  hypothesis), from the job's invariant `Inv` (which reads no byte a claim writes), `drain` leaves
  every byte `p` outside the scratch stack, the counter and `H` as `val (decode m) p` if a task
  writes it, else as it was;
- `SiteInv`: the job's invariant, the words the trampoline reads (`runWords`,
  `fromCommittedWords`: the environment's chain, as the trampolines read it) and the regions it
  reads and writes mapped, the words outside the buffers (`siteInv_frame`).

`run_site` and `fromCommitted_site` instantiate it with the trampolines, their vtables (objects
of the pinned assembly) and the byte ranges of the model's footprints (`ProverAsm.Model.KeccakGkr.
Witness`'s `colFoot` and `extFoot`): `strideRanges`, with different blocks' ranges disjoint
(`strideRanges_disjoint`).
-/

namespace ProverAsm.Runtime

open NativeRustcX64
open Classical

@[expose] public section

/-! ## Ranges of bytes -/

/-- `p` lies in one of the byte ranges `l`, each an address and a length. -/
def InRanges (l : List (BitVec 64 × Nat)) (p : BitVec 64) : Prop := ∃ r ∈ l, InRange r.1 r.2 p

/-- Write byte `p` of every range of `l` as `v p`. -/
def writeRanges (v : BitVec 64 → UInt8) (l : List (BitVec 64 × Nat)) (d : DataMem) : DataMem :=
  l.foldl (fun d r ↦ writeBytes d r.1 (fun i ↦ v (r.1 + BitVec.ofNat 64 i)) r.2) d

theorem get?_writeRanges (v : BitVec 64 → UInt8) :
    ∀ (l : List (BitVec 64 × Nat)), (∀ r ∈ l, r.2 ≤ 2 ^ 64) → ∀ (d : DataMem) (p : BitVec 64),
      (writeRanges v l d).get? p = if InRanges l p then some (v p) else d.get? p
  | [], _, d, p => by simp [writeRanges, InRanges]
  | r :: l, hl, d, p => by
    have hl' : ∀ r ∈ l, r.2 ≤ 2 ^ 64 := fun r' h ↦ hl r' (List.mem_cons_of_mem _ h)
    have h1 : writeRanges v (r :: l) d =
        writeRanges v l (writeBytes d r.1 (fun i ↦ v (r.1 + BitVec.ofNat 64 i)) r.2) := rfl
    rw [h1, get?_writeRanges v l hl', get?_writeBytes _ _ _ _ _ (hl r List.mem_cons_self)]
    have hp : r.1 + BitVec.ofNat 64 (p - r.1).toNat = p := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
    by_cases ha : InRanges l p
    · rw [ite_eq_left ha, ite_eq_left ⟨_, List.mem_cons_of_mem _ ha.choose_spec.1,
        ha.choose_spec.2⟩]
    · rw [ite_eq_right ha]
      by_cases hr : (p - r.1).toNat < r.2
      · rw [ite_eq_left hr, hp, ite_eq_left ⟨r, List.mem_cons_self, hr⟩]
      · rw [ite_eq_right hr, ite_eq_right]
        rintro ⟨r', hr', h⟩
        rcases List.mem_cons.1 hr' with rfl | h'
        · exact hr h
        · exact ha ⟨r', h', h⟩

/-! ## A claim's effect -/

variable (rg : Nat → List (BitVec 64 × Nat)) {I : Type} (decode : DataMem → I)
  (val : I → BitVec 64 → UInt8)

/-- The tasks `l`, in order, each writing its ranges with the values of `x`. -/
def blocksLoop (x : I) (l : List Nat) (d : DataMem) : DataMem :=
  l.foldl (fun d g ↦ writeRanges (val x) (rg g) d) d

/-- **A claim's effect**: its tasks in order, each writing byte `p` of its ranges as `val x p`, `x`
the inputs that `decode` reads from the memory the claim starts from. -/
def blocksEff (c : Claim) (d : DataMem) : DataMem :=
  blocksLoop rg val (decode d) (List.range' c.start (c.stop - c.start)) d

/-- Byte `p` lies in the ranges of one of the tasks `l`. -/
def InTasksOf (l : List Nat) (p : BitVec 64) : Prop := ∃ g ∈ l, InRanges (rg g) p

/-- The ranges are lengths of at most `2^64` bytes. -/
def RangesOk : Prop := ∀ g, ∀ r ∈ rg g, r.2 ≤ 2 ^ 64

variable {rg val decode}

theorem get?_blocksLoop (hok : RangesOk rg) (x : I) :
    ∀ (l : List Nat) (d : DataMem) (p : BitVec 64),
      (blocksLoop rg val x l d).get? p = if InTasksOf rg l p then some (val x p) else d.get? p
  | [], d, p => by simp [blocksLoop, InTasksOf]
  | g :: l, d, p => by
    have h1 : blocksLoop rg val x (g :: l) d = blocksLoop rg val x l (writeRanges (val x) (rg g) d) :=
      rfl
    rw [h1, get?_blocksLoop hok x l, get?_writeRanges _ _ (hok g)]
    by_cases ha : InTasksOf rg l p
    · rw [ite_eq_left ha, ite_eq_left (by
        obtain ⟨g', hg', h⟩ := ha
        exact ⟨g', List.mem_cons_of_mem _ hg', h⟩)]
    · rw [ite_eq_right ha]
      by_cases hg : InRanges (rg g) p
      · rw [ite_eq_left hg, ite_eq_left ⟨g, List.mem_cons_self, hg⟩]
      · rw [ite_eq_right hg, ite_eq_right]
        rintro ⟨g', hg', h⟩
        rcases List.mem_cons.1 hg' with rfl | h'
        · exact hg h
        · exact ha ⟨g', h', h⟩

/-- A claim's footprint: its tasks' ranges. -/
def blocksW (rg : Nat → List (BitVec 64 × Nat)) (c : Claim) (p : BitVec 64) : Prop :=
  InTasksOf rg (List.range' c.start (c.stop - c.start)) p

theorem get?_blocksEff (hok : RangesOk rg) (c : Claim) (d : DataMem) (p : BitVec 64) :
    (blocksEff rg decode val c d).get? p =
      if blocksW rg c p then some (val (decode d) p) else d.get? p :=
  get?_blocksLoop hok _ _ _ _

/-! ## Footprints -/

/-- What the site's hypotheses say of its ranges and inputs: the ranges are lengths of at most
`2^64` bytes; different tasks' ranges are disjoint; no task writes the bytes `Rd` that `decode`
reads; `decode` reads only `Rd`; and neither holds a byte of the thread-local word at `cell`. -/
structure BlocksOk (rg : Nat → List (BitVec 64 × Nat)) {I : Type} (decode : DataMem → I)
    (Rd : BitVec 64 → Prop) (cell : BitVec 64) : Prop where
  ok : RangesOk rg
  disjoint : ∀ g g' p, g ≠ g' → InRanges (rg g) p → ¬ InRanges (rg g') p
  apart : ∀ g p, InRanges (rg g) p → ¬ Rd p
  dec : ∀ d d', (∀ p, Rd p → d.get? p = d'.get? p) → decode d = decode d'
  cellW : ∀ g i, i < 8 → ¬ InRanges (rg g) (cell + BitVec.ofNat 64 i)
  cellR : ∀ i, i < 8 → ¬ Rd (cell + BitVec.ofNat 64 i)

variable {Rd : BitVec 64 → Prop} {cell : BitVec 64}

/-- A claim keeps what `decode` reads. -/
theorem decode_blocksEff (h : BlocksOk rg decode Rd cell) (c : Claim) (d : DataMem) :
    decode (blocksEff rg decode val c d) = decode d := by
  refine h.dec _ _ fun p hp ↦ ?_
  rw [get?_blocksEff h.ok, ite_eq_right]
  rintro ⟨g, -, hg⟩
  exact h.apart g p hg hp

/-- **The claims are confined to their tasks' ranges**, and read only the inputs `Rd`. -/
theorem blocks_confined (h : BlocksOk rg decode Rd cell) :
    Confined (blocksEff rg decode val) (blocksW rg) (fun _ ↦ Rd) cell := by
  refine ⟨fun c d p hp ↦ ?_, fun c d d' hdd p hp ↦ ?_, fun c i hi ↦ ⟨?_, h.cellR i hi⟩⟩
  · rw [get?_blocksEff h.ok, ite_eq_right hp]
  · rw [get?_blocksEff h.ok, get?_blocksEff h.ok, ite_eq_left hp, ite_eq_left hp,
      h.dec d d' fun q hq ↦ hdd q (.inl hq)]
  · rintro ⟨g, -, hg⟩
    exact h.cellW g i hi hg

/-- **Concurrent claims do not race**: their tasks' ranges are disjoint and meet no input. -/
theorem blocks_raceFree (h : BlocksOk rg decode Rd cell) :
    RaceFree (blocksW rg) (fun _ ↦ Rd) (fun _ ↦ False) := by
  rintro c c' hc p ⟨g, hg, hpg⟩ hp'
  rcases hp' with hr | ⟨g', hg', hpg'⟩
  · exact h.apart g p hpg hr
  · simp only [List.mem_range'_1] at hg hg'
    exact h.disjoint g g' p (by rcases hc.2 with h | h <;> omega) hpg hpg'

theorem blocks_commute (h : BlocksOk rg decode Rd cell) : Commute (blocksEff rg decode val) :=
  commute_of_raceFree (blocks_confined h) (blocks_raceFree h)

/-! ## The allocator's scratch -/

/-- Memories that agree outside `H`. -/
def sameOff (H : BitVec 64 → Prop) (d d' : DataMem) : Prop := ∀ p, ¬ H p → d.get? p = d'.get? p

/-- **The claims' allocations, up to the heap's scratch region `H`**: memories that agree outside
`H` are a renaming of the blocks there, when `decode` reads nothing of `H`. -/
theorem blocks_upToBlocks (h : BlocksOk rg decode Rd cell) {H : BitVec 64 → Prop}
    (hH : ∀ p, Rd p → ¬ H p) :
    UpToBlocks (blocksEff rg decode val) (sameOff H) (fun _ ↦ H) (fun _ ↦ False) where
  refl _ _ _ := rfl
  symm _ _ hs p hp := (hs p hp).symm
  trans _ _ _ h1 h2 p hp := (h1 p hp).trans (h2 p hp)
  congr c d d' hs p hp := by
    rw [get?_blocksEff h.ok, get?_blocksEff h.ok,
      h.dec d d' fun q hq ↦ hs q (hH q hq)]
    split
    · rfl
    · exact hs p hp
  agree _ _ hs p hp _ _ := hs p hp

theorem commuteUpTo_sameOff {eff : Claim → DataMem → DataMem} (H : BitVec 64 → Prop)
    (he : Commute eff) : CommuteUpTo (sameOff H) eff :=
  fun c c' hc d p _ ↦ by rw [he c c' hc d]

/-! ## The site -/

/-- The claims of a tiling from `0` to `n`, in order: the tasks `0` to `n`, with the inputs of the
memory they start from. -/
theorem runClaims_blocks (h : BlocksOk rg decode Rd cell) {T n : Nat} {cs : List Claim}
    (ht : Tiles T 0 n cs) (d : DataMem) :
    runClaims (blocksEff rg decode val) cs d = blocksLoop rg val (decode d) (List.range n) d := by
  have key : ∀ (c : Nat) (cs : List Claim), Tiles T c n cs → ∀ d,
      runClaims (blocksEff rg decode val) cs d =
        blocksLoop rg val (decode d) (List.range' c (n - c)) d := by
    intro c cs
    induction cs generalizing c with
    | nil =>
      intro ht d
      have : n - c = 0 := by have : n ≤ c := ht; omega
      simp [runClaims, this, blocksLoop]
    | cons k ks ih =>
      intro ht d
      obtain ⟨hs, hlt, hle, -, ht⟩ := ht
      rw [runClaims, ih _ ht, decode_blocksEff h, blocksEff]
      simp only [blocksLoop]
      rw [← List.foldl_append, hs]
      congr 1
      have := List.range'_append (s := c) (m := k.stop - c) (n := n - k.stop) (step := 1)
      rw [show c + 1 * (k.stop - c) = k.stop by omega,
        show k.stop - c + (n - k.stop) = n - c by omega] at this
      exact this
  rw [key 0 cs ht d, Nat.sub_zero, List.range_eq_range']

/-- After the dispatch: every byte outside `DrainFrame` (the scratch stack, the counter and the
memory the runtime may change) and the heap's scratch `H` is `val x p` where a task below `n` writes
it, else as it was; `x` the inputs at the start;
the callee-saved registers are kept. -/
def BlocksPost (rg : Nat → List (BitVec 64 × Nat)) {I : Type} (decode : DataMem → I)
    (val : I → BitVec 64 → UInt8) (n S : Nat) (H : BitVec 64 → Prop) (σ : RtState) (T : Nat)
    (lines : Nat → BitVec 64 × Nat) (m m' : MachineData) : Prop :=
  (∀ p, ¬ DrainFrame S σ T lines m p → ¬ H p → m'.dmem.get? p =
    if InTasksOf rg (List.range n) p then some (val (decode m.dmem) p) else m.dmem.get? p) ∧
    Saved m m' ∧ m'.df = false

/-- **A block dispatch on the machine**: under the pool's contract for race-free jobs and the
trampoline's contract (with the claims' effect `blocksEff`, up to the heap's scratch `H`), `drain`,
entered with the job of `n` tasks published, the counter at `0`, the job's invariant `Inv` (which
reads no byte a claim writes), the runtime's state and the workers' scratches in place, the job's
bytes and its stack off them (`OffRt`), and its stack apart from the job's bytes `J`, leaves the
tasks' bytes. -/
theorem blocks_site [Host] {rt : Runtime} {S off : Nat} (hd : DrainSpecRaceFree rt S cell off)
    {σ : RtState} {tbs : Nat → BitVec 64} {lines : Nat → BitVec 64 × Nat}
    (h : BlocksOk rg decode Rd cell)
    {H : BitVec 64 → Prop} (hH : ∀ p, Rd p → ¬ H p) {T w0 : Nat} {job : Job}
    {Inv : DataMem → Prop} {J : BitVec 64 → Prop} (hinv : InvFrame Inv (blocksW rg))
    (hinvS : InvSame (sameOff H) Inv)
    (hjob : JobSpec rt S T tbs off job cell Inv J (fun _ _ ↦ True) (blocksEff rg decode val) (sameOff H)
      (fun _ ↦ [])) :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre S T job cell 0 w0 m ∧ Inv m.dmem ∧
        RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
        (∀ p, J p ∨ scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p) ∧
        ∀ p, scratchRet m (S + drainFrame) p → ¬ J p)
      (BlocksPost rg decode val job.tasks S H σ T lines) := by
  have hu := blocks_upToBlocks (val := val) h hH
  have he := commuteUpTo_sameOff H (blocks_commute (val := val) h)
  intro m hP
  refine (hd T job 0 w0 _ _ _ _ _ _ _ _ _ _ _ σ tbs lines _ hu hjob (blocks_confined h) hinv (readyFrame_true _)
    hinvS (readySame_true _) (freeFrame_none _ _ _) (blocks_raceFree h) (fun _ h ↦ h.elim) he m
    ⟨hP.1, hP.2.1, allReady_true _ _ _ _, heapPre_nil, hP.2.2⟩).mono ?_
  refine fun _ hpo ↦ hpo.imp_left ?_
  rintro ⟨hpc, hsp, hpost⟩
  refine ⟨hpc, hsp, ?_⟩
  obtain ⟨⟨cs, d, ht, hs, hso⟩, hsv⟩ := hpost.inOrder hu he
  refine ⟨fun p hp hpH ↦ ?_, hsv⟩
  rw [hso p fun h ↦ hp (show DrainFrame S σ T lines m p from
      h.imp_right (·.imp_right (·.resolve_left id))), hs p hpH, runClaims_blocks h ht,
    get?_blocksLoop h.ok]

/-! ## Strided ranges -/

/-- The ranges of block `g` of a buffer of words at `base` laid out as `A` rows of `M = L·G`
words: `L` words at word `a·M + L·g` of every row `a`. Both of `run`'s footprints are such
(`colFoot`: rows the slots, `L = 512`; `extFoot`: rows the rounds, `L = 12800`). -/
def strideRanges (base : BitVec 64) (A M L g : Nat) : List (BitVec 64 × Nat) :=
  (List.range A).map fun a ↦ (base + BitVec.ofNat 64 (8 * (a * M + L * g)), 8 * L)

/-- Block `g`'s range of row `a` ends within the buffer. -/
theorem stride_le {A M L G a g : Nat} (hM : M = L * G) (ha : a < A) (hg : g < G) :
    a * M + L * g + L ≤ A * M := by
  have h1 : (a + 1) * M ≤ A * M := Nat.mul_le_mul_right _ ha
  have h2 : L * (g + 1) ≤ L * G := Nat.mul_le_mul_left _ hg
  rw [Nat.succ_mul] at h1
  rw [Nat.mul_succ, ← hM] at h2
  omega

theorem inRanges_stride {base : BitVec 64} {A M L G g : Nat} (hM : M = L * G) (hg : g < G)
    (hb : base.toNat + 8 * (A * M) ≤ 2 ^ 64) {p : BitVec 64} :
    InRanges (strideRanges base A M L g) p ↔
      ∃ a < A, ∃ k < 8 * L, (p - base).toNat = 8 * (a * M + L * g) + k := by
  simp only [InRanges, strideRanges, List.mem_map, List.mem_range, InRange]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, hin⟩
    refine ⟨a, ha, _, hin, ?_⟩
    have hle : 8 * (a * M + L * g) + 8 * L ≤ 8 * (A * M) := by
      have := stride_le hM ha hg; omega
    have h1 : (BitVec.ofNat 64 (8 * (a * M + L * g))).toNat = 8 * (a * M + L * g) := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    dsimp only at hin ⊢
    bv_omega
  · rintro ⟨a, ha, k, hk, he⟩
    refine ⟨_, ⟨a, ha, rfl⟩, ?_⟩
    have hle : 8 * (a * M + L * g) + 8 * L ≤ 8 * (A * M) := by
      have := stride_le hM ha hg; omega
    have h1 : (BitVec.ofNat 64 (8 * (a * M + L * g))).toNat = 8 * (a * M + L * g) := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    dsimp only
    bv_omega

/-- **Different blocks' strided ranges are disjoint.** -/
theorem strideRanges_disjoint {base : BitVec 64} {A M L G : Nat} (hM : M = L * G)
    (hb : base.toNat + 8 * (A * M) ≤ 2 ^ 64) {g g' : Nat} (hg : g < G) (hg' : g' < G)
    (hne : g ≠ g') {p : BitVec 64} (h1 : InRanges (strideRanges base A M L g) p)
    (h2 : InRanges (strideRanges base A M L g') p) : False := by
  obtain ⟨a, -, k, hk, he⟩ := (inRanges_stride hM hg hb).1 h1
  obtain ⟨a', -, k', hk', he'⟩ := (inRanges_stride hM hg' hb).1 h2
  -- the word index's block, `idx % M / L`
  have hL : 0 < L := by omega
  have key : ∀ a g k, g < G → k < 8 * L →
      (8 * (a * M + L * g) + k) / 8 % M / L = g := by
    intro a g k hg hk
    have : (8 * (a * M + L * g) + k) / 8 = a * M + (L * g + k / 8) := by omega
    have h2 : L * (g + 1) ≤ L * G := Nat.mul_le_mul_left _ hg
    rw [Nat.mul_succ, ← hM] at h2
    rw [this, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega), Nat.add_comm,
      Nat.add_mul_div_left _ _ hL, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have := key a g k hg hk
  rw [← he, he', key a' g' k' hg' hk'] at this
  exact hne this.symm

theorem strideRanges_ok (base : BitVec 64) (A M L g : Nat) (hL : 8 * L ≤ 2 ^ 64) :
    ∀ r ∈ strideRanges base A M L g, r.2 ≤ 2 ^ 64 := by
  simp only [strideRanges, List.mem_map, List.mem_range]
  rintro _ ⟨a, -, rfl⟩
  exact hL

/-- A strided range lies in the buffer's `8·A·M` bytes. -/
theorem inRange_of_stride {base : BitVec 64} {A M L G g : Nat} (hM : M = L * G) (hg : g < G)
    (hb : base.toNat + 8 * (A * M) ≤ 2 ^ 64) {p : BitVec 64}
    (h : InRanges (strideRanges base A M L g) p) : InRange base (8 * (A * M)) p := by
  obtain ⟨a, ha, k, hk, he⟩ := (inRanges_stride hM hg hb).1 h
  simp only [InRange, he]
  have := stride_le hM ha hg
  omega

/-- A word index of a strided buffer is in its block's range. -/
theorem inRanges_stride_of {base : BitVec 64} {A M L G : Nat} (hM : M = L * G) (hL : 0 < L)
    (hb : base.toNat + 8 * (A * M) ≤ 2 ^ 64) {p : BitVec 64} (hp : InRange base (8 * (A * M)) p) :
    InRanges (strideRanges base A M L ((p - base).toNat / 8 % M / L)) p ∧
      (p - base).toNat / 8 % M / L < G := by
  simp only [InRange] at hp
  generalize hx : (p - base).toNat = x at hp ⊢
  have hM0 : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · rw [h, Nat.mul_zero] at hp; omega
    · exact h
  have hG : x / 8 % M / L < G := by
    rw [Nat.div_lt_iff_lt_mul hL, Nat.mul_comm, ← hM]; exact Nat.mod_lt _ hM0
  refine ⟨(inRanges_stride hM hG hb).2 ⟨x / 8 / M, ?_, x - 8 * (x / 8 / M * M + L * (x / 8 % M / L)),
    ?_, ?_⟩, hG⟩
  · rw [Nat.div_lt_iff_lt_mul hM0]; omega
  · have h1 := Nat.div_add_mod (x / 8) M
    have h2 := Nat.div_add_mod (x / 8 % M) L
    have h3 := Nat.mod_lt (x / 8 % M) hL
    have h4 := Nat.div_add_mod x 8
    have h5 := Nat.mod_lt x (show 0 < 8 by decide)
    rw [Nat.mul_comm M] at h1
    omega
  · rw [hx]
    have h1 := Nat.div_add_mod (x / 8) M
    have h2 := Nat.div_add_mod (x / 8 % M) L
    have h4 := Nat.div_add_mod x 8
    rw [Nat.mul_comm M] at h1
    omega

/-! ## Buffers of blocks -/

/-- A buffer of words at `base`, `A` rows of `G` blocks of `L` words: block `g` writes its `L`
words of every row. -/
structure Buf where
  base : BitVec 64
  A : Nat
  L : Nat
  G : Nat

/-- Its bytes. -/
def Buf.size (b : Buf) : Nat := 8 * (b.A * (b.L * b.G))

/-- Block `g`'s ranges of the buffer, none past its blocks. -/
def Buf.ranges (b : Buf) (g : Nat) : List (BitVec 64 × Nat) :=
  if g < b.G then strideRanges b.base b.A (b.L * b.G) b.L g else []

/-- Block `g`'s ranges of every buffer. -/
def bufsRanges (bs : List Buf) (g : Nat) : List (BitVec 64 × Nat) := bs.flatMap (·.ranges g)

/-- The buffers do not wrap around, their blocks are nonempty and of at most `2^64` bytes, and
different buffers are apart. -/
structure BufsOk (bs : List Buf) : Prop where
  noWrap : ∀ b ∈ bs, b.base.toNat + b.size ≤ 2 ^ 64
  pos : ∀ b ∈ bs, 0 < b.L
  len : ∀ b ∈ bs, 8 * b.L ≤ 2 ^ 64
  apart : ∀ b ∈ bs, ∀ b' ∈ bs, b ≠ b' → ∀ p, InRange b.base b.size p → ¬ InRange b'.base b'.size p

theorem inRanges_bufs {bs : List Buf} {g : Nat} {p : BitVec 64} :
    InRanges (bufsRanges bs g) p ↔ ∃ b ∈ bs, InRanges (b.ranges g) p := by
  simp only [InRanges, bufsRanges, List.mem_flatMap]
  constructor
  · rintro ⟨r, ⟨b, hb, hr⟩, h⟩; exact ⟨b, hb, r, hr, h⟩
  · rintro ⟨b, hb, r, hr, h⟩; exact ⟨r, ⟨b, hb, hr⟩, h⟩

theorem Buf.inRange_of {b : Buf} (hw : b.base.toNat + b.size ≤ 2 ^ 64) {g : Nat} {p : BitVec 64}
    (h : InRanges (b.ranges g) p) : InRange b.base b.size p := by
  unfold Buf.ranges at h
  split at h
  · exact inRange_of_stride rfl (by assumption) hw h
  · obtain ⟨_, h, _⟩ := h; simp at h

/-- **Different blocks' ranges of the buffers are disjoint.** -/
theorem bufs_disjoint {bs : List Buf} (h : BufsOk bs) {g g' : Nat} (hne : g ≠ g') {p : BitVec 64}
    (h1 : InRanges (bufsRanges bs g) p) (h2 : InRanges (bufsRanges bs g') p) : False := by
  obtain ⟨b, hb, h1⟩ := inRanges_bufs.1 h1
  obtain ⟨b', hb', h2⟩ := inRanges_bufs.1 h2
  by_cases he : b = b'
  · subst he
    unfold Buf.ranges at h1 h2
    split at h1
    · split at h2
      · exact strideRanges_disjoint rfl (h.noWrap b hb) (by assumption) (by assumption) hne h1 h2
      · obtain ⟨_, h2, _⟩ := h2; simp at h2
    · obtain ⟨_, h1, _⟩ := h1; simp at h1
  · exact h.apart b hb b' hb' he p ((b.inRange_of (h.noWrap b hb)) h1)
      ((b'.inRange_of (h.noWrap b' hb')) h2)

/-- **Every byte of a buffer is one of its first `G` blocks'.** -/
theorem bufs_cover {bs : List Buf} (h : BufsOk bs) {n : Nat} (hn : ∀ b ∈ bs, b.G ≤ n)
    {p : BitVec 64} : InTasksOf (bufsRanges bs) (List.range n) p ↔ ∃ b ∈ bs, InRange b.base b.size p := by
  constructor
  · rintro ⟨g, -, hg⟩
    obtain ⟨b, hb, h1⟩ := inRanges_bufs.1 hg
    exact ⟨b, hb, b.inRange_of (h.noWrap b hb) h1⟩
  · rintro ⟨b, hb, hp⟩
    obtain ⟨h1, h2⟩ := inRanges_stride_of rfl (h.pos b hb) (h.noWrap b hb) hp
    refine ⟨_, List.mem_range.2 (Nat.lt_of_lt_of_le h2 (hn b hb)), inRanges_bufs.2 ⟨b, hb, ?_⟩⟩
    unfold Buf.ranges
    rw [ite_eq_left h2]
    exact h1

/-- The site's hypotheses from its buffers: the buffers are fine, the inputs `Rd` and the
thread-local word at `cell` lie outside them, and `decode` reads only `Rd`. -/
theorem blocksOk_bufs {bs : List Buf} (h : BufsOk bs) {I : Type} {decode : DataMem → I}
    {Rd : BitVec 64 → Prop} {cell : BitVec 64}
    (hR : ∀ b ∈ bs, ∀ p, InRange b.base b.size p → ¬ Rd p)
    (hdec : ∀ d d', (∀ p, Rd p → d.get? p = d'.get? p) → decode d = decode d')
    (hcell : ∀ b ∈ bs, ∀ i < 8, ¬ InRange b.base b.size (cell + BitVec.ofNat 64 i))
    (hcellR : ∀ i < 8, ¬ Rd (cell + BitVec.ofNat 64 i)) :
    BlocksOk (bufsRanges bs) decode Rd cell where
  ok g r hr := by
    obtain ⟨b, hb, hr⟩ := List.mem_flatMap.1 hr
    unfold Buf.ranges at hr
    split at hr
    · exact strideRanges_ok _ _ _ _ _ (h.len b hb) r hr
    · simp at hr
  disjoint g g' p hne h1 h2 := bufs_disjoint h hne h1 h2
  apart g p hg := by
    obtain ⟨b, hb, h1⟩ := inRanges_bufs.1 hg
    exact hR b hb p (b.inRange_of (h.noWrap b hb) h1)
  dec := hdec
  cellW g i hi hg := by
    obtain ⟨b, hb, h1⟩ := inRanges_bufs.1 hg
    exact hcell b hb i hi (b.inRange_of (h.noWrap b hb) h1)
  cellR := hcellR

/-- **A block dispatch's invariant**: the words `ws` that the trampoline reads hold their values
(`(address, value)`), the regions `rs` it reads (the inputs, its `.rodata` constants) and the
buffers `bs` it writes are mapped, and the words lie outside the buffers. -/
structure SiteInv (ws rs : List (BitVec 64 × Nat)) (bs : List Buf) (d : DataMem) : Prop where
  words : ∀ w ∈ ws, WordAt d w.1 8 w.2
  reads : ∀ r ∈ rs, Mapped d r.1 r.2
  bufs : ∀ b ∈ bs, Mapped d b.base b.size
  apart : ∀ w ∈ ws, ∀ b ∈ bs, ∀ i < 8, ¬ InRange b.base b.size (w.1 + BitVec.ofNat 64 i)

/-- The job's bytes, which the trampoline's stack must not hold: the buffers, the words and the
regions it reads. -/
def SiteJ (ws rs : List (BitVec 64 × Nat)) (bs : List Buf) (p : BitVec 64) : Prop :=
  (∃ b ∈ bs, InRange b.base b.size p) ∨ (∃ w ∈ ws, InRange w.1 8 p) ∨ ∃ r ∈ rs, InRange r.1 r.2 p

/-- **The invariant reads no byte that a claim writes**: the claims write only the buffers. -/
theorem siteInv_frame {ws rs : List (BitVec 64 × Nat)} {bs : List Buf} (hb : BufsOk bs) :
    InvFrame (SiteInv ws rs bs) (blocksW (bufsRanges bs)) := by
  intro d d' h hk hs
  have hout : ∀ p, (∀ b ∈ bs, ¬ InRange b.base b.size p) → d'.get? p = d.get? p := fun p hp ↦
    hs p (by
      rintro ⟨c, g, -, hg⟩
      obtain ⟨b, hb', h1⟩ := inRanges_bufs.1 hg
      exact hp b hb' (b.inRange_of (hb.noWrap b hb') h1))
  exact ⟨fun w hw ↦ (h.words w hw).of_agree (fun i hi ↦ hout _ (fun b hb' ↦ h.apart w hw b hb' i hi)),
    fun r hr i hi ↦ hk _ (h.reads r hr i hi), fun b hb' i hi ↦ hk _ (h.bufs b hb' i hi), h.apart⟩

/-- **The invariant reads no byte of the heap's scratch `H`**: when `H` holds no byte of the job's
words, regions and buffers, memories that agree outside `H` meet the invariant together. -/
theorem siteInv_sameOff {ws rs : List (BitVec 64 × Nat)} {bs : List Buf} {H : BitVec 64 → Prop}
    (hHw : ∀ w ∈ ws, ∀ i < 8, ¬ H (w.1 + BitVec.ofNat 64 i))
    (hHr : ∀ r ∈ rs, ∀ i < r.2, ¬ H (r.1 + BitVec.ofNat 64 i))
    (hHb : ∀ b ∈ bs, ∀ i < b.size, ¬ H (b.base + BitVec.ofNat 64 i)) :
    InvSame (sameOff H) (SiteInv ws rs bs) := fun d d' hs h ↦
  ⟨fun w hw ↦ (h.words w hw).of_agree (fun i hi ↦ (hs _ (hHw w hw i hi)).symm),
    fun r hr i hi ↦ by rw [← hs _ (hHr r hr i hi)]; exact h.reads r hr i hi,
    fun b hb i hi ↦ by rw [← hs _ (hHb b hb i hi)]; exact h.bufs b hb i hi, h.apart⟩

/-- After a block dispatch over buffers: every byte of a buffer is `val x p`, every other byte as
it was, outside `DrainFrame` and the heap's scratch `H`. -/
def BufsPost (bs : List Buf) {I : Type} (decode : DataMem → I) (val : I → BitVec 64 → UInt8)
    (S : Nat) (H : BitVec 64 → Prop) (σ : RtState) (T : Nat) (lines : Nat → BitVec 64 × Nat)
    (m m' : MachineData) : Prop :=
  (∀ p, ¬ DrainFrame S σ T lines m p → ¬ H p → m'.dmem.get? p =
    if ∃ b ∈ bs, InRange b.base b.size p then some (val (decode m.dmem) p) else m.dmem.get? p) ∧
    Saved m m' ∧ m'.df = false

/-- **A block dispatch over buffers on the machine**: the job of `n` tasks, each buffer of at most
`n` blocks; `drain` leaves every buffer byte as `val x p`. -/
theorem bufs_site [Host] {rt : Runtime} {S off : Nat} {cell : BitVec 64}
    (hd : DrainSpecRaceFree rt S cell off) {σ : RtState} {tbs : Nat → BitVec 64}
    {lines : Nat → BitVec 64 × Nat}
    {bs : List Buf} (hb : BufsOk bs) {I : Type} {decode : DataMem → I} {val : I → BitVec 64 → UInt8}
    {Rd : BitVec 64 → Prop} (hR : ∀ b ∈ bs, ∀ p, InRange b.base b.size p → ¬ Rd p)
    (hdec : ∀ d d', (∀ p, Rd p → d.get? p = d'.get? p) → decode d = decode d')
    (hcell : ∀ b ∈ bs, ∀ i < 8, ¬ InRange b.base b.size (cell + BitVec.ofNat 64 i))
    (hcellR : ∀ i < 8, ¬ Rd (cell + BitVec.ofNat 64 i))
    {H : BitVec 64 → Prop} (hH : ∀ p, Rd p → ¬ H p) {T w0 : Nat} {job : Job}
    (hn : ∀ b ∈ bs, b.G ≤ job.tasks) {Inv : DataMem → Prop} {J : BitVec 64 → Prop}
    (hinv : InvFrame Inv (blocksW (bufsRanges bs))) (hinvS : InvSame (sameOff H) Inv)
    (hjob : JobSpec rt S T tbs off job cell Inv J (fun _ _ ↦ True) (blocksEff (bufsRanges bs) decode val) (sameOff H)
      (fun _ ↦ [])) :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre S T job cell 0 w0 m ∧ Inv m.dmem ∧
        RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
        (∀ p, J p ∨ scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p) ∧
        ∀ p, scratchRet m (S + drainFrame) p → ¬ J p)
      (BufsPost bs decode val S H σ T lines) := by
  intro m hP
  refine (blocks_site hd (blocksOk_bufs hb hR hdec hcell hcellR) hH hinv hinvS hjob m hP).mono ?_
  refine fun _ hpo ↦ hpo.imp_left ?_
  rintro ⟨hpc, hsp, hpost, hsv⟩
  refine ⟨hpc, hsp, fun p hp hpH ↦ ?_, hsv⟩
  rw [hpost p hp hpH]
  by_cases hc : ∃ b ∈ bs, InRange b.base b.size p
  · rw [ite_eq_left ((bufs_cover hb hn).2 hc), ite_eq_left hc]
  · rw [ite_eq_right (fun h' ↦ hc ((bufs_cover hb hn).1 h')), ite_eq_right hc]

/-! ## The two sites -/

/-- `witness::run`'s trampoline: the `call` method of its `for_each` closure. -/
def runTrampoline : Label :=
  "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCNvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul7witness3runs_0E0BG_"

/-- Its `call_once` vtable shim. -/
def runCallOnce : Label :=
  "_RNSNvYNCINvCsbEINLP2WzYj_8parallel8for_eachNCNvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul7witness3runs_0E0INtNtNtCskADBYZwJmSU_4core3ops8function6FnOnceTjjEE9call_once6vtableBL_"

/-- `Witness::from_committed`'s trampoline. -/
def fromCommittedTrampoline : Label :=
  "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCNvMs1_NtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul7witnessNtBI_7Witness14from_committeds_0E0BK_"

/-- Its `call_once` vtable shim. -/
def fromCommittedCallOnce : Label :=
  "_RNSNvYNCINvCsbEINLP2WzYj_8parallel8for_eachNCNvMs1_NtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul7witnessNtBN_7Witness14from_committeds_0E0INtNtNtCskADBYZwJmSU_4core3ops8function6FnOnceTjjEE9call_once6vtableBP_"

/-- A `for_each` closure's vtable at `vt`, as the pinned assembly's `.data.rel.ro` holds it: no
drop, size `8`, alignment `8`, then `call_once`, `call_mut` and `call`, the last two the
trampoline. `run`'s is `.Lanon.1c3fde9392cb6b7d548c96c127253740.20`, `from_committed`'s
`.Lanon.1c3fde9392cb6b7d548c96c127253740.19`. -/
def ForEachVtableAt [Kraken.Labels] (callOnce tramp : Label) (d : DataMem) (vt : BitVec 64) : Prop :=
  WordAt d vt 8 0 ∧ WordAt d (vt + 8#64) 8 8 ∧ WordAt d (vt + 16#64) 8 8 ∧
    WordAt d (vt + 24#64) 8 (Kraken.label! callOnce).toBitVec.toNat ∧
    WordAt d (vt + 32#64) 8 (Kraken.label! tramp).toBitVec.toNat ∧
    WordAt d (vt + 40#64) 8 (Kraken.label! tramp).toBitVec.toNat

/-- The job `for_each(n, …)` publishes with the trampoline `tramp`: `n` tasks. -/
def forEachJob [Kraken.Labels] (tramp : Label) (data vt : BitVec 64) (n : Nat) : Job :=
  ⟨data, vt, n, Kraken.label! tramp⟩

theorem forEach_jobAt [Kraken.Labels] {callOnce tramp : Label} {d : DataMem} {p data vt : BitVec 64}
    {n : Nat} (h0 : data ≠ 0) (hd : WordAt d (p + BitVec.ofNat 64 poolJob) 8 data.toNat)
    (hv : WordAt d (p + BitVec.ofNat 64 (poolJob + 8)) 8 vt.toNat)
    (hn : WordAt d (p + BitVec.ofNat 64 (poolJob + 16)) 8 n)
    (hvt : ForEachVtableAt callOnce tramp d vt) (hnw : NoWrap vt (vtableCall + 8)) :
    JobAt p (forEachJob tramp data vt n) d :=
  ⟨h0, hd, hv, hn, hvt.2.2.2.2.2, hnw⟩

/-- An extent's slots, as the trampolines read them, as words: `None` is the capacity word `-1` at
`sl`; `Some (ext, written, cap, arr)` is the capacity `cap` (not `-1`), the slots' array `arr` at
`sl + 8` and its length `written` at `sl + 16`, slot `g` the words `ext + 8·12800·g` (block `g`'s
first round) and `written·12800` (the stride, in words). -/
def slotsWords (sl : BitVec 64) : Option (BitVec 64 × Nat × BitVec 64 × BitVec 64) →
    List (BitVec 64 × Nat)
  | none => [(sl, 2 ^ 64 - 1)]
  | some (ext, written, cap, arr) =>
    [(sl, cap.toNat), (sl + 8#64, arr.toNat), (sl + 16#64, written)] ++
      (List.range written).flatMap fun g ↦
        [(arr + BitVec.ofNat 64 (16 * g), (ext + BitVec.ofNat 64 (8 * 12800 * g)).toNat),
          (arr + BitVec.ofNat 64 (16 * g + 8), written * 12800)]

/-- `run`'s environment at `data`, as its trampoline reads it, as words: a word `c`, the closure,
whose words are `&written` (`w`), the inputs' address and length, `&depth` (`dp`), `&slots`
(`sl`), `&column` (`cp`: the column's words, `n` and the slot count) and `&padding` (`pd`: its
address, `0` for `None`, and length). -/
def runWords (data c w dp sl cp pd : BitVec 64) (written depth nInputs n slots : Nat)
    (inputs col pad : BitVec 64) (padLen : Nat)
    (extent : Option (BitVec 64 × Nat × BitVec 64 × BitVec 64)) : List (BitVec 64 × Nat) :=
  [(data, c.toNat), (c, w.toNat), (w, written), (c + 8#64, inputs.toNat), (c + 16#64, nInputs),
    (c + 24#64, dp.toNat), (dp, depth), (c + 32#64, sl.toNat), (c + 40#64, cp.toNat),
    (cp, col.toNat), (cp + 8#64, n), (cp + 16#64, slots), (c + 48#64, pd.toNat), (pd, pad.toNat),
    (pd + 8#64, padLen)] ++ slotsWords sl extent

/-- `from_committed`'s environment at `data`, as words: a word `c`, whose words are the committed
column's address and length, `&n` (`np`), `&depth` (`dp`) and `&slots` (`sl`, a `Vec<Slot>`). -/
def fromCommittedWords (data c np dp sl : BitVec 64) (committed : BitVec 64)
    (committedLen n depth : Nat) (ext : BitVec 64) (written : Nat) (cap arr : BitVec 64) :
    List (BitVec 64 × Nat) :=
  [(data, c.toNat), (c, committed.toNat), (c + 8#64, committedLen), (c + 16#64, np.toNat),
    (np, n), (c + 24#64, dp.toNat), (dp, depth), (c + 32#64, sl.toNat)] ++
    slotsWords sl (some (ext, written, cap, arr))

/-- `run`'s column: `slots` rows of `nBlocks` blocks of `512` words (`colFoot`). -/
def colBuf (col : BitVec 64) (slots nBlocks : Nat) : Buf := ⟨col, slots, 512, nBlocks⟩

/-- An extent of `written` blocks: `25` rounds of `written` blocks of `12800` words (`extFoot`). -/
def extBuf (ext : BitVec 64) (written : Nat) : Buf := ⟨ext, 25, 12800, written⟩

/-- `run`'s buffers: the column, and the extent if there is one. -/
def runBufs (col : BitVec 64) (slots nBlocks : Nat) : Option (BitVec 64 × Nat) → List Buf
  | none => [colBuf col slots nBlocks]
  | some (ext, written) => [colBuf col slots nBlocks, extBuf ext written]

/-- **`witness::run`'s dispatch**: `drain`, entered with `run`'s job of `nBlocks` tasks published
and the counter at `0`, leaves every byte of the column's states (and of the extent's blocks) as
`val x p`, `x` the inputs at the start, and every other byte as it was, outside the scratch stack,
the counter and the heap's scratch `H`. The hypotheses: the pool's contract, the trampoline's
contract with the effect `blocksEff`, the buffers apart and within memory, the inputs `Rd` apart
from them and from `H`, and the written blocks at most `nBlocks`. The trampoline's contract and
`drain`'s entry assume the job's invariant `SiteInv ws rs`: `ws` the environment's words
(`runWords …`), `rs` the regions the trampoline reads (the inputs, the padding lanes, its `.rodata`
constants), which reads no byte a claim writes (`siteInv_frame`); and the stack apart from the
job's bytes (`SiteJ`). -/
theorem run_site [Host] {rt : Runtime} {S off : Nat} {cell : BitVec 64}
    (hd : DrainSpecRaceFree rt S cell off) {σ : RtState} {tbs : Nat → BitVec 64}
    {lines : Nat → BitVec 64 × Nat}
    {col : BitVec 64} {slots nBlocks : Nat} {extent : Option (BitVec 64 × Nat)}
    (hb : BufsOk (runBufs col slots nBlocks extent))
    (hw : ∀ e, extent = some e → e.2 ≤ nBlocks)
    {I : Type} {decode : DataMem → I} {val : I → BitVec 64 → UInt8} {Rd : BitVec 64 → Prop}
    (hR : ∀ b ∈ runBufs col slots nBlocks extent, ∀ p, InRange b.base b.size p → ¬ Rd p)
    (hdec : ∀ d d', (∀ p, Rd p → d.get? p = d'.get? p) → decode d = decode d')
    (hcell : ∀ b ∈ runBufs col slots nBlocks extent, ∀ i < 8,
      ¬ InRange b.base b.size (cell + BitVec.ofNat 64 i))
    (hcellR : ∀ i < 8, ¬ Rd (cell + BitVec.ofNat 64 i))
    {H : BitVec 64 → Prop} (hH : ∀ p, Rd p → ¬ H p) {T w0 : Nat} {data vt : BitVec 64}
    {ws rs : List (BitVec 64 × Nat)}
    (hHw : ∀ w ∈ ws, ∀ i < 8, ¬ H (w.1 + BitVec.ofNat 64 i))
    (hHr : ∀ r ∈ rs, ∀ i < r.2, ¬ H (r.1 + BitVec.ofNat 64 i))
    (hHb : ∀ b ∈ runBufs col slots nBlocks extent, ∀ i < b.size, ¬ H (b.base + BitVec.ofNat 64 i))
    (hjob : JobSpec rt S T tbs off (forEachJob runTrampoline data vt nBlocks) cell
      (SiteInv ws rs (runBufs col slots nBlocks extent)) (SiteJ ws rs (runBufs col slots nBlocks extent))
      (fun _ _ ↦ True) (blocksEff (bufsRanges (runBufs col slots nBlocks extent)) decode val) (sameOff H)
      (fun _ ↦ [])) :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre S T (forEachJob runTrampoline data vt nBlocks) cell 0 w0 m ∧
        SiteInv ws rs (runBufs col slots nBlocks extent) m.dmem ∧
        RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
        (∀ p, SiteJ ws rs (runBufs col slots nBlocks extent) p ∨ scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p) ∧
        ∀ p, scratchRet m (S + drainFrame) p → ¬ SiteJ ws rs (runBufs col slots nBlocks extent) p)
      (BufsPost (runBufs col slots nBlocks extent) decode val S H σ T lines) := by
  refine bufs_site hd hb hR hdec hcell hcellR hH (fun b hb' ↦ ?_) (siteInv_frame hb)
    (siteInv_sameOff hHw hHr hHb) hjob
  cases extent with
  | none =>
    simp only [runBufs, List.mem_singleton] at hb'
    subst hb'; exact Nat.le_refl _
  | some e =>
    simp only [runBufs, List.mem_cons, List.not_mem_nil, or_false] at hb'
    rcases hb' with rfl | rfl
    · exact Nat.le_refl _
    · exact hw e rfl

/-- **`Witness::from_committed`'s dispatch**: `drain`, entered with its job of `written` tasks
published and the counter at `0`, leaves every byte of the extent's blocks as `val x p`, `x` the
committed column's words at the start, and every other byte as it was, outside the scratch stack,
the counter and the heap's scratch `H` (each task allocates its inputs and its block's state). The
job's invariant is `SiteInv ws rs`, `ws` the environment's words (`fromCommittedWords …`), `rs`
the committed column and the trampoline's constants. -/
theorem fromCommitted_site [Host] {rt : Runtime} {S off : Nat} {cell : BitVec 64}
    (hd : DrainSpecRaceFree rt S cell off) {σ : RtState} {tbs : Nat → BitVec 64}
    {lines : Nat → BitVec 64 × Nat}
    {ext : BitVec 64} {written : Nat} (hb : BufsOk [extBuf ext written])
    {I : Type} {decode : DataMem → I} {val : I → BitVec 64 → UInt8} {Rd : BitVec 64 → Prop}
    (hR : ∀ p, InRange ext (extBuf ext written).size p → ¬ Rd p)
    (hdec : ∀ d d', (∀ p, Rd p → d.get? p = d'.get? p) → decode d = decode d')
    (hcell : ∀ i < 8, ¬ InRange ext (extBuf ext written).size (cell + BitVec.ofNat 64 i))
    (hcellR : ∀ i < 8, ¬ Rd (cell + BitVec.ofNat 64 i))
    {H : BitVec 64 → Prop} (hH : ∀ p, Rd p → ¬ H p) {T w0 : Nat} {data vt : BitVec 64}
    {ws rs : List (BitVec 64 × Nat)}
    (hHw : ∀ w ∈ ws, ∀ i < 8, ¬ H (w.1 + BitVec.ofNat 64 i))
    (hHr : ∀ r ∈ rs, ∀ i < r.2, ¬ H (r.1 + BitVec.ofNat 64 i))
    (hHb : ∀ b ∈ [extBuf ext written], ∀ i < b.size, ¬ H (b.base + BitVec.ofNat 64 i))
    (hjob : JobSpec rt S T tbs off (forEachJob fromCommittedTrampoline data vt written) cell
      (SiteInv ws rs [extBuf ext written]) (SiteJ ws rs [extBuf ext written])
      (fun _ _ ↦ True) (blocksEff (bufsRanges [extBuf ext written]) decode val) (sameOff H)
      (fun _ ↦ [])) :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre S T (forEachJob fromCommittedTrampoline data vt written) cell 0 w0 m ∧
        SiteInv ws rs [extBuf ext written] m.dmem ∧
        RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
        (∀ p, SiteJ ws rs [extBuf ext written] p ∨ scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p) ∧
        ∀ p, scratchRet m (S + drainFrame) p → ¬ SiteJ ws rs [extBuf ext written] p)
      (BufsPost [extBuf ext written] decode val S H σ T lines) := by
  refine bufs_site hd hb (fun b hb' ↦ ?_) hdec (fun b hb' ↦ ?_) hcellR hH (fun b hb' ↦ ?_)
    (siteInv_frame hb) (siteInv_sameOff hHw hHr hHb) hjob
  all_goals (simp only [List.mem_singleton] at hb'; subst hb')
  · exact hR
  · exact hcell
  · exact Nat.le_refl _

/-! ## The link to the model (planned: `Sites/BlocksLink.lean`)

Stated here, proved once the Runtime libraries and `ProverAsm.Model.KeccakGkr.Witness` share one
Kraken pin:

```
-- The column's bytes after `run`'s dispatch are the model's: with `decode` reading the inputs'
-- lanes (`inp + 8·(25k + l)`) and the padding lanes, and `val x p` byte `(p - col) % 8` of word
-- `(p - col) / 8` of `colVal shape x.inputs written x.pad` (`extVal written (blockInputs x.inputs)`
-- on the extent), `BufsPost` gives, for every word `i < slots·n` of the column whose bytes are
-- outside the scratch stack, the counter and `H`:
theorem run_site_model … (h : BufsPost (runBufs col shape.slots shape.nBlocks extent) decode val S H m m')
    (hi : i < shape.slots * shape.n) (hf : …) :
    WordAt m'.dmem (col + BitVec.ofNat 64 (8 * i)) 8
      ((run shape x.inputs committed len extentM x.pad).1 i).toNat
-- by `runLoop_mwrites` (the model's loop writes `colVal` on the column's states) and `run_perm`
-- (any order of the model's tasks is the loop in order); likewise
theorem fromCommitted_site_model … :
    WordAt m'.dmem (ext + BitVec.ofNat 64 (8 * ((r * written + g) * 12800 + k))) 8
      ((fromCommitted shape written x fresh).layer r g k).toNat
-- by `fromCommittedChunk_mwrites` and `fromCommitted_perm`.
```
-/

end

end ProverAsm.Runtime
