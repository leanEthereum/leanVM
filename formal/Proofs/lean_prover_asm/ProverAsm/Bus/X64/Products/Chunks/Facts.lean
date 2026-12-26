module

public import ProverAsm.Bus.X64.Products.Defs
public import ProverAsm.Runtime.Drain
public import ProverAsm.Runtime.Footprint
public import ProverX64V3Clmul.Runtime.Common
public import ProverAsm.Heavy

/-!
# A `chunks_mut` job's claims

What the two `for_each_chunks_mut` jobs (`ChunksJobSpec`) share, whatever their trampoline:

- **the chunks**: chunk `t`'s bytes (`ChunkAt`, by their offset from the destination), inside the
  destination (`chunkAt_dst`) and apart from every other chunk's (`chunkAt_apart`); a task past the
  last has an empty chunk. A job's values fit their chunks (`Fits`).
- **a claim's effect** (`ChunksView.eff`): bytes outside its chunks kept (`get?_eff_out`), bytes
  inside them not depending on memory (`get?_eff_in`), mapped memory kept (`kept_eff`).
- **admissibility** (`admissible`): claims confined to their chunks, which concurrent claims do not
  share, so they are race-free and commute; the job's invariant reads no chunk; equality as the
  renaming of blocks (no claim allocates), no readiness, no heap: every hypothesis of
  `drain`'s return on the job (`DrainReturnAt`) but the trampoline's contract.
- **a claim's run** (`Done`): memory after the claim's first tasks is their effect, but for the
  trampoline's stack; a task's writes of its chunk take it to the next (`Done.step`); a byte off the
  stack and the destination is as at the claim's start (`Done.get?`), so the words the trampoline
  reads are in place (`Done.wordAt`); at the claim's end, the trampoline's contract
  (`Done.post`).
-/

namespace ProverAsm.Bus.X64.Products

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus

namespace ChunksView

@[expose] public section

/-- The bytes of chunk `t`, by their offset from the destination. -/
def ChunkAt (y : ChunksView) (t : Nat) (p : BitVec 64) : Prop :=
  24 * (y.chunk t).1 ≤ (p - y.dst).toNat ∧ (p - y.dst).toNat < 24 * ((y.chunk t).1 + (y.chunk t).2)

instance (y : ChunksView) (t : Nat) (p : BitVec 64) : Decidable (y.ChunkAt t p) := by
  unfold ChunkAt; infer_instance

/-- A claim's footprint: its tasks' chunks. -/
def W (y : ChunksView) (c : Claim) (p : BitVec 64) : Prop :=
  ∃ t, c.start ≤ t ∧ t < c.stop ∧ y.ChunkAt t p

/-- Each task's values fill its chunk (none past the last task). -/
def Fits (y : ChunksView) (vals : Nat → List E) : Prop := ∀ t, (vals t).length = (y.chunk t).2

/-- Task `t`'s write: its values at its chunk. -/
def put (y : ChunksView) (vals : Nat → List E) (t : Nat) (d : DataMem) : DataMem :=
  putBytes d (off y.dst (24 * (y.chunk t).1)) ((vals t).flatMap E.toBytes)

/-- The byte task `t` writes at `p`. -/
def byte (y : ChunksView) (vals : Nat → List E) (t : Nat) (p : BitVec 64) : UInt8 :=
  ((vals t).flatMap E.toBytes).getD ((p - y.dst).toNat - 24 * (y.chunk t).1) 0

/-- Memory after the tasks `c.start .. t` of claim `c`: their effect on `d0`, but in `R` (the
trampoline's stack), mapped memory kept. -/
def Done (y : ChunksView) (vals : Nat → List E) (d0 : DataMem) (c : Claim) (R : BitVec 64 → Prop)
    (t : Nat) (d : DataMem) : Prop :=
  SameOutside (y.eff vals ⟨c.start, t, c.worker⟩ d0) d R ∧ Kept d0 d

end

public section

/-! ## The chunks -/

theorem length_flatMap_toBytes : ∀ xs : List E, (xs.flatMap E.toBytes).length = 24 * xs.length
  | [] => rfl
  | x :: xs => by
    rw [List.flatMap_cons, List.length_append, length_flatMap_toBytes xs, List.length_cons]
    simp only [E.toBytes, K.toBytes, List.length_append, LeanVM.Protocol.KeccakHash.wordBytes,
      List.length_map, List.length_range]
    omega

variable {y : ChunksView} {vals : Nat → List E}

/-- A chunk ends by the destination's end. -/
theorem chunk_snd_le (y : ChunksView) (t : Nat) : (y.chunk t).2 ≤ y.len - (y.chunk t).1 := by
  simp only [chunk]; omega

/-- A chunk's scalars are at most the width. -/
theorem chunk_snd_le_width (y : ChunksView) (t : Nat) : (y.chunk t).2 ≤ y.width := by
  simp only [chunk]; omega

/-- **A task below the count starts inside the destination.** -/
theorem chunk_fst_lt (hw : 0 < y.width) {t : Nat} (ht : t < y.tasks) : y.width * t < y.len := by
  unfold tasks at ht
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hw, Nat.add_mul, Nat.one_mul, Nat.mul_comm] at ht
  omega

/-- A task inside the destination is below the count. -/
theorem lt_tasks (hw : 0 < y.width) {t : Nat} (ht : y.width * t < y.len) : t < y.tasks := by
  unfold tasks
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hw, Nat.add_mul, Nat.one_mul, Nat.mul_comm]
  omega

/-- A chunk's bytes are the destination's. -/
theorem chunkAt_dst {t : Nat} {p : BitVec 64} (h : y.ChunkAt t p) : y.Dst p := by
  have := chunk_snd_le y t
  unfold ChunkAt at h
  unfold Dst InRange
  rcases Nat.eq_zero_or_pos (y.chunk t).2 with h0 | h0 <;> omega

/-- **Different tasks' chunks are apart.** -/
theorem chunkAt_apart {t t' : Nat} (hne : t ≠ t') {p : BitVec 64} (h : y.ChunkAt t p) :
    ¬ y.ChunkAt t' p := by
  intro h'
  have hw := chunk_snd_le_width y t
  have hw' := chunk_snd_le_width y t'
  unfold ChunkAt at h h'
  simp only [chunk] at h h' hw hw'
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · have := Nat.mul_le_mul_left y.width (show t + 1 ≤ t' by omega)
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  · have := Nat.mul_le_mul_left y.width (show t' + 1 ≤ t by omega)
    rw [Nat.mul_add, Nat.mul_one] at this
    omega

/-- The offset from `a + k`, from the offset from `a`. -/
theorem toNat_sub_off (a p : BitVec 64) {k : Nat} (hk : k < 2 ^ 64) :
    (p - off a k).toNat = ((p - a).toNat + (2 ^ 64 - k)) % 2 ^ 64 := by
  simp only [off, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
  have := a.isLt
  have := p.isLt
  omega

/-- A nonempty chunk's first byte's offset fits a word. -/
theorem chunk_fst_lt_pow (hnw : y.dst.toNat + 24 * y.len < 2 ^ 64) {t : Nat} (h0 : 0 < (y.chunk t).2) :
    24 * (y.chunk t).1 < 2 ^ 64 := by
  have := chunk_snd_le y t
  omega

/-- Chunk `t`'s bytes as a range from its first byte. -/
theorem inRange_chunk_iff (hnw : y.dst.toNat + 24 * y.len < 2 ^ 64) {t : Nat} {p : BitVec 64} :
    InRange (off y.dst (24 * (y.chunk t).1)) (24 * (y.chunk t).2) p ↔ y.ChunkAt t p := by
  have hle := chunk_snd_le y t
  unfold InRange ChunkAt
  rcases Nat.eq_zero_or_pos (y.chunk t).2 with h0 | h0
  · rw [h0]
    omega
  rw [toNat_sub_off _ _ (chunk_fst_lt_pow hnw h0)]
  have := (p - y.dst).isLt
  omega

/-! ## Writes -/

/-- **A read of written bytes.** -/
theorem get?_putBytes (d : DataMem) (a p : BitVec 64) (bs : List UInt8) (hn : bs.length ≤ 2 ^ 64) :
    (putBytes d a bs).get? p =
      if (p - a).toNat < bs.length then some (bs.getD (p - a).toNat 0) else d.get? p := by
  rw [putBytes, get?_writeBytes _ _ _ _ _ hn]

theorem kept_putBytes (d : DataMem) (a : BitVec 64) (bs : List UInt8) : Kept d (putBytes d a bs) :=
  kept_writeBytes _ _ _ _

/-- **A task's write**: its chunk's bytes, and nothing else. -/
theorem get?_put (hF : y.Fits vals) (hnw : y.dst.toNat + 24 * y.len < 2 ^ 64) (t : Nat)
    (d : DataMem) (p : BitVec 64) :
    (y.put vals t d).get? p = if y.ChunkAt t p then some (y.byte vals t p) else d.get? p := by
  have hlen : ((vals t).flatMap E.toBytes).length = 24 * (y.chunk t).2 := by
    rw [length_flatMap_toBytes, hF t]
  have hle := chunk_snd_le y t
  rw [put, get?_putBytes _ _ _ _ (by omega), hlen]
  have hiff := inRange_chunk_iff (t := t) (p := p) hnw
  unfold InRange at hiff
  by_cases h : y.ChunkAt t p
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, byte]
    have h0 : 0 < (y.chunk t).2 := by unfold ChunkAt at h; omega
    rw [toNat_sub_off _ _ (chunk_fst_lt_pow hnw h0)]
    unfold ChunkAt at h
    have := (p - y.dst).isLt
    congr 2
    omega
  · rw [ite_eq_right (fun h' ↦ h (hiff.mp h')), ite_eq_right h]

theorem puts_out (hF : y.Fits vals) (hnw : y.dst.toNat + 24 * y.len < 2 ^ 64) :
    ∀ (l : List Nat) (d : DataMem) (p : BitVec 64), (∀ t ∈ l, ¬ y.ChunkAt t p) →
      (l.foldl (fun d t ↦ y.put vals t d) d).get? p = d.get? p
  | [], _, _, _ => rfl
  | t :: l, d, p, h => by
    rw [List.foldl_cons, puts_out hF hnw l _ p fun t' ht' ↦ h t' (.tail _ ht'),
      get?_put hF hnw, ite_eq_right (h t (.head _))]

theorem puts_in (hF : y.Fits vals) (hnw : y.dst.toNat + 24 * y.len < 2 ^ 64) :
    ∀ (l : List Nat) (d d' : DataMem) (p : BitVec 64), (∃ t ∈ l, y.ChunkAt t p) →
      (l.foldl (fun d t ↦ y.put vals t d) d).get? p = (l.foldl (fun d t ↦ y.put vals t d) d').get? p
  | [], _, _, _, ⟨_, h, _⟩ => absurd h List.not_mem_nil
  | t :: l, d, d', p, h => by
    rw [List.foldl_cons, List.foldl_cons]
    by_cases hl : ∃ t' ∈ l, y.ChunkAt t' p
    · exact puts_in hF hnw l _ _ p hl
    · simp only [not_exists, not_and] at hl
      rw [puts_out hF hnw l _ p hl, puts_out hF hnw l _ p hl]
      obtain ⟨t', ht', hc⟩ := h
      rcases List.mem_cons.mp ht' with rfl | ht'
      · rw [get?_put hF hnw, get?_put hF hnw, ite_eq_left hc, ite_eq_left hc]
      · exact absurd hc (hl t' ht')

theorem kept_puts : ∀ (l : List Nat) (d : DataMem), Kept d (l.foldl (fun d t ↦ y.put vals t d) d)
  | [], _ => fun _ h ↦ h
  | _ :: l, _ => fun p h ↦ kept_puts l _ p (kept_putBytes _ _ _ p h)

theorem eff_eq (c : Claim) (d : DataMem) :
    y.eff vals c d = (List.range' c.start (c.stop - c.start)).foldl (fun d t ↦ y.put vals t d) d := rfl

theorem mem_range'_iff {c : Claim} {t : Nat} :
    t ∈ List.range' c.start (c.stop - c.start) ↔ c.start ≤ t ∧ t < c.stop := by
  rw [List.mem_range'_1]; omega

/-- **A claim keeps every byte outside its chunks.** -/
theorem get?_eff_out (hF : y.Fits vals) (hnw : y.dst.toNat + 24 * y.len < 2 ^ 64) (c : Claim)
    (d : DataMem) {p : BitVec 64} (hp : ¬ y.W c p) : (y.eff vals c d).get? p = d.get? p :=
  puts_out hF hnw _ d p fun t ht h ↦ hp ⟨t, (mem_range'_iff.mp ht).1, (mem_range'_iff.mp ht).2, h⟩

/-- **What a claim writes in its chunks does not depend on memory.** -/
theorem get?_eff_in (hF : y.Fits vals) (hnw : y.dst.toNat + 24 * y.len < 2 ^ 64) (c : Claim)
    (d d' : DataMem) {p : BitVec 64} (hp : y.W c p) :
    (y.eff vals c d).get? p = (y.eff vals c d').get? p := by
  obtain ⟨t, h1, h2, h⟩ := hp
  exact puts_in hF hnw _ d d' p ⟨t, mem_range'_iff.mpr ⟨h1, h2⟩, h⟩

theorem kept_eff (c : Claim) (d : DataMem) : Kept d (y.eff vals c d) := kept_puts _ d

theorem W_dst {c : Claim} {p : BitVec 64} (h : y.W c p) : y.Dst p :=
  let ⟨_, _, _, h⟩ := h; chunkAt_dst h

/-! ## Admissibility -/

/-- **The claims are confined to their chunks**, read nothing, and miss `cell`, apart from the
destination. -/
theorem confined (hF : y.Fits vals) (hnw : y.dst.toNat + 24 * y.len < 2 ^ 64) {cell : BitVec 64}
    (hcell : ∀ i < 8, ¬ y.Dst (cell + BitVec.ofNat 64 i)) :
    Confined (y.eff vals) y.W (fun _ _ ↦ False) cell :=
  ⟨fun c d _ hp ↦ get?_eff_out hF hnw c d hp, fun c d d' _ _ hp ↦ get?_eff_in hF hnw c d d' hp,
    fun _ i hi ↦ ⟨fun h ↦ hcell i hi (W_dst h), id⟩⟩

/-- **Concurrent claims do not race**: their tasks differ, so do their chunks. -/
theorem raceFree (y : ChunksView) : RaceFree y.W (fun _ _ ↦ False) (fun _ ↦ False) := by
  rintro c c' hc p ⟨t, h1, h2, h⟩ (hr | ⟨t', h1', h2', h'⟩)
  · exact hr
  · exact chunkAt_apart (by rcases hc.2 with h | h <;> omega) h h'

/-- **The job's invariant reads no chunk**: its words, constants and inputs are apart from the
destination. -/
theorem invFrame [Kraken.Labels] (P : DataMem → Prop) (inputs : BitVec 64 → Prop) :
    InvFrame (fun d ↦ y.Inv d ∧ RodataIn d ∧ Reads inputs P d ∧
      ∀ p, inputs p ∨ RodataBytes p → ¬ y.Dst p) y.W := by
  rintro d d' ⟨⟨hw, hm, hnw, hpos⟩, hro, hr, hap⟩ hk hs
  have hsame : ∀ p, ¬ y.Dst p → d'.get? p = d.get? p := fun p hp ↦
    hs p fun ⟨_, h⟩ ↦ hp (W_dst h)
  refine ⟨⟨fun w hw' ↦ ?_, fun i hi ↦ hk _ (hm i hi), hnw, hpos⟩, fun t ht ↦ ?_, fun d'' hd'' ↦ ?_,
    hap⟩
  · obtain ⟨h1, h2, h3⟩ := hw w hw'
    exact ⟨WordAt.of_agree h1 fun i hi ↦ hsame _ (h3 i hi), h2, h3⟩
  · obtain ⟨h1, h2, h3⟩ := hro t ht
    refine ⟨fun i hi ↦ ?_, h2, h3⟩
    have hin : RodataBytes ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) := by
      refine ⟨_, List.mem_map_of_mem ht, ?_⟩
      unfold InRange
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by unfold NoWrap at h2; omega)]
      exact hi
    rw [hsame _ fun h ↦ hap _ (.inr hin) h]
    exact h1 i hi
  · exact hr d'' fun p hp ↦ (hd'' p hp).trans (hsame p fun h ↦ hap p (.inl hp) h)

/-- **A `chunks_mut` job meets `DrainReturnAt`'s hypotheses** but the trampoline's contract:
no claim allocates (`Same` is equality), none needs readiness, none keeps a heap block; the claims
are confined to their chunks, race-free and commute; the invariant reads no chunk. -/
theorem admissible [Kraken.Labels] (hF : y.Fits vals) (hnw : y.dst.toNat + 24 * y.len < 2 ^ 64)
    {cell : BitVec 64} (hcell : ∀ i < 8, ¬ y.Dst (cell + BitVec.ofNat 64 i))
    (P : DataMem → Prop) (inputs : BitVec 64 → Prop) :
    UpToBlocks (y.eff vals) Eq (fun _ _ ↦ False) (fun _ ↦ False) ∧
      HeapReads (fun p ↦ y.J p ∨ RodataBytes p ∨ inputs p) (fun _ ↦ []) ∧
      Confined (y.eff vals) y.W (fun _ _ ↦ False) cell ∧
      InvFrame (fun d ↦ y.Inv d ∧ RodataIn d ∧ Reads inputs P d ∧
        ∀ p, inputs p ∨ RodataBytes p → ¬ y.Dst p) y.W ∧
      ReadyFrame (fun _ _ ↦ True) y.W ∧
      InvSame Eq (fun d ↦ y.Inv d ∧ RodataIn d ∧ Reads inputs P d ∧
        ∀ p, inputs p ∨ RodataBytes p → ¬ y.Dst p) ∧
      ReadySame Eq (fun _ _ ↦ True) ∧
      FreeFrame (y.eff vals) (fun d ↦ y.Inv d ∧ RodataIn d ∧ Reads inputs P d ∧
        ∀ p, inputs p ∨ RodataBytes p → ¬ y.Dst p) (fun _ _ ↦ True) (fun _ ↦ False) ∧
      RaceFree y.W (fun _ _ ↦ False) (fun _ ↦ False) ∧ AtomicWords (fun _ ↦ False) ∧
      CommuteUpTo Eq (y.eff vals) :=
  ⟨upToBlocks_eq _, fun _ _ _ ↦ rfl, confined hF hnw hcell, invFrame P inputs, readyFrame_true _,
    invSame_eq _, readySame_eq _, freeFrame_none _ _ _, raceFree y, fun _ h ↦ h.elim,
    commute_of_raceFree (confined hF hnw hcell) (raceFree y)⟩

/-! ## A claim's run -/

theorem eff_succ {c : Claim} {t : Nat} (ht : c.start ≤ t) (d : DataMem) :
    y.eff vals ⟨c.start, t + 1, c.worker⟩ d = y.put vals t (y.eff vals ⟨c.start, t, c.worker⟩ d) := by
  rw [eff_eq, eff_eq]
  dsimp only
  rw [show t + 1 - c.start = (t - c.start) + 1 by omega, List.range'_concat, List.foldl_append,
    List.foldl_cons, List.foldl_nil, Nat.one_mul, Nat.add_sub_cancel' ht]

/-- Before the claim's first task: its start. -/
theorem Done.start (d0 : DataMem) (c : Claim) (R : BitVec 64 → Prop) :
    y.Done vals d0 c R c.start d0 :=
  ⟨fun p _ ↦ by rw [eff_eq]; simp, fun _ h ↦ h⟩

/-- **A task's step**: from the claim's first tasks' memory, a write of task `t`'s values at its
chunk, changing memory only there and in `R`, is the next tasks' memory. -/
theorem Done.step (hF : y.Fits vals) (hnw : y.dst.toNat + 24 * y.len < 2 ^ 64) {d0 : DataMem}
    {c : Claim} {R : BitVec 64 → Prop} {t : Nat} (ht : c.start ≤ t) {d d' : DataMem}
    (h : y.Done vals d0 c R t d)
    (hs : SameOutside d d' fun p ↦ InRange (off y.dst (24 * (y.chunk t).1)) (24 * (y.chunk t).2) p ∨ R p)
    (hb : BytesAt d' (off y.dst (24 * (y.chunk t).1)) ((vals t).flatMap E.toBytes)) (hk : Kept d d') :
    y.Done vals d0 c R (t + 1) d' := by
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ hk p (h.2 p hp)⟩
  rw [eff_succ ht, get?_put hF hnw]
  by_cases hc : y.ChunkAt t p
  · rw [ite_eq_left hc]
    have hlen : ((vals t).flatMap E.toBytes).length = 24 * (y.chunk t).2 := by
      rw [length_flatMap_toBytes, hF t]
    have hin := (inRange_chunk_iff hnw).mpr hc
    have hi : (p - off y.dst (24 * (y.chunk t).1)).toNat < ((vals t).flatMap E.toBytes).length := by
      rw [hlen]; exact hin
    have hb' := hb _ hi
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at hb'
    have h0 : 0 < (y.chunk t).2 := by unfold ChunkAt at hc; omega
    have hj : (p - off y.dst (24 * (y.chunk t).1)).toNat = (p - y.dst).toNat - 24 * (y.chunk t).1 := by
      rw [toNat_sub_off _ _ (chunk_fst_lt_pow hnw h0)]
      unfold ChunkAt at hc
      have := (p - y.dst).isLt
      omega
    rw [hb', byte, List.getD_eq_getElem?_getD, ← hj, List.getElem?_eq_getElem hi, Option.getD_some]
  · rw [ite_eq_right hc, hs p fun h' ↦ h'.elim (fun h'' ↦ hc ((inRange_chunk_iff hnw).mp h'')) hp]
    exact h.1 p hp

/-- **A byte off `R` and the destination is as at the claim's start.** -/
theorem Done.get? (hF : y.Fits vals) (hnw : y.dst.toNat + 24 * y.len < 2 ^ 64) {d0 : DataMem}
    {c : Claim} {R : BitVec 64 → Prop} {t : Nat} {d : DataMem} (h : y.Done vals d0 c R t d)
    {p : BitVec 64} (hR : ¬ R p) (hD : ¬ y.Dst p) : d.get? p = d0.get? p := by
  rw [h.1 p hR, get?_eff_out hF hnw _ _ fun hw ↦ hD (W_dst hw)]

/-- **The words the trampoline reads are in place**, off `R`. -/
theorem Done.wordAt (hF : y.Fits vals) {d0 : DataMem} (hI : y.Inv d0) {c : Claim}
    {R : BitVec 64 → Prop} {t : Nat} {d : DataMem} (h : y.Done vals d0 c R t d)
    {w : BitVec 64 × Nat} (hw : w ∈ y.words) (hR : ∀ i < 8, ¬ R (w.1 + BitVec.ofNat 64 i)) :
    WordAt d w.1 8 w.2 :=
  WordAt.of_agree (hI.1 w hw).1 fun i hi ↦ h.get? hF hI.2.2.1 (hR i hi) ((hI.1 w hw).2.2 i hi)

/-- **The claim's end meets the trampoline's contract**: memory the claim's effect but on the
trampoline's stack, the callee-saved registers and mapped memory kept, the direction flag clear,
the hole left alone (the claim writes only the destination and its stack, data memory); the
runtime's state and the workers' scratches untouched (the job's bytes and the stack are off them),
no heap. -/
theorem Done.post [Kraken.Labels] (hF : y.Fits vals) (hnw : y.dst.toNat + 24 * y.len < 2 ^ 64)
    {rt : Runtime} {S T off' : Nat} {tbs : Nat → BitVec 64} {σ : RtState}
    {lines : Nat → BitVec 64 × Nat} {J : BitVec 64 → Prop} (hJ : ∀ p, y.Dst p → J p) {c : Claim}
    {m m' : MachineData} (hmD : Mapped m.dmem y.dst (24 * y.len)) (hst : StackOk m S)
    (hrt : RtAt rt σ m.dmem) (hts : TlsScratch σ T tbs off' lines m.dmem)
    (hoff : ∀ p, J p ∨ scratchRet m S p → OffRt σ T tbs off' lines p)
    (h : y.Done vals m.dmem c (scratch m S) c.stop m'.dmem) (hsv : Saved m m') (hdf : m'.df = false) :
    ∃ σ' lines', ClaimPost S (y.eff vals) Eq σ σ' T lines lines' c m m' ∧
      RtStep rt T tbs off' σ lines σ' lines' m m' ∧ JobHeap σ' T tbs off' lines' (fun _ ↦ []) m'.dmem := by
  have hsc : ∀ p, scratch m S p → scratchRet m S p := fun p hp ↦ by
    unfold scratch scratchRet InRange at *; omega
  have hout : SameOutside m.dmem m'.dmem (fun p ↦ y.W c p ∨ scratch m S p) := fun p hp ↦
    (h.1 p fun h' ↦ hp (.inr h')).trans (get?_eff_out hF hnw c _ fun h' ↦ hp (.inl h'))
  have hhole : HoleKept m m' := HoleKept.of_sameOutside hout fun p hp ↦ hp.elim
    (fun hw ↦ ProverX64V3Clmul.Runtime.Mapped.get_of_inRange hmD (W_dst hw))
    fun hs ↦ ProverX64V3Clmul.Runtime.Mapped.get_of_inRange hst.2.2 (hsc p hs)
  refine ⟨σ, lines, ⟨⟨_, rfl, fun p hp ↦ h.1 p fun h' ↦ hp (.inl h')⟩, ⟨hsv.1, fun p _ ↦ hsv.2 p⟩, hdf, hhole⟩,
    ProverX64V3Clmul.Runtime.rtStep_of_offRt hrt hts hsv.2 (W := fun p ↦ y.W c p ∨ scratch m S p)
      (fun p hp ↦ ?_) (fun p hp ↦ ?_), jobHeap_nil⟩
  · exact hout p hp
  · rcases hp with hp | hp
    · exact hoff p (.inl (hJ p (W_dst hp)))
    · exact hoff p (.inr (hsc p hp))

end

end ChunksView

#guard_axioms ChunksView.admissible
#guard_axioms ChunksView.Done.step
#guard_axioms ChunksView.Done.post

end ProverAsm.Bus.X64.Products
