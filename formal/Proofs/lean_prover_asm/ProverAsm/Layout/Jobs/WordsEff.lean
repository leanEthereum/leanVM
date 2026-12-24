module

public import ProverAsm.Heavy
public import ProverAsm.Contract.Layout.BuildCallees

/-!
# A chunked word fill's dispatch on the machine

`wordsEff cols w n val` (`Contract.Layout.BuildCallees`) is the effect of the build fragment's pad tail, memory image
and bytecode counters jobs: task `t` writes, in each column `c`, the words `val c j` of its chunk
`[chunkLo w t, chunkHi w n t)`, little-endian at `cols[c] + 8j`.

`wordsEff_site`: under `DrainSpecRaceFree` and the trampoline's contract (`JobSpec`, for every readiness, the
effect `wordsEff`), `drain`, entered with a job of `N` tasks published, the columns of `n` words, `w` a chunk,
not wrapping around, pairwise apart and apart from the dispatcher's `WORKER_ID` word, and an invariant that survives
any change to the columns, leaves the columns' first `min (N·w) n` words `val c j` and every other byte as it was,
outside `DrainFrame` (`WordsPost`).
-/

namespace ProverAsm.Contract.Layout

open NativeRustcX64 ProverAsm.Runtime
open Classical

@[expose] public section

/-- The columns' bytes: the first `n` words of each column. -/
def InColumns (cols : List (BitVec 64)) (n : Nat) (p : BitVec 64) : Prop := ∃ c ∈ cols, InRange c (8 * n) p

/-- Byte `p`'s offset in column `k`. -/
def colOff (cols : List (BitVec 64)) (k : Nat) (p : BitVec 64) : Nat := (p - cols.getD k 0).toNat

/-- What a chunked word fill writes at byte `p` of column `k`: the byte of its word `val k j` at its offset. -/
def wordsByte (cols : List (BitVec 64)) (val : Nat → Nat → BitVec 64) (k : Nat) (p : BitVec 64) : UInt8 :=
  byteOf (val k (colOff cols k p / 8)) (colOff cols k p % 8)

/-- Byte `p` lies in the words `[lo, hi)` of column `k`. -/
def InWordsOf (cols : List (BitVec 64)) (lo hi k : Nat) (p : BitVec 64) : Prop :=
  k < cols.length ∧ 8 * lo ≤ colOff cols k p ∧ colOff cols k p < 8 * hi

/-- A claim's footprint in a chunked word fill: the words of its chunks in every column. -/
def wordsW (cols : List (BitVec 64)) (w n : Nat) (c : Claim) (p : BitVec 64) : Prop :=
  ∃ k, InWordsOf cols (c.start * w) (min (c.stop * w) n) k p

/-- One column's chunk of a task `x = (t, k)`: `wordsTask`'s write of column `k`. -/
def wordsWrite (cols : List (BitVec 64)) (w n : Nat) (val : Nat → Nat → BitVec 64) (x : Nat × Nat) (d : DataMem) :
    DataMem :=
  writeBytes d (cols.getD x.2 0 + BitVec.ofNat 64 (8 * chunkLo w x.1))
    (fun i ↦ byteOf (val x.2 (chunkLo w x.1 + i / 8)) (i % 8)) (8 * (chunkHi w n x.1 - chunkLo w x.1))

/-- The tasks `l`'s writes, in order: each task's columns in order. -/
def taskCols (cols : List (BitVec 64)) (l : List Nat) : List (Nat × Nat) :=
  l.flatMap fun t ↦ (List.range cols.length).map fun k ↦ (t, k)

/-! ## Writes in order -/

section Folds

variable {α : Type} (write : α → DataMem → DataMem) (In : α → BitVec 64 → Prop) (v : α → BitVec 64 → UInt8)

/-- Writes none of which writes `p` leave it. -/
theorem get?_foldl_not {l : List α}
    (hw : ∀ x ∈ l, ∀ d q, (write x d).get? q = if In x q then some (v x q) else d.get? q) {p : BitVec 64}
    (hp : ∀ x ∈ l, ¬ In x p) : ∀ d, (l.foldl (fun d x ↦ write x d) d).get? p = d.get? p := by
  induction l with
  | nil => exact fun _ ↦ rfl
  | cons x l ih =>
    intro d
    rw [List.foldl_cons, ih (fun y hy ↦ hw y (List.mem_cons_of_mem _ hy)) (fun y hy ↦ hp y (List.mem_cons_of_mem _ hy)),
      hw x List.mem_cons_self, ite_eq_right (hp x List.mem_cons_self)]

/-- Writes one of which writes `p` leave the value of the last that writes it. -/
theorem get?_foldl_mem {l : List α}
    (hw : ∀ x ∈ l, ∀ d q, (write x d).get? q = if In x q then some (v x q) else d.get? q) {p : BitVec 64}
    (hp : ∃ x ∈ l, In x p) : ∀ d, ∃ x ∈ l, In x p ∧ (l.foldl (fun d x ↦ write x d) d).get? p = some (v x p) := by
  induction l with
  | nil => obtain ⟨x, hx, -⟩ := hp; cases hx
  | cons x l ih =>
    intro d
    have hw' : ∀ y ∈ l, ∀ d q, (write y d).get? q = if In y q then some (v y q) else d.get? q :=
      fun y hy ↦ hw y (List.mem_cons_of_mem _ hy)
    rw [List.foldl_cons]
    by_cases hl : ∃ y ∈ l, In y p
    · obtain ⟨y, hy, hIn, he⟩ := ih hw' hl (write x d)
      exact ⟨y, List.mem_cons_of_mem _ hy, hIn, he⟩
    · have hx : In x p := by
        obtain ⟨y, hy, hIn⟩ := hp
        rcases List.mem_cons.1 hy with rfl | hy
        · exact hIn
        · exact absurd ⟨y, hy, hIn⟩ hl
      refine ⟨x, List.mem_cons_self, hx, ?_⟩
      rw [get?_foldl_not write In v hw' (fun y hy h ↦ hl ⟨y, hy, h⟩), hw x List.mem_cons_self, ite_eq_left hx]

end Folds

/-! ## The columns -/

variable {cols : List (BitVec 64)} {w n : Nat} {val : Nat → Nat → BitVec 64}

theorem getD_eq {k : Nat} (hk : k < cols.length) : cols.getD k 0 = cols[k] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]

theorem getD_mem {k : Nat} (hk : k < cols.length) : cols.getD k 0 ∈ cols := by
  rw [getD_eq hk]
  exact List.getElem_mem hk

/-- Bytes in the words `[lo, hi)` of column `k`, `hi ≤ n`, are in its first `n` words. -/
theorem InWordsOf.inRange {lo hi k : Nat} {p : BitVec 64} (h : InWordsOf cols lo hi k p) (hhi : hi ≤ n) :
    InRange (cols.getD k 0) (8 * n) p := by
  have := h.2.2
  unfold colOff at this
  unfold InRange
  omega

/-- **Pairwise apart columns share no byte**: a byte in the first `n` words of two columns is in the same column. -/
theorem col_unique (hnw : ∀ c ∈ cols, NoWrap c (8 * n))
    (hap : (cols.map fun c ↦ (c, 8 * n)).Pairwise (fun r r' ↦ Apart r.1 r.2 r'.1 r'.2)) {k k' : Nat}
    {p : BitVec 64} (hk : k < cols.length) (hk' : k' < cols.length) (h : colOff cols k p < 8 * n)
    (h' : colOff cols k' p < 8 * n) : k = k' := by
  have habs : ∀ a b, a < b → b < cols.length → colOff cols a p < 8 * n → colOff cols b p < 8 * n → False := by
    intro a b hab hb ha' hb'
    have hA := List.pairwise_iff_getElem.1 hap a b (by simp only [List.length_map]; omega)
      (by simp only [List.length_map]; omega) hab
    simp only [List.getElem_map] at hA
    have hna := hnw _ (List.getElem_mem (show a < cols.length by omega))
    have hnb := hnw _ (List.getElem_mem hb)
    unfold colOff at ha' hb'
    rw [getD_eq (by omega)] at ha'
    rw [getD_eq hb] at hb'
    unfold Apart at hA
    unfold NoWrap at hna hnb
    bv_omega
  rcases Nat.lt_trichotomy k k' with hlt | heq | hgt
  · exact (habs k k' hlt hk' h h').elim
  · exact heq
  · exact (habs k' k hgt hk h' h).elim

/-- **A column's chunk**: the write of the words `[lo, hi)` of column `k`, `hi ≤ n`. -/
theorem get?_wordsWrite (hnw : ∀ c ∈ cols, NoWrap c (8 * n)) {k : Nat} (hk : k < cols.length) {lo hi : Nat}
    (hhi : hi ≤ n) (d : DataMem) (p : BitVec 64) :
    (writeBytes d (cols.getD k 0 + BitVec.ofNat 64 (8 * lo)) (fun i ↦ byteOf (val k (lo + i / 8)) (i % 8))
        (8 * (hi - lo))).get? p =
      if InWordsOf cols lo hi k p then some (wordsByte cols val k p) else d.get? p := by
  have ha := hnw _ (getD_mem hk)
  unfold NoWrap at ha
  rw [get?_writeBytes _ _ _ _ _ (by omega)]
  simp only [InWordsOf, wordsByte, colOff, hk, true_and]
  set a := cols.getD k 0
  by_cases hlh : lo < hi
  · have hx : (BitVec.ofNat 64 (8 * lo)).toNat = 8 * lo := by
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    have key : (p - (a + BitVec.ofNat 64 (8 * lo))).toNat < 8 * (hi - lo) ↔
        8 * lo ≤ (p - a).toNat ∧ (p - a).toNat < 8 * hi := by
      constructor <;> intro h <;> bv_omega
    by_cases h : 8 * lo ≤ (p - a).toNat ∧ (p - a).toNat < 8 * hi
    · have he : (p - (a + BitVec.ofNat 64 (8 * lo))).toNat = (p - a).toNat - 8 * lo := by bv_omega
      rw [ite_eq_left (key.mpr h), ite_eq_left h, he]
      congr 2
      · congr 1
        omega
      · omega
    · rw [ite_eq_right (fun h' ↦ h (key.mp h')), ite_eq_right h]
  · rw [show 8 * (hi - lo) = 0 by omega, ite_eq_right (Nat.not_lt_zero _),
      ite_eq_right (fun h ↦ by obtain ⟨h1, h2⟩ := h; omega)]

theorem mem_taskCols {l : List Nat} {t k : Nat} : (t, k) ∈ taskCols cols l ↔ t ∈ l ∧ k < cols.length := by
  simp [taskCols]

/-- The tasks `l`, in order, are their columns' chunks in order. -/
theorem foldl_tasks (l : List Nat) (d : DataMem) :
    l.foldl (fun d t ↦ wordsTask cols w n val t d) d =
      (taskCols cols l).foldl (fun d x ↦ wordsWrite cols w n val x d) d := by
  induction l generalizing d with
  | nil => rfl
  | cons t l ih =>
    rw [List.foldl_cons, ih]
    simp only [taskCols, List.flatMap_cons, List.foldl_append, List.foldl_map]
    rfl

theorem get?_wordsWrite' (hnw : ∀ c ∈ cols, NoWrap c (8 * n)) (l : List Nat) :
    ∀ x ∈ taskCols cols l, ∀ d q, (wordsWrite cols w n val x d).get? q =
      if InWordsOf cols (chunkLo w x.1) (chunkHi w n x.1) x.2 q then some (wordsByte cols val x.2 q)
      else d.get? q := by
  rintro ⟨t, k⟩ hx d q
  exact get?_wordsWrite hnw (mem_taskCols.1 hx).2 (Nat.min_le_right _ _) d q

/-! ## The tasks -/

/-- **Tasks `[s, s + m)` leave the bytes out of their chunks.** -/
theorem get?_wordsLoop_not (hnw : ∀ c ∈ cols, NoWrap c (8 * n)) (s m : Nat) (d : DataMem) {p : BitVec 64}
    (h : ∀ k, ¬ InWordsOf cols (s * w) (min ((s + m) * w) n) k p) :
    ((List.range' s m).foldl (fun d t ↦ wordsTask cols w n val t d) d).get? p = d.get? p := by
  rw [foldl_tasks]
  refine get?_foldl_not _ (fun x q ↦ InWordsOf cols (chunkLo w x.1) (chunkHi w n x.1) x.2 q)
    (fun x q ↦ wordsByte cols val x.2 q) (get?_wordsWrite' hnw _) ?_ d
  rintro ⟨t, k⟩ hx ⟨-, h1, h2⟩
  obtain ⟨ht, hk⟩ := mem_taskCols.1 hx
  rw [List.mem_range'_1] at ht
  have e1 := Nat.mul_le_mul_right w ht.1
  have e2 := Nat.mul_le_mul_right w (show t + 1 ≤ s + m by omega)
  simp only [chunkLo, chunkHi] at h1 h2
  exact h k ⟨hk, by omega, by omega⟩

/-- **Tasks `[s, s + m)` write their chunks' words.** -/
theorem get?_wordsLoop_of (hnw : ∀ c ∈ cols, NoWrap c (8 * n))
    (hap : (cols.map fun c ↦ (c, 8 * n)).Pairwise (fun r r' ↦ Apart r.1 r.2 r'.1 r'.2)) (s m : Nat)
    (d : DataMem) {k : Nat} {p : BitVec 64} (h : InWordsOf cols (s * w) (min ((s + m) * w) n) k p) :
    ((List.range' s m).foldl (fun d t ↦ wordsTask cols w n val t d) d).get? p = some (wordsByte cols val k p) := by
  obtain ⟨hk, h1, h2⟩ := h
  have hw : 0 < w := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp at h2
  obtain ⟨j, hj⟩ : ∃ j, j = colOff cols k p / 8 := ⟨_, rfl⟩
  have hn := Nat.min_le_right ((s + m) * w) n
  have hsj : s * w ≤ j := by omega
  have hjm : j < (s + m) * w := by have := Nat.min_le_left ((s + m) * w) n; omega
  have ht1 : s ≤ j / w := (Nat.le_div_iff_mul_le hw).2 hsj
  have ht2 : j / w < s + m := (Nat.div_lt_iff_lt_mul hw).2 hjm
  have ht3 : j / w * w ≤ j := Nat.div_mul_le_self j w
  have ht4 : j < (j / w + 1) * w := by
    rw [Nat.mul_comm]
    exact Nat.lt_mul_div_succ j hw
  rw [foldl_tasks]
  obtain ⟨⟨t', k'⟩, -, hin, he⟩ := get?_foldl_mem _ (fun x q ↦ InWordsOf cols (chunkLo w x.1) (chunkHi w n x.1) x.2 q)
    (fun x q ↦ wordsByte cols val x.2 q) (get?_wordsWrite' hnw _)
    ⟨(j / w, k), mem_taskCols.2 ⟨List.mem_range'_1.2 ⟨ht1, ht2⟩, hk⟩,
      ⟨hk, by show 8 * (j / w * w) ≤ colOff cols k p; omega,
        by show colOff cols k p < 8 * min ((j / w + 1) * w) n; omega⟩⟩ d
  have hin' : colOff cols k' p < 8 * n :=
    Nat.lt_of_lt_of_le hin.2.2 (Nat.mul_le_mul_left 8 (Nat.min_le_right _ _))
  rw [he, col_unique hnw hap hin.1 hk hin' (by omega)]

/-! ## A claim -/

/-- **A claim leaves the bytes out of its chunks.** -/
theorem get?_wordsEff_not (hnw : ∀ c ∈ cols, NoWrap c (8 * n)) (c : Claim) (d : DataMem) {p : BitVec 64}
    (h : ∀ k, ¬ InWordsOf cols (c.start * w) (min (c.stop * w) n) k p) :
    (wordsEff cols w n val c d).get? p = d.get? p := by
  rw [wordsEff, loopEff]
  refine get?_wordsLoop_not hnw _ _ d fun k ⟨hk, h1, h2⟩ ↦ h k ⟨hk, h1, ?_⟩
  by_cases hs : c.start ≤ c.stop
  · rwa [Nat.add_sub_cancel' hs] at h2
  · rw [show c.start + (c.stop - c.start) = c.start by omega] at h2
    omega

/-- **A claim writes its chunks' words**, the columns pairwise apart. -/
theorem get?_wordsEff_of (hnw : ∀ c ∈ cols, NoWrap c (8 * n))
    (hap : (cols.map fun c ↦ (c, 8 * n)).Pairwise (fun r r' ↦ Apart r.1 r.2 r'.1 r'.2)) (c : Claim)
    (d : DataMem) {k : Nat} {p : BitVec 64} (h : InWordsOf cols (c.start * w) (min (c.stop * w) n) k p) :
    (wordsEff cols w n val c d).get? p = some (wordsByte cols val k p) := by
  rw [wordsEff, loopEff]
  obtain ⟨hk, h1, h2⟩ := h
  by_cases hs : c.start ≤ c.stop
  · exact get?_wordsLoop_of hnw hap _ _ d ⟨hk, h1, by rwa [Nat.add_sub_cancel' hs]⟩
  · have := Nat.mul_le_mul_right w (show c.stop ≤ c.start by omega)
    omega

/-! ## Footprints -/

/-- **The claims are confined to their chunks**, read nothing, and leave `WORKER_ID`'s word, apart from the
columns. -/
theorem words_confined (hnw : ∀ c ∈ cols, NoWrap c (8 * n))
    (hap : (cols.map fun c ↦ (c, 8 * n)).Pairwise (fun r r' ↦ Apart r.1 r.2 r'.1 r'.2)) {cell : BitVec 64}
    (hcell : ∀ c ∈ cols, ∀ i < 8, ¬ InRange c (8 * n) (cell + BitVec.ofNat 64 i)) :
    Confined (wordsEff cols w n val) (wordsW cols w n) (fun _ _ ↦ False) cell := by
  refine ⟨fun c d p hp ↦ get?_wordsEff_not hnw c d fun k hk ↦ hp ⟨k, hk⟩, fun c d d' _ p ⟨k, hk⟩ ↦ ?_,
    fun c i hi ↦ ⟨fun ⟨k, hk⟩ ↦ hcell _ (getD_mem hk.1) i hi (hk.inRange (Nat.min_le_right _ _)), id⟩⟩
  rw [get?_wordsEff_of hnw hap c d hk, get?_wordsEff_of hnw hap c d' hk]

/-- **Concurrent claims do not race**: their chunks are disjoint, and they read nothing. -/
theorem words_raceFree (hnw : ∀ c ∈ cols, NoWrap c (8 * n))
    (hap : (cols.map fun c ↦ (c, 8 * n)).Pairwise (fun r r' ↦ Apart r.1 r.2 r'.1 r'.2)) :
    RaceFree (wordsW cols w n) (fun _ _ ↦ False) (fun _ ↦ False) := by
  rintro c c' hc p ⟨k, hk⟩ (h | ⟨k', hk'⟩)
  · exact h
  · obtain rfl := col_unique hnw hap hk.1 hk'.1
      (Nat.lt_of_lt_of_le hk.2.2 (Nat.mul_le_mul_left 8 (Nat.min_le_right _ _)))
      (Nat.lt_of_lt_of_le hk'.2.2 (Nat.mul_le_mul_left 8 (Nat.min_le_right _ _)))
    obtain ⟨-, h1, h2⟩ := hk
    obtain ⟨-, h1', h2'⟩ := hk'
    rcases hc.2 with h | h
    · have := Nat.mul_le_mul_right w h
      omega
    · have := Nat.mul_le_mul_right w h
      omega

/-! ## The site -/

/-- After a chunked word fill of `N` tasks: word `j < min (N·w) n` of each column `c` is `val c j`, when its bytes
lie outside `DrainFrame` (the scratch stack, the pool's counter and the memory the runtime may change); every byte
outside `DrainFrame` and those words is as it was; the callee-saved registers are kept and the direction flag is
clear. -/
def WordsPost (cols : List (BitVec 64)) (w n N : Nat) (val : Nat → Nat → BitVec 64) (S : Nat) (σ : RtState)
    (T : Nat) (lines : Nat → BitVec 64 × Nat) (m m' : MachineData) : Prop :=
  (∀ c < cols.length, ∀ j < min (N * w) n,
      (∀ i < 8, ¬ DrainFrame S σ T lines m (cols.getD c 0 + BitVec.ofNat 64 (8 * j + i))) →
      ProverAsm.Runtime.WordAt m'.dmem (cols.getD c 0 + BitVec.ofNat 64 (8 * j)) 8 (val c j).toNat) ∧
    (∀ p, ¬ DrainFrame S σ T lines m p → ¬ InColumns cols (min (N * w) n) p → m'.dmem.get? p = m.dmem.get? p) ∧
    Saved m m' ∧ m'.df = false

/-- **A chunked word fill's dispatch**: under the pool's contract for race-free jobs and the trampoline's contract
with the effect `wordsEff cols w n val` (for every readiness, as the jobs' `JobSpec`s state it), `drain`, entered with
the job published, the counter at `0`, the invariant `Inv` (which survives any change to the columns' bytes that keeps
mapped memory mapped), the runtime's state and the workers' scratches in place, the job's bytes and its stack off them
(`OffRt`), and its stack apart from the job's bytes `J`, writes the columns' words (`WordsPost`). The columns, `n`
words each, `w` a chunk, do not wrap around, are pairwise apart and hold no byte of `WORKER_ID` (at `cell`). -/
theorem wordsEff_site [Host] {rt : Runtime} {S off : Nat} {cell : BitVec 64}
    (hd : DrainSpecRaceFree rt S cell off) {σ : RtState} {tbs : Nat → BitVec 64}
    {lines : Nat → BitVec 64 × Nat} {T w0 w n : Nat} {cols : List (BitVec 64)}
    (val : Nat → Nat → BitVec 64) {job : Job}
    (hnw : ∀ c ∈ cols, NoWrap c (8 * n))
    (hap : (cols.map fun c ↦ (c, 8 * n)).Pairwise (fun r r' ↦ Apart r.1 r.2 r'.1 r'.2))
    (hcell : ∀ c ∈ cols, ∀ i < 8, ¬ InRange c (8 * n) (cell + BitVec.ofNat 64 i))
    {Inv : DataMem → Prop} {J : BitVec 64 → Prop}
    (hinv : ∀ d d', Inv d → Kept d d' → SameOutside d d' (InColumns cols n) → Inv d')
    (hjob : JobSpec rt S T tbs off job cell Inv J (fun _ _ ↦ True) (wordsEff cols w n val) Eq (fun _ ↦ [])) :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre S T job cell 0 w0 m ∧ Inv m.dmem ∧ RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
        (∀ p, J p ∨ scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p) ∧
        ∀ p, scratchRet m (S + drainFrame) p → ¬ J p)
      (WordsPost cols w n job.tasks val S σ T lines) := by
  have hcf := words_confined (w := w) (val := val) hnw hap hcell
  have he := commute_of_raceFree hcf (words_raceFree (w := w) hnw hap)
  have hinvW : InvFrame Inv (wordsW cols w n) := fun d d' h hk hs ↦
    hinv d d' h hk fun p hp ↦ hs p fun ⟨_, k, hkc⟩ ↦ hp ⟨_, getD_mem hkc.1, hkc.inRange (Nat.min_le_right _ _)⟩
  intro m hP
  refine (hd T _ 0 w0 _ Eq _ _ _ _ _ _ _ _ _ σ tbs lines _ (fun _ ↦ True) (upToBlocks_eq _) (hjob.in (fun _ ↦ rfl) _)
    (fun _ _ _ ↦ rfl) hcf hinvW
    (readyFrame_true _) (invSame_eq _) (readySame_eq _) (freeFrame_none _ _ _) (words_raceFree hnw hap)
    (fun _ h ↦ h.elim) he.upTo m
    ⟨hP.1, hP.2.1, allReady_true _ _ _ _, heapPre_nil, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1,
      hP.2.2.2.2.2, fun _ _ ↦ trivial⟩).mono ?_
  refine fun st hpo ↦ hpo.imp_left ?_
  rintro ⟨hpc, hsp, hpost⟩
  refine ⟨hpc, hsp, ?_⟩
  obtain ⟨⟨cs, d, ht, rfl, hso⟩, hsv⟩ := hpost.inOrder (upToBlocks_eq _) he.upTo
  -- Outside `drain`'s frame, memory is the tasks `[0, N)` in order.
  have hrun : ∀ p, ¬ DrainFrame S σ T lines m p → st.data.dmem.get? p =
      ((List.range' 0 job.tasks).foldl (fun d t ↦ wordsTask cols w n val t d) m.dmem).get? p := fun p hp ↦ by
    rw [hso p fun h ↦ hp (show DrainFrame S σ T lines m p from
      h.imp_right (·.imp_right (·.resolve_left id))), wordsEff, ht.runClaims_loop, Nat.sub_zero]
  refine ⟨fun k hk j hj hf ↦ ?_, fun p hp hnc ↦ ?_, hsv⟩
  · have ha := hnw _ (getD_mem hk)
    unfold NoWrap at ha
    have hjn := Nat.lt_of_lt_of_le hj (Nat.min_le_right _ _)
    refine wordAt_of_digits (BitVec.isLt (val k j)) fun i hi ↦ ?_
    have haddr : cols.getD k 0 + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 i =
        cols.getD k 0 + BitVec.ofNat 64 (8 * j + i) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hoff : colOff cols k (cols.getD k 0 + BitVec.ofNat 64 (8 * j + i)) = 8 * j + i := by
      unfold colOff
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    rw [haddr, hrun _ (hf i hi), get?_wordsLoop_of hnw hap 0 job.tasks m.dmem
      ⟨hk, by rw [hoff]; omega, by rw [hoff, Nat.zero_add]; omega⟩, wordsByte, hoff,
      show (8 * j + i) / 8 = j by omega, show (8 * j + i) % 8 = i by omega]
    rfl
  · rw [hrun p hp, get?_wordsLoop_not hnw 0 job.tasks m.dmem fun k hk ↦ hnc ⟨_, getD_mem hk.1, ?_⟩]
    have := hk.2.2
    rw [Nat.zero_add] at this
    exact this

end

#guard_axioms wordsEff_site

end ProverAsm.Contract.Layout
