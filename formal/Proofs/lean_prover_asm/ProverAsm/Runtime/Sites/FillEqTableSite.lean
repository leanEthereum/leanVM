module

public import ProverAsm.Runtime.GPowersSite

/-!
# `fill_eq_table`'s dispatch on the machine

`primitives::multilinear::fill_eq_table(r, seed, out)` on a table of at least `2^16` entries writes
`out[h·L + l] = high[h]·low[l]` by `parallel::chunks_mut(out, rows·L, …)`: `low` is the `L`-entry
table of `r`'s first ten coordinates, `high` the `H`-entry table of the others (`seed` folded in),
and `rows = recommended_chunk_size(H)`. The pinned prover's dispatch, in `fill_eq_table`'s own
frame, publishes this job (`fillJob`) and calls `drain`:

- the environment `data` points to a word `e`; the word at `e` is the closure `f`, the word at
  `e + 8` the chunk view `v`: the output `base`, the width `rows·L` and the length `n = H·L`;
- the closure `f` points to its captures `caps`: the vectors `low` and `high` (each a capacity, a
  pointer and a length) and the word holding `rows`;
- the vtable `.Lanon.b200fe83cd96b2f76967ecd9681daf6d.8` holds no drop, size `8`, alignment `8`, the
  `call_once` shim and the trampoline `fillTrampoline` twice (`FillVtableAt`);
- the task count is `⌈n / (rows·L)⌉`.

Task `t` writes the entries `j` of its chunk `[min n (w·t), min n (w·(t + 1)))`, `w = rows·L`: the
24 bytes little-endian at `base + 24·j` of `mul high[j / L] low[j % L]`, the operands read from
memory (`fillEntry`), `mul` the product of two `F192`s as 192-bit words (`mul4`'s lanes in the
trampoline). A claim runs its tasks in order (`fillEff`). Its footprint is its chunks' bytes, and
it reads `high` and `low`, which no claim writes, so concurrent claims do not race and commute
(`fill_confined`, `fill_raceFree`).

The job's invariant (`FillInv`) is the environment's fifteen words, the three tables mapped, apart
and not wrapping around, and the trampoline's 32-byte constant `.LCPI759_0`; the job's bytes
(`FillJ`) are those words, the tables and the constant. The invariant reads no byte that a claim
writes (`fill_invFrame`).

`fill_site`: under `DrainSpecRaceFree` and the trampoline's contract (`JobSpec`, the one hypothesis
left: the machine proof of the trampoline), `drain` leaves every entry of the output as
`fillEntry` of the memory it was entered with, and every other byte as it was, outside the scratch
stack and the counter (`FillPost`, `FillPost.entry`).
-/

namespace ProverAsm.Runtime

open NativeRustcX64
open Classical

@[expose] public section

/-! ## The job -/

/-- The trampoline: the `call` method of `fill_eq_table`'s dispatch closure. -/
def fillTrampoline : Label :=
  "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_19for_each_chunks_mutINtNtNtCskADBYZwJmSU_4core3mem12maybe_uninit11MaybeUninitNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192EKj1_NCINvB4_10chunks_mutB13_NCNvNtB24_11multilinear13fill_eq_tables_0E0E0E0B24_"

/-- The closure's `call_once` vtable shim. -/
def fillCallOnce : Label :=
  "_RNSNvYNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB9_19for_each_chunks_mutINtNtNtCskADBYZwJmSU_4core3mem12maybe_uninit11MaybeUninitNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192EKj1_NCINvB9_10chunks_mutB18_NCNvNtB29_11multilinear13fill_eq_tables_0E0E0E0INtNtNtB1f_3ops8function6FnOnceTjjEE9call_once6vtableB29_"

/-- The trampoline's 32-byte constant (`.rodata.cst32`), which it reads by `vmovdqa`. -/
def fillConst : Label := ".LCPI759_0"

/-- The constant's contents in the pinned assembly, little-endian: `G_SPILL_256`, twice the bytes
`0, 27, 45, 54, 90, 65, 119, 108, 175, 180, 130, 153, 245, 238, 216, 195`. -/
def fillConstWord : Nat :=
  0xc3d8eef59982b4af6c77415a362d1b00_c3d8eef59982b4af6c77415a362d1b00

/-- The vtable at `vt`, as the pinned assembly's `.rodata` holds it. -/
def FillVtableAt [Kraken.Labels] (d : DataMem) (vt : BitVec 64) : Prop :=
  WordAt d vt 8 0 ∧ WordAt d (vt + 8#64) 8 8 ∧ WordAt d (vt + 16#64) 8 8 ∧
    WordAt d (vt + 24#64) 8 (Kraken.label! fillCallOnce).toBitVec.toNat ∧
    WordAt d (vt + 32#64) 8 (Kraken.label! fillTrampoline).toBitVec.toNat ∧
    WordAt d (vt + 40#64) 8 (Kraken.label! fillTrampoline).toBitVec.toNat

/-- The dispatch's layout: the environment's addresses, the output at `base` (`n` entries), `high`
at `hp` (`H` entries), `low` at `lp` (`L` entries), and `rows` rows of `high` per chunk. -/
structure FillLayout where
  data : BitVec 64
  e : BitVec 64
  f : BitVec 64
  caps : BitVec 64
  lowV : BitVec 64
  highV : BitVec 64
  rowsp : BitVec 64
  v : BitVec 64
  base : BitVec 64
  hp : BitVec 64
  lp : BitVec 64
  n : Nat
  L : Nat
  H : Nat
  rows : Nat

namespace FillLayout

/-- The chunk width, `rows·L` entries. -/
def width (y : FillLayout) : Nat := y.rows * y.L

/-- The task count, `⌈n / width⌉`. -/
def tasks (y : FillLayout) : Nat := (y.n + y.width - 1) / y.width

/-- The words the trampoline reads, with their values. -/
def words (y : FillLayout) : List (BitVec 64 × Nat) :=
  [(y.data, y.e.toNat), (y.e, y.f.toNat), (y.e + 8#64, y.v.toNat), (y.v, y.base.toNat),
    (y.v + 8#64, y.width), (y.v + 16#64, y.n), (y.f, y.caps.toNat), (y.caps, y.lowV.toNat),
    (y.caps + 8#64, y.highV.toNat), (y.caps + 16#64, y.rowsp.toNat), (y.rowsp, y.rows),
    (y.lowV + 8#64, y.lp.toNat), (y.lowV + 16#64, y.L), (y.highV + 8#64, y.hp.toNat),
    (y.highV + 16#64, y.H)]

/-- The output's bytes. -/
def Out (y : FillLayout) (p : BitVec 64) : Prop := InRange y.base (24 * y.n) p

/-- The bytes the claims read: `high` and `low`. -/
def Reads (y : FillLayout) (p : BitVec 64) : Prop :=
  InRange y.hp (24 * y.H) p ∨ InRange y.lp (24 * y.L) p

end FillLayout

/-- The layout's conditions on numbers and addresses: `n = H·L`, `L` a positive multiple of `4`, a
positive row count, the three tables not wrapping around, and the output apart from the tables
read. -/
structure FillOk (y : FillLayout) : Prop where
  n_eq : y.n = y.H * y.L
  L_pos : 0 < y.L
  L_four : y.L % 4 = 0
  rows_pos : 0 < y.rows
  base_lt : y.base.toNat + 24 * y.n < 2 ^ 64
  hp_lt : y.hp.toNat + 24 * y.H < 2 ^ 64
  lp_lt : y.lp.toNat + 24 * y.L < 2 ^ 64
  apart : ∀ p, y.Out p → ¬ y.Reads p

/-- The job's invariant: the environment's words, the layout's conditions, the three tables mapped,
the constant in place and 32-aligned, the words and the constant not wrapping around and apart from
the output, and the groups of words the trampoline reads together (the two at `e`, the view, the
captures, `low`'s and `high`'s pointer and length) not wrapping around. -/
structure FillInv [Kraken.Labels] (y : FillLayout) (d : DataMem) : Prop where
  words : ∀ w ∈ y.words, WordAt d w.1 8 w.2
  ok : FillOk y
  out_mapped : Mapped d y.base (24 * y.n)
  high_mapped : Mapped d y.hp (24 * y.H)
  low_mapped : Mapped d y.lp (24 * y.L)
  const_word : WordAt d (addrOf fillConst) 32 fillConstWord
  const_aligned : (addrOf fillConst).toNat % 32 = 0
  words_apart : ∀ w ∈ y.words, w.1.toNat + 8 ≤ 2 ^ 64 ∧
    ∀ i < 8, ¬ y.Out (w.1 + BitVec.ofNat 64 i)
  const_apart : ∀ i < 32, ¬ y.Out (addrOf fillConst + BitVec.ofNat 64 i)
  env_lt : y.e.toNat + 16 ≤ 2 ^ 64 ∧ y.v.toNat + 24 ≤ 2 ^ 64 ∧ y.caps.toNat + 24 ≤ 2 ^ 64 ∧
    (y.lowV + 8#64).toNat + 16 ≤ 2 ^ 64 ∧ (y.highV + 8#64).toNat + 16 ≤ 2 ^ 64

/-- The job's bytes, which the trampoline's stack must not hold: the tables, the words and the
constant. -/
def FillJ [Kraken.Labels] (y : FillLayout) (p : BitVec 64) : Prop :=
  y.Out p ∨ y.Reads p ∨ (∃ w ∈ y.words, InRange w.1 8 p) ∨ InRange (addrOf fillConst) 32 p

/-- The job that the dispatch publishes. -/
def fillJob [Kraken.Labels] (y : FillLayout) (vt : BitVec 64) : Job :=
  ⟨y.data, vt, y.tasks, Kraken.label! fillTrampoline⟩

/-- The vtable gives the job's trampoline: with the pool's job words, `JobAt`. -/
theorem fill_jobAt [Kraken.Labels] {d : DataMem} {p vt : BitVec 64} {y : FillLayout} (h0 : y.data ≠ 0)
    (hd : WordAt d (p + BitVec.ofNat 64 poolJob) 8 y.data.toNat)
    (hv : WordAt d (p + BitVec.ofNat 64 (poolJob + 8)) 8 vt.toNat)
    (hn : WordAt d (p + BitVec.ofNat 64 (poolJob + 16)) 8 y.tasks)
    (hvt : FillVtableAt d vt) (hnw : NoWrap vt (vtableCall + 8)) :
    JobAt p (fillJob y vt) d :=
  ⟨h0, hd, hv, hn, hvt.2.2.2.2.2, hnw⟩

/-! ## The claims' effect -/

/-- The 192-bit word in the 24 bytes from `a`. -/
def word192 (d : DataMem) (a : BitVec 64) : BitVec 192 := BitVec.ofNat 192 (wordOf d a 24)

/-- Byte `i` of a 192-bit word, little-endian. -/
def byte192 (w : BitVec 192) (i : Nat) : UInt8 := UInt8.ofNat (w.toNat / 256 ^ i)

/-- Entry `j` of the output: `mul high[j / L] low[j % L]`, the operands read from `d`. -/
def fillEntry (mul : BitVec 192 → BitVec 192 → BitVec 192) (y : FillLayout) (d : DataMem)
    (j : Nat) : BitVec 192 :=
  mul (word192 d (y.hp + BitVec.ofNat 64 (24 * (j / y.L))))
    (word192 d (y.lp + BitVec.ofNat 64 (24 * (j % y.L))))

/-- The first entry of task `t`'s chunk. -/
def fLo (y : FillLayout) (t : Nat) : Nat := min y.n (y.width * t)

/-- Task `t`: the entries of its chunk, 24 bytes each, little-endian at `base + 24·j`. -/
def fillTask (mul : BitVec 192 → BitVec 192 → BitVec 192) (y : FillLayout) (t : Nat)
    (d : DataMem) : DataMem :=
  writeBytes d (y.base + BitVec.ofNat 64 (24 * fLo y t))
    (fun i ↦ byte192 (fillEntry mul y d (fLo y t + i / 24)) (i % 24))
    (24 * (fLo y (t + 1) - fLo y t))

/-- A claim: its tasks in order. -/
def fillEff (mul : BitVec 192 → BitVec 192 → BitVec 192) (y : FillLayout) :
    Claim → DataMem → DataMem :=
  loopEff (fillTask mul y)

/-- The bytes of the tasks `s` to `e`: offsets from `24·fLo s` to `24·fLo e`. -/
def FInTasks (y : FillLayout) (s e : Nat) (p : BitVec 64) : Prop :=
  24 * fLo y s ≤ (p - y.base).toNat ∧ (p - y.base).toNat < 24 * fLo y e

/-- What the claims write at `p`: byte `k % 24` of entry `k / 24`, `k` the offset from `base`. -/
def fillByte (mul : BitVec 192 → BitVec 192 → BitVec 192) (y : FillLayout) (d : DataMem)
    (p : BitVec 64) : UInt8 :=
  byte192 (fillEntry mul y d ((p - y.base).toNat / 24)) ((p - y.base).toNat % 24)

theorem fLo_mono (y : FillLayout) {a b : Nat} (h : a ≤ b) : fLo y a ≤ fLo y b := by
  have := Nat.mul_le_mul_left y.width h
  simp only [fLo]; omega

theorem fLo_le (y : FillLayout) (t : Nat) : fLo y t ≤ y.n := Nat.min_le_left _ _

theorem FInTasks.out {y : FillLayout} {s e : Nat} {p : BitVec 64} (h : FInTasks y s e p) :
    y.Out p := by
  have := fLo_le y e
  simp only [FInTasks, FillLayout.Out, InRange] at h ⊢
  omega

/-- An operand's 24 bytes lie in its table. -/
theorem inRange_entry {a : BitVec 64} {m k i : Nat} (ha : a.toNat + 24 * m < 2 ^ 64) (hk : k < m)
    (hi : i < 24) : InRange a (24 * m) (a + BitVec.ofNat 64 (24 * k) + BitVec.ofNat 64 i) := by
  simp only [InRange]
  have e : a + BitVec.ofNat 64 (24 * k) + BitVec.ofNat 64 i - a = BitVec.ofNat 64 (24 * k + i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel]
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- **An entry reads only `high` and `low`.** -/
theorem fillEntry_congr (mul : BitVec 192 → BitVec 192 → BitVec 192) {y : FillLayout}
    (hok : FillOk y) {d d' : DataMem} (h : ∀ q, y.Reads q → d.get? q = d'.get? q) {j : Nat}
    (hj : j < y.n) : fillEntry mul y d j = fillEntry mul y d' j := by
  have hjL : j / y.L < y.H := by
    rw [Nat.div_lt_iff_lt_mul hok.L_pos, ← hok.n_eq]; exact hj
  have hmL : j % y.L < y.L := Nat.mod_lt _ hok.L_pos
  unfold fillEntry word192
  rw [wordOf_congr (fun i hi ↦ h _ (.inl (inRange_entry hok.hp_lt hjL hi))),
    wordOf_congr (fun i hi ↦ h _ (.inr (inRange_entry hok.lp_lt hmL hi)))]

theorem get?_fillTask (mul : BitVec 192 → BitVec 192 → BitVec 192) {y : FillLayout}
    (hok : FillOk y) (t : Nat) (d : DataMem) (p : BitVec 64) :
    (fillTask mul y t d).get? p =
      if FInTasks y t (t + 1) p then some (fillByte mul y d p) else d.get? p := by
  have hb := hok.base_lt
  have hlo : fLo y t ≤ fLo y (t + 1) := fLo_mono y (by omega)
  have hhi : fLo y (t + 1) ≤ y.n := fLo_le y _
  rw [fillTask, get?_writeBytes _ _ _ _ _ (by omega)]
  have key : (p - (y.base + BitVec.ofNat 64 (24 * fLo y t))).toNat <
      24 * (fLo y (t + 1) - fLo y t) ↔ FInTasks y t (t + 1) p := by
    simp only [FInTasks]
    constructor <;> intro h <;> bv_omega
  by_cases h : FInTasks y t (t + 1) p
  · have h' := h
    simp only [FInTasks] at h'
    have he : (p - (y.base + BitVec.ofNat 64 (24 * fLo y t))).toNat =
        (p - y.base).toNat - 24 * fLo y t := by bv_omega
    have e1 : fLo y t + ((p - y.base).toNat - 24 * fLo y t) / 24 = (p - y.base).toNat / 24 := by
      omega
    have e2 : ((p - y.base).toNat - 24 * fLo y t) % 24 = (p - y.base).toNat % 24 := by omega
    rw [ite_eq_left (key.mpr h), ite_eq_left h, he, e1, e2, fillByte]
  · rw [ite_eq_right (fun h' ↦ h (key.mp h')), ite_eq_right h]

/-- The tasks `s` to `s + m`, in order, write their entries, read from the memory they start
from. -/
theorem get?_fillTasks (mul : BitVec 192 → BitVec 192 → BitVec 192) {y : FillLayout}
    (hok : FillOk y) (s : Nat) :
    ∀ (m : Nat) (d : DataMem) (p : BitVec 64),
      ((List.range' s m).foldl (fun d i ↦ fillTask mul y i d) d).get? p =
        if FInTasks y s (s + m) p then some (fillByte mul y d p) else d.get? p
  | 0, d, p => by
    rw [List.range'_zero, List.foldl_nil, ite_eq_right]
    simp only [FInTasks, Nat.add_zero]
    omega
  | m + 1, d, p => by
    rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil,
      get?_fillTask mul hok, get?_fillTasks mul hok s m]
    have h1 := fLo_mono y (show s ≤ s + m by omega)
    have h2 := fLo_mono y (show s + m ≤ s + m + 1 by omega)
    -- The entries of the later task read the tables, which the earlier tasks leave.
    have hsame : FInTasks y (s + m) (s + m + 1) p →
        fillByte mul y ((List.range' s m).foldl (fun d i ↦ fillTask mul y i d) d) p =
          fillByte mul y d p := by
      intro hp
      have hj : (p - y.base).toNat / 24 < y.n := by
        have := hp.out
        simp only [FillLayout.Out, InRange] at this
        omega
      unfold fillByte
      rw [fillEntry_congr mul hok (fun q hq ↦ ?_) hj]
      rw [get?_fillTasks mul hok s m, ite_eq_right fun h ↦ hok.apart q h.out hq]
    simp only [Nat.one_mul]
    rw [show s + (m + 1) = s + m + 1 from (Nat.add_assoc ..).symm]
    by_cases ha : FInTasks y (s + m) (s + m + 1) p
    · rw [ite_eq_left ha, ite_eq_left, hsame ha]
      simp only [FInTasks] at ha ⊢; omega
    · rw [ite_eq_right ha]
      by_cases hb : FInTasks y s (s + m) p
      · rw [ite_eq_left hb, ite_eq_left]
        simp only [FInTasks] at hb ⊢; omega
      · rw [ite_eq_right hb, ite_eq_right]
        simp only [FInTasks] at ha hb ⊢; omega

/-- A claim writes its chunks' entries. -/
theorem get?_fillEff (mul : BitVec 192 → BitVec 192 → BitVec 192) {y : FillLayout}
    (hok : FillOk y) (c : Claim) (d : DataMem) (p : BitVec 64) :
    (fillEff mul y c d).get? p =
      if FInTasks y c.start c.stop p then some (fillByte mul y d p) else d.get? p := by
  rw [fillEff, loopEff, get?_fillTasks mul hok]
  by_cases h : c.start ≤ c.stop
  · rw [Nat.add_sub_cancel' h]
  · have : c.stop - c.start = 0 := by omega
    rw [this, Nat.add_zero]
    have e1 : ¬ FInTasks y c.start c.start p := by simp only [FInTasks]; omega
    have e2 : ¬ FInTasks y c.start c.stop p := by
      have := fLo_mono y (show c.stop ≤ c.start by omega)
      simp only [FInTasks] at *; omega
    rw [ite_eq_right e1, ite_eq_right e2]

/-! ## Footprints -/

/-- A claim's footprint: its chunks' bytes. -/
def fillW (y : FillLayout) (c : Claim) (p : BitVec 64) : Prop := FInTasks y c.start c.stop p

/-- **The claims are confined to their chunks**, read `high` and `low`, and leave the dispatcher's
`WORKER_ID` word. -/
theorem fill_confined (mul : BitVec 192 → BitVec 192 → BitVec 192) {y : FillLayout} {cell : BitVec 64}
    (hok : FillOk y) (hcell : ∀ i < 8, ¬ y.Out (cell + BitVec.ofNat 64 i) ∧
      ¬ y.Reads (cell + BitVec.ofNat 64 i)) :
    Confined (fillEff mul y) (fillW y) (fun _ ↦ y.Reads) cell := by
  refine ⟨fun c d p hp ↦ ?_, fun c d d' hdd p hp ↦ ?_, fun c i hi ↦ ⟨fun hw ↦ ?_, (hcell i hi).2⟩⟩
  · simp only [fillW] at hp
    rw [get?_fillEff mul hok, ite_eq_right hp]
  · simp only [fillW] at hp
    have hj : (p - y.base).toNat / 24 < y.n := by
      have := hp.out
      simp only [FillLayout.Out, InRange] at this
      omega
    rw [get?_fillEff mul hok, get?_fillEff mul hok, ite_eq_left hp, ite_eq_left hp, fillByte,
      fillByte, fillEntry_congr mul hok (fun q hq ↦ hdd q (.inl hq)) hj]
  · exact (hcell i hi).1 hw.out

/-- **Concurrent claims do not race**: their chunks are disjoint, and what they read is outside
the output. -/
theorem fill_raceFree {y : FillLayout} (hok : FillOk y) :
    RaceFree (fillW y) (fun _ ↦ y.Reads) (fun _ ↦ False) := by
  intro c c' hc p hw hw'
  rcases hw' with h | hw'
  · exact hok.apart p hw.out h
  · simp only [fillW, FInTasks] at hw hw'
    rcases hc.2 with h | h
    · have := fLo_mono y h; omega
    · have := fLo_mono y h; omega

/-- A claim keeps mapped memory mapped. -/
theorem fill_kept (mul : BitVec 192 → BitVec 192 → BitVec 192) (y : FillLayout) (c : Claim)
    (d : DataMem) : Kept d (fillEff mul y c d) := by
  rw [fillEff, loopEff]
  generalize List.range' c.start (c.stop - c.start) = l
  induction l generalizing d with
  | nil => exact fun _ h ↦ h
  | cons i l ih => exact fun p h ↦ ih _ p (kept_writeBytes _ _ _ _ p h)

/-- **The invariant reads no byte that a claim writes**: the words and the constant lie outside
the output, and the tables stay mapped. -/
theorem fill_invFrame [Kraken.Labels] (y : FillLayout) : InvFrame (FillInv y) (fillW y) := by
  intro d d' h hk hs
  have hout : ∀ q, ¬ y.Out q → d'.get? q = d.get? q := fun q hq ↦
    hs q fun ⟨c, hc⟩ ↦ hq hc.out
  exact ⟨fun w hw ↦ (h.words w hw).of_agree fun i hi ↦ hout _ ((h.words_apart w hw).2 i hi),
    h.ok, fun i hi ↦ hk _ (h.out_mapped i hi), fun i hi ↦ hk _ (h.high_mapped i hi),
    fun i hi ↦ hk _ (h.low_mapped i hi),
    h.const_word.of_agree fun i hi ↦ hout _ (h.const_apart i hi), h.const_aligned,
    h.words_apart, h.const_apart, h.env_lt⟩

theorem fill_commute (mul : BitVec 192 → BitVec 192 → BitVec 192) {y : FillLayout} {cell : BitVec 64}
    (hok : FillOk y) (hcell : ∀ i < 8, ¬ y.Out (cell + BitVec.ofNat 64 i) ∧
      ¬ y.Reads (cell + BitVec.ofNat 64 i)) :
    Commute (fillEff mul y) :=
  commute_of_raceFree (fill_confined mul hok hcell) (fill_raceFree hok)

/-! ## The site -/

/-- The output after the dispatch: every byte of the `n` entries at `base` is the entry's, read
from `m`'s tables, every other byte as it was, outside `drain`'s unstated bytes (`DrainFrame`); the
callee-saved registers are kept. -/
def FillPost (mul : BitVec 192 → BitVec 192 → BitVec 192) (y : FillLayout) (S : Nat) (σ : RtState)
    (T : Nat) (lines : Nat → BitVec 64 × Nat) (m m' : MachineData) : Prop :=
  (∀ p, ¬ DrainFrame S σ T lines m p → m'.dmem.get? p =
    if y.Out p then some (fillByte mul y m.dmem p) else m.dmem.get? p) ∧ Saved m m' ∧ m'.df = false

/-- The chunks of all the tasks cover the output. -/
theorem fLo_tasks {y : FillLayout} (hok : FillOk y) : fLo y y.tasks = y.n := by
  have hw : 0 < y.width := Nat.mul_pos hok.rows_pos hok.L_pos
  simp only [fLo, FillLayout.tasks]
  have h1 := Nat.div_add_mod (y.n + y.width - 1) y.width
  have h2 := Nat.mod_lt (y.n + y.width - 1) hw
  generalize y.width * ((y.n + y.width - 1) / y.width) = x at *
  omega

/-- **`fill_eq_table`'s dispatch**: under the pool's contract for race-free jobs and the
trampoline's contract, `drain`, entered with the job published, the counter at `0`, the job's
invariant (`FillInv`), the runtime's state and the workers' scratches in place, the job's bytes and
its stack off them (`OffRt`), and its stack apart from the job's bytes, leaves the output's entries
`fillEntry` (`FillPost`). -/
theorem fill_site [Host] {rt : Runtime} {S off : Nat} {cell : BitVec 64}
    (hd : DrainSpecRaceFree rt S cell off) {σ : RtState} {tbs : Nat → BitVec 64}
    {lines : Nat → BitVec 64 × Nat}
    {T w0 : Nat} {vt : BitVec 64} (mul : BitVec 192 → BitVec 192 → BitVec 192) {y : FillLayout}
    (hok : FillOk y)
    (hcell : ∀ i < 8, ¬ y.Out (cell + BitVec.ofNat 64 i) ∧ ¬ y.Reads (cell + BitVec.ofNat 64 i))
    (hjob : JobSpec rt S T tbs off (fillJob y vt) cell (FillInv y) (FillJ y) (fun _ _ ↦ True) (fillEff mul y) Eq) :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre S T (fillJob y vt) cell 0 w0 m ∧ FillInv y m.dmem ∧
        RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
        (∀ p, FillJ y p ∨ scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p) ∧
        ∀ p, scratchRet m (S + drainFrame) p → ¬ FillJ y p)
      (FillPost mul y S σ T lines) := by
  have he := fill_commute mul hok hcell
  intro m hP
  refine (hd T _ 0 w0 _ Eq _ _ _ _ _ _ _ _ _ σ tbs lines (upToBlocks_eq _) hjob (fill_confined mul hok hcell)
    (fill_invFrame y) (readyFrame_true _) (invSame_eq _) (readySame_eq _) (freeFrame_none _ _ _)
    (fill_raceFree hok) (fun _ h ↦ h.elim) he.upTo m
    ⟨hP.1, hP.2.1, allReady_true _ _ _ _, hP.2.2⟩).mono ?_
  refine fun _ hpo ↦ hpo.imp_left ?_
  rintro ⟨hpc, hsp, hpost⟩
  refine ⟨hpc, hsp, ?_⟩
  obtain ⟨⟨cs, d, ht, rfl, hso⟩, hsv⟩ := hpost.inOrder (upToBlocks_eq _) he.upTo
  refine ⟨fun p hp ↦ ?_, hsv⟩
  rw [hso p fun h ↦ hp (show DrainFrame S σ T lines m p from
      h.imp_right (·.imp_right (·.resolve_left id))), fillEff, ht.runClaims_loop, Nat.sub_zero,
    get?_fillTasks mul hok]
  have hiff : FInTasks y 0 (0 + (fillJob y vt).tasks) p ↔ y.Out p := by
    simp only [FInTasks, FillLayout.Out, InRange, Nat.zero_add, fillJob]
    rw [fLo_tasks hok]
    simp [fLo]
  by_cases h : y.Out p
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' ↦ h (hiff.mp h')), ite_eq_right h]

/-- **Entry `j` of the output is `fillEntry`** of the tables `drain` was entered with, when its
bytes are outside `DrainFrame`. -/
theorem FillPost.entry {mul : BitVec 192 → BitVec 192 → BitVec 192} {y : FillLayout} {S T : Nat}
    {σ : RtState} {lines : Nat → BitVec 64 × Nat} {m m' : MachineData} (hok : FillOk y)
    (h : FillPost mul y S σ T lines m m') {j : Nat} (hj : j < y.n)
    (hf : ∀ i < 24, ¬ DrainFrame S σ T lines m (y.base + BitVec.ofNat 64 (24 * j + i))) :
    WordAt m'.dmem (y.base + BitVec.ofNat 64 (24 * j)) 24 (fillEntry mul y m.dmem j).toNat := by
  have hb := hok.base_lt
  refine wordAt_of_digits (BitVec.isLt (fillEntry mul y m.dmem j)) fun i hi ↦ ?_
  have ha : y.base + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 i =
      y.base + BitVec.ofNat 64 (24 * j + i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hk : (y.base + BitVec.ofNat 64 (24 * j + i) - y.base).toNat = 24 * j + i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  rw [ha, h.1 _ (hf i hi), ite_eq_left (by simp only [FillLayout.Out, InRange]; rw [hk]; omega),
    fillByte, hk, show (24 * j + i) / 24 = j by omega, show (24 * j + i) % 24 = i by omega]
  rfl

<<<<<<< HEAD
||||||| dd734fad7d
/-! ## The model

The link to `ProverAsm.Mle`'s `fill_eq_table` model needs the field library (`FieldE`), on another
branch, and lands after it is merged. Its statement, with `F192.toBV` the 192-bit word of an `F192`
(limb `k` in bits `64k` to `64k + 63`) and `mul a b := F192.toBV (FieldE.mul (ofBV a) (ofBV b))`
(`mul4`'s lane `l` is `FieldE.mul` of the lanes, `FieldE.mul4_eq`):

```text
theorem fill_site_model … (h : FillPost mul y S m m')
    (hlow : ∀ l < y.L, word192 m.dmem (y.lp + 24·l) = F192.toBV (F192.ofE (eqTable (r.take 10)).getD l 0))
    (hhigh : ∀ k < y.H, word192 m.dmem (y.hp + 24·k) =
      F192.toBV (F192.ofE (fillEqTable threads (r.drop 10) seed uninit k)))
    (hn : y.n = 2 ^ r.length) (hbig : ¬ 2 ^ r.length < eqParLen) (hL : y.L = 2 ^ 10)
    (hrows : y.rows = recommendedChunkSize threads y.H) {j} (hj : j < y.n) (hf : …) :
    WordAt m'.dmem (y.base + 24·j) 24 (F192.toBV (F192.ofE (fillEqTable threads r seed out j))).toNat
```

by `FillPost.entry`, `FieldE.toE_mul` and `fillEqTable`'s unfolding at a large table with
`tensorFill_value` (entry `j` is `high[j / L]·low[j % L]`, for any chunk width), then
`fillEqTable_eq`: the word is `seed·eq(r, j)`.
-/

=======
/-! ## The model

The link to `ProverAsm.Mle`'s `fill_eq_table` model needs the field library (`FieldE`), on another
branch, and lands after it is merged. Its statement, with `F192.toBV` the 192-bit word of an `F192`
(limb `k` in bits `64k` to `64k + 63`) and `mul a b := F192.toBV (FieldE.mul (ofBV a) (ofBV b))`
(`mul4`'s lane `l` is `FieldE.mul` of the lanes, `FieldE.mul4_eq`):

```text
theorem fill_site_model … (h : FillPost mul y S σ T lines m m')
    (hlow : ∀ l < y.L, word192 m.dmem (y.lp + 24·l) = F192.toBV (F192.ofE (eqTable (r.take 10)).getD l 0))
    (hhigh : ∀ k < y.H, word192 m.dmem (y.hp + 24·k) =
      F192.toBV (F192.ofE (fillEqTable threads (r.drop 10) seed uninit k)))
    (hn : y.n = 2 ^ r.length) (hbig : ¬ 2 ^ r.length < eqParLen) (hL : y.L = 2 ^ 10)
    (hrows : y.rows = recommendedChunkSize threads y.H) {j} (hj : j < y.n) (hf : …) :
    WordAt m'.dmem (y.base + 24·j) 24 (F192.toBV (F192.ofE (fillEqTable threads r seed out j))).toNat
```

by `FillPost.entry`, `FieldE.toE_mul` and `fillEqTable`'s unfolding at a large table with
`tensorFill_value` (entry `j` is `high[j / L]·low[j % L]`, for any chunk width), then
`fillEqTable_eq`: the word is `seed·eq(r, j)`.
-/

>>>>>>> cody/prover-fv/b-int
end

end ProverAsm.Runtime
