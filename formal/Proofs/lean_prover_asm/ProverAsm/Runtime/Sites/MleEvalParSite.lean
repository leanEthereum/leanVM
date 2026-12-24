module

public import ProverAsm.Runtime.Sites.FillEqTableSite
public import ProverAsm.Runtime.Reduce

/-!
# `mle_eval_par`'s dispatch on the machine

`primitives::multilinear::mle_eval_par(table, point)` on a large table sums the rows' values
`high[row]·dot_base(low, table's row).reduce()` by `parallel::map_reduce(rows, 0, eval, +)`, which
`drain_into_slots` runs: each worker folds the rows it claims into its own slot, and after `drain`
the dispatcher adds the slots. The pinned prover's dispatch, in `mle_eval_par`'s own frame,
publishes this job (`mleJob`) and calls `drain`:

- the environment `data` holds two words: the slots' view `s` (the slots' address, the width `1`
  and the count `T`, `num_threads()`) and the closures `cl`; the word at `cl` is the map closure's
  captures `mc`: the vectors `high` (`F192`s) and `low` (`Weights8`s, each a capacity, a pointer and
  a length), the table's address and length (`F64`s), and the address of the byte `low_vars`;
- a slot is 128 bytes: an `Option<F192>`, its tag word then the value's three limbs;
- the vtable `.Lanon.b200fe83cd96b2f76967ecd9681daf6d.2` holds no drop, size `16`, alignment `8`,
  the `call_once` shim and the trampoline `mleTrampoline` twice (`MleVtableAt`);
- the task count is `rows = table.len() >> low_vars`.

A claim of the worker `w < T` takes its slot (`Option::take`), folds the values `ev d i` of its rows
into it by `+` (XOR of the 192-bit words), and puts back `Some` of the sum (`mleEff`): the slot's
value `(old if the tag is set, else 0) ^ ev(start) ^ … ^ ev(stop - 1)`, its tag word `1`. `ev` is
the row's value, read from memory: it reads only `high`, `low` and the table (`EvLocal`), which no
claim writes. A claim's footprint is its worker's slot, so concurrent claims (different workers) do
not race and commute (`mle_confined`, `mle_raceFree`).

The job's invariant (`MleInv`) is the environment's words, the slots and the tables mapped, the
slots not wrapping around and apart from the tables, and the trampoline's 16-byte constant
`.LCPI756_0` in place; the job's bytes (`MleJ`) are those. The invariant reads no byte that a
claim writes (`mle_invFrame`).

`mle_site`: under `DrainSpecRaceFree` and the trampoline's contract (`JobSpec`, the one hypothesis
left: the machine proof of the trampoline), `drain` changes no byte outside the slots, the scratch
stack and the counter, and the slots' values (`slotVals`: a slot with its tag clear is `0`) combine
by XOR, in worker order as the dispatcher combines them, to their combine before `drain` XOR the
values of every row (`MlePost`); from empty slots, to the values of every row (`mle_site_empty`).
-/

namespace ProverAsm.Runtime

open NativeRustcX64
open Classical

@[expose] public section

/-! ## The job -/

/-- The trampoline: `drain_into_slots`'s closure for `mle_eval_par`'s `map_reduce`. -/
def mleTrampoline : Label :=
  "_RNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192NCINvB4_10map_reduceBJ_NCNvNtBP_11multilinear12mle_eval_pars_0NCB29_0NCB29_s0_0E0Es_0BP_"

/-- The closure's `call_once` vtable shim. -/
def mleCallOnce : Label :=
  "_RNSNvYNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192NCINvB9_10map_reduceBO_NCNvNtBU_11multilinear12mle_eval_pars_0NCB2e_0NCB2e_s0_0E0Es_0INtNtNtCskADBYZwJmSU_4core3ops8function6FnOnceTjjEE9call_once6vtableBU_"

/-- The row's evaluation (`mle_eval_par::{closure#0}`), which the trampoline calls per row. -/
def mleEval : Label := "_RNCNvNtCs7VU6Pm764Vb_21primitives_x86v3clmul11multilinear12mle_eval_par0B5_"

/-- The row evaluation's 16-byte constant (`.rodata.cst16`), which it reads by `vmovdqa`. -/
def mleConst : Label := ".LCPI756_0"

/-- The constant's contents in the pinned assembly, little-endian: `G_SPILL_256`'s low 16 bytes
`0, 27, 45, 54, 90, 65, 119, 108, 175, 180, 130, 153, 245, 238, 216, 195`. -/
def mleConstWord : Nat := 0xc3d8eef59982b4af6c77415a362d1b00

/-- The `tls_index` of the trampoline's local-dynamic access to `WORKER_ID` (`…@TLSLD`), which it
passes to `__tls_get_addr`. -/
def mleTlsIndex : Label :=
  "_RNvNCNKNvCsbEINLP2WzYj_8parallel9WORKER_ID0s_023___RUST_STD_INTERNAL_VAL@TLSLD"

/-- `WORKER_ID`'s offset in its module's block of thread-local storage (`…@DTPOFF`). -/
def mleWorkerDtpoff : Label :=
  "_RNvNCNKNvCsbEINLP2WzYj_8parallel9WORKER_ID0s_023___RUST_STD_INTERNAL_VAL@DTPOFF"

/-- The vtable at `vt`, as the pinned assembly's `.rodata` holds it. -/
def MleVtableAt [Kraken.Labels] (d : DataMem) (vt : BitVec 64) : Prop :=
  WordAt d vt 8 0 ∧ WordAt d (vt + 8#64) 8 16 ∧ WordAt d (vt + 16#64) 8 8 ∧
    WordAt d (vt + 24#64) 8 (Kraken.label! mleCallOnce).toBitVec.toNat ∧
    WordAt d (vt + 32#64) 8 (Kraken.label! mleTrampoline).toBitVec.toNat ∧
    WordAt d (vt + 40#64) 8 (Kraken.label! mleTrampoline).toBitVec.toNat

/-- The dispatch's layout: the environment's addresses, the `T` slots at `slots`, `high` at `hp`
(`H` entries), the `W8` `Weights8`s of `low` at `wp`, the table at `tp` (`tl` words), and
`low_vars`. -/
structure MleLayout where
  data : BitVec 64
  s : BitVec 64
  cl : BitVec 64
  mc : BitVec 64
  highV : BitVec 64
  lowV : BitVec 64
  lvp : BitVec 64
  slots : BitVec 64
  hp : BitVec 64
  wp : BitVec 64
  tp : BitVec 64
  T : Nat
  H : Nat
  W8 : Nat
  tl : Nat
  lv : Nat

namespace MleLayout

/-- The task count: the table's rows, `tl >> lv`. -/
def rows (y : MleLayout) : Nat := y.tl / 2 ^ y.lv

/-- The 8-byte words the trampoline and the row evaluation read, with their values. -/
def words (y : MleLayout) : List (BitVec 64 × Nat) :=
  [(y.data, y.s.toNat), (y.data + 8#64, y.cl.toNat), (y.s, y.slots.toNat), (y.s + 8#64, 1),
    (y.s + 16#64, y.T), (y.cl, y.mc.toNat), (y.mc, y.highV.toNat), (y.mc + 8#64, y.lowV.toNat),
    (y.mc + 16#64, y.tp.toNat), (y.mc + 24#64, y.tl), (y.mc + 32#64, y.lvp.toNat),
    (y.highV + 8#64, y.hp.toNat), (y.highV + 16#64, y.H), (y.lowV + 8#64, y.wp.toNat),
    (y.lowV + 16#64, y.W8)]

/-- The slots' bytes. -/
def Slots (y : MleLayout) (p : BitVec 64) : Prop := InRange y.slots (128 * y.T) p

/-- The bytes the rows' values read: `high`, `low` and the table. -/
def Reads (y : MleLayout) (p : BitVec 64) : Prop :=
  InRange y.hp (24 * y.H) p ∨ InRange y.wp (192 * y.W8) p ∨ InRange y.tp (8 * y.tl) p

/-- Slot `w`'s address. -/
def slot (y : MleLayout) (w : Nat) : BitVec 64 := y.slots + BitVec.ofNat 64 (128 * w)

end MleLayout

/-- The layout's conditions: the slots and the tables do not wrap around, the slots are apart from
what the rows' values read, every row has its `high` entry, and a row of the table is the `8·W8`
words that `low`'s weights cover. -/
structure MleOk (y : MleLayout) : Prop where
  slots_lt : y.slots.toNat + 128 * y.T < 2 ^ 64
  apart : ∀ p, y.Slots p → ¬ y.Reads p
  rows_le : y.rows ≤ y.H
  lv_eq : 2 ^ y.lv = 8 * y.W8
  hp_lt : y.hp.toNat + 24 * y.H < 2 ^ 64
  wp_lt : y.wp.toNat + 192 * y.W8 < 2 ^ 64
  tp_lt : y.tp.toNat + 8 * y.tl < 2 ^ 64

/-- The job's invariant: the environment's words and the byte `low_vars`, the layout's conditions,
the slots and the tables mapped, the constant in place and 16-aligned, the `tls_index` of `WORKER_ID`
(offset `0`, local-dynamic) mapped, the words, the byte, the constant and the `tls_index` not
wrapping around and apart from the slots, and the groups of words the code reads together (the
environment, the view, the captures, the vectors' headers) not wrapping around. -/
structure MleInv [Kraken.Labels] (y : MleLayout) (d : DataMem) : Prop where
  words : ∀ w ∈ y.words, WordAt d w.1 8 w.2
  lv_byte : WordAt d y.lvp 1 y.lv
  ok : MleOk y
  slots_mapped : Mapped d y.slots (128 * y.T)
  high_mapped : Mapped d y.hp (24 * y.H)
  low_mapped : Mapped d y.wp (192 * y.W8)
  table_mapped : Mapped d y.tp (8 * y.tl)
  const_mapped : Mapped d (addrOf mleConst) 16
  const_val : WordAt d (addrOf mleConst) 16 mleConstWord
  const_aligned : (addrOf mleConst).toNat % 16 = 0
  words_apart : ∀ w ∈ y.words, w.1.toNat + 8 ≤ 2 ^ 64 ∧
    ∀ i < 8, ¬ y.Slots (w.1 + BitVec.ofNat 64 i)
  lv_apart : ¬ y.Slots y.lvp
  const_apart : ∀ i < 16, ¬ y.Slots (addrOf mleConst + BitVec.ofNat 64 i)
  tls_mapped : Mapped d (addrOf mleTlsIndex) 16
  tls_noWrap : NoWrap (addrOf mleTlsIndex) 16
  tls_off : WordAt d (addrOf mleTlsIndex + 8#64) 8 0
  tls_apart : ∀ i < 16, ¬ y.Slots (addrOf mleTlsIndex + BitVec.ofNat 64 i)
  groups_noWrap : y.data.toNat + 16 ≤ 2 ^ 64 ∧ y.s.toNat + 24 ≤ 2 ^ 64 ∧ y.mc.toNat + 40 ≤ 2 ^ 64 ∧
    y.highV.toNat + 24 ≤ 2 ^ 64 ∧ y.lowV.toNat + 24 ≤ 2 ^ 64

/-- The job's bytes, which the trampoline's stack must not hold, and which are not the runtime's:
those the invariant names, and the running thread's `WORKER_ID` at `cell`, which the trampoline
reads after its call of `__tls_get_addr`. -/
def MleJ [Kraken.Labels] (y : MleLayout) (cell : BitVec 64) (p : BitVec 64) : Prop :=
  y.Slots p ∨ y.Reads p ∨ (∃ w ∈ y.words, InRange w.1 8 p) ∨ InRange y.lvp 1 p ∨
    InRange (addrOf mleConst) 16 p ∨ InRange (addrOf mleTlsIndex) 16 p ∨ InRange cell 8 p

/-- The job that the dispatch publishes. -/
def mleJob [Kraken.Labels] (y : MleLayout) (vt : BitVec 64) : Job :=
  ⟨y.data, vt, y.rows, Kraken.label! mleTrampoline⟩

/-- The vtable gives the job's trampoline: with the pool's job words, `JobAt`. -/
theorem mle_jobAt [Kraken.Labels] {d : DataMem} {p vt : BitVec 64} {y : MleLayout} (h0 : y.data ≠ 0)
    (hd : WordAt d (p + BitVec.ofNat 64 poolJob) 8 y.data.toNat)
    (hv : WordAt d (p + BitVec.ofNat 64 (poolJob + 8)) 8 vt.toNat)
    (hn : WordAt d (p + BitVec.ofNat 64 (poolJob + 16)) 8 y.rows)
    (hvt : MleVtableAt d vt) (hnw : NoWrap vt (vtableCall + 8)) :
    JobAt p (mleJob y vt) d :=
  ⟨h0, hd, hv, hn, hvt.2.2.2.2.2, hnw⟩

/-! ## The claims' effect -/

/-- The rows' values read only what `Reads` names. -/
def EvLocal (y : MleLayout) (ev : DataMem → Nat → BitVec 192) : Prop :=
  ∀ d d', (∀ q, y.Reads q → d.get? q = d'.get? q) → ∀ i < y.rows, ev d i = ev d' i

/-- A slot's value: the value's three limbs if the tag's low bit is set, else `0`. -/
def slotVal (d : DataMem) (a : BitVec 64) : BitVec 192 :=
  if wordOf d a 8 % 2 = 1 then word192 d (a + 8#64) else 0

/-- The XOR of the values of the rows `start` to `stop`, in order. -/
def xorFold (v : Nat → BitVec 192) (start stop : Nat) : BitVec 192 :=
  (List.range' start (stop - start)).foldl (fun acc i ↦ acc ^^^ v i) 0

/-- The 32 bytes the trampoline puts back in a slot: the tag word `1`, then the value. -/
def slotBytes (acc : BitVec 192) (i : Nat) : UInt8 :=
  if i < 8 then (if i = 0 then 1 else 0) else byte192 acc (i - 8)

/-- A claim: on a claim a dispatch makes, its worker's slot becomes `Some` of the slot's value XOR
its rows' values. -/
noncomputable def mleEff (ev : DataMem → Nat → BitVec 192) (y : MleLayout) (c : Claim) (d : DataMem) :
    DataMem :=
  if ClaimOf y.T y.rows c then
    writeBytes d (y.slot c.worker)
      (slotBytes (slotVal d (y.slot c.worker) ^^^ xorFold (ev d) c.start c.stop)) 32
  else d

/-- A claim's footprint: its worker's slot. -/
def mleW (y : MleLayout) (c : Claim) (p : BitVec 64) : Prop :=
  c.worker < y.T ∧ InRange (y.slot c.worker) 32 p

/-- What a claim reads: the tables and its worker's slot. -/
def mleR (y : MleLayout) (c : Claim) (p : BitVec 64) : Prop := y.Reads p ∨ mleW y c p

theorem sub_slot (a : BitVec 64) (i : Nat) (hi : i < 32) :
    (a + BitVec.ofNat 64 i - a).toNat = i := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem inRange_slot {a : BitVec 64} {i : Nat} (hi : i < 32) :
    InRange a 32 (a + BitVec.ofNat 64 i) := by
  simp only [InRange]; rw [sub_slot a i hi]; exact hi

/-- Folds that agree on the list's members agree. -/
theorem foldl_congr_mem {β : Type} {f g : β → Nat → β} :
    ∀ {l : List Nat}, (∀ acc, ∀ i ∈ l, f acc i = g acc i) → ∀ a, l.foldl f a = l.foldl g a
  | [], _, _ => rfl
  | i :: l, h, a => by
    rw [List.foldl_cons, List.foldl_cons, h a i (List.mem_cons_self ..)]
    exact foldl_congr_mem (fun acc j hj ↦ h acc j (List.mem_cons_of_mem _ hj)) _

theorem slot_in {y : MleLayout} (hok : MleOk y) {w : Nat} (hw : w < y.T) {p : BitVec 64}
    (h : InRange (y.slot w) 32 p) : y.Slots p := by
  have := hok.slots_lt
  simp only [MleLayout.Slots, MleLayout.slot, InRange] at h ⊢
  bv_omega

theorem slot_apart {y : MleLayout} (hok : MleOk y) {w w' : Nat} (hw : w < y.T) (hw' : w' < y.T)
    (hne : w ≠ w') {p : BitVec 64} (h : InRange (y.slot w) 32 p) :
    ¬ InRange (y.slot w') 32 p := by
  have := hok.slots_lt
  simp only [MleLayout.slot, InRange] at h ⊢
  intro h'
  have hw1 : 128 * w + 128 ≤ 128 * y.T := by omega
  have hw2 : 128 * w' + 128 ≤ 128 * y.T := by omega
  rcases Nat.lt_or_gt_of_ne hne with hl | hl <;> bv_omega

theorem get?_mleEff (ev : DataMem → Nat → BitVec 192) (y : MleLayout) (c : Claim) (d : DataMem)
    (p : BitVec 64) :
    (mleEff ev y c d).get? p =
      if ClaimOf y.T y.rows c ∧ InRange (y.slot c.worker) 32 p then
        some (slotBytes (slotVal d (y.slot c.worker) ^^^ xorFold (ev d) c.start c.stop)
          (p - y.slot c.worker).toNat)
      else d.get? p := by
  unfold mleEff
  by_cases hc : ClaimOf y.T y.rows c
  · rw [ite_eq_left hc, get?_writeBytes _ _ _ _ _ (by decide)]
    simp only [hc, true_and, InRange]
  · rw [ite_eq_right hc, ite_eq_right fun h ↦ hc h.1]

/-- A slot's value reads its 32 bytes. -/
theorem slotVal_congr {d d' : DataMem} {a : BitVec 64}
    (h : ∀ i < 32, d.get? (a + BitVec.ofNat 64 i) = d'.get? (a + BitVec.ofNat 64 i)) :
    slotVal d a = slotVal d' a := by
  have h8 : wordOf d a 8 = wordOf d' a 8 := wordOf_congr fun i hi ↦ h i (by omega)
  have h24 : wordOf d (a + 8#64) 24 = wordOf d' (a + 8#64) 24 := wordOf_congr fun i hi ↦ by
    have e : a + 8#64 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (8 + i) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [e]; exact h _ (by omega)
  simp only [slotVal, word192, h8, h24]

/-- The slot's bytes as written read back its value, tag set. -/
theorem slotVal_written {d : DataMem} {a : BitVec 64} (acc : BitVec 192)
    (h : ∀ i < 32, d.get? (a + BitVec.ofNat 64 i) = some (slotBytes acc i)) :
    slotVal d a = acc := by
  have h8 : WordAt d a 8 1 := wordAt_of_digits (by decide) fun i hi ↦ by
    rw [h i (by omega), slotBytes, ite_eq_left hi]
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rfl
    · rw [ite_eq_right (by omega), Nat.div_eq_of_lt (Nat.one_lt_pow (by omega) (by decide))]; rfl
  have h24 : WordAt d (a + 8#64) 24 acc.toNat := wordAt_of_digits acc.isLt fun i hi ↦ by
    have e : a + 8#64 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (8 + i) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [e, h _ (by omega), slotBytes, ite_eq_right (by omega), show 8 + i - 8 = i by omega]
    rfl
  rw [slotVal, h8.2, ite_eq_left (by decide), word192, h24.2, BitVec.ofNat_toNat,
    BitVec.setWidth_eq]

/-! ## Footprints -/

/-- **The claims are confined to their slots**, read the tables and their slot, and leave the
dispatcher's `WORKER_ID` word. -/
theorem mle_confined (ev : DataMem → Nat → BitVec 192) {y : MleLayout} {cell : BitVec 64}
    (hev : EvLocal y ev)
    (hcell : ∀ i < 8, ¬ y.Slots (cell + BitVec.ofNat 64 i) ∧ ¬ y.Reads (cell + BitVec.ofNat 64 i))
    (hok : MleOk y) :
    Confined (mleEff ev y) (mleW y) (mleR y) cell := by
  refine ⟨fun c d p hp ↦ ?_, fun c d d' hdd p hp ↦ ?_, fun c i hi ↦ ⟨fun hw ↦ ?_, fun hr ↦ ?_⟩⟩
  · rw [get?_mleEff, ite_eq_right fun h ↦ hp ⟨h.1.2.2, h.2⟩]
  · rw [get?_mleEff, get?_mleEff]
    by_cases hc : ClaimOf y.T y.rows c ∧ InRange (y.slot c.worker) 32 p
    · rw [ite_eq_left hc, ite_eq_left hc,
        slotVal_congr (fun i hi ↦ hdd _ (.inr ⟨hc.1.2.2, by
          exact inRange_slot (by omega)⟩))]
      congr 3
      unfold xorFold
      refine foldl_congr_mem (fun acc i hi ↦ ?_) _
      rw [List.mem_range'_1] at hi
      rw [hev d d' (fun q hq ↦ hdd q (.inl (.inl hq))) i (by have := hc.1.2.1; omega)]
    · rw [ite_eq_right hc, ite_eq_right hc, hdd p (.inr hp)]
  · exact (hcell i hi).1 (slot_in hok hw.1 hw.2)
  · rcases hr with hr | hw
    · exact (hcell i hi).2 hr
    · exact (hcell i hi).1 (slot_in hok hw.1 hw.2)

/-- **Concurrent claims do not race**: different workers have different slots, apart from the
tables. -/
theorem mle_raceFree {y : MleLayout} (hok : MleOk y) :
    RaceFree (mleW y) (mleR y) (fun _ ↦ False) := by
  intro c c' hc p hw hw'
  have hW' : ∀ hw' : mleW y c' p, False := fun hw' ↦
    slot_apart hok hw.1 hw'.1 hc.1 hw.2 hw'.2
  rcases hw' with hr | hw'
  · rcases hr with hr | hw'
    · exact hok.apart p (slot_in hok hw.1 hw.2) hr
    · exact hW' hw'
  · exact hW' hw'

theorem mle_kept (ev : DataMem → Nat → BitVec 192) (y : MleLayout) (c : Claim) (d : DataMem) :
    Kept d (mleEff ev y c d) := by
  unfold mleEff
  split
  · exact kept_writeBytes _ _ _ _
  · exact fun _ h ↦ h

/-- **The invariant reads no byte that a claim writes**. -/
theorem mle_invFrame [Kraken.Labels] (y : MleLayout) : InvFrame (MleInv y) (mleW y) := by
  intro d d' h hk hs
  have hout : ∀ q, ¬ y.Slots q → d'.get? q = d.get? q := fun q hq ↦
    hs q fun ⟨c, hc⟩ ↦ hq (slot_in h.ok hc.1 hc.2)
  exact ⟨fun w hw ↦ (h.words w hw).of_agree fun i hi ↦ hout _ ((h.words_apart w hw).2 i hi),
    h.lv_byte.of_agree fun i hi ↦ by
      obtain rfl : i = 0 := by omega
      rw [BitVec.add_zero]; exact hout _ h.lv_apart,
    h.ok, fun i hi ↦ hk _ (h.slots_mapped i hi), fun i hi ↦ hk _ (h.high_mapped i hi),
    fun i hi ↦ hk _ (h.low_mapped i hi), fun i hi ↦ hk _ (h.table_mapped i hi),
    fun i hi ↦ hk _ (h.const_mapped i hi),
    h.const_val.of_agree fun i hi ↦ hout _ (h.const_apart i hi), h.const_aligned, h.words_apart,
    h.lv_apart, h.const_apart, fun i hi ↦ hk _ (h.tls_mapped i hi), h.tls_noWrap,
    h.tls_off.of_agree fun i hi ↦ hout _ (by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact h.tls_apart (8 + i) (by omega)), h.tls_apart, h.groups_noWrap⟩

/-- The invariant reads only the words, the byte `low_vars`, the constant and the `tls_index` (and
what it needs mapped): a memory that keeps mapped memory mapped and agrees on those bytes keeps
it. -/
theorem MleInv.of_agree [Kraken.Labels] {y : MleLayout} {d d' : DataMem} (h : MleInv y d)
    (hk : Kept d d')
    (ha : ∀ p, ((∃ w ∈ y.words, InRange w.1 8 p) ∨ InRange y.lvp 1 p ∨
      InRange (addrOf mleConst) 16 p ∨ InRange (addrOf mleTlsIndex) 16 p) →
      d'.get? p = d.get? p) : MleInv y d' := by
  have hin : ∀ (a : BitVec 64) (n i : Nat), i < n → InRange a n (a + BitVec.ofNat 64 i) :=
    fun a n i hi ↦ by
      rw [InRange, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi
  exact ⟨fun w hw ↦ (h.words w hw).of_agree fun i hi ↦ ha _ (.inl ⟨w, hw, hin _ _ _ hi⟩),
    h.lv_byte.of_agree fun i hi ↦ ha _ (.inr (.inl (hin _ _ _ hi))),
    h.ok, fun i hi ↦ hk _ (h.slots_mapped i hi), fun i hi ↦ hk _ (h.high_mapped i hi),
    fun i hi ↦ hk _ (h.low_mapped i hi), fun i hi ↦ hk _ (h.table_mapped i hi),
    fun i hi ↦ hk _ (h.const_mapped i hi),
    h.const_val.of_agree fun i hi ↦ ha _ (.inr (.inr (.inl (hin _ _ _ hi)))), h.const_aligned,
    h.words_apart, h.lv_apart, h.const_apart, fun i hi ↦ hk _ (h.tls_mapped i hi), h.tls_noWrap,
    h.tls_off.of_agree fun i hi ↦ ha _ (.inr (.inr (.inr (by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hin _ _ _ (by omega))))), h.tls_apart, h.groups_noWrap⟩

theorem mle_commute (ev : DataMem → Nat → BitVec 192) {y : MleLayout} {cell : BitVec 64}
    (hev : EvLocal y ev)
    (hcell : ∀ i < 8, ¬ y.Slots (cell + BitVec.ofNat 64 i) ∧ ¬ y.Reads (cell + BitVec.ofNat 64 i))
    (hok : MleOk y) : Commute (mleEff ev y) :=
  commute_of_raceFree (mle_confined ev hev hcell hok) (mle_raceFree hok)

/-! ## The slots as a reduction -/

/-- The slots' values, `0` past the `T` slots. -/
def slotVals (y : MleLayout) (d : DataMem) (w : Nat) : BitVec 192 :=
  if w < y.T then slotVal d (y.slot w) else 0

/-- The XOR fold from a value is the value XOR the fold from `0`. -/
theorem foldl_xor (v : Nat → BitVec 192) (l : List Nat) (a : BitVec 192) :
    l.foldl (fun acc i ↦ acc ^^^ v i) a = a ^^^ l.foldl (fun acc i ↦ acc ^^^ v i) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons i l ih =>
    have h0 : (0 : BitVec 192) ^^^ v i = v i := (commOp_xor 192).e_op _
    rw [List.foldl_cons, List.foldl_cons, ih, ih (0 ^^^ v i), h0, BitVec.xor_assoc]

/-- **A claim is a step of the reduction** on the slots' values, with the rows' values of a memory
that agrees on the tables. -/
theorem slotVals_mleEff (ev : DataMem → Nat → BitVec 192) {y : MleLayout} (hok : MleOk y)
    (hev : EvLocal y ev) {d0 : DataMem} {c : Claim} (hc : ClaimOf y.T y.rows c) {d : DataMem}
    (hd : ∀ q, y.Reads q → d.get? q = d0.get? q) :
    slotVals y (mleEff ev y c d) =
      reduceClaim (fun a b ↦ a ^^^ b) (ev d0) c (slotVals y d) := by
  funext w
  simp only [slotVals, reduceClaim]
  by_cases hw : w = c.worker
  · subst hw
    rw [ite_eq_left hc.2.2, ite_eq_left rfl, ite_eq_left hc.2.2]
    rw [slotVal_written _ fun i hi ↦ by
      rw [get?_mleEff, ite_eq_left ⟨hc, by
        exact inRange_slot (by omega)⟩,
        sub_slot _ _ hi]]
    rw [fold, List.foldl_map, foldl_xor, xorFold]
    congr 1
    refine foldl_congr_mem (fun acc i hi ↦ ?_) _
    rw [List.mem_range'_1] at hi
    rw [hev d d0 hd i (by have := hc.2.1; omega)]
  · rw [ite_eq_right hw]
    by_cases hwT : w < y.T
    · rw [ite_eq_left hwT, ite_eq_left hwT]
      refine slotVal_congr fun i hi ↦ ?_
      rw [get?_mleEff, ite_eq_right fun h ↦ slot_apart hok hc.2.2 hwT (Ne.symm hw) h.2 (by
        exact inRange_slot (by omega))]
    · rw [ite_eq_right hwT, ite_eq_right hwT]

/-- The claims of a tiling are the reduction's claims on the slots' values. -/
theorem slotVals_runClaims (ev : DataMem → Nat → BitVec 192) {y : MleLayout} (hok : MleOk y)
    (hev : EvLocal y ev) (d0 : DataMem) :
    ∀ (cs : List Claim) (d : DataMem), (∀ c ∈ cs, ClaimOf y.T y.rows c) →
      (∀ q, y.Reads q → d.get? q = d0.get? q) →
      slotVals y (runClaims (mleEff ev y) cs d) =
        runClaims (reduceClaim (fun a b ↦ a ^^^ b) (ev d0)) cs (slotVals y d)
  | [], _, _, _ => rfl
  | c :: cs, d, hcs, hd => by
    simp only [runClaims]
    have hc := hcs c (List.mem_cons_self ..)
    rw [← slotVals_mleEff ev hok hev hc hd]
    refine slotVals_runClaims ev hok hev d0 cs _ (fun c' h ↦ hcs c' (List.mem_cons_of_mem _ h))
      fun q hq ↦ ?_
    rw [get?_mleEff, ite_eq_right fun h ↦ hok.apart q (slot_in hok hc.2.2 h.2) hq, hd q hq]

/-! ## The site -/

/-- The slots after the dispatch: no byte outside the slots changes, outside `drain`'s unstated
bytes (`DrainFrame`), and, when the slots are outside those, their values combine (XOR in worker
order) to
their combine before `drain` XOR the values of the rows `0` to `rows`, read from `m`'s tables; the
callee-saved registers are kept. -/
def MlePost (ev : DataMem → Nat → BitVec 192) (y : MleLayout) (S : Nat) (σ : RtState)
    (lines : Nat → BitVec 64 × Nat) (m m' : MachineData) : Prop :=
  (∀ p, ¬ DrainFrame S σ y.T lines m p → ¬ y.Slots p → m'.dmem.get? p = m.dmem.get? p) ∧
    ((∀ p, y.Slots p → ¬ DrainFrame S σ y.T lines m p) →
      combine (fun a b ↦ a ^^^ b) 0 y.T (slotVals y m'.dmem) =
        combine (fun a b ↦ a ^^^ b) 0 y.T (slotVals y m.dmem) ^^^
          fold (fun a b ↦ a ^^^ b) 0 ((List.range y.rows).map (ev m.dmem))) ∧
    Saved m m' ∧ m'.df = false

/-- **`mle_eval_par`'s dispatch**: under the pool's contract for race-free jobs and the
trampoline's contract, `drain`, entered with the job published, the counter at `0`, the job's
invariant (`MleInv`), the runtime's state and the workers' scratches in place, the job's bytes and
its stack off them (`OffRt`), and its stack apart from the job's bytes, folds every row's value into
the slots (`MlePost`). -/
theorem mle_site [Host] {rt : Runtime} {S off : Nat} {cell : BitVec 64}
    (hd : DrainSpecRaceFree rt S cell off) {σ : RtState} {tbs : Nat → BitVec 64}
    {lines : Nat → BitVec 64 × Nat}
    {w0 : Nat} {vt : BitVec 64} (ev : DataMem → Nat → BitVec 192) {y : MleLayout} (hok : MleOk y)
    (hev : EvLocal y ev)
    (hcell : ∀ i < 8, ¬ y.Slots (cell + BitVec.ofNat 64 i) ∧ ¬ y.Reads (cell + BitVec.ofNat 64 i))
    (hjob : JobSpec rt S y.T tbs off (mleJob y vt) cell (MleInv y) (MleJ y cell) (fun _ _ ↦ True)
      (mleEff ev y) Eq (fun _ ↦ [])) :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre S y.T (mleJob y vt) cell 0 w0 m ∧ MleInv y m.dmem ∧
        RtAt rt σ m.dmem ∧ TlsScratch σ y.T tbs off lines m.dmem ∧
        (∀ p, MleJ y cell p ∨ scratchRet m (S + drainFrame) p → OffRt σ y.T tbs off lines p) ∧
        ∀ p, scratchRet m (S + drainFrame) p → ¬ MleJ y cell p)
      (MlePost ev y S σ lines) := by
  have he := mle_commute ev hev hcell hok
  intro m hP
  refine (hd y.T _ 0 w0 _ Eq _ _ _ _ _ _ _ _ _ σ tbs lines _ (fun _ ↦ True) (upToBlocks_eq _) (hjob.in (fun _ ↦ rfl) _)
    (fun _ _ _ ↦ rfl) (mle_confined ev hev hcell hok)
    (mle_invFrame y) (readyFrame_true _) (invSame_eq _) (readySame_eq _) (freeFrame_none _ _ _)
    (mle_raceFree hok) (fun _ h ↦ h.elim) he.upTo m
    ⟨hP.1, hP.2.1, allReady_true _ _ _ _, heapPre_nil, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1, hP.2.2.2.2.2,
      fun _ _ ↦ trivial⟩).mono ?_
  refine fun st hpo ↦ hpo.imp_left ?_
  rintro ⟨hpc, hsp, hpost⟩
  refine ⟨hpc, hsp, ?_⟩
  obtain ⟨⟨cs, d, ht, rfl, hso⟩, hsv⟩ := hpost.inOrder (upToBlocks_eq _) he.upTo
  have hcs : ∀ c ∈ cs, ClaimOf y.T y.rows c := ht.claimOf
  -- The tasks' writes are in the slots.
  have hframe : ∀ (cs' : List Claim) (d' : DataMem), (∀ c ∈ cs', ClaimOf y.T y.rows c) →
      ∀ q, ¬ y.Slots q → (runClaims (mleEff ev y) cs' d').get? q = d'.get? q := by
    intro cs'
    induction cs' with
    | nil => intro _ _ _ _; rfl
    | cons c cs' ih =>
      intro d' hc q hq
      rw [runClaims, ih _ (fun c' h ↦ hc c' (List.mem_cons_of_mem _ h)) q hq, get?_mleEff,
        ite_eq_right fun h ↦ hq (slot_in hok (hc c (List.mem_cons_self ..)).2.2 h.2)]
  refine ⟨fun p hp hs ↦ by
    rw [hso p fun h ↦ hp (show DrainFrame S σ y.T lines m p from
      h.imp_right (·.imp_right (·.resolve_left id))), hframe cs _ hcs p hs], fun hf ↦ ?_, hsv⟩
  have hvals : slotVals y st.data.dmem = slotVals y (runClaims (mleEff ev y) cs m.dmem) := by
    funext w
    simp only [slotVals]
    split
    · refine slotVal_congr fun i hi ↦ hso _ (fun h ↦ hf _ (slot_in hok (by assumption) ?_)
        (show DrainFrame S σ y.T lines m _ from h.imp_right (·.imp_right (·.resolve_left id))))
      exact inRange_slot (by omega)
    · rfl
  rw [hvals, slotVals_runClaims ev hok hev m.dmem cs m.dmem hcs (fun _ _ ↦ rfl),
    ht.combine_reduce (commOp_xor 192), Nat.sub_zero, ← List.range_eq_range',
    fold_eq (commOp_xor 192)]
  rfl

/-- **From empty slots**, the slots' values combine to the XOR of every row's value: the
dispatcher clears every slot's tag before `drain`. -/
theorem mle_site_empty {ev : DataMem → Nat → BitVec 192} {y : MleLayout} {S : Nat} {σ : RtState}
    {lines : Nat → BitVec 64 × Nat} {m m' : MachineData} (h : MlePost ev y S σ lines m m')
    (hf : ∀ p, y.Slots p → ¬ DrainFrame S σ y.T lines m p)
    (hempty : ∀ w < y.T, wordOf m.dmem (y.slot w) 8 % 2 = 0) :
    combine (fun a b ↦ a ^^^ b) 0 y.T (slotVals y m'.dmem) =
      fold (fun a b ↦ a ^^^ b) 0 ((List.range y.rows).map (ev m.dmem)) := by
  have h0 : slotVals y m.dmem = fun _ ↦ 0 := by
    funext w
    simp only [slotVals, slotVal]
    split
    · rw [ite_eq_right (by have := hempty w (by assumption); omega)]
    · rfl
  rw [h.2.1 hf, h0, combine, fold_const (commOp_xor 192)]
  exact (commOp_xor 192).e_op _

end

end ProverAsm.Runtime
