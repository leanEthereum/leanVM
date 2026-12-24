module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueModel
public import ProverAsm.Runtime.Bytes
public import ProverAsm.Runtime.Order
public import ProverAsm.Heavy

/-!
# `AtInstance::value`'s accumulators in memory (x86-64)

`fold_reduce` keeps one accumulator per worker, `Slot(Option<F192Unreduced>)`, 128 bytes each
(`#[repr(align(128))]`; `shlq $7`, `1281`): the tag at `0` (`1` for `Some`, a quadword: the
allocation zeroes it, `movq $0`, `1373`–`1390`, a claim sets it, `movq $1, (%rcx)`), the value's
six qwords at `8` (`d0`), `24` (`d1`, `d2`) (`1555`–`1559`, the trampoline's `.LBB270_3`).

- `slotA buf w`: worker `w`'s accumulator; `slotQ d s j`, `slotTag d s`: its words in `d`;
- `slotDec`: its value, `uzero` unless the tag is `1`;
- `slotWrite d s tag u`: the tag word and `u`'s qwords written;
- `vEff`: **a claim's effect**, as the trampoline (`drain_into_slots`' closure) has it: the
  worker's accumulator, `uzero` if its tag's low half is not `1` (`cmpl $1`), XORed with the
  claim's tasks' values (`taskV`), the tag set to `1` if it was not; nothing for a worker not
  below `T` (a claim the dispatch never makes, so that the footprints are the `T` accumulators);
- `decT_runClaims`: with every tag `0` or `1` (`TagsOk`), the accumulators' values after claims run
  in order are `reduceClaim`'s.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.FieldE (F192 F192Unreduced mulUnreduced pair pair_lanes)

@[expose] public section

/-! ## An accumulator's words -/

/-- Worker `w`'s accumulator in the buffer `buf`. -/
def slotA (buf : BitVec 64) (w : Nat) : BitVec 64 := buf + BitVec.ofNat 64 (128 * w)

/-- Qword `j` of the value at the accumulator `s`. -/
def slotQ (d : DataMem) (s : BitVec 64) (j : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (wordOf d (s + BitVec.ofNat 64 (8 + 8 * j)) 8)

/-- The accumulator's tag word. -/
def slotTag (d : DataMem) (s : BitVec 64) : Nat := wordOf d s 8

/-- **The accumulator's value**: its six qwords if its tag is `1`, else `uzero`. -/
def slotDec (d : DataMem) (s : BitVec 64) : F192Unreduced :=
  if slotTag d s = 1 then ofQ (slotQ d s) else uzero

/-- The accumulator's 56 bytes: the tag word `tag`, then `u`'s qwords. -/
def slotBytes (tag : Nat) (u : F192Unreduced) (i : Nat) : UInt8 :=
  if i < 8 then UInt8.ofNat (tag / 256 ^ i) else UInt8.ofNat ((qOf u ((i - 8) / 8)).toNat / 256 ^ ((i - 8) % 8))

/-- The tag word `tag` and the value `u` written at the accumulator `s`. -/
def slotWrite (d : DataMem) (s : BitVec 64) (tag : Nat) (u : F192Unreduced) : DataMem :=
  writeBytes d s (slotBytes tag u) 56

/-- The accumulator's 56 bytes. -/
def SlotByte (s : BitVec 64) (p : BitVec 64) : Prop := InRange s 56 p

/-! ## A claim -/

/-- **The claim `c`'s effect**, the tasks' values `tv`, the `T` accumulators at `buf`: the
worker's accumulator, `uzero` if its tag's low four bytes are not `1`, XORed with the claim's
tasks' values; the tag `1` if those four bytes were not. A worker not below `T` changes nothing. -/
def vEff (buf : BitVec 64) (T : Nat) (tv : Nat → F192Unreduced) (c : Claim) (d : DataMem) :
    DataMem :=
  if c.worker < T then
    let s := slotA buf c.worker
    let full := wordOf d s 4 = 1
    slotWrite d s (if full then slotTag d s else 1)
      (fold uxor (if full then ofQ (slotQ d s) else uzero)
        ((List.range' c.start (c.stop - c.start)).map tv))
  else d

/-- Every accumulator below `T` has the tag `0` or `1`. -/
def TagsOk (buf : BitVec 64) (T : Nat) (d : DataMem) : Prop :=
  ∀ w < T, slotTag d (slotA buf w) = 0 ∨ slotTag d (slotA buf w) = 1

/-- The accumulators' values, below `T`. -/
def decT (buf : BitVec 64) (T : Nat) (d : DataMem) (w : Nat) : F192Unreduced :=
  if w < T then slotDec d (slotA buf w) else uzero

/-! ## Reads of a written accumulator -/

theorem sub_add_self (s x : BitVec 64) : (s + x - s) = x := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel]

theorem get?_slotWrite_in (d : DataMem) (s : BitVec 64) (tag : Nat) (u : F192Unreduced) {i : Nat}
    (hi : i < 56) :
    (slotWrite d s tag u).get? (s + BitVec.ofNat 64 i) = some (slotBytes tag u i) := by
  rw [slotWrite, get?_writeBytes _ _ _ _ _ (by decide), sub_add_self, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), ite_eq_left hi]

theorem get?_slotWrite_out (d : DataMem) (s : BitVec 64) (tag : Nat) (u : F192Unreduced)
    {p : BitVec 64} (hp : ¬ SlotByte s p) : (slotWrite d s tag u).get? p = d.get? p := by
  rw [slotWrite, get?_writeBytes _ _ _ _ _ (by decide), ite_eq_right (by exact hp)]

theorem kept_slotWrite (d : DataMem) (s : BitVec 64) (tag : Nat) (u : F192Unreduced) :
    Kept d (slotWrite d s tag u) := kept_writeBytes _ _ _ _

theorem add_add (s : BitVec 64) (a b : Nat) :
    s + BitVec.ofNat 64 a + BitVec.ofNat 64 b = s + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- The tag word reads back, for `tag < 2^64`. -/
theorem slotTag_slotWrite (d : DataMem) (s : BitVec 64) {tag : Nat} (ht : tag < 2 ^ 64)
    (u : F192Unreduced) : slotTag (slotWrite d s tag u) s = tag := by
  refine (wordAt_of_digits (n := 8) (by simpa using ht) fun i hi ↦ ?_).2
  rw [get?_slotWrite_in _ _ _ _ (by omega), slotBytes, ite_eq_left hi]

/-- The tag's low four bytes read back. -/
theorem wordOf4_slotWrite (d : DataMem) (s : BitVec 64) {tag : Nat} (ht : tag < 2 ^ 32)
    (u : F192Unreduced) : wordOf (slotWrite d s tag u) s 4 = tag := by
  refine (wordAt_of_digits (n := 4) (by simpa using ht) fun i hi ↦ ?_).2
  rw [get?_slotWrite_in _ _ _ _ (by omega), slotBytes, ite_eq_left (by omega)]

/-- The value's qwords read back. -/
theorem slotQ_slotWrite (d : DataMem) (s : BitVec 64) (tag : Nat) (u : F192Unreduced) {j : Nat}
    (hj : j < 6) : slotQ (slotWrite d s tag u) s j = qOf u j := by
  have hw : wordOf (slotWrite d s tag u) (s + BitVec.ofNat 64 (8 + 8 * j)) 8 = (qOf u j).toNat := by
    refine (wordAt_of_digits (n := 8) (by simpa using (qOf u j).isLt) fun i hi ↦ ?_).2
    rw [add_add, get?_slotWrite_in _ _ _ _ (by omega), slotBytes, ite_eq_right (by omega),
      show (8 + 8 * j + i - 8) / 8 = j by omega, show (8 + 8 * j + i - 8) % 8 = i by omega]
  rw [slotQ, hw, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem slotDec_slotWrite_one (d : DataMem) (s : BitVec 64) (u : F192Unreduced) :
    slotDec (slotWrite d s 1 u) s = u := by
  rw [slotDec, slotTag_slotWrite _ _ (by decide), ite_eq_left rfl,
    ofQ_congr (q' := qOf u) fun j hj ↦ slotQ_slotWrite _ _ _ _ hj, ofQ_qOf]

/-- A tag word `0` or `1`: its low four bytes are `1` exactly when it is. -/
theorem wordOf4_iff {d : DataMem} {s : BitVec 64} (ht : slotTag d s = 0 ∨ slotTag d s = 1)
    (hm : Mapped d s 8) : wordOf d s 4 = 1 ↔ slotTag d s = 1 := by
  have hb : ∀ i < 8, d.get? (s + BitVec.ofNat 64 i) =
      some (UInt8.ofNat (slotTag d s / 256 ^ i)) := fun i hi ↦
    (WordAt.byte (n := 8) ⟨hm, rfl⟩ hi)
  have hw : wordOf d s 4 = slotTag d s := by
    refine (wordAt_of_digits (n := 4) (by rcases ht with h | h <;> rw [h] <;> decide)
      fun i hi ↦ hb i (by omega)).2
  rw [hw]

/-! ## Claims on distinct accumulators -/

/-- The accumulators below `T` are apart, in a buffer that does not wrap around. -/
theorem slot_apart {buf : BitVec 64} {T : Nat} (hnw : buf.toNat + 128 * T ≤ 2 ^ 64) {w w' : Nat}
    (hw : w < T) (hw' : w' < T) (hne : w ≠ w') {p : BitVec 64} (hp : SlotByte (slotA buf w) p) :
    ¬ SlotByte (slotA buf w') p := by
  unfold SlotByte InRange slotA at *
  have h1 : (buf + BitVec.ofNat 64 (128 * w)).toNat = buf.toNat + 128 * w := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h2 : (buf + BitVec.ofNat 64 (128 * w')).toNat = buf.toNat + 128 * w' := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_sub, h1] at hp
  rw [BitVec.toNat_sub, h2]
  have := p.isLt
  omega

/-- An accumulator below `T` is in the buffer, which does not wrap around. -/
theorem slotByte_inRange {buf : BitVec 64} {T : Nat} (hnw : buf.toNat + 128 * T ≤ 2 ^ 64) {w : Nat}
    (hw : w < T) {p : BitVec 64} (hp : SlotByte (slotA buf w) p) : InRange buf (128 * T) p := by
  unfold SlotByte InRange slotA at *
  have h1 : (buf + BitVec.ofNat 64 (128 * w)).toNat = buf.toNat + 128 * w := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_sub, h1] at hp
  rw [BitVec.toNat_sub]
  have := p.isLt
  omega

/-- A claim writes only its worker's accumulator. -/
theorem vEff_out (buf : BitVec 64) (T : Nat) (tv : Nat → F192Unreduced) (c : Claim) (d : DataMem)
    {p : BitVec 64} (hp : ¬ SlotByte (slotA buf c.worker) p) :
    (vEff buf T tv c d).get? p = d.get? p := by
  unfold vEff
  split
  · exact get?_slotWrite_out _ _ _ _ hp
  · rfl

/-- A claim keeps mapped memory mapped. -/
theorem kept_vEff (buf : BitVec 64) (T : Nat) (tv : Nat → F192Unreduced) (c : Claim)
    (d : DataMem) : Kept d (vEff buf T tv c d) := by
  unfold vEff
  split
  · exact kept_slotWrite _ _ _ _
  · exact fun _ h ↦ h

/-- The accumulator `s`'s words read the same in memory that agrees on its bytes. -/
theorem slotDec_congr {d d' : DataMem} {s : BitVec 64}
    (h : ∀ i < 56, d.get? (s + BitVec.ofNat 64 i) = d'.get? (s + BitVec.ofNat 64 i)) :
    slotDec d s = slotDec d' s := by
  have ht : slotTag d s = slotTag d' s := wordOf_congr fun i hi ↦ h i (by omega)
  have hq : ∀ j < 6, slotQ d s j = slotQ d' s j := fun j hj ↦ by
    unfold slotQ
    rw [wordOf_congr (d' := d') fun i hi ↦ by
      rw [add_add]; exact h (8 + 8 * j + i) (by omega)]
  rw [slotDec, slotDec, ht, ofQ_congr hq]

/-- **One claim on the accumulators' values**: `reduceClaim`, with every tag `0` or `1`. -/
theorem decT_vEff {buf : BitVec 64} {T : Nat} (hnw : buf.toNat + 128 * T ≤ 2 ^ 64)
    (tv : Nat → F192Unreduced) {c : Claim} (hc : c.worker < T) {d : DataMem}
    (ht : TagsOk buf T d) (hm : Mapped d (slotA buf c.worker) 8) :
    decT buf T (vEff buf T tv c d) = reduceClaim uxor tv c (decT buf T d) := by
  funext w
  simp only [decT, reduceClaim]
  by_cases hw : w = c.worker
  · rw [hw, ite_eq_left hc, ite_eq_left rfl, ite_eq_left hc]
    have hf := wordOf4_iff (ht _ hc) hm
    simp only [vEff, ite_eq_left hc]
    by_cases h1 : slotTag d (slotA buf c.worker) = 1
    · rw [ite_eq_left (hf.mpr h1), ite_eq_left (hf.mpr h1), h1, slotDec_slotWrite_one, slotDec, ite_eq_left h1]
    · rw [ite_eq_right (fun h ↦ h1 (hf.mp h)), ite_eq_right (fun h ↦ h1 (hf.mp h)), slotDec_slotWrite_one,
        slotDec, ite_eq_right h1]
  · rw [ite_eq_right hw]
    by_cases hwT : w < T
    · rw [ite_eq_left hwT, ite_eq_left hwT]
      refine slotDec_congr fun i hi ↦ vEff_out _ _ _ _ _ fun hs ↦ ?_
      exact slot_apart hnw hc hwT (Ne.symm hw) hs (by unfold SlotByte; exact inRange_of_lt _ hi)
    · rw [ite_eq_right hwT, ite_eq_right hwT]

/-- A claim keeps every tag `0` or `1`. -/
theorem tagsOk_vEff {buf : BitVec 64} {T : Nat} (hnw : buf.toNat + 128 * T ≤ 2 ^ 64)
    (tv : Nat → F192Unreduced) {c : Claim} (hc : c.worker < T) {d : DataMem}
    (ht : TagsOk buf T d) : TagsOk buf T (vEff buf T tv c d) := by
  intro w hw
  by_cases hwc : w = c.worker
  · subst hwc
    simp only [vEff, ite_eq_left hc]
    split
    · rw [slotTag_slotWrite _ _ (by rcases ht _ hw with h | h <;> rw [h] <;> decide)]
      exact ht _ hw
    · rw [slotTag_slotWrite _ _ (by decide)]; exact .inr rfl
  · have : slotTag (vEff buf T tv c d) (slotA buf w) = slotTag d (slotA buf w) :=
      wordOf_congr fun i hi ↦ vEff_out _ _ _ _ _ fun hs ↦
        slot_apart hnw hc hw (Ne.symm hwc) hs (by unfold SlotByte; exact inRange_of_lt _ (by omega))
    rw [this]; exact ht w hw

/-- **Claims run in order, on the accumulators' values**: `reduceClaim`'s run, with every tag `0`
or `1` and the accumulators' tag words data memory. -/
theorem decT_runClaims {buf : BitVec 64} {T : Nat} (hnw : buf.toNat + 128 * T ≤ 2 ^ 64)
    (tv : Nat → F192Unreduced) :
    ∀ (π : List Claim) (d : DataMem), (∀ c ∈ π, c.worker < T) → TagsOk buf T d →
      (∀ w < T, Mapped d (slotA buf w) 8) →
      decT buf T (runClaims (vEff buf T tv) π d) = runClaims (reduceClaim uxor tv) π (decT buf T d)
  | [], _, _, _, _ => rfl
  | c :: π, d, hπ, ht, hm => by
    have hc := hπ c List.mem_cons_self
    rw [runClaims, runClaims, ← decT_vEff hnw tv hc ht (hm _ hc)]
    exact decT_runClaims hnw tv π _ (fun c' h ↦ hπ c' (List.mem_cons_of_mem _ h))
      (tagsOk_vEff hnw tv hc ht) fun w hw i hi ↦ kept_vEff _ _ _ _ _ _ (hm w hw i hi)

/-- Accumulators whose tags are all `0` hold `uzero`. -/
theorem decT_zero {buf : BitVec 64} {T : Nat} {d : DataMem}
    (h0 : ∀ w < T, slotTag d (slotA buf w) = 0) : decT buf T d = fun _ ↦ uzero := by
  funext w
  unfold decT slotDec
  split
  · rw [ite_eq_right (by rw [h0 w ‹_›]; decide)]
  · rfl

/-- **The dispatch's reduction**: from zero tags, claims tiling the `n` tasks among `T` workers, run
in an order that keeps each worker's claims in order, leave accumulators whose values combine to
the tasks' values XORed. -/
theorem combine_runClaims {buf : BitVec 64} {T n : Nat} (hnw : buf.toNat + 128 * T ≤ 2 ^ 64)
    (tv : Nat → F192Unreduced) {cs π : List Claim} (htl : Tiles T 0 n cs) (hr : Reorder cs π)
    {d : DataMem} (h0 : ∀ w < T, slotTag d (slotA buf w) = 0)
    (hm : ∀ w < T, Mapped d (slotA buf w) 8) :
    combine uxor uzero T (decT buf T (runClaims (vEff buf T tv) π d)) =
      fold uxor uzero ((List.range n).map tv) := by
  have hπ : ∀ c ∈ π, c.worker < T := fun c hc ↦
    htl.worker_lt c (hr.perm.mem_iff.mpr hc)
  rw [decT_runClaims hnw tv π d hπ (fun w hw ↦ .inl (h0 w hw)) hm, decT_zero h0]
  exact reduce_deterministic commOp_uxor tv htl hr

/-- **One worker's accumulator**: with every other accumulator's tag `0`, the combine is worker `w`'s
accumulator's value (the inline dispatch runs every claim as the dispatching worker). -/
theorem combine_one {buf : BitVec 64} {T w : Nat} (hw : w < T) {d : DataMem}
    (h0 : ∀ w' < T, w' ≠ w → slotTag d (slotA buf w') = 0) :
    combine uxor uzero T (decT buf T d) = decT buf T d w := by
  have hm := fold_map_update commOp_uxor (fun _ ↦ uzero) w [decT buf T d w] (List.range T) uzero
    List.nodup_range (List.mem_range.mpr hw)
  rw [fold_const commOp_uxor] at hm
  unfold combine
  rw [show (List.range T).map (decT buf T d) = (List.range T).map fun w' ↦
      if w' = w then fold uxor ((fun _ ↦ uzero) w') [decT buf T d w] else (fun _ ↦ uzero) w' from
    List.map_congr_left fun w' hw' ↦ by
      by_cases h : w' = w
      · subst h
        rw [ite_eq_left rfl]
        exact (commOp_uxor.e_op _).symm
      · rw [ite_eq_right h]
        have hw'T := List.mem_range.mp hw'
        simp only [decT, ite_eq_left hw'T, slotDec, h0 w' hw'T h]
        rfl, hm]
  exact commOp_uxor.e_op _

end

#guard_axioms combine_runClaims
#guard_axioms combine_one

end ProverX64V3Clmul.KeccakGkr.Prove
