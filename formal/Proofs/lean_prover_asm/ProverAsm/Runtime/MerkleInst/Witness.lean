module

public import ProverAsm.Runtime.MerkleInst

/-!
# A witness for `flagsOk`

`flagsOk_witness`: for a tree of at most `2^50` leaves, a memory that `RepL` relates to a dispatch's
start with no block begun, the flags not allocated and `G0 > 0` blocks at their first step, the
builder's header off the builder, `Arena` and `Free` (`flagsOk`'s hypothesis), so `MerkleFlagsOk`'s
second branch is not vacuous. `WitnessLayout.lean` shows the same shape meets `simulates`'s
hypotheses.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder LeanVM.Parameters
  LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash ProverAsm.Statement.Commit.X64

@[expose] public section

namespace MerkleInst

open Classical

/-! ## A witness: the flags not allocated, blocks at their first step

The builder's header at `0`, its counters from `2^60` (level `j`'s at `2^60 + j * 2^45`), its nodes
from `2^61` (below the hole, `InHole`), for a tree of at most `2^50` leaves; `Arena` the `2^50` bytes from `2^59`, nothing in
`Free`. -/

/-- The witness's counters' region and nodes' buffer. -/
def wUnits : BitVec 64 := BitVec.ofNat 64 (2 ^ 60)
def wBase : BitVec 64 := BitVec.ofNat 64 (2 ^ 61)

/-- Level `j`'s counters' offset in the witness's counters' region. -/
def wOff (j : Nat) : Nat := j * 2 ^ 45

/-- The witness's counters of level `j`. -/
def wUptr (j : Nat) : BitVec 64 := BitVec.ofNat 64 (2 ^ 60 + wOff j)

theorem wOff_le {j : Nat} (hj : j ≤ 50) : wOff j ≤ 50 * 2 ^ 45 := Nat.mul_le_mul_right _ hj

/-- A higher level's counters start `2^45` bytes or more after a lower one's. -/
theorem wOff_gap {j j' : Nat} (h : j < j') : wOff j + 2 ^ 45 ≤ wOff j' := by
  unfold wOff
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ h

/-- The witness's `Arena`: the `2^50` bytes from `2^59`. -/
def wArena (q : BitVec 64) : Prop := 2 ^ 59 ≤ q.toNat ∧ q.toNat < 2 ^ 59 + 2 ^ 50

/-- The witness's memory: the counters `0`, the flags' pointer mapped (zero) and the `Once` word
`INCOMPLETE`. -/
def witnessMem : DataMem :=
  writeBytes (writeBytes (writeBytes ∅ wUnits (fun _ ↦ 0) (2 ^ 51))
      (BitVec.ofNat 64 mbFlagsPtr) (fun _ ↦ 0) 8) (BitVec.ofNat 64 mbOnce)
    (fun k ↦ UInt8.ofNat (onceIncomplete / 256 ^ k)) 4

theorem witness_get (q : BitVec 64) :
    witnessMem.get? q =
      if (q - BitVec.ofNat 64 mbOnce).toNat < 4 then
        some (UInt8.ofNat (onceIncomplete / 256 ^ (q - BitVec.ofNat 64 mbOnce).toNat))
      else if (q - BitVec.ofNat 64 mbFlagsPtr).toNat < 8 then some 0
      else if (q - wUnits).toNat < 2 ^ 51 then some 0 else none := by
  unfold witnessMem
  rw [get?_writeBytes _ _ _ _ 4 (by decide), get?_writeBytes _ _ _ _ 8 (by decide),
    get?_writeBytes _ _ _ _ _ (by decide)]
  simp

theorem zero_add_ofNat (i : Nat) : (0 : BitVec 64) + BitVec.ofNat 64 i = BitVec.ofNat 64 i :=
  BitVec.zero_add _

/-- Every task of the start with no block begun stands at its first step or is done. -/
theorem pcsOf_false (cx : Ctx) : cx.pcsOf (fun _ ↦ false) = cx.initPcs := by
  funext t
  by_cases h : t < cx.G0 <;> simp [Ctx.pcsOf, Ctx.initPcs, h, Nat.not_le.mpr, Nat.le_of_not_lt]

/-- An offset that does not wrap adds to the address. (These lemmas keep `% 2^64` out of `omega`,
whose proofs over it the kernel cannot check in memory.) -/
theorem toNat_add_ofNat {a : BitVec 64} {k : Nat} (h : a.toNat + k < 2 ^ 64) :
    (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left k _) h),
    Nat.mod_eq_of_lt h]

/-- A byte `n` bytes from `a`, when they do not wrap, lies between `a` and `a + n`. -/
theorem toNat_of_inRange {a q : BitVec 64} {n : Nat} (h : InRange a n q) (hb : a.toNat + n ≤ 2 ^ 64) :
    a.toNat ≤ q.toNat ∧ q.toNat < a.toNat + n := by
  have hk : (q - a).toNat < n := h
  rw [eq_add_of_inRange h, toNat_add_ofNat (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) hb)]
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hk _⟩

/-- A node of a tree of at most `2^50` leaves lies inside the witness's nodes' buffer. -/
theorem wNode_toNat {N cut j i : Nat} (hN : N ≤ 2 ^ 50) (hin : InTree N cut j i) :
    (nodeAddr wBase N cut j i).toNat = 2 ^ 61 + 32 * ((2 * N) >>> cut - (2 * N) >>> j + i) ∧
      32 * ((2 * N) >>> cut - (2 * N) >>> j + i) ≤ 2 ^ 57 := by
  have h1 : (2 * N) >>> cut ≤ 2 * N := Nat.shiftRight_le _ _
  have h2 : i < N := Nat.lt_of_lt_of_le hin.2.2 (Nat.shiftRight_le _ _)
  have h3 : (2 * N) >>> cut - (2 * N) >>> j ≤ 2 * N := Nat.le_trans (Nat.sub_le _ _) h1
  have hb : 32 * ((2 * N) >>> cut - (2 * N) >>> j + i) ≤ 2 ^ 57 := by omega
  refine ⟨?_, hb⟩
  simp only [nodeAddr, wBase, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- A level of a tree of at most `2^50` leaves is at most `50`. -/
theorem log2_le_50 {N : Nat} (hN : N ≤ 2 ^ 50) : Nat.log2 N ≤ 50 := by
  by_cases h0 : N = 0
  · subst h0; decide
  · exact Nat.le_of_lt_succ ((Nat.log2_lt h0).mpr (by omega))

/-- A counter of a tree of at most `2^50` leaves lies inside its level's `2^45` bytes of the witness's
counters. -/
theorem wUnit_toNat {N j u : Nat} (hN : N ≤ 2 ^ 50) (hin : InUnits N j u) :
    (unitAddr wUptr j u).toNat = 2 ^ 60 + wOff j + 8 * u ∧ j ≤ 50 ∧ 8 * u + 8 ≤ 2 ^ 45 := by
  have hj : j ≤ 50 := Nat.le_trans hin.1 (log2_le_50 hN)
  have hu : 8 * u + 8 ≤ 2 ^ 45 := by
    have h2 : u < (N >>> j + unitSize - 1) / unitSize := hin.2
    have : N >>> j ≤ N := Nat.shiftRight_le _ _
    have : (N >>> j + unitSize - 1) / unitSize ≤ 2 ^ 40 + 1 := by
      unfold unitSize; omega
    omega
  refine ⟨?_, hj, hu⟩
  have hb : 2 ^ 60 + wOff j + 8 * u < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add_left (wOff_le hj) _)
      (Nat.le_trans (Nat.le_add_right _ 8) hu)) (by decide)
  have h1 : 2 ^ 60 + wOff j < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hb
  have e : (wUptr j).toNat = 2 ^ 60 + wOff j := by
    unfold wUptr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]
  have hlt : (wUptr j).toNat + 8 * u < 2 ^ 64 := by rw [e]; exact hb
  unfold unitAddr
  rw [toNat_add_ofNat hlt, e]

/-- The witness's builder bytes lie at `2^60` and above. -/
theorem wBuilder_ge {N cut : Nat} (hN : N ≤ 2 ^ 50) {q : BitVec 64}
    (hq : InBuilder wBase wUptr N cut q) : 2 ^ 60 ≤ q.toNat := by
  rcases hq with ⟨j, i, hin, hr⟩ | ⟨j, u, hin, hr⟩
  · obtain ⟨e, hb⟩ := wNode_toNat (cut := cut) hN hin
    have h := (toNat_of_inRange hr (by
      rw [e]; exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left hb _) _) (by decide))).1
    rw [e] at h
    exact Nat.le_trans (Nat.le_trans (by decide) (Nat.le_add_right _ _)) h
  · obtain ⟨e, hj, hu⟩ := wUnit_toNat hN hin
    have h := (toNat_of_inRange hr (by
      rw [e, Nat.add_assoc (2 ^ 60 + wOff j)]
      exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add_left (wOff_le hj) _) hu) (by decide))).1
    rw [e] at h
    exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) h

/-- The header's bytes are off the witness's builder and `Arena`. -/
theorem wHdr {N cut : Nat} (hN : N ≤ 2 ^ 50) {i : Nat} (hi : i < mbBytes) :
    ¬ InBuilder wBase wUptr N cut ((0 : BitVec 64) + BitVec.ofNat 64 i) ∧
      ¬ wArena ((0 : BitVec 64) + BitVec.ofNat 64 i) ∧ ¬ False := by
  have e : ((0 : BitVec 64) + BitVec.ofNat 64 i).toNat = i := by
    rw [zero_add_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold mbBytes at hi; omega)]
  unfold mbBytes at hi
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, id⟩
  · have := wBuilder_ge hN h; omega
  · have := h.1; omega

/-- **A memory that represents a dispatch's start with no block begun and the flags not allocated**
(`Ctx.MPreL`'s start), for any shape of at most `2^50` leaves: the builder at `0`, its counters `0`,
nothing written, `Arena` the witness's, nothing in `Free`; `G0 > 0` blocks at their first step.
`MerkleFlagsOk`'s second branch holds of it (`flagsOk`), so it is not vacuous, and `RepL` (with its
`Run`) is satisfiable. -/
theorem flagsOk_witness (cx : Ctx) (hh : cx.sh.h ≤ 50) :
    let N := 2 ^ cx.sh.h
    let d0 := witnessMem
    RepL (L := Unit) cx 0 wBase wUptr N cx.sh.c d0 wArena (fun _ ↦ False)
        (Out cx 0 d0) OutFlags (fun _ _ ↦ True) (d0, fun _ ↦ ()) (cx.emptyBuilder, cx.pcsOf fun _ ↦ false) ∧
      cx.Pre (cx.emptyBuilder, cx.pcsOf fun _ ↦ false) ∧
      (∀ i < mbBytes, ¬ InBuilder wBase wUptr N cx.sh.c ((0 : BitVec 64) + BitVec.ofNat 64 i) ∧
        ¬ wArena ((0 : BitVec 64) + BitVec.ofNat 64 i) ∧ ¬ False) ∧
      ¬ OnceDone 0 d0 ∧ 0 < cx.G0 ∧ ∀ t < cx.G0, AtStart (cx.pcsOf (fun _ ↦ false) t) := by
  intro N d0
  have hN : N ≤ 2 ^ 50 := Nat.pow_le_pow_right (by decide) hh
  have hstart : ∀ t < cx.G0, AtStart (cx.pcsOf (fun _ ↦ false) t) :=
    fun t ht ↦ (atStart_pcsOf _ ht).mpr rfl
  have hnbg : ¬ Begun cx (cx.pcsOf fun _ ↦ false) := fun ⟨t, ht, h⟩ ↦ h (hstart t ht)
  have hnd : ¬ OnceDone 0 d0 := by
    have hw : WordAt d0 ((0 : BitVec 64) + BitVec.ofNat 64 mbOnce) 4 onceIncomplete :=
      wordAt_of_digits (by decide) fun k hk ↦ by
        have h1 := (inRange_hdr (0 : BitVec 64) (o := mbOnce) hk (by decide)).2
        simp only [zero_add_ofNat] at h1
        show witnessMem.get? _ = _
        rw [zero_add_ofNat, ← BitVec.ofNat_add, witness_get, h1]
        simp [hk]
    unfold OnceDone; rw [hw.2]; simp [onceIncomplete]
  have hpre : cx.Pre (cx.emptyBuilder, cx.pcsOf fun _ ↦ false) := by
    rw [pcsOf_false]; exact ⟨_, _, Ctx.run_empty⟩
  have hrep : RepL (L := Unit) cx 0 wBase wUptr N cx.sh.c d0 wArena (fun _ ↦ False)
      (Out cx 0 d0) OutFlags (fun _ _ ↦ True) (d0, fun _ ↦ ()) (cx.emptyBuilder, cx.pcsOf fun _ ↦ false) := by
    have hrm : RepMem wBase wUptr N cx.sh.c d0 d0 cx.emptyBuilder := by
      refine ⟨rfl, rfl, fun j i _ k _ ↦ rfl, fun j u hin k hk ↦ ?_⟩
      obtain ⟨e, hj, hu⟩ := wUnit_toNat hN hin
      show witnessMem.get? _ = _
      have := wOff_le hj
      have ha : (unitAddr wUptr j u + BitVec.ofNat 64 k).toNat = 2 ^ 60 + wOff j + 8 * u + k := by
        rw [BitVec.toNat_add, e, BitVec.toNat_ofNat]; omega
      have h1 : ¬ ((unitAddr wUptr j u + BitVec.ofNat 64 k - BitVec.ofNat 64 mbOnce).toNat < 4) := by
        rw [BitVec.toNat_sub, ha, BitVec.toNat_ofNat]; unfold mbOnce; omega
      have h2 : ¬ ((unitAddr wUptr j u + BitVec.ofNat 64 k - BitVec.ofNat 64 mbFlagsPtr).toNat < 8) := by
        rw [BitVec.toNat_sub, ha, BitVec.toNat_ofNat]; unfold mbFlagsPtr; omega
      have h3 : (unitAddr wUptr j u + BitVec.ofNat 64 k - wUnits).toNat < 2 ^ 51 := by
        rw [BitVec.toNat_sub, ha]; simp only [wUnits, BitVec.toNat_ofNat]; omega
      rw [witness_get]
      simp only [h1, h2, h3, ↓reduceIte, Ctx.emptyBuilder, Nat.zero_div]
      rfl
    refine ⟨hrm, fun q _ _ _ _ ↦ ?_, fun i hi ↦ ?_, fun ho ↦ absurd ho hnd, trivial, _, _, _, _,
      (pcsOf_false cx) ▸ Ctx.run_empty⟩
    · by_cases ho : InRange ((0 : BitVec 64) + BitVec.ofNat 64 mbOnce) 4 q
      · simp only [Out, ho, hnbg, ↓reduceIte]
        rw [zero_add_ofNat] at ho ⊢
        show witnessMem.get? q = _
        simp only [InRange] at ho
        rw [witness_get]
        simp only [ho, ↓reduceIte]
      · simp only [Out, ho, hnbg, and_false, ↓reduceIte]
    · show (witnessMem.get? _).isSome
      have h1 := (inRange_hdr (0 : BitVec 64) (o := mbFlagsPtr) hi (by decide)).2
      simp only [zero_add_ofNat] at h1 ⊢
      have h2 : ¬ ((BitVec.ofNat 64 (mbFlagsPtr + i) - BitVec.ofNat 64 mbOnce).toNat < 4) := by
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, mbFlagsPtr, mbOnce]; omega
      rw [witness_get]
      simp only [h2, h1, hi, ↓reduceIte, Option.isSome_some]
  exact ⟨hrep, hpre, fun i hi ↦ wHdr hN hi, hnd, Nat.two_pow_pos _, hstart⟩

end MerkleInst

end

#guard_axioms MerkleInst.flagsOk_witness

end ProverAsm.Runtime
