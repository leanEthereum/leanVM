module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.SumsSpec
public import ProverAsm.Runtime.TaskRegions
public import ProverAsm.Model.KeccakGkr.Open.StepSums

/-!
# `step_sums`' sums job: its tasks on the buffer's entries (x86-64)

The sums job as tasks over ranges of elements (`ProverAsm.Runtime.TaskRegions`). Element `x` is the
buffer's entry `x`, `48` bytes at `buf + 48 x`: it adds to each of its two `F192`s (half `k` at
`24 k`, table `k`) the folds of its step under the table's groups, in the groups' order
(`SumsLayout.newE`, the `E` at an address `eOf`), as the trampoline's XORs do (`fold_group`'s row
`stepInv (x % 64)` of the block from `x / 64 · 64`, `SumsLayout.groupAt`). Task `t`, chunk `t`,
runs the entries of its whole blocks, `[w t, w t + 64 ⌊min (n - w t) w / 64⌋)` (`sLo`, `sHi`), as
the trampoline's block loop does.

- `entry_taskRegions`: the entries are tasks on disjoint regions, for a buffer that does not wrap
  around and holds no byte of the word at `cell`;
- `sRanges`: the chunks' ranges are disjoint;
- `taskRegions`: the chunks are tasks on disjoint regions (`TaskRegions.ranges`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime
open LeanVM.Parameters (E)

@[expose] public section

/-- The `E` at `a`: its three limbs, `8` bytes each, little-endian. -/
def eOf (d : DataMem) (a : BitVec 64) : E :=
  ⟨⟨UInt64.ofNat (wordOf d a 8)⟩, ⟨UInt64.ofNat (wordOf d (a + 8#64) 8)⟩,
    ⟨UInt64.ofNat (wordOf d (a + 16#64) 8)⟩⟩

namespace SumsLayout

/-- Group `g`'s fold at step `x`: row `stepInv (x % 64)` of `fold_group` on the block from
`x / 64 · 64`. -/
def groupAt (y : SumsLayout) (g : Nat × List Nat) (x : Nat) : E :=
  (ProverAsm.Model.KeccakGkr.foldGroup (ProverAsm.Model.KeccakGkr.groupChunks g.2.length)
    (ProverAsm.Model.KeccakGkr.BitFold.new (y.row g)) y.committed y.n g.2 (x / 64 * 64)).getD
    (ProverAsm.Model.KeccakGkr.stepInv (x % 64)) 0

/-- **Entry `x`'s half `k` after its task**, from `d`: the table `k` groups' folds at step `x`
added to it, in the groups' order. -/
def newE (y : SumsLayout) (d : DataMem) (x k : Nat) : E :=
  (y.gs.filter fun g ↦ g.1 = k).foldl (fun a g ↦ a + y.groupAt g x)
    (eOf d (y.buf + BitVec.ofNat 64 (48 * x + 24 * k)))

/-- Entry `x`'s bytes. -/
def entryReg (y : SumsLayout) (x : Nat) (p : BitVec 64) : Prop :=
  InRange (y.buf + BitVec.ofNat 64 (48 * x)) 48 p

/-- **Entry `x`'s effect**: its two halves after its task. -/
def entryEff (y : SumsLayout) (x : Nat) (d : DataMem) : DataMem :=
  writeBytes d (y.buf + BitVec.ofNat 64 (48 * x))
    (fun o ↦ ((y.newE d x 0).toBytes ++ (y.newE d x 1).toBytes).getD o 0) 48

/-- Chunk `t`'s first entry. -/
def sLo (y : SumsLayout) (t : Nat) : Nat := y.w * t

/-- Chunk `t`'s end: past its whole blocks. -/
def sHi (y : SumsLayout) (t : Nat) : Nat := y.w * t + min (y.n - y.w * t) y.w / 64 * 64

/-- **Task `t`**: chunk `t`'s entries of its whole blocks. -/
def task (y : SumsLayout) : Nat → DataMem → DataMem := rangeTask y.entryEff y.n y.sLo y.sHi

/-- Task `t`'s bytes. -/
def reg (y : SumsLayout) : Nat → BitVec 64 → Prop := rangeReg y.entryReg y.n y.sLo y.sHi

/-- **The job's effect**: a claim's tasks in order. -/
def eff (y : SumsLayout) : Claim → DataMem → DataMem := regionsEff y.task y.tasks

end SumsLayout

end

/-! ## The entries are tasks on disjoint regions -/

public section

theorem eOf_congr {d d' : DataMem} {a : BitVec 64}
    (h : ∀ i < 24, d.get? (a + BitVec.ofNat 64 i) = d'.get? (a + BitVec.ofNat 64 i)) :
    eOf d a = eOf d' a := by
  have hw : ∀ o, o + 8 ≤ 24 → wordOf d (a + BitVec.ofNat 64 o) 8 = wordOf d' (a + BitVec.ofNat 64 o) 8 :=
    fun o ho ↦ wordOf_congr fun i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact h (o + i) (by omega)
  have h0 := hw 0 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
  unfold eOf
  rw [h0, hw 8 (by decide), hw 16 (by decide)]

namespace SumsLayout

variable (y : SumsLayout)

/-- A byte `o < 48` of entry `x`. -/
theorem entryReg_of_lt {x o : Nat} (ho : o < 48) :
    y.entryReg x (y.buf + BitVec.ofNat 64 (48 * x) + BitVec.ofNat 64 o) :=
  inRange_of_lt _ ho

/-- Entry `x`'s halves read only its bytes. -/
theorem newE_congr {d d' : DataMem} {x : Nat}
    (h : ∀ p, y.entryReg x p → d.get? p = d'.get? p) {k : Nat} (hk : k < 2) :
    y.newE d x k = y.newE d' x k := by
  unfold newE
  rw [eOf_congr fun i hi ↦ ?_]
  have e : y.buf + BitVec.ofNat 64 (48 * x + 24 * k) + BitVec.ofNat 64 i =
      y.buf + BitVec.ofNat 64 (48 * x) + BitVec.ofNat 64 (24 * k + i) := by
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, Nat.add_assoc]
  rw [e]
  exact h _ (y.entryReg_of_lt (by omega))

/-- An address of the buffer, `buf + o`, `o` below its size. -/
theorem buf_inj {N a b : Nat} (hnw : NoWrap y.buf N) (ha : a < N) (hb : b < N)
    (h : y.buf + BitVec.ofNat 64 a = y.buf + BitVec.ofNat 64 b) : a = b := by
  rw [BitVec.add_comm y.buf, BitVec.add_comm y.buf] at h
  have h' := congrArg (· - y.buf) h
  simp only [BitVec.add_sub_cancel] at h'
  have := congrArg BitVec.toNat h'
  unfold NoWrap at hnw
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at this
  exact this

/-- **The entries are tasks on disjoint regions**, for a buffer of `48 n` bytes that does not wrap
around and holds no byte of the word at `cell`. -/
theorem entry_taskRegions {cell : BitVec 64} (hnw : NoWrap y.buf (48 * y.n))
    (hcell : ∀ i < 8, ¬ InRange y.buf (48 * y.n) (cell + BitVec.ofNat 64 i)) :
    TaskRegions y.entryEff y.entryReg y.n cell where
  writes x _ d p hp := by
    rw [entryEff, get?_writeBytes _ _ _ _ _ (by decide),
      ite_eq_right (show ¬ (p - (y.buf + BitVec.ofNat 64 (48 * x))).toNat < 48 from hp)]
  reads x _ d d' hdd p hp := by
    have hp' : (p - (y.buf + BitVec.ofNat 64 (48 * x))).toNat < 48 := hp
    rw [entryEff, entryEff, get?_writeBytes _ _ _ _ _ (by decide),
      get?_writeBytes _ _ _ _ _ (by decide), ite_eq_left hp', ite_eq_left hp',
      y.newE_congr hdd (k := 0) (by decide), y.newE_congr hdd (k := 1) (by decide)]
  disjoint x x' hx hx' hne p hp hp' := by
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hp
    obtain ⟨j', hj', he⟩ := eq_add_of_inRange hp'
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at he
    have := y.buf_inj hnw (a := 48 * x + j) (b := 48 * x' + j') (by omega) (by omega) he
    omega
  cell x hx i hi hp := by
    obtain ⟨j, hj, he⟩ := eq_add_of_inRange hp
    refine hcell i hi ?_
    rw [he, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_of_lt _ (by omega)

/-- **The chunks' ranges are disjoint**: chunk `t`'s lie in `[w t, w (t + 1))`. -/
theorem sRanges : RangesDisjoint y.sLo y.sHi := by
  intro t t' htt j h1 h2 ⟨h1', h2'⟩
  have hb : ∀ s, y.sHi s ≤ y.w * s + y.w := fun s ↦ by
    have : min (y.n - y.w * s) y.w / 64 * 64 ≤ y.w :=
      (Nat.div_mul_le_self _ _).trans (Nat.min_le_right _ _)
    unfold sHi
    omega
  have e1 := (hb t).trans_lt' h2
  have e2 := (hb t').trans_lt' h2'
  unfold sLo at h1 h1'
  rcases Nat.lt_or_gt_of_ne htt with h | h
  · have : y.w * t + y.w ≤ y.w * t' := by
      rw [← Nat.mul_add_one]; exact Nat.mul_le_mul_left _ h
    omega
  · have : y.w * t' + y.w ≤ y.w * t := by
      rw [← Nat.mul_add_one]; exact Nat.mul_le_mul_left _ h
    omega

/-- **The chunks are tasks on disjoint regions.** -/
theorem taskRegions {cell : BitVec 64} (hnw : NoWrap y.buf (48 * y.n))
    (hcell : ∀ i < 8, ¬ InRange y.buf (48 * y.n) (cell + BitVec.ofNat 64 i)) (T : Nat) :
    TaskRegions y.task y.reg T cell :=
  (y.entry_taskRegions hnw hcell).ranges y.sRanges T

end SumsLayout

end

end ProverX64V3Clmul.KeccakGkr.Prove
