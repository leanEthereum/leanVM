module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.SumsDrain

/-!
# `step_sums`' sums trampoline: the buffer as its loops leave it (x86-64)

The trampoline runs a claim's tasks `t` from `s`, in each the groups `g` in order, in each the
chunk's whole blocks `b` in order: `fold_group` on block `b`, then each row `q` XORed into entry
`64 b + stepOf q` of the chunk, its half the group's table. So entry `x`'s half `k` holds, at each
cut, its value at the claim's start plus the folds of the first groups of the table `k`
(`SumsLayout.partE`), the count of those groups `SumsLayout.doneG`:

- every group for an entry of an earlier task of the claim;
- `g + 1` for an entry of task `t` in a block below `b`, `g` for one in a later block;
- none for any other entry.

`SumsLayout.BufAt` states the buffer so. The loops' steps keep it:

- `bufAt_start`: at the claim's first task, every entry as at the start;
- `bufAt_block`: block `b`'s XORs (each of its entries, half the group's table, added the group's
  fold at its step) go from block `b` to block `b + 1`;
- `bufAt_nextGroup`, `bufAt_nextTask`: past the chunk's last block, the next group; past the last
  group (or with no group or block), the next task;
- `bufAt_end`: past the claim's last task, the buffer is the claim's effect `SumsLayout.eff`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime
open LeanVM.Parameters (E)

/-! ## An entry's half after some groups -/

@[expose] public section

namespace SumsLayout

/-- Entry `x`'s half `k`'s address. -/
abbrev halfA (y : SumsLayout) (x k : Nat) : BitVec 64 := y.buf + BitVec.ofNat 64 (48 * x + 24 * k)

/-- **Entry `x`'s half `k` after the first `G` groups**, from `d`: the table `k` groups among them
added, in order. -/
def partE (y : SumsLayout) (d : DataMem) (x k G : Nat) : E :=
  ((y.gs.take G).filter fun g ↦ g.1 = k).foldl (fun a g ↦ a + y.groupAt g x) (eOf d (y.halfA x k))

/-- The count of `L` groups that element `x` has had, chunks of `w`, chunk `t`'s range
`[lo t, hi t)` in blocks of `64`, in a claim from chunk `s`, at chunk `t`'s group `g`, block `b`. -/
def doneN (L w : Nat) (hi lo : Nat → Nat) (s t g b x : Nat) : Nat :=
  if s ≤ x / w ∧ x / w < t ∧ x < hi (x / w) then L
  else if x / w = t ∧ x < hi t ∧ (x - lo t) / 64 < b then g + 1
  else if x / w = t ∧ x < hi t then g
  else 0

/-- **The groups entry `x` has had**, in a claim from task `s`, at task `t`'s group `g`, block
`b`. -/
def doneG (y : SumsLayout) (s t g b x : Nat) : Nat := doneN y.gs.length y.w y.sHi y.sLo s t g b x

/-- **The buffer at a cut** of the claim from task `s` on `d0`, at task `t`'s group `g`, block `b`:
each entry's half its value after `doneG` groups. -/
def BufAt (y : SumsLayout) (d0 : DataMem) (s t g b : Nat) (d : DataMem) : Prop :=
  ∀ x < y.n, ∀ k < 2, BytesAt d (y.halfA x k) (y.partE d0 x k (y.doneG s t g b x)).toBytes

end SumsLayout

end

public section

/-! ## The groups' counts -/

section doneN

variable {L w : Nat} {hi lo : Nat → Nat} {s t g b x : Nat}

theorem doneN_start : SumsLayout.doneN L w hi lo s s 0 0 x = 0 := by
  unfold SumsLayout.doneN; (repeat' split) <;> omega

theorem doneN_blk (hc : x / w = t) (h1 : lo t + 64 * b ≤ x) (h2 : x < lo t + 64 * (b + 1))
    (hh : lo t + 64 * (b + 1) ≤ hi t) :
    SumsLayout.doneN L w hi lo s t g b x = g ∧ SumsLayout.doneN L w hi lo s t g (b + 1) x = g + 1 := by
  unfold SumsLayout.doneN; rw [hc]; constructor <;> (repeat' split) <;> omega

theorem doneN_out (hlo : x / w = t → lo t ≤ x)
    (hin : ¬ (lo t + 64 * b ≤ x ∧ x < lo t + 64 * (b + 1))) :
    SumsLayout.doneN L w hi lo s t g (b + 1) x = SumsLayout.doneN L w hi lo s t g b x := by
  unfold SumsLayout.doneN
  by_cases hc : x / w = t
  · have := hlo hc; rw [hc]; (repeat' split) <;> omega
  · (repeat' split) <;> omega

theorem doneN_nextGroup {B : Nat} (hB : hi t = lo t + 64 * B) (hlo : x / w = t → lo t ≤ x) :
    SumsLayout.doneN L w hi lo s t (g + 1) 0 x = SumsLayout.doneN L w hi lo s t g B x := by
  unfold SumsLayout.doneN
  by_cases hc : x / w = t
  · have := hlo hc; rw [hc]; (repeat' split) <;> omega
  · (repeat' split) <;> omega

theorem doneN_nextTask (hst : s ≤ t) :
    SumsLayout.doneN L w hi lo s (t + 1) 0 0 x = SumsLayout.doneN L w hi lo s t L 0 x := by
  unfold SumsLayout.doneN
  by_cases hc : x / w = t
  · rw [hc]; (repeat' split) <;> omega
  · (repeat' split) <;> omega

theorem doneN_skip (hst : s ≤ t) (h0 : L = 0 ∨ hi t = lo t) (hlo : x / w = t → lo t ≤ x) :
    SumsLayout.doneN L w hi lo s (t + 1) 0 0 x = SumsLayout.doneN L w hi lo s t 0 0 x := by
  unfold SumsLayout.doneN
  by_cases hc : x / w = t
  · have := hlo hc; rw [hc]; (repeat' split) <;> omega
  · (repeat' split) <;> omega

theorem doneN_all (h : s ≤ x / w ∧ x / w < t ∧ x < hi (x / w)) : SumsLayout.doneN L w hi lo s t 0 0 x = L := by
  unfold SumsLayout.doneN; rw [ite_eq_left h]

theorem doneN_none (h : ¬ (s ≤ x / w ∧ x / w < t)) : SumsLayout.doneN L w hi lo s t 0 0 x = 0 := by
  unfold SumsLayout.doneN; (repeat' split) <;> omega

end doneN

namespace SumsLayout

variable (y : SumsLayout)

theorem partE_zero (d : DataMem) (x k : Nat) : y.partE d x k 0 = eOf d (y.halfA x k) := by
  simp [partE]

theorem partE_all (d : DataMem) (x k : Nat) : y.partE d x k y.gs.length = y.newE d x k := by
  rw [partE, List.take_of_length_le (le_refl _)]
  rfl

/-- One more group: its fold added if its table is `k`. -/
theorem partE_succ (d : DataMem) (x k : Nat) {G : Nat} (hG : G < y.gs.length) :
    y.partE d x k (G + 1) =
      y.partE d x k G + if y.gs[G].1 = k then y.groupAt y.gs[G] x else 0 := by
  rw [partE, partE, List.take_add_one, List.getElem?_eq_getElem hG, Option.toList_some,
    List.filter_append, List.foldl_append]
  by_cases h : y.gs[G].1 = k
  · simp [h]
  · simp [h]

end SumsLayout

/-! ## Words read back -/

theorem wordOf_lt (d : DataMem) (a : BitVec 64) : ∀ n, wordOf d a n < 256 ^ n
  | 0 => by simp [wordOf]
  | n + 1 => by
    have ih := wordOf_lt d a n
    have hb := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 n)).getD 0)
    unfold wordOf at ih ⊢
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      pow_succ]
    have : ((d.get? (a + BitVec.ofNat 64 n)).getD 0).toNat * 256 ^ n ≤ 255 * 256 ^ n :=
      Nat.mul_le_mul_right _ (by omega)
    omega

/-- Bytes in memory, two pieces. -/
theorem bytesAt_append {d : DataMem} {a : BitVec 64} {xs ys : List UInt8} (hx : BytesAt d a xs)
    (hy : BytesAt d (a + BitVec.ofNat 64 xs.length) ys) : BytesAt d a (xs ++ ys) := by
  intro i hi
  by_cases h : i < xs.length
  · rw [List.getElem_append_left h]
    exact hx i h
  · rw [List.getElem_append_right (by omega)]
    have := hy (i - xs.length) (by simp at hi; omega)
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' (by omega)] at this

/-- The eight bytes of a word of data memory are its `K`'s. -/
theorem bytesAt_word {d : DataMem} {a : BitVec 64} (h : Mapped d a 8) :
    BytesAt d a (LeanVM.Parameters.K.toBytes ⟨UInt64.ofNat (wordOf d a 8)⟩) := by
  have hlt : wordOf d a 8 < 2 ^ 64 := wordOf_lt d a 8
  have e : LeanVM.Parameters.K.toBytes ⟨UInt64.ofNat (wordOf d a 8)⟩ =
      ProverAsm.Statement.leBytes 8 (wordOf d a 8) := by
    rw [LeanVM.Parameters.K.toBytes, ← leBytes_wordBytes, UInt64.toNat_ofNat_of_lt' hlt]
  rw [e]
  intro i hi
  have hi' : i < 8 := by simpa [ProverAsm.Statement.leBytes] using hi
  rw [WordAt.byte (show WordAt d a 8 (wordOf d a 8) from ⟨h, rfl⟩) hi']
  simp only [ProverAsm.Statement.leBytes, List.getElem_map, List.getElem_range]
  apply congrArg some
  apply UInt8.toNat_inj.mp
  simp only [UInt8.toNat_ofNat', Nat.mod_mod]

/-- **The 24 bytes of data memory at `a` are the bytes of the `E` there** (`eOf`). -/
theorem bytesAt_eOf {d : DataMem} {a : BitVec 64} (h : Mapped d a 24) :
    BytesAt d a (eOf d a).toBytes := by
  have hm : ∀ o, o + 8 ≤ 24 → Mapped d (a + BitVec.ofNat 64 o) 8 := fun o ho i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h _ (by omega)
  have h0 := bytesAt_word (hm 0 (by decide))
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
  have h1 := bytesAt_word (hm 8 (by decide))
  have h2 := bytesAt_word (hm 16 (by decide))
  have hl : ∀ y : LeanVM.Parameters.K, y.toBytes.length = 8 := fun y ↦ by
    simp [LeanVM.Parameters.K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]
  refine bytesAt_append (bytesAt_append h0 ?_) ?_
  · rw [hl]; exact h1
  · rw [List.length_append, hl, hl]; exact h2

/-! ## The loops' steps -/

namespace SumsLayout

variable (y : SumsLayout)

/-- `n` a multiple of `512`, the chunks are `512` entries. -/
theorem w_eq (h9 : 9 ≤ y.sh.nLog) (hn : 0 < y.n) : y.w = 512 := by
  have := Nat.le_of_dvd hn (y.dvd512 h9)
  exact Nat.min_eq_left this

/-- A chunk below the task count is whole: `8` blocks. -/
theorem sHi_eq (h9 : 9 ≤ y.sh.nLog) (hn : 0 < y.n) {t : Nat} (ht : t < y.tasks) :
    y.sHi t = y.sLo t + 512 := by
  obtain ⟨q, hq⟩ := y.dvd512 h9
  have hw := y.w_eq h9 hn
  rw [y.tasks_eq h9 hn, hq] at ht
  simp only [sHi, sLo, hw]
  rw [hq] at hn ⊢
  rw [Nat.min_eq_right (by omega)]

/-- **At the claim's first task**, the buffer is as at the start: no entry has had a group. -/
theorem bufAt_start {d0 : DataMem} (hm : Mapped d0 y.buf (48 * y.n)) (s : Nat) :
    y.BufAt d0 s s 0 0 d0 := by
  intro x hx k hk
  have hd : y.doneG s s 0 0 x = 0 := doneN_start
  rw [hd, partE_zero]
  refine bytesAt_eOf fun i hi ↦ ?_
  rw [halfA, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hm _ (by omega)

/-- **Block `b`'s XORs**: from block `b` of task `t`'s group `g` (`g` a group, `b` a block of the
chunk), memory whose entries of the block have, in the half of the group's table, the group's
fold at their step added, and whose other halves and entries are as they were, is at block
`b + 1`. -/
theorem bufAt_block {d0 d d' : DataMem} {s t g b : Nat} (hg : g < y.gs.length)
    (ht : y.sLo t + 64 * (b + 1) ≤ y.sHi t)
    (h : y.BufAt d0 s t g b d)
    (hblk : ∀ x < y.n, y.sLo t + 64 * b ≤ x → x < y.sLo t + 64 * (b + 1) →
      BytesAt d' (y.halfA x y.gs[g].1)
        (y.partE d0 x y.gs[g].1 (y.doneG s t g b x) + y.groupAt y.gs[g] x).toBytes)
    (hout : ∀ x < y.n, ∀ k < 2, ¬ (y.sLo t + 64 * b ≤ x ∧ x < y.sLo t + 64 * (b + 1) ∧
      k = y.gs[g].1) → ∀ i < 24, d'.get? (y.halfA x k + BitVec.ofNat 64 i) =
        d.get? (y.halfA x k + BitVec.ofNat 64 i)) :
    y.BufAt d0 s t g (b + 1) d' := by
  intro x hx k hk
  have hw : 0 < y.w := by simp only [SumsLayout.w]; have := Nat.zero_lt_of_lt hx; omega
  by_cases hin : y.sLo t + 64 * b ≤ x ∧ x < y.sLo t + 64 * (b + 1)
  · -- An entry of the block: in the chunk's whole blocks, below `b + 1`, at `g` before.
    have hlo : y.sLo t ≤ x := by omega
    have hhi : x < y.sLo t + y.w := by
      have : y.sHi t ≤ y.sLo t + y.w := by
        simp only [sHi, sLo]
        have := (Nat.div_mul_le_self (min (y.n - y.w * t) y.w) 64).trans (Nat.min_le_right _ _)
        omega
      omega
    have hch : x / y.w = t := Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; exact hlo)
      (by rw [Nat.succ_mul, Nat.mul_comm]; exact hhi)
    obtain ⟨hd, hd'⟩ := doneN_blk (L := y.gs.length) (hi := y.sHi) (s := s) (g := g) hch hin.1
      hin.2 ht
    change y.doneG s t g b x = g at hd
    change y.doneG s t g (b + 1) x = g + 1 at hd'
    rw [hd', y.partE_succ _ _ _ hg]
    by_cases hk' : k = y.gs[g].1
    · subst hk'
      have := hblk x hx hin.1 hin.2
      rw [hd] at this
      rw [ite_eq_left rfl]
      exact this
    · rw [ite_eq_right (Ne.symm hk'), add_zero, ← hd]
      have hb := h x hx k hk
      intro i hi
      rw [hout x hx k hk (fun h' ↦ hk' h'.2.2) i (by
        simpa [LeanVM.Parameters.E.toBytes, LeanVM.Parameters.K.toBytes,
          LeanVM.Protocol.KeccakHash.wordBytes] using hi)]
      exact hb i hi
  · -- Any other entry: its count and its bytes as they were.
    have hd : y.doneG s t g (b + 1) x = y.doneG s t g b x :=
      doneN_out (fun hc ↦ by have := Nat.mul_div_le x y.w; rw [hc] at this; exact this) hin
    rw [hd]
    intro i hi
    rw [hout x hx k hk (fun h' ↦ hin ⟨h'.1, h'.2.1⟩) i (by
      simpa [LeanVM.Parameters.E.toBytes, LeanVM.Parameters.K.toBytes,
        LeanVM.Protocol.KeccakHash.wordBytes] using hi)]
    exact h x hx k hk i hi

/-- **Past the chunk's last block**, the next group: every entry of the chunk's whole blocks is in a
block below the count `B`. -/
theorem bufAt_nextGroup {d0 d : DataMem} {s t g B : Nat} (hB : y.sHi t = y.sLo t + 64 * B)
    (h : y.BufAt d0 s t g B d) : y.BufAt d0 s t (g + 1) 0 d := by
  intro x hx k hk
  have hd : y.doneG s t (g + 1) 0 x = y.doneG s t g B x :=
    doneN_nextGroup hB (fun hc ↦ by have := Nat.mul_div_le x y.w; rw [hc] at this; exact this)
  rw [hd]
  exact h x hx k hk

/-- **Past the last group**, the next task: every entry of the chunk has had every group. -/
theorem bufAt_nextTask {d0 d : DataMem} {s t : Nat} (hst : s ≤ t)
    (h : y.BufAt d0 s t y.gs.length 0 d) : y.BufAt d0 s (t + 1) 0 0 d := by
  intro x hx k hk
  have hd : y.doneG s (t + 1) 0 0 x = y.doneG s t y.gs.length 0 x := doneN_nextTask hst
  rw [hd]
  exact h x hx k hk

/-- **With no group, or no block**, the next task. -/
theorem bufAt_skip {d0 d : DataMem} {s t : Nat} (hst : s ≤ t)
    (h0 : y.gs.length = 0 ∨ y.sHi t = y.sLo t) (h : y.BufAt d0 s t 0 0 d) :
    y.BufAt d0 s (t + 1) 0 0 d := by
  intro x hx k hk
  have hd : y.doneG s (t + 1) 0 0 x = y.doneG s t 0 0 x :=
    doneN_skip hst h0 (fun hc ↦ by have := Nat.mul_div_le x y.w; rw [hc] at this; exact this)
  rw [hd]
  exact h x hx k hk

/-- An entry's byte is no other entry's. -/
theorem entry_unique {cell : BitVec 64} (hT : TaskRegions y.entryEff y.entryReg y.n cell)
    {x e : Nat} (hx : x < y.n) (he : e < y.n) {p : BitVec 64} (hpx : y.entryReg x p)
    (hpe : y.entryReg e p) : e = x :=
  Classical.byContradiction fun hne ↦ hT.disjoint e x he hx hne p hpe hpx

/-- **Past the claim's last task**, the buffer is the claim's effect on it. -/
theorem bufAt_end {cell : BitVec 64} (hT : TaskRegions y.entryEff y.entryReg y.n cell)
    (h9 : 9 ≤ y.sh.nLog) (hn : 0 < y.n) {d0 d : DataMem} (hm : Mapped d0 y.buf (48 * y.n))
    {c : Claim} (hc : c.stop ≤ y.tasks) (h : y.BufAt d0 c.start c.stop 0 0 d) {p : BitVec 64}
    (hp : InRange y.buf (48 * y.n) p) : d.get? p = (y.eff c d0).get? p := by
  have hw := y.w_eq h9 hn
  have hTT : TaskRegions y.task y.reg y.tasks cell := hT.ranges y.sRanges y.tasks
  obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hp
  obtain ⟨x, o, ho, rfl⟩ : ∃ x o, o < 48 ∧ j = 48 * x + o := ⟨j / 48, j % 48, by omega, by omega⟩
  have hx : x < y.n := by omega
  obtain ⟨k, i, hk, hi, rfl⟩ : ∃ k i, k < 2 ∧ i < 24 ∧ o = 24 * k + i :=
    ⟨o / 24, o % 24, by omega, by omega, by omega⟩
  have ep : y.buf + BitVec.ofNat 64 (48 * x + (24 * k + i)) = y.halfA x k + BitVec.ofNat 64 i := by
    rw [halfA, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
  have ep' : y.buf + BitVec.ofNat 64 (48 * x + (24 * k + i)) =
      y.buf + BitVec.ofNat 64 (48 * x) + BitVec.ofNat 64 (24 * k + i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hlen : ∀ e : E, e.toBytes.length = 24 := toBytes_length
  have hb := h x hx k hk i (by rw [hlen]; exact hi)
  rw [ep, hb]
  have hpx : y.entryReg x (y.buf + BitVec.ofNat 64 (48 * (x : Nat)) + BitVec.ofNat 64 (24 * k + i)) :=
    y.entryReg_of_lt (by omega)
  -- the chunk of `x`, and its range
  set ch := x / 512 with hch
  have hchw : x / y.w = ch := by rw [hw]
  have hlo : y.sLo ch ≤ x := by simp only [sLo, hw]; omega
  by_cases hin : c.start ≤ ch ∧ ch < c.stop
  · have hct : ch < y.tasks := by omega
    have hhi : x < y.sHi ch := by rw [y.sHi_eq h9 hn hct]; simp only [sLo, hw]; omega
    have hd : y.doneG c.start c.stop 0 0 x = y.gs.length :=
      doneN_all (by rw [hchw]; exact ⟨hin.1, hin.2, hhi⟩)
    rw [hd, partE_all]
    have hr : regionAt y.reg y.tasks ch (y.halfA x k + BitVec.ofNat 64 i) := by
      rw [← ep, ep']
      exact ⟨hct, x, hlo, hhi, hx, hpx⟩
    rw [SumsLayout.eff, regionsEff, loopEff, hTT.foldl_get?_of_mem c.start (c.stop - c.start) d0 hr,
      ite_eq_left ⟨hin.1, by omega⟩, taskAt, ite_eq_left hct, SumsLayout.task, rangeTask,
      hT.foldl_get?_of_mem (y.sLo ch) _ d0 (t := x) (by rw [← ep, ep']; exact ⟨hx, hpx⟩),
      ite_eq_left ⟨hlo, by omega⟩, taskAt, ite_eq_left hx, ← ep, ep', entryEff,
      get?_writeBytes _ _ _ _ _ (by decide), BitVec.add_comm (y.buf + BitVec.ofNat 64 (48 * x)),
      BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), ite_eq_left (by omega)]
    obtain ⟨g0, g1⟩ := getD_pair (y.newE d0 x 0) (y.newE d0 x 1) hi
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · rw [show 24 * 0 + i = i by omega, g0, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [hlen]; exact hi), Option.getD_some]
    · rw [show 24 * 1 + i = 24 + i by omega, g1, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [hlen]; exact hi), Option.getD_some]
  · have hd : y.doneG c.start c.stop 0 0 x = 0 := doneN_none (by rw [hchw]; exact hin)
    rw [hd, partE_zero]
    have he := bytesAt_eOf (d := d0) (a := y.halfA x k) fun i' hi' ↦ by
      rw [halfA, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hm _ (by omega)
    rw [← he i (by rw [hlen]; exact hi), SumsLayout.eff, regionsEff, loopEff]
    refine (hTT.foldl_writes c.start (c.stop - c.start) d0 _ fun ⟨t, h1, h2, ht, e, he1, he2, hen, hre⟩ ↦
      hin ?_).symm
    rw [← ep, ep'] at hre
    have hex := y.entry_unique hT hx hen hpx hre
    subst hex
    have : y.sHi t ≤ y.sLo t + 512 := by rw [y.sHi_eq h9 hn ht]
    simp only [sLo, hw] at he1 this
    have : e / 512 = t := by omega
    omega

end SumsLayout

end

end ProverX64V3Clmul.KeccakGkr.Prove
