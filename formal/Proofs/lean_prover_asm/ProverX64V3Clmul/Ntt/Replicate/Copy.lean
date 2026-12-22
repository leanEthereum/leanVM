module

public import ProverX64V3Clmul.Ntt.Replicate.Env
public import Elf.X64.Got

/-!
# `replicate`'s task: what a copy changes

A task's copy is in the window, apart from the stack (`copy_apart_stack`) and from every other task's
copy (`copies_apart`). Its source is the message's words `[start, start + len)`: in the message apart
from the window, or, in place, in replica 0, which no task that is not skipped writes (`Src`,
`src_ok`). So after the tasks `[lo, t)` the source holds the entry's bytes (`src_bytes`), and a copy of
task `t` takes memory as after `[lo, t)` to memory as after `[lo, t + 1)` (`memInv_copy`).
-/

namespace ProverX64V3Clmul.Ntt.Replicate

open NativeRustcX64 NativeRustcX64.Sym

namespace Run

variable {R : Run}

public section

variable [Kraken.Labels] (h : R.Pre)
include h

theorem stk_noWrap : (stackBelow R.m0 R.n).toNat + (R.n + 8) ≤ 2 ^ 64 := by
  have := stk_toNat h
  have := F_noWrap h
  omega

theorem win_stack : Apart R.c.dst R.c.winBytes (stackBelow R.m0 R.n) (R.n + 8) := h.2.2.2.2.2.2.2.2.2.1

/-- Task `t`'s copy is apart from the call's stack. -/
theorem copy_apart_stack {t : Nat} (ht : t < R.c.chunks * R.c.replicas) :
    Apart (R.c.copyDst t) (8 * R.c.len t) (stackBelow R.m0 R.n) (R.n + 8) := by
  have := copyDst_toNat h ht
  have := win_stack h
  unfold Apart at *
  omega

/-- **Copies of distinct tasks are apart.** -/
theorem copies_apart {t t' : Nat} (ht : t < R.c.chunks * R.c.replicas) (ht' : t' < R.c.chunks * R.c.replicas)
    (hne : t ≠ t') : Apart (R.c.copyDst t) (8 * R.c.len t) (R.c.copyDst t') (8 * R.c.len t') := by
  have h1 := (copyDst_toNat h ht).1
  have h2 := (copyDst_toNat h ht').1
  have := off_apart ht ht' (replicas_pos h) hne
  unfold Apart
  omega

omit [Kraken.Labels] h in
/-- A byte of a range that does not wrap, outside a range apart from it. -/
theorem not_in {a b : BitVec 64} {n m i : Nat} (hap : Apart a n b m) (ha : a.toNat + n ≤ 2 ^ 64)
    (hb : b.toNat + m ≤ 2 ^ 64) (hi : i < n) : ¬InRange b m (a + BitVec.ofNat 64 i) :=
  Apart.not_inRange hap ha hb hi

/-- **Task `t`'s source**: the message's words `[start, start + len)`, not wrapping around, mapped at
the entry, apart from the stack, from task `t`'s copy, and written by no task. -/
structure Src (t : Nat) : Prop where
  noWrap : (R.c.copySrc t).toNat + 8 * R.c.len t ≤ 2 ^ 64
  mapped : Mapped R.m0.dmem (R.c.copySrc t) (8 * R.c.len t)
  stack : Apart (R.c.copySrc t) (8 * R.c.len t) (stackBelow R.m0 R.n) (R.n + 8)
  copy : Apart (R.c.copyDst t) (8 * R.c.len t) (R.c.copySrc t) (8 * R.c.len t)
  others : ∀ t', t' < R.c.chunks * R.c.replicas → ¬R.c.Skip t' →
    Apart (R.c.copySrc t) (8 * R.c.len t) (R.c.copyDst t') (8 * R.c.len t')

theorem src_ok {t : Nat} (ht : t < R.c.chunks * R.c.replicas) (hns : ¬R.c.Skip t) : R.Src t := by
  have hs := start_lt ht (replicas_pos h)
  have hsl : R.c.start t + R.c.len t ≤ R.c.msgLen := by unfold Capture.len; omega
  have hw := win_noWrap h
  have hst := stk_toNat h
  have hws := win_stack h
  have hd := copyDst_toNat h ht
  have hdt : ∀ t', t' < R.c.chunks * R.c.replicas → R.c.dst.toNat + 8 * R.off t' + 8 * R.c.len t' ≤
      R.c.dst.toNat + R.c.winBytes := fun t' ht' ↦ (copyDst_toNat h ht').2
  have hL : R.c.msgLen ≤ R.c.replicas * R.c.msgLen := Nat.le_mul_of_pos_left _ (replicas_pos h)
  have hwb : R.c.winBytes = 8 * (R.c.replicas * R.c.msgLen) := rfl
  have hn : R.n = replStack R.S := rfl
  rcases h.2.2.2.2.2.2.2.1 with ⟨hin, hmd⟩ | ⟨hmap, hmnw, hmw, hms⟩
  · -- In place: the source is in replica 0.
    have hsrc : (R.c.copySrc t).toNat = R.c.dst.toNat + 8 * R.c.start t := by
      unfold Capture.copySrc
      rw [hmd, toNat_add_ofNat _ _ (by unfold Capture.winBytes at hw; omega)]
    unfold Capture.winBytes at hw hd hdt
    refine ⟨by omega, fun i hi ↦ ?_, ?_, ?_, fun t' ht' hns' ↦ ?_⟩
    · have := h.2.2.2.2.2.1 (8 * R.c.start t + i) (by unfold Capture.winBytes; omega)
      rwa [← addr_add, show R.c.dst + BitVec.ofNat 64 (8 * R.c.start t) = R.c.copySrc t by
        unfold Capture.copySrc; rw [hmd]] at this
    · unfold Apart at hws ⊢
      omega
    · have := off_apart_src ht (replicas_pos h) hin hns
      unfold Apart
      omega
    · have := off_apart_src ht (replicas_pos h) hin hns'
      have := (copyDst_toNat h ht').1
      unfold Apart
      omega
  · -- The message, apart from the window.
    have hsrc : (R.c.copySrc t).toNat = R.c.msg.toNat + 8 * R.c.start t := by
      unfold Capture.copySrc
      rw [toNat_add_ofNat _ _ (by unfold NoWrap at hmnw; omega)]
    unfold NoWrap at hmnw
    simp only at hms
    rw [← hn] at hms
    refine ⟨by omega, fun i hi ↦ ?_, ?_, ?_, fun t' ht' _ ↦ ?_⟩
    · have := hmap (8 * R.c.start t + i) (by omega)
      rwa [← addr_add] at this
    · unfold Apart at hms ⊢
      omega
    · unfold Apart at hmw ⊢
      omega
    · have := copyDst_toNat h ht'
      unfold Apart at hmw ⊢
      omega

/-- **The source holds the entry's bytes** after the tasks `[lo, t)`. -/
theorem src_bytes {t t0 : Nat} (hs : R.Src t) {d : DataMem}
    (hmem : R.MemInv t0 d) (ht0 : t0 ≤ R.hi) (hlo : R.lo < R.hi) {i : Nat} (hi : i < 8 * R.c.len t) :
    d.get? (R.c.copySrc t + BitVec.ofNat 64 i) = R.m0.dmem.get? (R.c.copySrc t + BitVec.ofNat 64 i) := by
  have hst := stk_noWrap h
  refine hmem.same _ fun hin ↦ ?_
  rcases hin with ⟨t', h1, h2, hns', hc⟩ | hin
  · have ht' := tasks_lt h (Nat.lt_of_lt_of_le h2 ht0) hlo
    have := copyDst_toNat h ht'
    have := win_noWrap h
    exact not_in (hs.others t' ht' hns') hs.noWrap (by omega) hi hc
  · refine not_in hs.stack hs.noWrap hst hi ?_
    rw [inRange_iff (by omega)] at hin ⊢
    omega

theorem stack_in {a : BitVec 64} (ha : InRange (stackBelow R.m0 R.n) R.n a) :
    InRange (stackBelow R.m0 R.n) (R.n + 8) a := by
  have hst := stk_noWrap h
  rw [inRange_iff (by omega)] at ha ⊢
  omega

/-- **Memory after task `t`'s copy**: memory as after `[lo, t)`, then the copy of the source's bytes,
other bytes kept but the stack's. -/
theorem memInv_copy {t : Nat} (htlo : R.lo ≤ t) (hthi : t < R.hi) (hns : ¬R.c.Skip t) {d0 d1 : DataMem}
    (hmem : R.MemInv t d0)
    (hcopy : BytesAt d1 (R.c.copyDst t) (NativeRustcX64.bytesOf d0 (R.c.copySrc t) (8 * R.c.len t)))
    (hsame : SameOutside d0 d1 (fun p ↦ InRange (R.c.copyDst t) (8 * R.c.len t) p ∨
      InRange (stackBelow R.m0 R.n) R.n p))
    (hk : Kept d0 d1) : R.MemInv (t + 1) d1 := by
  have hlo : R.lo < R.hi := Nat.lt_of_le_of_lt htlo hthi
  have ht := tasks_lt h hthi hlo
  have hs := src_ok h ht hns
  have hst := stk_noWrap h
  have hw := win_noWrap h
  have hd := copyDst_toNat h ht
  have hbytes : NativeRustcX64.bytesOf d0 (R.c.copySrc t) (8 * R.c.len t) =
      NativeRustcX64.bytesOf R.m0.dmem (R.c.copySrc t) (8 * R.c.len t) := by
    unfold NativeRustcX64.bytesOf
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    rw [src_bytes h hs hmem (Nat.le_of_lt hthi) hlo hi]
  refine ⟨fun t' h1 h2 hns' ↦ ?_, fun a ha ↦ ?_, fun a ha ↦ hk a (hmem.kept a ha)⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h2 | rfl
    · have ht' := tasks_lt h (Nat.lt_trans h2 hthi) hlo
      have hd' := copyDst_toNat h ht'
      have hap := copies_apart h ht' ht (by omega)
      have hsa := copy_apart_stack h ht'
      intro i hi
      simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range] at hi
      rw [hsame _ fun hin ↦ ?_]
      · exact hmem.copies t' h1 h2 hns' i (by simp [NativeRustcX64.bytesOf]; omega)
      rcases hin with hin | hin
      · exact not_in hap (by omega) (by omega) hi hin
      · exact not_in hsa (by omega) hst hi (stack_in h hin)
    · rw [← hbytes]
      exact hcopy
  · rw [hsame a fun hin ↦ ha ?_, hmem.same a fun hin ↦ ha ?_]
    · rcases hin with ⟨t', h1, h2, hc⟩ | hin
      · exact .inl ⟨t', h1, Nat.lt_succ_of_lt h2, hc⟩
      · exact .inr hin
    · rcases hin with hin | hin
      · exact .inl ⟨t, htlo, Nat.lt_succ_self t, hns, hin⟩
      · exact .inr hin

end

end Run

end ProverX64V3Clmul.Ntt.Replicate
