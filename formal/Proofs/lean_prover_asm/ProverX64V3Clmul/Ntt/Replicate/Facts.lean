module

public import ProverX64V3Clmul.Ntt.Replicate.Contract
public import Elf.X64.Sym

/-!
# `replicate`'s tasks: their places and why they are apart

`Run` bundles `memcpy`'s stack `S`, the captures and the entry state. Task `t` copies `len t` words to
word `off t = (t % replicas) · msg_len + start t` of the window, from word `start t` of the message.
For a task of `replicate` (`t < chunks · replicas`), `start t < msg_len`, so the copy is in its replica
(`off_add_len_le`): copies of distinct tasks are apart (`off_apart`), and a copy is apart from every
source, the message's own replica 0 included when the message is in place (`off_apart_src`).
-/

namespace ProverX64V3Clmul.Ntt.Replicate

open NativeRustcX64

@[expose] public section

/-- **A call of the task closure**: `memcpy`'s stack, the captures, the entry state. -/
structure Run where
  S : Nat
  c : Capture
  m0 : MachineData

namespace Run

variable (R : Run)

/-- The tasks' range. -/
def lo : Nat := (reg R.m0 .rsi).toNat
def hi : Nat := (reg R.m0 .rdx).toNat
/-- The stack the call uses. -/
def n : Nat := replStack R.S
/-- The closure's own frame: the 64 bytes below the entry's RSP. -/
def F : BitVec 64 := stackBelow R.m0 replFrame
/-- `ReplPre` of the run. -/
def Pre [Kraken.Labels] : Prop := ReplPre R.S R.c R.m0

/-- Task `t`'s first word in the window. -/
def off (t : Nat) : Nat := t % R.c.replicas * R.c.msgLen + R.c.start t

/-- The bytes task `t` writes: its copy, unless it is skipped. -/
def Copied (t : Nat) (p : BitVec 64) : Prop := ¬R.c.Skip t ∧ InRange (R.c.copyDst t) (8 * R.c.len t) p

/-- **Memory after the tasks `[lo, t)`**: their copies done, from the entry's message; the same but
there and on the stack; mapped bytes kept. -/
structure MemInv (t : Nat) (d : DataMem) : Prop where
  copies : ∀ t', R.lo ≤ t' → t' < t → ¬R.c.Skip t' →
    BytesAt d (R.c.copyDst t') (bytesOf R.m0.dmem (R.c.copySrc t') (8 * R.c.len t'))
  same : SameOutside R.m0.dmem d (fun p ↦ (∃ t', R.lo ≤ t' ∧ t' < t ∧ R.Copied t' p) ∨
    InRange (stackBelow R.m0 R.n) R.n p)
  kept : Kept R.m0.dmem d

end Run

end

namespace Run

variable {R : Run}

public section

theorem start_lt {t : Nat} (ht : t < R.c.chunks * R.c.replicas) (hR : 0 < R.c.replicas) :
    R.c.start t < R.c.msgLen := by
  have h1 : t / R.c.replicas < R.c.chunks := (Nat.div_lt_iff_lt_mul hR).mpr ht
  have hc : chunk = 16384 := rfl
  unfold Capture.chunks at h1
  unfold Capture.start
  have h3 : chunk * (t / R.c.replicas) + chunk ≤ R.c.msgLen + chunk - 1 := by
    have := (Nat.le_div_iff_mul_le (by decide : 0 < chunk)).mp (show t / R.c.replicas + 1 ≤ _ from h1)
    rw [Nat.add_mul, Nat.one_mul] at this
    rw [Nat.mul_comm]
    exact this
  omega

theorem len_le (t : Nat) : R.c.len t ≤ chunk := Nat.min_le_left _ _

theorem start_add_len {t : Nat} : R.c.start t + R.c.len t ≤ R.c.msgLen ∨ R.c.msgLen ≤ R.c.start t := by
  unfold Capture.len
  omega

/-- A task's copy is in its replica. -/
theorem off_add_len_le {t : Nat} (ht : t < R.c.chunks * R.c.replicas) (hR : 0 < R.c.replicas) :
    R.off t + R.c.len t ≤ (t % R.c.replicas + 1) * R.c.msgLen := by
  have := start_lt ht hR
  unfold off Capture.len
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- A task's copy is in the window. -/
theorem off_add_len_le_win {t : Nat} (ht : t < R.c.chunks * R.c.replicas) (hR : 0 < R.c.replicas) :
    R.off t + R.c.len t ≤ R.c.replicas * R.c.msgLen := by
  have h := off_add_len_le ht hR
  have : (t % R.c.replicas + 1) * R.c.msgLen ≤ R.c.replicas * R.c.msgLen :=
    Nat.mul_le_mul_right _ (Nat.mod_lt _ hR)
  omega

/-- **Copies of distinct tasks are apart.** -/
theorem off_apart {t t' : Nat} (ht : t < R.c.chunks * R.c.replicas) (ht' : t' < R.c.chunks * R.c.replicas)
    (hR : 0 < R.c.replicas) (hne : t ≠ t') :
    R.off t + R.c.len t ≤ R.off t' ∨ R.off t' + R.c.len t' ≤ R.off t := by
  have h1 := off_add_len_le ht hR
  have h2 := off_add_len_le ht' hR
  by_cases hr : t % R.c.replicas = t' % R.c.replicas
  · have hq : t / R.c.replicas ≠ t' / R.c.replicas := fun hq ↦ hne (by
      rw [← Nat.div_add_mod t R.c.replicas, ← Nat.div_add_mod t' R.c.replicas, hq, hr])
    have hl := len_le (R := R) t
    have hl' := len_le (R := R) t'
    unfold off Capture.start at *
    rw [hr]
    rcases Nat.lt_or_gt_of_ne hq with h | h
    · have := Nat.mul_le_mul_left chunk (show t / R.c.replicas + 1 ≤ t' / R.c.replicas from h)
      rw [Nat.mul_add, Nat.mul_one] at this
      exact .inl (by omega)
    · have := Nat.mul_le_mul_left chunk (show t' / R.c.replicas + 1 ≤ t / R.c.replicas from h)
      rw [Nat.mul_add, Nat.mul_one] at this
      exact .inr (by omega)
  · have hoff : ∀ s, s % R.c.replicas * R.c.msgLen ≤ R.off s := fun s ↦ by unfold off; omega
    rcases Nat.lt_or_gt_of_ne hr with h | h
    · have := Nat.mul_le_mul_right R.c.msgLen (show t % R.c.replicas + 1 ≤ t' % R.c.replicas from h)
      have := hoff t'
      exact .inl (by omega)
    · have := Nat.mul_le_mul_right R.c.msgLen (show t' % R.c.replicas + 1 ≤ t % R.c.replicas from h)
      have := hoff t
      exact .inr (by omega)

/-- **A copy is apart from the message's replica 0**, where the task is not skipped and the message
is in place: its replica is not 0. -/
theorem off_apart_src {t t' : Nat} (ht : t < R.c.chunks * R.c.replicas) (hR : 0 < R.c.replicas)
    (hin : R.c.inPlace = true) (hs : ¬R.c.Skip t') :
    R.c.start t + R.c.len t ≤ R.off t' := by
  have h0 : t' % R.c.replicas ≠ 0 := fun h ↦ hs ⟨hin, h⟩
  have := start_lt ht hR
  have : R.c.msgLen ≤ t' % R.c.replicas * R.c.msgLen := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h0)
  unfold off Capture.len
  omega

end

end Run

end ProverX64V3Clmul.Ntt.Replicate
