module

public import ProverAsm.Contract.Commit.TransformJobs
public import ProverAsm.Runtime.TaskRegions
public import ProverX64V3Clmul.Ntt.Replicate.Facts
public import ProverX64V3Clmul.Runtime.Common
public import ProverX64V3Clmul.Trace.Common
public import ProverAsm.Commit.X64.Twiddle

/-!
# `replicate`'s tasks as writes of the message's bytes

`source::replicate` runs the tasks of its closure (`Replicate.Capture`) on the pool or inline. Task `t`
writes, unless it is skipped, the bytes of chunk `t / replicas` of the message into replica
`t % replicas` of the window. No task writes the message (held apart, or the window's replica 0, which
no task writes), so a task's bytes are the message's bytes at the dispatch, fixed: `task c B t` writes
them, `B` the message's bytes (`taskRegions`: tasks on disjoint regions).

`tasksRun_eq_writeWin`: the tasks run in order leave memory as `writeWin` of the model's `replicate`
(`ProverAsm.Model.Ntt.replicate`) leaves it, byte for byte.
-/

namespace ProverX64V3Clmul.Ntt.ReplicateFn

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.Ntt ProverAsm.Contract.Commit.TransformJobs
open ProverX64V3Clmul.Ntt.Replicate (Capture chunk)
open LeanVM.Parameters
open ProverAsm.Commit.X64.Twiddle (KsAt.word)
open ProverAsm.Statement.Commit

@[expose] public section

/-- Task `t`'s bytes: its copy's `8 len`, none when it is skipped. -/
def taskSz (c : Capture) (t : Nat) : Nat :=
  if c.inPlace = true ∧ t % c.replicas = 0 then 0 else 8 * c.len t

/-- Byte `b` of task `t`'s copy: byte `8 start + b` of the message, `B`. -/
def taskB (c : Capture) (B : Nat → UInt8) (t b : Nat) : UInt8 := B (8 * c.start t + b)

/-- **Task `t`** on memory: its copy's bytes written. -/
def task (c : Capture) (B : Nat → UInt8) : Nat → DataMem → DataMem :=
  bytesWrite c.copyDst (taskB c B) (taskSz c)

/-- Task `t`'s region: its copy's bytes. -/
def taskReg (c : Capture) : Nat → BitVec 64 → Prop := bytesReg c.copyDst (taskSz c)

/-- The tasks: `chunks · replicas`. -/
def ntask (c : Capture) : Nat := c.chunks * c.replicas

/-- The message's bytes in `d`, from `a`. -/
def msgBytes (d : DataMem) (a : BitVec 64) (j : Nat) : UInt8 := (d.get? (a + BitVec.ofNat 64 j)).getD 0

end

/-! ## Arithmetic -/

public section

theorem toNat_add_of {a : BitVec 64} {k : Nat} (h : a.toNat + k < 2 ^ 64) :
    (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt h]

/-- The copy's run: `start + len ≤ msg_len` for a task of `replicate`. -/
theorem start_add_len_le {c : Capture} {t : Nat} (ht : t < ntask c) (hR : 0 < c.replicas) :
    c.start t + c.len t ≤ c.msgLen := by
  have : c.start t < c.msgLen := Replicate.Run.start_lt (R := ⟨0, c, {}⟩) ht hR
  unfold Capture.len
  omega

/-- Task `t`'s first word in the window, `(t % replicas) · msg_len + start`. -/
@[expose] def copyOff (c : Capture) (t : Nat) : Nat := t % c.replicas * c.msgLen + c.start t

theorem off_add_len_le {c : Capture} {t : Nat} (ht : t < ntask c) (hR : 0 < c.replicas) :
    copyOff c t + c.len t ≤ c.replicas * c.msgLen :=
  Replicate.Run.off_add_len_le_win (R := ⟨0, c, {}⟩) ht hR

/-- **Task `t`'s region**, numerically: not skipped, the bytes `8 off` to `8 (off + len)` of the window. -/
theorem taskReg_iff {c : Capture} {t : Nat} (ht : t < ntask c) (hR : 0 < c.replicas)
    (hw : c.dst.toNat + c.winBytes ≤ 2 ^ 64) (p : BitVec 64) :
    taskReg c t p ↔ ¬ c.Skip t ∧ c.dst.toNat + 8 * copyOff c t ≤ p.toNat ∧
      p.toNat < c.dst.toNat + 8 * (copyOff c t + c.len t) := by
  have h1 := off_add_len_le ht hR
  have h2 : c.start t < c.msgLen := Replicate.Run.start_lt (R := ⟨0, c, {}⟩) ht hR
  have hl : 0 < c.len t := by unfold Capture.len chunk; omega
  have hwb : c.winBytes = 8 * (c.replicas * c.msgLen) := rfl
  have e : c.copyDst t = c.dst + BitVec.ofNat 64 (8 * copyOff c t) := rfl
  unfold taskReg bytesReg taskSz Capture.Skip
  by_cases hs : c.inPlace = true ∧ t % c.replicas = 0
  · rw [ite_eq_left hs]
    constructor
    · intro h; unfold InRange at h; omega
    · intro h; exact absurd hs h.1
  · rw [ite_eq_right hs]
    simp only [hs, not_false_eq_true, true_and]
    rw [e, ProverX64V3Clmul.Runtime.inRange_iff (by rw [toNat_add_of (by omega)]; omega),
      toNat_add_of (by omega)]
    omega

/-- A task's region is in the window. -/
theorem taskReg_win {c : Capture} {t : Nat} (ht : t < ntask c) (hR : 0 < c.replicas)
    (hw : c.dst.toNat + c.winBytes ≤ 2 ^ 64) {p : BitVec 64} (hp : taskReg c t p) :
    InRange c.dst c.winBytes p := by
  have h1 := off_add_len_le ht hR
  have hwb : c.winBytes = 8 * (c.replicas * c.msgLen) := rfl
  rw [taskReg_iff ht hR hw] at hp
  rw [ProverX64V3Clmul.Runtime.inRange_iff hw]
  omega

theorem taskSz_le (c : Capture) (t : Nat) : taskSz c t ≤ 2 ^ 64 := by
  unfold taskSz
  by_cases hs : c.inPlace = true ∧ t % c.replicas = 0
  · rw [ite_eq_left hs]; omega
  · rw [ite_eq_right hs]
    have : c.len t ≤ chunk := Replicate.Run.len_le (R := ⟨0, c, {}⟩) t
    unfold chunk at this; omega

/-- **Replicate's tasks are tasks on disjoint regions**, none holding a byte of the word at `cell`. -/
theorem taskRegions {c : Capture} (B : Nat → UInt8) (hR : 0 < c.replicas)
    (hw : c.dst.toNat + c.winBytes ≤ 2 ^ 64) {cell : BitVec 64}
    (hcell : ∀ i < 8, ¬ InRange c.dst c.winBytes (cell + BitVec.ofNat 64 i)) :
    TaskRegions (task c B) (taskReg c) (ntask c) cell := by
  refine bytes_taskRegions (taskB c B) (fun t _ ↦ ?_) (fun t t' ht ht' hne p hp hp' ↦ ?_)
    (fun t ht i hi hp ↦ hcell i hi (taskReg_win ht hR hw hp))
  · exact taskSz_le c t
  · have ha : copyOff c t + c.len t ≤ copyOff c t' ∨ copyOff c t' + c.len t' ≤ copyOff c t :=
      Replicate.Run.off_apart (R := ⟨0, c, {}⟩) ht ht' hR hne
    have e1 := (taskReg_iff ht hR hw p).mp hp
    have e2 := (taskReg_iff ht' hR hw p).mp hp'
    omega

end

/-! ## A byte of a word -/

public section

/-- Byte `j` of a lane read from memory: digit `j` of the word. -/
theorem getD_wordBytes_ofNat {v : Nat} (hv : v < 2 ^ 64) {j : Nat} (hj : j < 8) :
    (LeanVM.Protocol.KeccakHash.wordBytes (UInt64.ofNat v)).getD j 0 = UInt8.ofNat (v / 256 ^ j) := by
  have hw : (LeanVM.Protocol.KeccakHash.wordBytes (UInt64.ofNat v)).getD j 0 =
      (UInt64.ofNat v >>> (8 * j).toUInt64).toUInt8 := by
    unfold LeanVM.Protocol.KeccakHash.wordBytes
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
    rfl
  rw [hw]
  apply UInt8.toNat_inj.mp
  have h8 : (8 * j).toUInt64.toNat % 64 = 8 * j := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by omega : 8 * j < 64)
      (by decide)), Nat.mod_eq_of_lt (by omega)]
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv, h8,
    Nat.shiftRight_eq_div_pow, UInt8.toNat_ofNat', Nat.pow_mul]

/-- **A mapped byte is a byte of the lane read there.** -/
theorem get?_wordBytes {d : DataMem} {a : BitVec 64} (hm : Mapped d a 8) {j : Nat} (hj : j < 8) :
    d.get? (a + BitVec.ofNat 64 j) =
      some ((LeanVM.Protocol.KeccakHash.wordBytes (UInt64.ofNat (wordOf d a 8))).getD j 0) := by
  rw [WordAt.byte (v := wordOf d a 8) ⟨hm, rfl⟩ hj,
    getD_wordBytes_ofNat (Nat.lt_of_lt_of_le (ProverX64V3Clmul.Trace.wordOf_lt' d a 8) (by decide)) hj]

end


/-! ## The tasks leave the model's window -/

public section

/-- `(p - q).toNat` for `q = a + x ≤ p = a + y`, no wrap. -/
theorem sub_toNat {a : BitVec 64} {x y : Nat} (hxy : x ≤ y) (hy : a.toNat + y < 2 ^ 64) :
    (a + BitVec.ofNat 64 y - (a + BitVec.ofNat 64 x)).toNat = y - x := by
  have h1 := toNat_add_of (a := a) (k := y) hy
  have h2 := toNat_add_of (a := a) (k := x) (by omega)
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h1, h2]; omega), h1, h2]
  omega

/-- The model's message, `msgW` held apart or the window's first replica. -/
@[expose] def msgBuf (inPlace : Bool) (numNtts : Nat) (msgW : List K) : Option Buf :=
  if inPlace then none else some fun i l ↦ msgW.getD (i * numNtts + l) 0

/-- The byte index of lane `l`, byte `j`, of row `i`: its word, its row, its lane, its byte. -/
theorem idx_parts {numNtts i l j : Nat} (hl : l < numNtts) (hj : j < 8) :
    (8 * (i * numNtts + l) + j) / 8 = i * numNtts + l ∧ (i * numNtts + l) / numNtts = i ∧
      (i * numNtts + l) % numNtts = l ∧ (8 * (i * numNtts + l) + j) % 8 = j := by
  have h := div_mod_of_lt (a := i) hl
  exact ⟨by omega, h.1, h.2, by omega⟩

/-- **Byte `j` of lane `l` of row `firstRow + i` of the window after the tasks** is the same byte of `writeWin`
of the model's `replicate`, on the window read from the same memory `d`: the message in place (the window's
first replica) or held apart. -/
theorem tasksRun_window {c : Capture} {d : DataMem} {numNtts firstRow held msgRows R : Nat} {msgW : List K}
    (hn : 0 < numNtts) (hM : 0 < msgRows) (hHR : held = msgRows * R)
    (hRr : c.replicas = R) (hlen : c.msgLen = msgRows * numNtts)
    (hmap : Mapped d c.dst (8 * (held * numNtts))) (hnw : NoWrap c.dst (8 * (held * numNtts)))
    (hmsg : c.inPlace = true ∧ c.msg = c.dst ∨
      c.inPlace = false ∧ KsAt d c.msg msgW ∧ msgW.length = msgRows * numNtts)
    {cell : BitVec 64} (hcell : ∀ i < 8, ¬ InRange c.dst c.winBytes (cell + BitVec.ofNat 64 i))
    {i l j : Nat} (hi : i < held) (hl : l < numNtts) (hj : j < 8) :
    (tasksRun (task c (msgBytes d c.msg)) (ntask c) d).get?
        (c.dst + BitVec.ofNat 64 (8 * (i * numNtts + l) + j)) =
      (writeWin d c.dst numNtts firstRow held (replicate (msgBuf c.inPlace numNtts msgW) numNtts msgRows
        firstRow held (winBuf d c.dst numNtts firstRow))).get?
          (c.dst + BitVec.ofNat 64 (8 * (i * numNtts + l) + j)) := by
  have hR0 : 0 < R := Nat.pos_of_ne_zero fun h ↦ by subst h; simp [hHR] at hi
  have hwb : c.winBytes = 8 * (held * numNtts) := by
    show 8 * (c.replicas * c.msgLen) = _; rw [hRr, hlen, hHR, Nat.mul_comm msgRows R, Nat.mul_assoc]
  have hw : c.dst.toNat + c.winBytes ≤ 2 ^ 64 := by rw [hwb]; exact hnw
  have hTR := taskRegions (c := c) (msgBytes d c.msg) (by omega) hw hcell
  obtain ⟨e1, e2, e3, e4⟩ := idx_parts (i := i) (l := l) hl hj
  have hrow : (i + 1) * numNtts ≤ held * numNtts := Nat.mul_le_mul_right _ hi
  have hb : 8 * (i * numNtts + l) + j < 8 * (held * numNtts) := by rw [Nat.succ_mul] at hrow; omega
  have hbnw : c.dst.toNat + (8 * (i * numNtts + l) + j) < 2 ^ 64 := by unfold NoWrap at hnw; omega
  obtain ⟨hcw1, hcw2⟩ := cell_word i numNtts l msgRows hl hM
  have hyM : i % msgRows * numNtts + l < msgRows * numNtts := by
    have h1 := Nat.mod_lt i hM
    have h2 : (i % msgRows + 1) * numNtts ≤ msgRows * numNtts := Nat.mul_le_mul_right _ h1
    rw [Nat.succ_mul] at h2; omega
  have hyn := div_mod_of_lt (a := i % msgRows) hl
  -- The right side: the model's word at `y = (i % msgRows) · numNtts + l`.
  have hpw : (c.dst + BitVec.ofNat 64 (8 * (i * numNtts + l) + j) - c.dst).toNat = 8 * (i * numNtts + l) + j := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hrhs : (writeWin d c.dst numNtts firstRow held (replicate (msgBuf c.inPlace numNtts msgW) numNtts msgRows
        firstRow held (winBuf d c.dst numNtts firstRow))).get? (c.dst + BitVec.ofNat 64 (8 * (i * numNtts + l) + j)) =
      some ((msgWord (msgBuf c.inPlace numNtts msgW) (winBuf d c.dst numNtts firstRow) numNtts firstRow
        (i % msgRows * numNtts + l)).toBytes.getD j 0) := by
    unfold writeWin
    rw [get?_writeBytes _ _ _ _ _ (by unfold NoWrap at hnw; omega), hpw, ite_eq_left hb, e4, e1, e2, e3,
      replicate_eq _ _ _ _ _ hn hM ⟨R, hHR⟩ _ _ _ (Nat.le_add_right _ _) (by omega) hl, Nat.add_sub_cancel_left]
  rw [hrhs]
  -- Task `t` of chunk `ch` and replica `rep` of the byte.
  have hlenp : 0 < c.msgLen := by rw [hlen]; exact Nat.mul_pos hM hn
  have hrepR : i / msgRows < R := (Nat.div_lt_iff_lt_mul hM).mpr (by rw [Nat.mul_comm]; rw [hHR] at hi; exact hi)
  have hch : (i % msgRows * numNtts + l) / chunk < c.chunks := by
    unfold Capture.chunks
    rw [hlen]
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < chunk)).mpr
    have h1 := Nat.div_add_mod (msgRows * numNtts + chunk - 1) chunk
    have h2 := Nat.mod_lt (msgRows * numNtts + chunk - 1) (show 0 < chunk by decide)
    unfold chunk at *; omega
  have htn : (i % msgRows * numNtts + l) / chunk * c.replicas + i / msgRows < ntask c := by
    unfold ntask
    have h1 : ((i % msgRows * numNtts + l) / chunk + 1) * c.replicas ≤ c.chunks * c.replicas :=
      Nat.mul_le_mul_right _ hch
    rw [Nat.succ_mul, hRr] at h1; rw [hRr]; omega
  have hts := div_mod_of_lt (a := (i % msgRows * numNtts + l) / chunk) (show i / msgRows < c.replicas by rw [hRr]; exact hrepR)
  generalize ht : (i % msgRows * numNtts + l) / chunk * c.replicas + i / msgRows = t at hts htn
  have hoff : copyOff c t = i / msgRows * c.msgLen + chunk * ((i % msgRows * numNtts + l) / chunk) := by
    unfold copyOff Capture.start; rw [hts.1, hts.2]
  have hxsplit : i * numNtts + l = i / msgRows * c.msgLen + (i % msgRows * numNtts + l) := by
    have h1 := Nat.div_add_mod (i * numNtts + l) (msgRows * numNtts)
    rw [hcw1, hcw2] at h1; rw [hlen]; linarith
  have hchy := Nat.div_add_mod (i % msgRows * numNtts + l) chunk
  have hchy2 := Nat.mod_lt (i % msgRows * numNtts + l) (show 0 < chunk by decide)
  have hlenT : c.len t = min chunk (c.msgLen - chunk * ((i % msgRows * numNtts + l) / chunk)) := by
    unfold Capture.len Capture.start; rw [hts.1]
  -- The byte is in task `t`'s copy unless it is skipped.
  have hinT : ¬ c.Skip t → taskReg c t (c.dst + BitVec.ofNat 64 (8 * (i * numNtts + l) + j)) := fun hs ↦ by
    rw [taskReg_iff htn (by omega) hw, toNat_add_of hbnw]
    have hyl : i % msgRows * numNtts + l < c.msgLen := by rw [hlen]; exact hyM
    refine ⟨hs, ?_, ?_⟩
    · rw [hoff]; omega
    · rw [hoff, hlenT]; omega
  -- Task `t`'s byte there: the message's byte `8 y + j`.
  have hbyte : ¬ c.Skip t → (tasksRun (task c (msgBytes d c.msg)) (ntask c) d).get?
      (c.dst + BitVec.ofNat 64 (8 * (i * numNtts + l) + j)) =
      some (msgBytes d c.msg (8 * (i % msgRows * numNtts + l) + j)) := fun hs ↦ by
    rw [(hTR.tasksRun_get? d _).1 t htn (hinT hs), task, get?_bytesWrite _ _ _ (taskSz_le c t) d _,
      ite_eq_left (show bytesReg c.copyDst (taskSz c) t _ from hinT hs)]
    unfold taskB
    congr 2
    rw [show c.copyDst t = c.dst + BitVec.ofNat 64 (8 * copyOff c t) from rfl,
      sub_toNat (by rw [hoff]; omega) hbnw]
    unfold Capture.start; rw [hts.1, hoff]; omega
  rcases hmsg with ⟨hip, hmd⟩ | ⟨hip, hks, hml⟩
  · -- In place: the window's first replica.
    have hbuf : msgBuf c.inPlace numNtts msgW = none := by rw [hip]; rfl
    rw [hbuf]
    have hwa : winAddr c.dst numNtts firstRow (firstRow + i % msgRows) l =
        c.dst + BitVec.ofNat 64 (8 * (i % msgRows * numNtts + l)) := by
      unfold winAddr ProverAsm.Statement.Commit.off; rw [Nat.add_sub_cancel_left]
    have hm8 : Mapped d (c.dst + BitVec.ofNat 64 (8 * (i % msgRows * numNtts + l))) 8 := fun k hk ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have h3 : i % msgRows ≤ i := Nat.mod_le _ _
      have h4 : i % msgRows * numNtts ≤ i * numNtts := Nat.mul_le_mul_right _ h3
      exact hmap _ (by omega)
    have hval : (msgWord none (winBuf d c.dst numNtts firstRow) numNtts firstRow
        (i % msgRows * numNtts + l)).toBytes.getD j 0 =
        (d.get? (c.dst + BitVec.ofNat 64 (8 * (i % msgRows * numNtts + l) + j))).getD 0 := by
      unfold msgWord winBuf
      rw [hyn.1, hyn.2, hwa, BitVec.ofNat_add, ← BitVec.add_assoc, get?_wordBytes hm8 hj]
      rfl
    rw [hval]
    by_cases hs : c.Skip t
    · -- Replica `0`: no task writes it.
      have hr0 : i / msgRows = 0 := by have := hs.2; rw [hts.2] at this; exact this
      have hnone : ∀ t' < ntask c, ¬ taskReg c t' (c.dst + BitVec.ofNat 64 (8 * (i * numNtts + l) + j)) :=
        fun t' ht' hr ↦ by
          rw [taskReg_iff ht' (by omega) hw, toNat_add_of hbnw] at hr
          obtain ⟨hs', h1, h2⟩ := hr
          have hsl : c.start t' < c.msgLen := Replicate.Run.start_lt (R := ⟨0, c, {}⟩) ht' (show 0 < c.replicas by omega)
          have hle : c.len t' ≤ c.msgLen - c.start t' := Nat.min_le_right _ _
          apply hs'
          refine ⟨hip, ?_⟩
          have hlo : t' % c.replicas * c.msgLen ≤ i * numNtts + l := by unfold copyOff at h1; omega
          have hhi : i * numNtts + l < (t' % c.replicas + 1) * c.msgLen := by
            unfold copyOff at h2; rw [Nat.succ_mul]; omega
          have hq : (i * numNtts + l) / c.msgLen = t' % c.replicas :=
            Nat.div_eq_of_lt_le hlo hhi
          rw [← hq, hlen, hcw1, hr0]
      rw [(hTR.tasksRun_get? d _).2 hnone]
      have hi0 : i % msgRows = i := Nat.mod_eq_of_lt ((Nat.div_eq_zero_iff_lt hM).mp hr0)
      rw [hi0]
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hmap _ hb)
      rw [hv]; rfl
    · rw [hbyte hs, msgBytes, hmd]
  · -- Held apart.
    have hbuf : msgBuf c.inPlace numNtts msgW = some fun i l ↦ msgW.getD (i * numNtts + l) 0 := by
      rw [hip]; rfl
    have hns : ¬ c.Skip t := fun h ↦ by have h1 := h.1; rw [hip] at h1; exact absurd h1 (by decide)
    rw [hbuf, hbyte hns]
    unfold msgWord
    rw [hyn.1, hyn.2]
    have hw8 := ProverAsm.Commit.X64.Twiddle.KsAt.word hks (i := i % msgRows * numNtts + l) (by omega)
    have hb' := hw8 j (by simp only [LeanVM.Protocol.KeccakHash.wordBytes, List.length_map, List.length_range]; exact hj)
    unfold msgBytes
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, hb', Option.getD_some]
    show _ = some ((LeanVM.Protocol.KeccakHash.wordBytes (msgW.getD (i % msgRows * numNtts + l) 0).lane).getD j 0)
    generalize msgW.getD (i % msgRows * numNtts + l) 0 = x
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
      (by simp only [LeanVM.Protocol.KeccakHash.wordBytes, List.length_map, List.length_range]; exact hj),
      Option.getD_some]

end

end ProverX64V3Clmul.Ntt.ReplicateFn
