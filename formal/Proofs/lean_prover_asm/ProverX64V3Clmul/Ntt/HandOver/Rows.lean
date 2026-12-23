module

public import ProverX64V3Clmul.Ntt.HandOver.Basic
public import ProverAsm.Contract.Commit.Layout

/-!
# `hand_over`'s closure: the rows the sink is handed, and the calls' effects

- `rows_congr`: a block's rows read only the window's words;
- `E_succ`, `E_win`: the calls' effects after one more task; they keep the window's words
  (`SinkSeq.keep`);
- `ReadyE`, `readyE_start`, `readyE_succ`: the sink's invariant and the blocks left not done, fitting
  and with their `Pre`, from the claim's readiness and each call's `SinkJob.Steps`;
- `ksAt_rows`: block `i`'s rows in memory whose window's words are the entry's, as `KsAt`.
-/

namespace ProverX64V3Clmul.Ntt.HandOver

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs LeanVM.Parameters ProverAsm.Model.Ntt

@[expose] public section

namespace Ctx

variable (x : Ctx)

/-- The window's words: memory `d`'s bytes there are `d'`'s. -/
def WinEq (d d' : DataMem) : Prop :=
  ∀ i < 8 * (x.held * x.numNtts), d.get? (x.w + BitVec.ofNat 64 i) = d'.get? (x.w + BitVec.ofNat 64 i)

/-- The sink's invariant and, of the blocks from `t` on, not done, fitting and with their `Pre` for
the entry's rows, in the calls' effects after the tasks before `t`. -/
def ReadyE (t : Nat) : Prop :=
  x.j.Inv (x.E t) ∧ ∀ i, t ≤ i → i < x.c.stop →
    ¬ x.j.Done (x.E t) (x.first i) ∧ x.j.Fits x.lr (x.first i) (2 ^ x.lr * x.numNtts) (x.E t) ∧
      x.j.Pre (x.first i) (x.rows x.m0.dmem i) (x.E t)

end Ctx

/-! ## Bytes and words -/

theorem inRange_add' {a : BitVec 64} {n i : Nat} (hi : i < n) : InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi

theorem wordOf_lt (d : DataMem) (a : BitVec 64) : ∀ n, wordOf d a n < 256 ^ n
  | 0 => by simp [wordOf]
  | n + 1 => by
    have ih := wordOf_lt d a n
    have hb := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 n)).getD 0)
    unfold wordOf at ih ⊢
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Nat.pow_succ]
    have : ((d.get? (a + BitVec.ofNat 64 n)).getD 0).toNat * 256 ^ n ≤ 255 * 256 ^ n :=
      Nat.mul_le_mul_right _ (by omega)
    omega

/-- Byte `t` of `xs`'s bytes, eight a word. -/
theorem getElem?_flatMap_toBytes : ∀ (xs : List K) (y u : Nat), y < xs.length → u < 8 →
    (xs.flatMap K.toBytes)[8 * y + u]? = (xs.getD y 0).toBytes[u]?
  | [], _, _, hy, _ => absurd hy (Nat.not_lt_zero _)
  | a :: xs, 0, u, _, hu => by
    rw [Nat.mul_zero, Nat.zero_add, List.flatMap_cons, List.getElem?_append_left (by
      simp [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]; omega), List.getD_cons_zero]
  | a :: xs, y + 1, u, hy, hu => by
    rw [List.flatMap_cons, List.getElem?_append_right (by
      simp [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]; omega)]
    have hl : a.toBytes.length = 8 := by simp [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]
    rw [hl, show 8 * (y + 1) + u - 8 = 8 * y + u by omega]
    exact getElem?_flatMap_toBytes xs y u (by simp at hy; omega) hu

theorem toBytes_ofLane_getElem? (W : Nat) {u : Nat} (hu : u < 8) :
    (K.ofLane (UInt64.ofNat W)).toBytes[u]? = some (UInt8.ofNat (W % 2 ^ 64 / 256 ^ u)) := by
  have e : (K.ofLane (UInt64.ofNat W)).toBytes =
      (List.range 8).map (Sym.byteOf (K.ofLane (UInt64.ofNat W)).lane.toBitVec) := by
    rw [K.toBytes, ← NativeRustcX64.Hasher.wordBytes_ofBitVec]
  rw [e, List.getElem?_map, List.getElem?_range hu]
  simp only [Option.map_some, Option.some.injEq, Sym.byteOf]
  rw [show (K.ofLane (UInt64.ofNat W)).lane.toBitVec = BitVec.ofNat 64 W from rfl, BitVec.toNat_ofNat,
    Nat.pow_mul]

/-- **A word's bytes in memory**: byte `u` of the word read at `a` is the byte there. -/
theorem byte_of_wordOf {d : DataMem} {a : BitVec 64} (hm : Mapped d a 8) {u : Nat} (hu : u < 8) :
    d.get? (a + BitVec.ofNat 64 u) =
      (K.ofLane (UInt64.ofNat (wordOf d a 8))).toBytes[u]? := by
  rw [toBytes_ofLane_getElem? _ hu, Nat.mod_eq_of_lt (lt_of_lt_of_eq (wordOf_lt d a 8) (by norm_num))]
  exact WordAt.byte ⟨hm, rfl⟩ hu

section
variable {x : Ctx}

theorem length_rows (d : DataMem) (i : Nat) : (x.rows d i).length = 2 ^ x.lr * x.numNtts := by
  simp [Ctx.rows, handRows]

/-- The index in the window's words of word `y` of block `i`. -/
theorem rowIdx {i y : Nat} :
    (x.firstRow + i * 2 ^ x.lr + y / x.numNtts - x.firstRow) * x.numNtts + y % x.numNtts =
      i * (x.numNtts * 2 ^ x.lr) + y := by
  rw [Nat.add_assoc x.firstRow, Nat.add_sub_cancel_left, Nat.add_mul, Nat.add_assoc, Nat.div_add_mod']
  rw [Nat.mul_assoc, Nat.mul_comm (2 ^ x.lr) x.numNtts]

theorem E_succ {t : Nat} (ht : x.c.start ≤ t) : x.E (t + 1) = x.body t (x.E t) := by
  unfold Ctx.E
  rw [show t + 1 - x.c.start = t - x.c.start + 1 by omega, List.range'_concat, List.foldl_append,
    List.foldl_cons, List.foldl_nil, show x.c.start + 1 * (t - x.c.start) = t by omega]

/-- Steps that keep the byte `p` while it is off the heap's blocks, and leave it off them, keep it. -/
theorem foldl_keep {H : DataMem → List (BitVec 64 × Nat)} {p : BitVec 64} (f : Nat → DataMem → DataMem)
    (hf : ∀ i d, ¬ HeapAt H d p → (f i d).get? p = d.get? p ∧ ¬ HeapAt H (f i d) p) :
    ∀ (l : List Nat) (d : DataMem), ¬ HeapAt H d p → (l.foldl (fun d i ↦ f i d) d).get? p = d.get? p
  | [], _, _ => rfl
  | i :: l, d, hd => by
    obtain ⟨e, hd'⟩ := hf i d hd
    rw [List.foldl_cons, foldl_keep f hf l _ hd', e]

variable [Host]

namespace Ctx.Ok

variable (h : x.Ok)
include h

theorem stop_le : x.c.stop ≤ x.held / 2 ^ x.lr := h.claim.2.1

/-- Block `i`'s words are in the window, for a block of the job. -/
theorem rowIdx_lt {i y : Nat} (hi : i < x.held / 2 ^ x.lr) (hy : y < 2 ^ x.lr * x.numNtts) :
    i * (x.numNtts * 2 ^ x.lr) + y < x.held * x.numNtts := by
  obtain ⟨q, hq⟩ := h.dvdHeld
  have hp : 0 < 2 ^ x.lr := Nat.two_pow_pos _
  rw [hq, Nat.mul_div_cancel_left _ hp] at hi
  have hH : x.held * x.numNtts = q * (x.numNtts * 2 ^ x.lr) := by
    rw [hq, Nat.mul_comm (2 ^ x.lr) q, Nat.mul_assoc, Nat.mul_comm (2 ^ x.lr) x.numNtts]
  have h1 := Nat.mul_le_mul_right (x.numNtts * 2 ^ x.lr) (show i + 1 ≤ q by omega)
  rw [Nat.succ_mul] at h1
  rw [Nat.mul_comm (2 ^ x.lr) x.numNtts] at hy
  rw [hH]
  omega

/-- The window's words do not wrap around. -/
theorem win_nw : x.w.toNat + 8 * (x.held * x.numNtts) ≤ 2 ^ 64 :=
  h.nw (winRegion x.w x.numNtts x.held) (by simp [Ctx.rs])

/-- **A block's rows read only the window's words.** -/
theorem rows_congr {d d' : DataMem} (hw : x.WinEq d d') {i : Nat} (hi : i < x.held / 2 ^ x.lr) :
    x.rows d i = x.rows d' i := by
  unfold Ctx.rows handRows
  refine List.map_congr_left fun y hy ↦ ?_
  rw [List.mem_range] at hy
  unfold winBuf
  rw [wordOf_congr (d := d) (d' := d') fun u hu ↦ ?_]
  simp only [winAddr]
  rw [rowIdx, Sym.addr_add]
  exact hw _ (by have := h.rowIdx_lt hi hy; omega)

end Ctx.Ok

/-! ## The calls' effects -/

namespace Ctx.Ok

variable (h : x.Ok)
include h

/-- The window's words are off the heap's blocks at the claim's start. -/
theorem win_off_heap {u : Nat} (hu : u < 8 * (x.held * x.numNtts)) :
    ¬ HeapAt x.H x.m0.dmem (x.w + BitVec.ofNat 64 u) := fun ⟨b, hb, hin⟩ ↦ by
  obtain ⟨e, hi⟩ := inRange_base hin
  exact h.inv.2.2.2.2.2.2.2 b hb _ hi (by rw [e]; exact ⟨winRegion x.w x.numNtts x.held, by simp [Ctx.rs],
    inRange_add' hu⟩)

/-- **The calls' effects keep the window's words** (`SinkSeq.keep`), off the heap's blocks at the claim's
start and so after each call. -/
theorem E_win (t : Nat) : x.WinEq (x.E t) x.m0.dmem := fun _ hi ↦
  foldl_keep _ (fun _ d hd ↦ h.seq.keep _ _ d _ (inRange_add' hi) hd) _ _ (h.win_off_heap hi)

theorem first_dvd (i : Nat) : 2 ^ x.lr ∣ x.first i :=
  Nat.dvd_add h.dvdFirst (Dvd.intro_left _ rfl)

omit [Host] h in
theorem first_ne {i i' : Nat} (hne : i ≠ i') : x.first i ≠ x.first i' := fun he ↦ by
  unfold Ctx.first at he
  exact hne (Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos x.lr) (show i * 2 ^ x.lr = i' * 2 ^ x.lr by omega))

/-- **The claim's blocks are ready at its start.** -/
theorem readyE_start : x.ReadyE x.c.start := by
  have hE : x.E x.c.start = x.m0.dmem := by simp [Ctx.E]
  rw [Ctx.ReadyE, hE]
  exact ⟨h.inv.2.2.2.2.2.2.1, fun i h1 h2 ↦ h.ready i h1 h2⟩

/-- **A call keeps the next blocks ready** (`SinkJob.Steps`). -/
theorem readyE_succ {t : Nat} (ht : x.c.start ≤ t) (hts : t < x.c.stop) (hR : x.ReadyE t) :
    x.ReadyE (t + 1) := by
  obtain ⟨hinv, hb⟩ := hR
  obtain ⟨hd, hf, hpre⟩ := hb t (Nat.le_refl _) hts
  have hr : x.rows (x.E t) t = x.rows x.m0.dmem t := h.rows_congr (h.E_win t) (by have := h.stop_le; omega)
  have hst := h.steps x.lr (x.first t) (x.rows (x.E t) t) (x.E t) (h.first_dvd t) hinv (by rw [hr]; exact hpre)
    hd (by rw [length_rows]; exact hf)
  have hE : x.E (t + 1) = x.j.eff (x.first t) (x.rows (x.E t) t) (x.E t) := E_succ ht
  rw [Ctx.ReadyE, hE]
  refine ⟨hst.1, fun i h1 h2 ↦ ?_⟩
  obtain ⟨hd', hf', hp'⟩ := hb i (by omega) h2
  obtain ⟨e1, e2, e3⟩ := hst.2.2 (x.first i) (x.rows x.m0.dmem i) (h.first_dvd i) (first_ne (by omega))
  exact ⟨e1 hd', e2 _ hf', e3 hp'⟩

/-- **Block `i`'s rows in memory**, where the window's words are the entry's. -/
theorem ksAt_rows {d : DataMem} (hw : x.WinEq d x.m0.dmem) {i : Nat} (hi : i < x.held / 2 ^ x.lr) :
    KsAt d (x.w + BitVec.ofNat 64 (8 * (i * (x.numNtts * 2 ^ x.lr)))) (x.rows x.m0.dmem i) := by
  have hnw := h.win_nw
  have hlt := h.rowIdx_lt hi (y := 2 ^ x.lr * x.numNtts - 1)
  have hlen := length_rows (x := x) x.m0.dmem i
  have hmap : Mapped x.m0.dmem x.w (8 * (x.held * x.numNtts)) := h.inv.2.2.2.2.1
  by_cases hz : 2 ^ x.lr * x.numNtts = 0
  · refine ⟨by unfold NoWrap; rw [hlen, hz]; simp; omega, fun b hb ↦ ?_⟩
    have : x.rows x.m0.dmem i = [] := List.eq_nil_of_length_eq_zero (by rw [hlen, hz])
    rw [this] at hb
    simp at hb
  have hlt := hlt (by omega)
  refine ⟨?_, fun b hb ↦ ?_⟩
  · unfold NoWrap
    rw [hlen, BitVec.toNat_add_of_lt (by rw [BitVec.toNat_ofNat]; omega)]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [Nat.mul_comm (2 ^ x.lr) x.numNtts] at hlt ⊢
    omega
  · have hb' : b < 8 * (2 ^ x.lr * x.numNtts) := by
      rw [ProverAsm.Contract.Commit.length_flatMap_toBytes, hlen] at hb; exact hb
    obtain ⟨y, u, hu, rfl⟩ : ∃ y u, u < 8 ∧ b = 8 * y + u :=
      ⟨b / 8, b % 8, Nat.mod_lt _ (by decide), (Nat.div_add_mod b 8).symm⟩
    have hy : y < 2 ^ x.lr * x.numNtts := by omega
    rw [← List.getElem?_eq_getElem hb, getElem?_flatMap_toBytes _ y u (by rw [hlen]; exact hy) hu]
    have hidx := h.rowIdx_lt hi hy
    rw [Sym.addr_add, show 8 * (i * (x.numNtts * 2 ^ x.lr)) + (8 * y + u) =
      8 * (i * (x.numNtts * 2 ^ x.lr) + y) + u by omega]
    rw [hw _ (show 8 * (i * (x.numNtts * 2 ^ x.lr) + y) + u < 8 * (x.held * x.numNtts) by omega),
      ← Sym.addr_add]
    have hg : (x.rows x.m0.dmem i).getD y 0 =
        winBuf x.m0.dmem x.w x.numNtts x.firstRow (x.firstRow + i * 2 ^ x.lr + y / x.numNtts)
          (y % x.numNtts) := by
      simp [Ctx.rows, handRows, List.getD_eq_getElem?_getD, hy]
    rw [hg, winBuf]
    simp only [winAddr]
    rw [rowIdx]
    refine byte_of_wordOf (fun v hv ↦ ?_) hu
    rw [Sym.addr_add]
    exact hmap _ (by omega)

end Ctx.Ok

end

end

end ProverX64V3Clmul.Ntt.HandOver
