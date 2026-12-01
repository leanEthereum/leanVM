module

public import X86.Pilot.TransformCacheSpec

/-!
# `transform_in_cache`, lemmas: the callees' preconditions, the model's unrolling, the frame's places
-/

namespace X86.Pilot.TransformCache

open X86.Sym X86.Code.F.Transform_in_cache_c61cfb78
open X86.Pilot.NttButterfly (fwdU fwdV)

@[expose] public section

/-- The half of the block a turn `j` splits. -/
def hJ (m : MachineData) (j : Nat) : Nat := nnOf m * 2 ^ (rOf m - j - 1)
/-- The words before turn `j`'s block. -/
def oJ (m : MachineData) (j : Nat) : Nat := lenOf m - nnOf m * 2 ^ (rOf m - j)

theorem blkAt_add (m : MachineData) (o i : Nat) : blkAt m o + BitVec.ofNat 64 (8 * i) = blkAt m (o + i) := by
  rw [blkAt, blkAt, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]

theorem blkAt_mul (m : MachineData) (o h : Nat) : blkAt m o + BitVec.ofNat 64 h * 8#64 = blkAt m (o + h) := by
  rw [← blkAt_add]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

/-- The turn's numbers. -/
theorem turn_nat [XHostV] {m : MachineData} (hpre : Pre m) {j : Nat} (hj : j < rOf m) :
    nnOf m * 2 ^ (rOf m - j) = 2 * hJ m j ∧ oJ m j + 2 * hJ m j = lenOf m ∧ nnOf m ≤ hJ m j := by
  have e : rOf m - j = (rOf m - j - 1) + 1 := by omega
  have h1 : nnOf m * 2 ^ (rOf m - j) = 2 * hJ m j := by
    rw [e, pow_succ_mul]; unfold hJ; omega
  have h2 : nnOf m * 2 ^ (rOf m - j) ≤ lenOf m := by rw [hpre.shape]; exact pow_le_mul (by omega)
  have h3 : nnOf m ≤ hJ m j := by
    have := pow_le_mul (nn := nnOf m) (Nat.zero_le (rOf m - j - 1))
    simpa [hJ] using this
  refine ⟨h1, ?_, h3⟩
  unfold oJ
  omega

theorem turn_next {m : MachineData} {j : Nat} (hj : j + 1 < rOf m) : 2 * hJ m (j + 1) = hJ m j := by
  unfold hJ
  rw [show rOf m - j - 1 = (rOf m - (j + 1) - 1) + 1 by omega, pow_succ_mul]
  omega

theorem oJ_zero [XHostV] {m : MachineData} (hpre : Pre m) : oJ m 0 = 0 := by
  unfold oJ; rw [Nat.sub_zero, ← hpre.shape, Nat.sub_self]

theorem oJ_next [XHostV] {m : MachineData} (hpre : Pre m) {j : Nat} (hj : j < rOf m) :
    oJ m (j + 1) = oJ m j + hJ m j := by
  have ⟨h1, h2, _⟩ := turn_nat hpre hj
  unfold oJ at h2 ⊢
  rw [show rOf m - (j + 1) = rOf m - j - 1 from rfl]
  unfold hJ at h1 h2 ⊢
  omega

/-- The last turn's half is `num_ntts`, the others more. -/
theorem hJ_last [XHostV] {m : MachineData} (hpre : Pre m) {j : Nat} (hj : j < rOf m) :
    nnOf m < hJ m j ↔ j + 1 < rOf m := by
  constructor
  · intro h
    refine (Nat.lt_or_ge (j + 1) (rOf m)).resolve_right fun hn => ?_
    have : rOf m - j - 1 = 0 := by omega
    simp [hJ, this] at h
  · intro h
    exact lt_mul_pow hpre.nn1 (by omega)

/-! ## The model, one turn -/

theorem tic_top (tw : Nat → BitVec 64 → BitVec 64) (nn s L : Nat) (x : BitVec 64) (c : Nat → BitVec 64) {i : Nat}
    (hi : i < nn * 2 ^ s) : tic tw nn (s + 1) L x c i =
      tic tw nn s (L + 1) (x + x) (fun j => fwdU (c j) (c (j + nn * 2 ^ s)) (tw L x)) i := by
  simp only [tic, hi, ↓reduceIte]

theorem tic_bot (tw : Nat → BitVec 64 → BitVec 64) (nn s L : Nat) (x : BitVec 64) (c : Nat → BitVec 64) (i : Nat) :
    tic tw nn (s + 1) L x c (nn * 2 ^ s + i) =
      tic tw nn s (L + 1) (x + x + 1) (fun j => fwdV (c j) (c (j + nn * 2 ^ s)) (tw L x)) i := by
  simp only [tic, show ¬ nn * 2 ^ s + i < nn * 2 ^ s by omega, ↓reduceIte, Nat.add_sub_cancel_left]

/-! ## The twiddles stay -/

theorem notIn {a b : BitVec 64} {n nb : Nat} (h : Apart a n b nb) (ha : NoWrap a n) (hb : NoWrap b nb) {i : Nat}
    (hi : i < n) {nb' : Nat} (hle : nb' ≤ nb) : ¬InRange b nb' (a + BitVec.ofNat 64 i) :=
  not_inRange_of_apart (h.mono (Nat.le_refl _) hle) ha (hb.mono hle) hi

theorem notXm [XHostV] {m : MachineData} (hpre : Pre m) {a : BitVec 64} {n : Nat} (ha : NoWrap a n)
    (hb : Apart a n (blkOf m) (8 * lenOf m)) (hk : Apart a n (F m) (80 * rOf m + 96)) :
    ∀ i < n, ¬Xm m (a + BitVec.ofNat 64 i) := fun i hi h =>
  h.elim (notIn hb ha hpre.bNw hi (Nat.le_refl _)) (notIn hk ha hpre.kNw hi (by omega))

theorem rowAt_congr {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X) {self : BitVec 64}
    (hs : ∀ i < 32, ¬X (self + BitVec.ofNat 64 i)) (L : Nat) :
    rowAt d' self L = rowAt d self L ∧ startAt d' self L = startAt d self L ∧
      word d' (self + BitVec.ofNat 64 16) = word d (self + BitVec.ofNat 64 16) := by
  unfold rowAt startAt
  rw [word_off hf (o := 8) (by omega) hs, word_off hf (o := 24) (by omega) hs, word_off hf (o := 16) (by omega) hs]
  exact ⟨rfl, rfl, rfl⟩

theorem TwRow.congr {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hk : Kept d d')
    {self : BitVec 64} (hs : ∀ i < 32, ¬X (self + BitVec.ofNat 64 i)) {L : Nat} {b f : BitVec 64} {nb nf : Nat}
    (h : TwRow d self L b nb f nf) {b' f' : BitVec 64} {nb' nf' : Nat} (hb : Apart (rowAt d self L) (8 * L) b' nb')
    (hk' : Apart (rowAt d self L) (8 * L) f' nf') : TwRow d' self L b' nb' f' nf' := by
  obtain ⟨e1, e2, e3⟩ := rowAt_congr hf hs L
  obtain ⟨hst, hly, hrm, hrn, -, -⟩ := h
  exact ⟨by rw [e2, e3]; exact hst, by rw [e2, e3]; exact hly, by rw [e1]; exact hrm.of_kept hk,
    by rw [e1]; exact hrn, by rw [e1]; exact hb, by rw [e1]; exact hk'⟩

/-- Every point of the function keeps the twiddles of layers `layer..layer + r`. -/
theorem tw_eq [XHostV] {m : MachineData} (hpre : Pre m) {d : DataMem} (hf : SameOutside m.dmem d (Xm m)) {j : Nat}
    (hj : j < rOf m) (x : BitVec 64) : twv d (selfOf m) (layOf m + j) x = tw m (layOf m + j) x := by
  obtain ⟨-, -, -, hrn, hrb, hrk⟩ := hpre.rows j hj
  exact twv_congr hf (notXm hpre hpre.sNw hpre.sb hpre.sk) (notXm hpre hrn hrb hrk) x

/-- `twiddle`'s precondition. -/
theorem twPre {d : MachineData} {self : BitVec 64} {L : Nat} (hdi : d.regs.get64 .rdi = self)
    (hsi : d.regs.get64 .rsi = BitVec.ofNat 64 L) (hs : Mapped d.dmem self 32) (hsn : NoWrap self 32)
    (hk : Mapped d.dmem (rspOf d) 8) (hkn : NoWrap (rspOf d) 8) {b f : BitVec 64} {nb nf : Nat}
    (hrow : TwRow d.dmem self L b nb f nf) (hrk : Apart (rowAt d.dmem self L) (8 * L) (rspOf d) 8)
    (hsk : Apart self 32 (rspOf d) 8) : Twiddle.Pre d := by
  obtain ⟨hst', hly', hrm, hrn, -, -⟩ := hrow
  have hL : L < 2 ^ 64 := Nat.lt_of_le_of_lt hly' (BitVec.isLt _)
  have hly : Twiddle.layerOf d = L := by
    unfold Twiddle.layerOf; rw [hsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL]
  have hst : Twiddle.startOf d = startAt d.dmem self L := by
    unfold Twiddle.startOf Twiddle.dimOf Twiddle.selfOf startAt; rw [hdi, hsi]
  have hrw : Twiddle.rowOf d = rowAt d.dmem self L := by
    unfold Twiddle.rowOf Twiddle.ptrOf rowAt; rw [hst]; unfold Twiddle.selfOf; rw [hdi]
  have hln : Twiddle.lenOf d = word d.dmem (self + BitVec.ofNat 64 16) := by
    unfold Twiddle.lenOf Twiddle.selfOf; rw [hdi]
  have hsf : Twiddle.selfOf d = self := hdi
  exact ⟨by rw [hsf]; exact hs, by rw [hsf]; exact hsn, hk, hkn, by rw [hst, hln]; exact hst',
    by rw [hly, hst, hln]; exact hly', by rw [hrw, hly]; exact hrm, by rw [hrw, hly]; exact hrn,
    by rw [hrw, hly]; exact hrk, by rw [hsf]; exact hsk⟩

/-- `butterfly`'s precondition on two adjacent halves of `h` words. -/
theorem bfPre [XHostV] {d : MachineData} {a : BitVec 64} {h : Nat} (hdi : d.regs.get64 .rdi = a)
    (hsi : d.regs.get64 .rsi = BitVec.ofNat 64 h) (hdx : d.regs.get64 .rdx = a + BitVec.ofNat 64 (8 * h))
    (hcx : d.regs.get64 .rcx = BitVec.ofNat 64 h) (hh : h < 2 ^ 60) (hmap : Mapped d.dmem a (16 * h))
    (hnw : NoWrap a (16 * h)) (hlo : 8 ≤ (rspOf d).toNat)
    (hk : Mapped d.dmem (rspOf d - BitVec.ofNat 64 8) 16) (hkn : NoWrap (rspOf d - BitVec.ofNat 64 8) 16)
    (hak : Apart a (16 * h) (rspOf d - BitVec.ofNat 64 8) 16) (gMap : Mapped d.dmem tbl 16) (gNw : NoWrap tbl 16)
    (g0 : word d.dmem tbl = BitVec.ofNat 64 VecLanes.G0)
    (g1 : word d.dmem (tbl + BitVec.ofNat 64 8) = BitVec.ofNat 64 VecLanes.G1) : NttButterfly.Pre d := by
  have hn : (BitVec.ofNat 64 h).toNat = h := by rw [BitVec.toNat_ofNat]; omega
  have hT : NttButterfly.TOf d = a := hdi
  have hB : NttButterfly.BOf d = a + BitVec.ofNat 64 (8 * h) := hdx
  have hnT : NttButterfly.nTOf d = h := by unfold NttButterfly.nTOf; rw [hsi, hn]
  have hnB : NttButterfly.nBOf d = h := by unfold NttButterfly.nBOf; rw [hcx, hn]
  have hF : NttButterfly.Fk d = rspOf d - BitVec.ofNat 64 8 := rfl
  unfold NoWrap at hnw
  have ha8 : (a + BitVec.ofNat 64 (8 * h)).toNat = a.toNat + 8 * h := toNat_add_ofNat _ _ (by omega)
  refine ⟨by rw [hnT]; omega, by rw [hnB]; omega, by rw [hT, hnT]; exact hmap.mono (by omega),
    by rw [hT, hnT]; unfold NoWrap; omega, by rw [hB, hnB]; exact hmap.shift (by omega),
    by rw [hB, hnB]; unfold NoWrap; omega, ?_, hlo, hk, hkn, ?_, ?_, gMap, gNw, g0, g1⟩
  · rw [hT, hB, hnT, hnB]; unfold Apart; omega
  · rw [hT, hnT, hF]; exact hak.mono (by omega) (Nat.le_refl _)
  · rw [hB, hnB, hF]; unfold Apart at hak ⊢; omega

end

end X86.Pilot.TransformCache
