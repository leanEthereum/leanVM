module

public import X86.Pilot.OSWCalloc

/-!
# `slot_weights`: the loop's entries and what a write keeps

`val_at`, `valB_f`, `valB_end`, `valB_succ`: the output's entries as the loop writes them. `tbl_set`: a table with
one entry written. `Wr lo hi`: what a step writes (the frame's bytes `[lo, hi)`, the output's `Vec`, the output's
block); `Mem.upd`: `Mem` carried across such a write, the output's entries given; `out_keep`: the output's `Vec`
across a write elsewhere.
-/

namespace X86.Pilot.OSW

open X86 X86.Sym X86.Model X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.EqTableSerial (El TblAt)

@[expose] public section

/-! ## The entries -/

theorem val_at {m : MachineData} {s j : Nat} (hs : s < cOf m) (hj : j < 1600) :
    val m (1600 * (fOf m + s) + j) = mulW (eqV m s) (wV m j) := by
  have h1 : (1600 * (fOf m + s) + j) / 1600 = fOf m + s := by omega
  have h2 : (1600 * (fOf m + s) + j) % 1600 = j := by omega
  have c1 : fOf m ≤ fOf m + s := Nat.le_add_right _ _
  have c2 : fOf m + s < fOf m + cOf m := by omega
  simp only [val, h1, h2, c1, c2, and_self, ite_true, Nat.add_sub_cancel_left]

theorem valB_f (m : MachineData) (i : Nat) : valB m (1600 * fOf m) i = valB m 0 i := by
  unfold valB val
  by_cases h : i < 1600 * fOf m
  · have : ¬(fOf m ≤ i / 1600 ∧ i / 1600 < fOf m + cOf m) := fun ⟨h1, _⟩ => by omega
    simp only [h, this, ite_true, ite_false, Nat.not_lt_zero]
  · simp only [h, ite_false, Nat.not_lt_zero]

theorem valB_end (m : MachineData) (i : Nat) : valB m (1600 * (fOf m + cOf m)) i = val m i := by
  unfold valB
  by_cases h : i < 1600 * (fOf m + cOf m)
  · simp only [h, ite_true]
  · have : ¬(fOf m ≤ i / 1600 ∧ i / 1600 < fOf m + cOf m) := fun ⟨_, h2⟩ => by omega
    simp only [h, ite_false, val, this]

theorem valB_succ (m : MachineData) (b j : Nat) (hj : j ≠ b) : valB m (b + 1) j = valB m b j := by
  unfold valB
  by_cases h : j < b
  · simp only [h, show j < b + 1 by omega, ite_true]
  · simp only [h, show ¬j < b + 1 by omega, ite_false]

theorem valB_new (m : MachineData) (b : Nat) : valB m (b + 1) b = val m b := by
  simp only [valB, Nat.lt_succ_self, ite_true]

/-- **One entry written**: the table's other entries kept. -/
theorem tbl_set {d d' : DataMem} {p : BitVec 64} {v v' : Nat → El} {N i : Nat} (hT : TblAt d p v N)
    (hnw : NoWrap p (16 * N)) (hi : i < N) (hf : SameOutside d d' (InRange (p + BitVec.ofNat 64 (16 * i)) 16))
    (h0 : word d' (p + BitVec.ofNat 64 (16 * i)) = (v' i).1)
    (h8 : word d' (p + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 8) = (v' i).2)
    (hv : ∀ j, j ≠ i → v' j = v j) : TblAt d' p v' N := by
  intro j hj
  by_cases hji : j = i
  · subst hji
    exact ⟨h0, h8⟩
  unfold NoWrap at hnw
  have hpi : (p + BitVec.ofNat 64 (16 * i)).toNat = p.toNat + 16 * i := toNat_add_ofNat _ _ (by omega)
  have hnw' : (p + BitVec.ofNat 64 (16 * i)).toNat + 16 ≤ 2 ^ 64 := by omega
  have hw : ∀ o, o ≤ 8 → word d' (p + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 o) =
      word d (p + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 o) := fun o ho => hf.word fun t ht hin => by
    have ha : (p + BitVec.ofNat 64 (16 * j)).toNat = p.toNat + 16 * j := toNat_add_ofNat _ _ (by omega)
    have hb : (p + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 o).toNat = p.toNat + 16 * j + o := by
      rw [toNat_add_ofNat _ _ (by omega), ha]
    have hc : (p + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 o + BitVec.ofNat 64 t).toNat =
        p.toNat + 16 * j + o + t := by
      rw [toNat_add_ofNat _ _ (by omega), hb]
    rw [inRange_iff hnw', hpi, hc] at hin
    omega
  have h0' := hw 0 (by omega)
  rw [BitVec.add_zero] at h0'
  rw [hv j hji, h0', hw 8 (by omega)]
  exact hT j hj

/-! ## What a step writes -/

section
variable [AllocModel]

/-- A step's writes: the frame's bytes `[lo, hi)`, the output's `Vec`, the output's block. -/
def Wr (lo hi : Nat) (m : MachineData) (p : BitVec 64) (q : BitVec 64) : Prop :=
  InRange (B m + BitVec.ofNat 64 lo) (hi - lo) q ∨ InRange (outOf m) 24 q ∨ InRange p (16 * L m) q

/-- The output's `Vec`. -/
def Out (m : MachineData) (p : BitVec 64) (d : DataMem) : Prop :=
  word d (outOf m) = BitVec.ofNat 64 (L m) ∧ word d (outOf m + BitVec.ofNat 64 8) = p ∧
    word d (outOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (L m)

omit [AllocModel] in
/-- Two apart ranges share no byte. -/
theorem apart_no {a b q : BitVec 64} {n k : Nat} (h : Apart a n b k) (ha : NoWrap a n) (hb : NoWrap b k)
    (h1 : InRange a n q) (h2 : InRange b k q) : False := by
  unfold NoWrap at ha hb
  rw [inRange_iff ha] at h1
  rw [inRange_iff hb] at h2
  unfold Apart at h
  omega

omit [AllocModel] in
/-- A byte of a mapped range is data memory. -/
theorem mapped_in {d : DataMem} {a q : BitVec 64} {n : Nat} (h : Mapped d a n) (hq : InRange a n q) :
    (d.get? q).isSome := by
  have e : q = a + BitVec.ofNat 64 (q - a).toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  rw [e]
  exact h _ hq

/-- The frame's bytes `[lo, hi)` below the return address lie in the window. -/
theorem fr_win {D : Nat} {m : MachineData} (hs : Stk (fr D) m) {lo hi : Nat} (hh : hi ≤ 144) {q : BitVec 64}
    (h : InRange (B m + BitVec.ofNat 64 lo) (hi - lo) q) : InRange (W (fr D) m) (stack + fr D) q := by
  obtain ⟨hsp0, hW, hB, hr8⟩ := geo hs
  have e := fr_eq D
  have hlh : lo < hi := by unfold InRange at h; omega
  have hl : (B m + BitVec.ofNat 64 lo).toNat = (B m).toNat + lo := toNat_add_ofNat _ _ (by omega)
  rw [inRange_iff (by omega), hl] at h
  rw [inRange_iff (by omega)]
  omega

/-- A byte of the window is data memory at the entry. -/
theorem win_some {D : Nat} {m : MachineData} (hs : Stk (fr D) m) {q : BitVec 64}
    (h : InRange (W (fr D) m) (stack + fr D) q) : (m.dmem.get? q).isSome :=
  mapped_in hs.wMap (Nat.lt_of_lt_of_le h (by omega))

/-- A frame word's byte against a step's frame range. -/
theorem fr_off {D : Nat} {m : MachineData} (hs : Stk (fr D) m) {lo hi o i : Nat} (hh : hi ≤ 152) (ho : o + 8 ≤ 152)
    (hi8 : i < 8) (h : InRange (B m + BitVec.ofNat 64 lo) (hi - lo) (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 i)) :
    lo ≤ o + i ∧ o + i < hi := by
  obtain ⟨hsp0, hW, hB, hr8⟩ := geo hs
  have hlh : lo < hi := by unfold InRange at h; omega
  have hl : (B m + BitVec.ofNat 64 lo).toNat = (B m).toNat + lo := toNat_add_ofNat _ _ (by omega)
  have hq : (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = (B m).toNat + o + i := by
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
  rw [inRange_iff (by omega), hl, hq] at h
  omega

/-- A frame word's byte is a byte of the window. -/
theorem fr_word_win {D : Nat} {m : MachineData} (hs : Stk (fr D) m) {o i : Nat} (ho : o + 8 ≤ 152) (hi8 : i < 8) :
    InRange (W (fr D) m) (stack + fr D + 8) (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  obtain ⟨hsp0, hW, hB, hr8⟩ := geo hs
  have e := fr_eq D
  have hq : (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = (B m).toNat + o + i := by
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
  rw [inRange_iff hs.wNw, hq]
  omega

section
variable [XHostV]

/-- **A step's write misses a frame word** outside `[lo, hi)`. -/
theorem wr_word {D : Nat} {m d : MachineData} {blk p : BitVec 64} {b : Nat} (hpre : Pre D m)
    (hM : Mem D m blk p b d) {lo hi o i : Nat} (hh : hi ≤ 152) (ho : o + 8 ≤ 152) (hi8 : i < 8)
    (hout : o + 8 ≤ lo ∨ hi ≤ o) : ¬Wr lo hi m p (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  have hs := hpre.stk
  have hwin := fr_word_win hs ho hi8
  rintro (h | h | h)
  · have := fr_off hs hh ho hi8 h
    omega
  · exact apart_no hpre.oW hpre.oN hs.wNw h hwin
  · exact RustAlloc.not_fresh hM.pF (mapped_in hs.wMap hwin) h

/-- A step's write misses the registry. -/
theorem wr_reg {D : Nat} {m d : MachineData} {blk p : BitVec 64} {b : Nat} (hpre : Pre D m)
    (hM : Mem D m blk p b d) {lo hi : Nat} (hh : hi ≤ 144) {i : Nat} (hsz : i < size) :
    ¬Wr lo hi m p (base + BitVec.ofNat 64 i) := by
  have hs := hpre.stk
  have hb := base_nw (self := ‹AllocModel›)
  have hg : InRange base size (base + BitVec.ofNat 64 i) := by
    unfold NoWrap at hb
    rw [inRange_iff hb, toNat_add_ofNat _ _ (by omega)]
    omega
  rintro (h | h | h)
  · exact apart_no hs.wG hs.wNw hb (Nat.lt_of_lt_of_le (fr_win hs hh h) (by omega)) hg
  · exact apart_no hpre.oG hpre.oN hb h hg
  · exact apart_no hM.pF.2.2.2 hM.pF.1 hb h hg

/-- A step's write misses `segments`. -/
theorem wr_blk {D : Nat} {m d : MachineData} {blk p : BitVec 64} {b : Nat} (hpre : Pre D m)
    (hM : Mem D m blk p b d) {lo hi : Nat} (hh : hi ≤ 144) {q : BitVec 64} (hq : InRange blk (16 * 2 ^ nE m) q) :
    ¬Wr lo hi m p q := by
  have hs := hpre.stk
  have hn := inRange_none hM.bF.2.1 hq
  rintro (h | h | h)
  · have := win_some hs (fr_win hs hh h)
    rw [hn] at this
    exact absurd this (by decide)
  · have := mapped_in hpre.oM h
    rw [hn] at this
    exact absurd this (by decide)
  · exact apart_no hM.pb hM.pF.1 hM.bF.1 h hq

omit [XHostV] [AllocModel] in
/-- The offsets of `Mem`'s words: 8 and from 72. -/
theorem wsl_out (m : MachineData) (blk : BitVec 64) :
    (ws m ++ lwA m blk).all (fun p => decide (8 ≤ p.1) && (decide (p.1 + 8 ≤ 16) || decide (72 ≤ p.1)) &&
      decide (p.1 + 8 ≤ 152)) = true := rfl

/-- **`Mem` across a step's write**: the frame's bytes `[lo, hi)` (below 8, or in `[16, 72)`), the output's `Vec`,
the output's block with its entries given. -/
theorem Mem.upd {D : Nat} {m d d' : MachineData} {blk p : BitVec 64} {b : Nat} (hpre : Pre D m)
    (hM : Mem D m blk p b d) {lo hi : Nat} (hlh : hi ≤ 8 ∨ 16 ≤ lo ∧ hi ≤ 72) {X : BitVec 64 → Prop}
    (hf : SameOutside d.dmem d'.dmem X) (hX : ∀ q, X q → Wr lo hi m p q) (hdf : d'.df = d.df)
    (hk : Kept d.dmem d'.dmem) {b' : Nat} (hT : TblAt d'.dmem p (valB m b') (L m)) : Mem D m blk p b' d' := by
  have hs := hpre.stk
  have hh : hi ≤ 144 := by omega
  have hlv : ∀ q, live d'.dmem q = live d.dmem q := live_eq hf fun j hj hx => wr_reg hpre hM hh hj (hX _ hx)
  have hbN := hM.bF.1
  unfold NoWrap at hbN
  refine ⟨hM.cf.keep hf (fun w hw t ht hx => ?_) hdf hk,
    ⟨hM.bF.1, hM.bF.2.1, hM.bF.2.2.1.of_kept hk, hM.bF.2.2.2⟩,
    (hlv blk).trans hM.bL, fun j hj => ?_, hM.pNz, hM.pAl, ⟨hM.pF.1, hM.pF.2.1, hM.pF.2.2.1.of_kept hk,
    hM.pF.2.2.2⟩, (hlv p).trans hM.pL, hT, hM.pb, fun q h1 h2 h3 => (hlv q).trans (hM.lvo q h1 h2 h3),
    (hM.fr.trans hf).mono fun q hq => ?_⟩
  · have hw := List.all_eq_true.mp (wsl_out m blk) w hw
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hw
    exact wr_word hpre hM (by omega) hw.2 ht (by omega) (hX _ hx)
  · have ha : (blk + BitVec.ofNat 64 (16 * j)).toNat = blk.toNat + 16 * j := toNat_add_ofNat _ _ (by omega)
    have hb : (blk + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 8).toNat = blk.toNat + 16 * j + 8 := by
      rw [toNat_add_ofNat _ _ (by omega), ha]
    have h0 : ∀ t < 8, InRange blk (16 * 2 ^ nE m) (blk + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 t) :=
      fun t ht => by
        rw [inRange_iff hbN, toNat_add_ofNat _ _ (by omega), ha]
        omega
    have h8 : ∀ t < 8, InRange blk (16 * 2 ^ nE m) (blk + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 8 +
        BitVec.ofNat 64 t) := fun t ht => by
      rw [inRange_iff hbN, toNat_add_ofNat _ _ (by omega), hb]
      omega
    rw [hf.word fun t ht hx => wr_blk hpre hM hh (h0 t ht) (hX _ hx),
      hf.word fun t ht hx => wr_blk hpre hM hh (h8 t ht) (hX _ hx)]
    exact hM.bT j hj
  · rcases hq with h | h
    · exact h
    · rcases hX q h with h | h | h
      · exact .inr (.inl (fr_win hs hh h))
      · exact .inl h
      · exact .inr (.inr (.inr (inRange_none hM.pF.2.1 h)))

/-- The output's `Vec` across a write in the frame or the output's block. -/
theorem out_keep {D : Nat} {m d d' : MachineData} {blk p : BitVec 64} {b : Nat} (hpre : Pre D m)
    (hM : Mem D m blk p b d) (ho : Out m p d.dmem) {lo hi : Nat} (hh : hi ≤ 144) {X : BitVec 64 → Prop}
    (hf : SameOutside d.dmem d'.dmem X)
    (hX : ∀ q, X q → InRange (B m + BitVec.ofNat 64 lo) (hi - lo) q ∨ InRange p (16 * L m) q) :
    Out m p d'.dmem := by
  have hs := hpre.stk
  have hoN := hpre.oN
  unfold NoWrap at hoN
  have hk : ∀ o, o + 8 ≤ 24 →
      word d'.dmem (outOf m + BitVec.ofNat 64 o) = word d.dmem (outOf m + BitVec.ofNat 64 o) :=
    fun o ho => hf.word fun t ht hx => by
      have hin : InRange (outOf m) 24 (outOf m + BitVec.ofNat 64 o + BitVec.ofNat 64 t) := by
        have ha : (outOf m + BitVec.ofNat 64 o).toNat = (outOf m).toNat + o := toNat_add_ofNat _ _ (by omega)
        rw [inRange_iff hpre.oN, toNat_add_ofNat _ _ (by omega), ha]
        omega
      rcases hX _ hx with h | h
      · exact apart_no hpre.oW hpre.oN hs.wNw hin (Nat.lt_of_lt_of_le (fr_win hs hh h) (by omega))
      · exact RustAlloc.not_fresh hM.pF (mapped_in hpre.oM hin) h
  have h0 := hk 0 (by omega)
  rw [BitVec.add_zero] at h0
  exact ⟨h0.trans ho.1, (hk 8 (by omega)).trans ho.2.1, (hk 16 (by omega)).trans ho.2.2⟩

end

end

end

end X86.Pilot.OSW
