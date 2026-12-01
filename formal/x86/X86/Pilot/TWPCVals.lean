module

public import X86.Pilot.TWPCCongr

/-!
# `write_pairs`' task semantics from `pair_values`: the values and the rows

`V_same`, `RowsOk_same`: a call `c` with `Same c c0` has `c0`'s values and rows. `Good c0 d`: `d` holds rows as
`c0` writes them, mapped, and `c0`'s objects; `V_good`: the values over any two such memories agree. `rows_loc`: the
rows depend only on the rows' bytes.
-/

namespace X86.Pilot.TWPC

open X86 X86.Sym X86.Pilot.PairValuesModel
open X86.Pilot.PairValuesCongr (el_shift xs_congr pairV_congr)

@[expose] public section

variable [XHostV] {c c0 : MachineData}

/-- **The values at `c` are `c0`'s.** -/
theorem V_same (hS : Same c c0) (hR : Req c0) (d : DataMem) {k cc : Nat} (hk : k < 2) (hc : cc < 2) :
    V c d k cc = V c0 d k cc := by
  unfold V
  by_cases ht : IsTab c0
  · have htc : IsTab c := (e_tab hS).mpr ht
    simp only [eq_true ht, eq_true htc, ↓reduceIte]
    rw [e_rowsN hS, e_sm hS, e_rowsP hS]
  · have htc : ¬IsTab c := fun h => ht ((e_tab hS).mp h)
    simp only [eq_false ht, eq_false htc, ↓reduceIte]
    rw [e_segs hS ht, e_seg hS ht, e_gI hS ht, e_wrt hS ht, e_sm hS, e_rowsP hS]
    by_cases h1 : segs c0 ≤ seg c0
    · simp only [h1, ↓reduceIte]
    · by_cases h2 : gI c0 < wrt c0
      · simp only [h1, h2, ↓reduceIte]
      · simp only [h1, h2, ↓reduceIte]
        exact e_padV hS hR ht (by omega) (by omega) hk hc

/-- **The rows at `c` are `c0`'s.** -/
theorem RowsOk_same (hS : Same c c0) (hR : Req c0) {d : DataMem} (h : RowsOk c d) : RowsOk c0 d := by
  refine ⟨fun ht i hi hh hh2 => ?_, fun ht hs i hi hh hh2 => ?_, fun ht hs hw i hi b hb => ?_,
    fun ht hs hw i hi hh hh2 => ?_⟩
  · have := h.tab ((e_tab hS).mpr ht) i (by rw [e_nch hS]; exact hi) hh hh2
    rwa [e_rowsP hS, e_tabW hS hR ht hi hh2] at this
  · have htc : ¬IsTab c := fun h => ht ((e_tab hS).mp h)
    have := h.zero htc (by rw [e_segs hS ht, e_seg hS ht]; exact hs) i (by rw [e_rowsN hS]; exact hi) hh hh2
    rwa [e_rowsP hS] at this
  · have htc : ¬IsTab c := fun h => ht ((e_tab hS).mp h)
    have := h.fold htc (by rw [e_segs hS ht, e_seg hS ht]; exact hs) (by rw [e_wrt hS ht, e_gI hS ht]; exact hw)
      i hi b hb
    rwa [e_rowsP hS, e_foldB hS ht hs hw hi hb] at this
  · have htc : ¬IsTab c := fun h => ht ((e_tab hS).mp h)
    have := h.pad htc (by rw [e_segs hS ht, e_seg hS ht]; exact hs) (by rw [e_wrt hS ht, e_gI hS ht]; exact hw)
      i (by rw [e_rowsN hS]; exact hi) hh hh2
    rwa [e_rowsP hS, e_padRow hS hR ht hs hw hi hh2] at this

/-! ## Memories holding the rows -/

/-- **`d` as a memory after the call `c0`**: the rows as `c0` writes them, mapped, and `c0`'s objects' bytes. -/
structure Good (c0 : MachineData) (d : DataMem) : Prop where
  rows : RowsOk c0 d
  map : Mapped d (rowsP c0) (16 * rowsN c0)
  mem : ∀ o ∈ objs c0, ∀ k < o.2, d.get? (o.1 + BitVec.ofNat 64 k) = c0.dmem.get? (o.1 + BitVec.ofNat 64 k)

theorem Good.word {d : DataMem} (hg : Good c0 d) {a : BitVec 64} {n : Nat} (ho : (a, n) ∈ objs c0) {o : Nat}
    (h : o + 8 ≤ n) : X86.word d (a + BitVec.ofNat 64 o) = X86.word c0.dmem (a + BitVec.ofNat 64 o) :=
  word_congr fun j hj => by
    rw [← add_ofNat_add]
    exact hg.mem _ ho (o + j) (by show o + j < n; omega)

theorem Good.word0 {d : DataMem} (hg : Good c0 d) {a : BitVec 64} {n : Nat} (ho : (a, n) ∈ objs c0) (h : 8 ≤ n) :
    X86.word d a = X86.word c0.dmem a := by
  have := hg.word ho (o := 0) h
  rwa [BitVec.add_zero] at this

omit [XHostV] in
theorem opt_eq {x y : Option UInt8} (hx : x.isSome) (hy : y.isSome) (h : (x.getD 0).toBitVec = (y.getD 0).toBitVec) :
    x = y := by
  obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := Option.isSome_iff_exists.mp hy
  exact congrArg some (UInt8.toBitVec_inj.mp h)

omit [XHostV] in
theorem el_hi (d : DataMem) (P : BitVec 64) (i h : Nat) :
    el d (P + BitVec.ofNat 64 25600) i h = el d P (1600 + i) h := by
  rw [el_shift]
  unfold el
  congr 3
  omega

/-- The rows two good memories agree on. -/
theorem rows_agree (hR : Req c0) {d1 d2 : DataMem} (h1 : Good c0 d1) (h2 : Good c0 d2)
    (hb : (IsTab c0 ∧ 3200 ≤ rowsN c0) ∨ (¬IsTab c0 ∧ seg c0 < segs c0 ∧ gI c0 < wrt c0)) {i h : Nat}
    (hi : i < 3200) (hh : h < 2) : el d1 (rowsP c0) i h = el d2 (rowsP c0) i h := by
  rcases hb with ⟨ht, hr⟩ | ⟨ht, hs, hw⟩
  · have : i < 1600 * nch c0 := by unfold nch; omega
    rw [h1.rows.tab ht i this h hh, h2.rows.tab ht i this h hh]
  · have hr := hR.rows ht hs hw
    unfold el
    refine word_congr fun j hj => ?_
    rw [← add_ofNat_add]
    have e1 := h1.rows.fold ht hs hw i hi (8 * h + j) (by omega)
    have e2 := h2.rows.fold ht hs hw i hi (8 * h + j) (by omega)
    rw [← e1, show 16 * i + (8 * h + j) = 16 * i + 8 * h + j by omega] at e2
    exact opt_eq (h1.map _ (by omega)) (h2.map _ (by omega)) e2.symm

/-- **The values over two good memories agree.** -/
theorem V_good (hR : Req c0) {d1 d2 : DataMem} (h1 : Good c0 d1) (h2 : Good c0 d2) (k cc : Nat) :
    V c0 d1 k cc = V c0 d2 k cc := by
  have hs : X86.word d1 (smP c0) = X86.word d2 (smP c0) := by
    rw [h1.word0 m_sm (by decide), h2.word0 m_sm (by decide)]
  have pv : ((IsTab c0 ∧ 3200 ≤ rowsN c0) ∨ (¬IsTab c0 ∧ seg c0 < segs c0 ∧ gI c0 < wrt c0)) →
      pairV d1 (smP c0) (rowsP c0) (rowsP c0 + BitVec.ofNat 64 25600) k cc =
        pairV d2 (smP c0) (rowsP c0) (rowsP c0 + BitVec.ofNat 64 25600) k cc := fun hb =>
    pairV_congr hs
      (fun i hi hh hh2 => by
        unfold el
        rw [h2.word0 m_sm (by decide), h1.word m_wts (by omega), h2.word m_wts (by omega)])
      (fun i hi hh hh2 => by
        rw [el_shift, el_shift, h1.word m_sm (by omega), h2.word m_sm (by omega)])
      (fun i hi hh hh2 => rows_agree hR h1 h2 hb (by omega) hh2)
      (fun i hi hh hh2 => by rw [el_hi, el_hi]; exact rows_agree hR h1 h2 hb (by omega) hh2) k cc
  unfold V
  by_cases ht : IsTab c0
  · simp only [eq_true ht, ↓reduceIte]
    by_cases hr : 3200 ≤ rowsN c0
    · simp only [hr, ↓reduceIte]
      exact pv (.inl ⟨ht, hr⟩)
    · simp only [hr, ↓reduceIte]
  · simp only [eq_false ht, ↓reduceIte]
    by_cases h1 : segs c0 ≤ seg c0
    · simp only [h1, ↓reduceIte]
    · by_cases h2 : gI c0 < wrt c0
      · simp only [h1, h2, ↓reduceIte]
        exact pv (.inr ⟨ht, by omega, h2⟩)
      · simp only [h1, h2, ↓reduceIte]

/-! ## The rows are local -/

omit [XHostV] in
theorem inR {a : BitVec 64} {n k : Nat} (hk : k < n) (h64 : k < 2 ^ 64) : InRange a n (a + BitVec.ofNat 64 k) := by
  unfold InRange
  rw [show a + BitVec.ofNat 64 k - a = BitVec.ofNat 64 k by bv_omega, BitVec.toNat_ofNat]
  omega

/-- **The rows through a change outside them.** -/
theorem rows_loc (hR : Req c0) (hn : rowsN c0 ≤ 3200) {d d' : DataMem}
    (hd : ∀ p, InRange (rowsP c0) (16 * rowsN c0) p → d'.get? p = d.get? p) (h : RowsOk c0 d) : RowsOk c0 d' := by
  have hel : ∀ i hh, 16 * i + 8 * hh + 8 ≤ 16 * rowsN c0 → el d' (rowsP c0) i hh = el d (rowsP c0) i hh :=
    fun i hh hb => word_congr fun j hj => by
      rw [← add_ofNat_add]
      exact hd _ (inR (by omega) (by omega))
  refine ⟨fun ht i hi hh hh2 => ?_, fun ht hs i hi hh hh2 => ?_, fun ht hs hw i hi b hb => ?_,
    fun ht hs hw i hi hh hh2 => ?_⟩
  · have : 1600 * nch c0 ≤ rowsN c0 := by unfold nch; omega
    rw [hel i hh (by omega)]
    exact h.tab ht i hi hh hh2
  · rw [hel i hh (by omega)]
    exact h.zero ht hs i hi hh hh2
  · have hr := hR.rows ht hs hw
    unfold X86.Pilot.VecBytes.memByte
    rw [hd _ (inR (by omega) (by omega))]
    exact h.fold ht hs hw i hi b hb
  · rw [hel i hh (by omega)]
    exact h.pad ht hs hw i hi hh hh2

end

end X86.Pilot.TWPC
