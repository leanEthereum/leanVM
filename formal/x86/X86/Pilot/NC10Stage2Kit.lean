module

public import X86.Pilot.NC10StageCol

/-!
# `New_call_10`'s stage: what a column write keeps

A turn of a column's rows loop writes one word of column `q` (`cA`) and, on the last, the frame. `staged` was fresh
at the entry, so it is apart from every range the entry had mapped (`stg_apart`); a column's word is apart from every
other task row (`col_apart`), from the frame, the registry and `staged`.
-/

namespace X86.Pilot.NC10Stage2Kit

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.NC10Model X86.Pilot.NC10StageModel X86.Pilot.NC10Entry
open X86.Pilot.NC10StageKit

@[expose] public section

/-- Column `q`'s word of row `i` of stage `j`. -/
abbrev cA (m : MachineData) (t q j i : Nat) : BitVec 64 := colP m t q + BitVec.ofNat 64 (8 * (64 * j + i))

/-- `staged`'s word of row `i`, column `q`. -/
abbrev sA (m : MachineData) (p : BitVec 64) (i q : Nat) : BitVec 64 := p + BitVec.ofNat 64 (8 * (widthOf m * i + q))

/-- A block whose bytes were not data memory is apart from a range that was. -/
theorem fresh_apart {d0 : DataMem} {p a : BitVec 64} {n k : Nat}
    (hb : ∀ i < n, d0.get? (p + BitVec.ofNat 64 i) = none) (hp : NoWrap p n) (hm : Mapped d0 a k) (hn : 0 < n)
    (hk : 0 < k) : Apart p n a k := by
  unfold NoWrap at hp
  unfold Apart
  have ha := a.isLt
  have hp' := p.isLt
  rcases Nat.le_total a.toNat p.toNat with h | h
  · by_cases hc : a.toNat + k ≤ p.toNat
    · exact .inr hc
    have e : a + BitVec.ofNat 64 (p.toNat - a.toNat) = p := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
    have h1 := hm (p.toNat - a.toNat) (by omega)
    have h0 := hb 0 hn
    rw [BitVec.add_zero] at h0
    rw [e, h0] at h1
    exact absurd h1 (by decide)
  · by_cases hc : p.toNat + n ≤ a.toNat
    · exact .inl hc
    have e : p + BitVec.ofNat 64 (a.toNat - p.toNat) = a := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
    have h0 := hb (a.toNat - p.toNat) (by omega)
    have h1 := hm 0 hk
    rw [BitVec.add_zero] at h1
    rw [e] at h0
    rw [h0] at h1
    exact absurd h1 (by decide)

section
variable [AllocModel]

/-- **`staged` is apart from a range the entry had mapped.** -/
theorem stg_apart {m : MachineData} {d : DataMem} {c p : BitVec 64} (hS : Stg m d c p) (hc : c ≠ 0) {a : BitVec 64}
    {k : Nat} (hm : Mapped m.dmem a k) (hk : 0 < k) : Apart p (8 * c.toNat) a k :=
  fresh_apart (hS.blk hc).2.2.2.2.1 (hS.blk hc).2.1 hm
    (by have : c.toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h); omega) hk

/-- A column's word as numbers. -/
theorem col_nat {m : MachineData} (hpre : Pre m) {t q : Nat} (ht : InT m t) (hq : q < nch m t) {i : Nat}
    (hi : i < colN m t q) : (colP m t q + BitVec.ofNat 64 (8 * i)).toNat = (colP m t q).toNat + 8 * i ∧
    (colP m t q).toNat + 8 * colN m t q ≤ 2 ^ 64 := by
  have n := hpre.colNw t ht q hq
  unfold NoWrap at n
  exact ⟨toNat_add_ofNat _ _ (by omega), n⟩

theorem cnw {m : MachineData} (hpre : Pre m) {t q : Nat} (ht : InT m t) (hq : q < nch m t) {i : Nat}
    (hi : i < colN m t q) : NoWrap (colP m t q + BitVec.ofNat 64 (8 * i)) 8 := by
  obtain ⟨e, n⟩ := col_nat hpre ht hq hi
  unfold NoWrap
  rw [e]
  omega

/-- **Two task rows' words** of different tasks, columns or rows are apart. -/
theorem col_apart {m : MachineData} (hpre : Pre m) (hb : BPc m) {t t' q k i i' : Nat} (ht : InT m t)
    (ht' : InT m t') (hq : q < nch m t) (hk : k < nch m t') (hi : i < colN m t q) (hi' : i' < colN m t' k)
    (hne : t ≠ t' ∨ q ≠ k ∨ i ≠ i') :
    Apart (colP m t q + BitVec.ofNat 64 (8 * i)) 8 (colP m t' k + BitVec.ofNat 64 (8 * i')) 8 := by
  obtain ⟨e1, n1⟩ := col_nat hpre ht hq hi
  obtain ⟨e2, n2⟩ := col_nat hpre ht' hk hi'
  unfold Apart
  rw [e1, e2]
  by_cases htt : t = t'
  · subst htt
    by_cases hqk : q = k
    · subst hqk
      omega
    · have a := hb.colA t ht q hq k hk hqk
      unfold Apart at a
      omega
  · have a := hpre.colX t ht q hq t' ht' htt k hk
    unfold Apart at a
    omega

/-- A column's word misses the registry. -/
theorem col_reg {m : MachineData} (hpre : Pre m) {t q : Nat} (ht : InT m t) (hq : q < nch m t) {i : Nat}
    (hi : i < colN m t q) {x : BitVec 64} (hx : InRange (colP m t q + BitVec.ofNat 64 (8 * i)) 8 x) :
    ¬InRange base size x := by
  obtain ⟨e, n⟩ := col_nat hpre ht hq hi
  have a := hpre.rCol t ht q hq
  exact not_in (cnw hpre ht hq hi) (base_nw (self := ‹AllocModel›))
    (by unfold Apart at a ⊢; rw [e]; omega) hx

/-- A column's word of task `t` is in `XT` at `t + 1`. -/
theorem col_xt {m : MachineData} (hpre : Pre m) {t q : Nat} (ht : InT m t) (hq : q < nch m t) {i : Nat}
    (hi : i < colN m t q) {x : BitVec 64} (hx : InRange (colP m t q + BitVec.ofNat 64 (8 * i)) 8 x) :
    XT m (t + 1) x :=
  .inr (.inr (.inr ⟨t, ht.1, Nat.lt_succ_self t, q, hq, in_sub (hpre.colNw t ht q hq) (by omega) hx⟩))

/-- A column's word was data memory at the entry. -/
theorem col_some {m : MachineData} (hpre : Pre m) {t q : Nat} (ht : InT m t) (hq : q < nch m t) {i : Nat}
    (hi : i < colN m t q) {x : BitVec 64} (hx : InRange (colP m t q + BitVec.ofNat 64 (8 * i)) 8 x) :
    (m.dmem.get? x).isSome :=
  mapped_in (hpre.colMap t ht q hq) (in_sub (hpre.colNw t ht q hq) (by omega) hx)

/-- A column's word is apart from the frame. -/
theorem col_g {m : MachineData} (hpre : Pre m) {t q : Nat} (ht : InT m t) (hq : q < nch m t) {i : Nat}
    (hi : i < colN m t q) : Apart (colP m t q + BitVec.ofNat 64 (8 * i)) 8 (G m) 392 := by
  obtain ⟨e, n⟩ := col_nat hpre ht hq hi
  have a := g_apart hpre (hpre.fCol t ht q hq)
  unfold Apart
  rw [e]
  omega

/-- What a turn of a column's rows loop writes: the frame below the return address, column `q`'s word. -/
def X2 (m : MachineData) (t q j i : Nat) (x : BitVec 64) : Prop := InRange (G m) 384 x ∨ InRange (cA m t q j i) 8 x

/-- **A task row's word kept** through a turn that writes another. -/
theorem cw_keep {m : MachineData} (hpre : Pre m) (hb : BPc m) {t q j i : Nat} (ht : InT m t) (hq : q < nch m t)
    (hi : 64 * j + i < colN m t q) {d d' : DataMem} (hf : SameOutside d d' (X2 m t q j i)) {t' k i' : Nat}
    (ht' : InT m t') (hk : k < nch m t') (hi' : i' < colN m t' k) (hne : t ≠ t' ∨ q ≠ k ∨ 64 * j + i ≠ i') :
    word d' (colP m t' k + BitVec.ofNat 64 (8 * i')) = word d (colP m t' k + BitVec.ofNat 64 (8 * i')) :=
  word_keep hf fun _ hx => hx.elim (g_col hpre ht' hk hi') fun hx =>
    not_in (cnw hpre ht hq hi) (cnw hpre ht' hk hi') (col_apart hpre hb ht ht' hq hk hi hi' hne) hx

theorem x2_some {m : MachineData} (hpre : Pre m) {t q j i : Nat} (ht : InT m t) (hq : q < nch m t)
    (hi : 64 * j + i < colN m t q) {x : BitVec 64} (hx : X2 m t q j i x) : (m.dmem.get? x).isSome :=
  hx.elim (g_some hpre) (col_some hpre ht hq hi)

/-- `Base` through a turn of a column's rows loop, given the new RSP and RBP. -/
theorem _root_.X86.Pilot.NC10StageModel.Base.col {cv : Cv} {m : MachineData} (hpre : Pre m) (hb : BPc m)
    {t j : Nat} {c p : BitVec 64} {st st' : MachineState} {q i : Nat} (h : Base cv m t j c p st)
    (hq : q < nch m t) (hi : i < sl m t j) (hf : SameOutside st.data.dmem st'.data.dmem (X2 m t q j i))
    (hk : Kept st.data.dmem st'.data.dmem) (hsp : rspOf st'.data = G m + BitVec.ofNat 64 8)
    (hbp : reg st'.data .rbp = chE m t) : Base cv m t j c p st' := by
  have ht : InT m t := ⟨h.lo, h.hi⟩
  obtain ⟨s1, -, -⟩ := sl_le h.jlt
  have hcl := hpre.colLen t ht q hq
  have hci : 64 * j + i < colN m t q := by omega
  refine ⟨h.lo, h.hi, h.jlt, hsp, hbp,
    h.stg.keep hk (live_keep hf fun x hx => hx.elim (g_reg hpre) (col_reg hpre ht hq hci)),
    (h.frame.trans hf).mono fun x hx => hx.elim id fun hx => hx.elim (g_xt hpre) (col_xt hpre ht hq hci),
    fun t' h1 h2 k hk' i' hi' hl => ?_, fun k hk' i' hi' hl => ?_⟩
  · have ht' : InT m t' := ⟨h1, by have := h.hi; omega⟩
    have := hpre.colLen t' ht' k hk'
    exact (cw_keep hpre hb ht hq hci hf ht' hk' (by omega) (.inl (by omega))).trans (h.done t' h1 h2 k hk' i' hi' hl)
  · have := hpre.colLen t ht k hk'
    exact (cw_keep hpre hb ht hq hci hf ht hk' (by omega) (.inr (.inr (by omega)))).trans (h.cur k hk' i' hi' hl)

/-- The columns before `q` through a write of column `q`. -/
theorem cols_col {cv : Cv} {m : MachineData} (hpre : Pre m) (hb : BPc m) {t j q i : Nat} (ht : InT m t)
    (hj : j < nst m t) (hq : q < nch m t) (hi : i < sl m t j) {d d' : DataMem} (hf : SameOutside d d' (X2 m t q j i))
    (h : ColsW cv m t j q d) : ColsW cv m t j q d' := fun k hk i' hi' => by
  obtain ⟨s1, -, -⟩ := sl_le hj
  have := hpre.colLen t ht k (by omega)
  have := hpre.colLen t ht q hq
  exact (cw_keep hpre hb ht hq (by omega) hf ht (by omega) (by omega) (.inr (.inl (by omega)))).trans (h k hk i' hi')

/-- Column `q`'s rows before `i + 1`: those before `i` kept, row `i` written. -/
theorem coli_col {cv : Cv} {m : MachineData} (hpre : Pre m) (hb : BPc m) {t j q i : Nat} (ht : InT m t)
    (hj : j < nst m t) (hq : q < nch m t) (hi : i < sl m t j) {d d' : DataMem} (hf : SameOutside d d' (X2 m t q j i))
    (h : ColI cv m t j q i d) (hw : word d' (cA m t q j i) = cv m (4096 * t + 64 * j + i) q) :
    ColI cv m t j q (i + 1) d' := fun i' hi' => by
  obtain ⟨s1, -, -⟩ := sl_le hj
  have := hpre.colLen t ht q hq
  rcases Nat.lt_or_ge i' i with h' | h'
  · exact (cw_keep hpre hb ht hq (by omega) hf ht hq (by omega) (.inr (.inr (by omega)))).trans (h i' h')
  · rw [show i' = i by omega]
    exact hw

end

end

end X86.Pilot.NC10Stage2Kit
