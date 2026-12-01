module

public import X86.Pilot.LayoutBuildFlPre

/-!
# `cpu::layout::build`: the columns after the fill

On `dispatch`'s join over `flF` (`flJoin`): every chunk word its column's value. Words of `q` and `virt` outside the
table's filled columns' windows are kept (`qKeep`, `vKeep`: the chunks lie in those windows, the windows of distinct
columns apart, `win_disj`). Hence `flCols`: the columns of the tables to `t` written.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DispatchKit X86.Pilot.DispatchAlloc
open X86.End (stackWin)

@[expose] public section

theorem doneT_iff {t c : Nat} : DoneT t c ↔ DoneB t c ∨ TCol t c := by
  constructor
  · rintro ⟨t', h1, h2⟩
    rcases Nat.lt_or_ge t' t with hl | hl
    · exact .inl ⟨t', hl, h2⟩
    · have : t' = t := by omega
      subst this
      exact .inr h2
  · rintro (⟨t', h1, h2⟩ | h2)
    · exact ⟨t', by omega, h2⟩
    · exact ⟨t, Nat.le_refl _, h2⟩

/-- An index of another lane's run is outside lane `l`'s. -/
theorem lane_out {l l' s x : Nat} (hne : l ≠ l') (hx : x < s) : ¬(l' * s ≤ l * s + x ∧ l * s + x < l' * s + s) := by
  rintro ⟨h1, h2⟩
  exact hne (lane_eq hx (show l * s + x - l' * s < s by omega) (by omega)).1

section
variable [AllocModel] [XHostV]

variable {D : Nat} {TP : MachineData → Prop} {V : Vals} {m : MachineData} {B : Bufs} {t : Nat} {d d' : MachineData}

/-- **Every chunk word its column's value** on the join. -/
theorem flJoin (hj : AJoined (flF D m V B t) d d') (hn : nOf d = nT m t) :
    ∀ i < nT m t, ∀ c < tw t, ∀ r < chunkN m t i,
      word d'.dmem (chunkP m B t c i + BitVec.ofNat 64 (8 * r)) = cv V m (tbase t + lcol t c) (4096 * i + r) := by
  intro i hi
  rw [← hn] at hi
  refine hj.each (Res := fun i => ∀ c < tw t, ∀ r < chunkN m t i,
      word d'.dmem (chunkP m B t c i + BitVec.ofNat 64 (8 * r)) = cv V m (tbase t + lcol t c) (4096 * i + r))
    (fun tt rr h1 h2 hr i hi1 hi2 c hc r hrr => ?_) i hi
  rw [← hr.ret.1 i hi1 hi2 c hc r hrr]
  refine word_congr fun j hj => hr.out _ ⟨i, hi1, hi2, c, hc, ?_⟩
  rw [addr_add]
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  have : chunkN m t i ≤ 4096 := Nat.min_le_left _ _
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- The writes of the fill's dispatch, at a byte of `q` or `virt` that is no chunk's. -/
theorem flKeepB (hb : Body D V m B d) (hn : nOf d = nT m t)
    (hf : SameOutside d.dmem d'.dmem (AX D (flF D m V B t) d))
    (hwin : ∀ p, DispatchKit.Win D (flF D m V B t) d p → (m.dmem.get? p).isSome) {a : BitVec 64}
    (hq : InRange B.Q (8 * qn m) a ∨ InRange B.P (8 * B.Pc) a) (ho : ¬flOut m B t 0 (nT m t) a) :
    d'.dmem.get? a = d.dmem.get? a := by
  have qO := hb.own' (p := B.Q) (n := 8 * qn m) (by simp [Bufs.list])
  have pO := hb.own' (p := B.P) (n := 8 * B.Pc) (by simp [Bufs.list])
  have bF : ∀ {b n}, Own m d.dmem b n → InRange b n a →
      m.dmem.get? a = none ∧ ¬InRange base size a ∧ (d.dmem.get? a).isSome := fun {b n} bO hin => by
    have hn0 : n ≠ 0 := by intro h0; unfold InRange at hin; omega
    obtain ⟨-, -, bm, bnw, bg, -⟩ := bO.2 hn0
    exact ⟨bO.none hin, fun hx => apX bg bnw base_nw hin hx, mapAt bm hin⟩
  obtain ⟨n0, nr, nm⟩ : m.dmem.get? a = none ∧ ¬InRange base size a ∧ (d.dmem.get? a).isSome := by
    rcases hq with hq | hq
    · exact bF qO hq
    · exact bF pO hq
  refine hf a fun hx => ?_
  rcases hx with hx | hx | hx | hx
  · exact ho (by rw [hn] at hx; exact hx)
  · have := hwin a hx
    rw [n0] at this
    exact absurd this (by decide)
  · exact nr hx
  · rw [hx] at nm
    exact absurd nm (by decide)

/-- **A word of `q` outside the filled columns' windows** is kept. -/
theorem qKeep (h : Pre D TP m) (hb : Body D V m B d) (t6 : t < 6) (hn : nOf d = nT m t)
    (hf : SameOutside d.dmem d'.dmem (AX D (flF D m V B t) d))
    (hwin : ∀ p, DispatchKit.Win D (flF D m V B t) d p → (m.dmem.get? p).isSome) {j : Nat} (hj : j < qn m)
    (hw : ∀ c < tw t, ∀ pos n, winOf m (tbase t + lcol t c) = .q pos n → ¬(pos ≤ j ∧ j < pos + n)) :
    word d'.dmem (B.Q + BitVec.ofNat 64 (8 * j)) = word d.dmem (B.Q + BitVec.ofNat 64 (8 * j)) := by
  have qs := h.ck.qSz
  have qO := hb.own' (p := B.Q) (n := 8 * qn m) (by simp [Bufs.list])
  have pO := hb.own' (p := B.P) (n := 8 * B.Pc) (by simp [Bufs.list])
  have q0 : 8 * qn m ≠ 0 := by omega
  have qnw := (qO.2 q0).2.2.2.1
  refine word_congr fun b hb8 => ?_
  have hin : InRange (B.Q + BitVec.ofNat 64 (8 * j)) 8 (B.Q + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 b) := by
    unfold InRange
    rw [BitVec.add_comm _ (BitVec.ofNat 64 b), BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    omega
  have hidx := (inR8_iff (by omega)).mp hin
  refine flKeepB hb hn hf hwin (.inl (inR8_sub (N := 8 * qn m) (by omega) (by omega) hin)) fun ho => ?_
  obtain ⟨i, c, r, -, -, hc, hr, hw'⟩ := fl_word h hb.pc t6 ho
  have hrow := row_lt hr
  rcases hw' with ⟨pos, n, hpw, hn', -, -, hj'⟩ | ⟨l, -, hl, hs, hP, -⟩
  · exact hw c hc pos n hpw ⟨by omega, by omega⟩
  · have e1 : l * steps m + (4096 * i + r) < lanes * steps m := by
      have := Nat.mul_le_mul_right (steps m) (Nat.succ_le_of_lt hl)
      rw [Nat.succ_mul] at this
      omega
    have hpc := hb.pc
    have p0 : 8 * B.Pc ≠ 0 := by omega
    have qp : Apart B.Q (8 * qn m) B.P (8 * B.Pc) :=
      disj_idx hb.dj (i := 1) (j := 3) (by simp [Bufs.list]) (by simp [Bufs.list]) (by decide) q0 p0
    exact apX qp qnw (pO.2 p0).2.2.2.1 (inR8_sub (N := 8 * qn m) (by omega) (by omega) hin)
      (inR8_sub (N := 8 * B.Pc) (by omega) (by omega) hP)

/-- **A word of `virt` outside the filled columns' windows** is kept. -/
theorem vKeep (h : Pre D TP m) (hb : Body D V m B d) (t6 : t < 6) (hn : nOf d = nT m t)
    (hf : SameOutside d.dmem d'.dmem (AX D (flF D m V B t) d))
    (hwin : ∀ p, DispatchKit.Win D (flF D m V B t) d p → (m.dmem.get? p).isSome) {x : Nat} (hx : x < lanes * steps m)
    (hw : ∀ c < tw t, ∀ l, winOf m (tbase t + lcol t c) = .virt l → ¬(l * steps m ≤ x ∧ x < l * steps m + steps m)) :
    word d'.dmem (B.P + BitVec.ofNat 64 (8 * x)) = word d.dmem (B.P + BitVec.ofNat 64 (8 * x)) := by
  have hpc := hb.pc
  have qs := h.ck.qSz
  have qO := hb.own' (p := B.Q) (n := 8 * qn m) (by simp [Bufs.list])
  have pO := hb.own' (p := B.P) (n := 8 * B.Pc) (by simp [Bufs.list])
  have p0 : 8 * B.Pc ≠ 0 := by omega
  refine word_congr fun b hb8 => ?_
  have hin : InRange (B.P + BitVec.ofNat 64 (8 * x)) 8 (B.P + BitVec.ofNat 64 (8 * x) + BitVec.ofNat 64 b) := by
    unfold InRange
    rw [BitVec.add_comm _ (BitVec.ofNat 64 b), BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    omega
  have hidx := (inR8_iff (by omega)).mp hin
  refine flKeepB hb hn hf hwin (.inr (inR8_sub (N := 8 * B.Pc) (by omega) (by omega) hin)) fun ho => ?_
  obtain ⟨i, c, r, -, -, hc, hr, hw'⟩ := fl_word h hb.pc t6 ho
  have hrow := row_lt hr
  rcases hw' with ⟨pos, n, -, hn', hq, hQ, -⟩ | ⟨l, hlw, hl, hs, -, hj'⟩
  · have q0 : 8 * qn m ≠ 0 := by omega
    have qp : Apart B.Q (8 * qn m) B.P (8 * B.Pc) :=
      disj_idx hb.dj (i := 1) (j := 3) (by simp [Bufs.list]) (by simp [Bufs.list]) (by decide) q0 p0
    exact apX qp (qO.2 q0).2.2.2.1 (pO.2 p0).2.2.2.1 (inR8_sub (N := 8 * qn m) (by omega) (by omega) hQ)
      (inR8_sub (N := 8 * B.Pc) (by omega) (by omega) hin)
  · exact hw c hc l hlw ⟨by omega, by omega⟩

/-- **The columns of the tables to `t`** after the fill's dispatch. -/
theorem flCols (h : Pre D TP m) (hb : Body D V m B d) (t6 : t < 6) (hn : nOf d = nT m t)
    (hc : ColsP (DoneB t) V m d.dmem B) (hj : AJoined (flF D m V B t) d d')
    (hf : SameOutside d.dmem d'.dmem (AX D (flF D m V B t) d))
    (hwin : ∀ p, DispatchKit.Win D (flF D m V B t) d p → (m.dmem.get? p).isSome) :
    ColsP (DoneT t) V m d'.dmem B := by
  have nc := h.ck.nc
  have hJ := flJoin hj hn
  have hq := fun j => qKeep (j := j) h hb t6 hn hf hwin (d' := d')
  have hp := fun x => vKeep (x := x) h hb t6 hn hf hwin (d' := d')
  refine ⟨fun c' hc' hd pos n hw i hi => ?_, fun j hj hn' => ?_, fun l hl x hx => ?_⟩
  · have hq' := win_in_q h hc' hw
    by_cases ht : TCol t c'
    · obtain ⟨c, hcc, rfl⟩ := tcol_inv t6 (by rw [nc] at hc'; exact hc') ht
      have hwl := chunk_wl h t6 hcc
      unfold wl at hwl
      rw [hw] at hwl
      dsimp only at hwl
      subst hwl
      obtain ⟨r1, r2, r3⟩ := row_of hi
      have := hJ _ r1 c hcc _ r2
      rw [chunk_addr, wptr_q hw, r3] at this
      exact this
    · have hdb := (doneT_iff.mp hd).resolve_right ht
      rw [hq (pos + i) (by omega) fun c hcc pos' n' hw' hin => ?_]
      · exact hc.1 c' hc' hdb pos n hw i hi
      · obtain ⟨hT, hg, -⟩ := tcol_of t6 hcc
        refine win_disj (nv := nv m) (by rw [nc]; decide) h.ck.k4 (by rw [nc, show nCols = 158 from rfl]; exact hg)
          hc' (fun e => ht (by rw [← e]; exact hT)) hw' hw (j := pos + i) hin ⟨by omega, by omega⟩
  · rw [hq j hj fun c hcc pos' n' hw' hin => ?_]
    · exact hc.2.1 j hj fun c' hc' hd pos n hw => hn' c' hc' (doneT_iff.mpr (.inl hd)) pos n hw
    · obtain ⟨hT, hg, -⟩ := tcol_of t6 hcc
      exact hn' _ (by rw [nc, show nCols = 158 from rfl]; exact hg) (doneT_iff.mpr (.inr hT)) pos' n' hw' hin
  · by_cases htc : TCol t (outCol + l)
    · obtain ⟨c, hcc, he⟩ := tcol_inv t6 (by unfold outCol lanes at *; omega) htc
      have hw := winV_of (m := m) (g := outCol + l) (Nat.le_add_right _ _) (by omega)
      rw [Nat.add_sub_cancel_left] at hw
      have hwl := chunk_wl h t6 hcc
      rw [← he] at hwl
      unfold wl at hwl
      rw [hw] at hwl
      dsimp only at hwl
      obtain ⟨r1, r2, r3⟩ := row_of (show x < ht m t by omega)
      have := hJ _ r1 c hcc _ r2
      rw [chunk_addr, ← he, wptr_v hw, r3] at this
      exact ⟨fun _ => this, fun hd => absurd (doneT_iff.mpr (.inr htc)) hd⟩
    · have e1 : l * steps m + x < lanes * steps m := by
        have := Nat.mul_le_mul_right (steps m) (Nat.succ_le_of_lt hl)
        rw [Nat.succ_mul] at this
        omega
      rw [hp _ e1 fun c hcc l' hw' => ?_]
      · have := hc.2.2 l hl x hx
        exact ⟨fun hd => this.1 ((doneT_iff.mp hd).resolve_right htc),
          fun hd => this.2 fun hd' => hd (doneT_iff.mpr (.inl hd'))⟩
      · obtain ⟨hT, -, -⟩ := tcol_of t6 hcc
        obtain ⟨-, -, hl'⟩ := winV_iff hw'
        refine lane_out (fun e => htc ?_) hx
        have : tbase t + lcol t c = outCol + l := by
          have := winV_iff hw'
          omega
        rw [← this]
        exact hT

end

end

end X86.Pilot.LayoutBuild
