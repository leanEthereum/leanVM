module

public import X86.Pilot.LayoutBuildCnStep

/-!
# `cpu::layout::build`: the memory columns' dispatch family

`dispatch(nb, New_call_16, &closure)` (`map_reduce_chunks_mut` over the three memory columns' windows, chunks of
4096 words, `nb = min(nChunks cells, 128)` tasks, task `i` the chunks `nChunks cells * i / nb ..`) as a family
`ceF`: stack 184 (`CellsTask`'s frame); inputs every byte of data memory at the dispatch entry outside the dispatch's
window, the registry and the three windows' words; range `s..e`'s outputs each window's words from `ceLo s` to
`ceLo e` (`ceOut`); its result each of them the column's value. `CeD`: what the dispatch entry knows;
`CellsTasks`: `New_call_16`'s contract on every range, the hypothesis `CellsTask`'s Program theorem discharges.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.DispatchKit
open X86.End (stackWin)

@[expose] public section

/-- Task `i`'s first word of each window: `min(cells, 4096 * (nChunks * i / nb))`. -/
def ceLo (m : MachineData) (i : Nat) : Nat := min (cells m) (4096 * (nCe m * i / nbCe m))

theorem winM (m : MachineData) {k : Nat} (hk : k < 4) :
    winOf m k = .q (wpos0 (nv m) (ncol m) k) (wlen0 (nv m) k) := by
  unfold winOf win
  split
  · rename_i hc
    exfalso
    unfold outCol at hc
    omega
  · split
    · rename_i hc
      exfalso
      obtain ⟨k', -, hk'⟩ := hc
      unfold kBase at hk'
      omega
    · split
      · rename_i hc
        omega
      · rfl

theorem ceLo_mono (m : MachineData) {i i' : Nat} (h : i ≤ i') : ceLo m i ≤ ceLo m i' := by
  unfold ceLo
  have := Nat.div_le_div_right (c := nbCe m) (Nat.mul_le_mul_left (nCe m) h)
  omega

theorem ceLo_zero (m : MachineData) : ceLo m 0 = 0 := by simp [ceLo]

theorem ceLo_end (m : MachineData) : ceLo m (nbCe m) = cells m := by
  unfold ceLo nCe nChunks chunk
  by_cases h0 : nbCe m = 0
  · rw [h0]
    unfold nbCe nCe nChunks chunk at h0
    simp only [Nat.mul_zero, Nat.zero_div] at *
    omega
  · rw [Nat.mul_div_cancel _ (Nat.pos_of_ne_zero h0)]
    omega

section
variable [AllocModel] [XHostV]

/-- Each window's words of the range `s..e`. -/
noncomputable def ceOut (m : MachineData) (B : Bufs) (s e : Nat) (p : BitVec 64) : Prop :=
  ∃ k < 3, InRange (wptr m B k + BitVec.ofNat 64 (8 * ceLo m s)) (8 * (ceLo m e - ceLo m s)) p

/-- **The memory columns' dispatch family.** -/
noncomputable def ceF (D : Nat) (V : Vals) (m : MachineData) (B : Bufs) : Family where
  S := 184
  ro := fun d p => (d.dmem.get? p).isSome ∧ ¬InRange (stackWin (D + 184) d) (D + 184 + 8) p ∧
    ¬InRange base size p ∧ ¬ceOut m B 0 (nbCe m) p
  out := fun _ s e p => ceOut m B s e p
  post := fun _ s e _ m1' => ∀ x, ceLo m s ≤ x → x < ceLo m e → ∀ k < 3,
    word m1'.dmem (wptr m B k + BitVec.ofNat 64 (8 * x)) = cv V m k x

/-- **What the cells' dispatch entry knows**: RSP the frame's base less 8, the closure at frame 264, `nb` tasks,
`New_call_16`, the frame's words and the views' pointers, the columns, `BodyF`. -/
structure CeD (D : Nat) (V : Vals) (m : MachineData) (B : Bufs) (d : MachineData) : Prop where
  rsp : rspOf d = B0 m
  data : dataOf d = F m + BitVec.ofNat 64 264
  nn : nOf d = nbCe m
  call : callOf d = Labels.label X86.Code.F.New_call_f0940e8a.sym
  fw : WordsAt d.dmem (F m) (fws m B ++ LCe m)
  vp : ∀ c < 3, word d.dmem (F m + BitVec.ofNat 64 (432 + 32 * c)) = word d.dmem (B.Wp + BitVec.ofNat 64 (16 * c))
  cols : ColsP (DoneB 6) V m d.dmem B
  bd : BodyF D V m B d

variable (D : Nat) (TP : MachineData → Prop) (V : Vals)

/-- **The cells' tasks' contract** (`New_call_16`'s) at its dispatch. -/
def CellsTasks : Prop := ∀ m B d, Pre D TP m → CeD D V m B d → Tasks (ceF D V m B) d

variable {D TP V}

/-! ## The windows -/

omit [XHostV] in
/-- Window `k < 3` in `q`, `cells` long, where its pointer is. -/
theorem ce_win {m : MachineData} (h : Pre D TP m) {k : Nat} (hk : k < 3) :
    wl m k = cells m ∧ wpos0 (nv m) (ncol m) k + cells m ≤ qn m ∧ wlen0 (nv m) k = cells m := by
  have hw := win_in_q h (c := k) (by rw [h.ck.nc]; exact Nat.lt_trans hk (by decide)) (winM m (by omega))
  have hl := h.ck.mem k hk
  have e : wl m k = wlen0 (nv m) k := by unfold wl; rw [winM m (by omega)]
  exact ⟨hl, by omega, by omega⟩

omit [AllocModel] [XHostV] in
theorem ce_ptr (m : MachineData) (B : Bufs) {k : Nat} (hk : k < 3) :
    wptr m B k = B.Q + BitVec.ofNat 64 (8 * wpos0 (nv m) (ncol m) k) := by
  unfold wptr
  rw [winM m (by omega)]

/-- A byte of window `k`'s range `a..b` as an interval of addresses. -/
theorem ceR_iff {m : MachineData} (h : Pre D TP m) {B : Bufs} {d : MachineData} (hb : BodyF D V m B d) {k : Nat}
    (hk : k < 3) {a b : Nat} (hab : a < b) (hb' : b ≤ cells m) {p : BitVec 64} :
    InRange (wptr m B k + BitVec.ofNat 64 (8 * a)) (8 * (b - a)) p ↔
      B.Q.toNat + 8 * (wpos0 (nv m) (ncol m) k + a) ≤ p.toNat ∧
        p.toNat < B.Q.toNat + 8 * (wpos0 (nv m) (ncol m) k + b) := by
  have qs := h.ck.qSz
  obtain ⟨-, hw, -⟩ := ce_win h hk
  have qO : Own m d.dmem B.Q (8 * qn m) := hb.own (B.Q, 8 * qn m) (by simp [Bufs.listF])
  have qnw := (qO.2 (by omega)).2.2.2.1
  unfold NoWrap at qnw
  rw [ce_ptr m B hk, addr_add, inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
    toNat_add_ofNat _ _ (by omega)]
  omega

/-- A byte of the outputs: in `q`, fresh at the entry, off the registry, data memory at `d`. -/
theorem ce_q {m : MachineData} (h : Pre D TP m) {B : Bufs} {d : MachineData} (hb : BodyF D V m B d) {s e : Nat}
    (he : e ≤ nbCe m) {p : BitVec 64} (hp : ceOut m B s e p) :
    InRange B.Q (8 * qn m) p ∧ m.dmem.get? p = none ∧ ¬InRange base size p ∧ (d.dmem.get? p).isSome := by
  obtain ⟨k, hk, hin⟩ := hp
  have qs := h.ck.qSz
  have qO : Own m d.dmem B.Q (8 * qn m) := hb.own (B.Q, 8 * qn m) (by simp [Bufs.listF])
  have hlt : ceLo m s < ceLo m e := by unfold InRange at hin; omega
  have he' : ceLo m e ≤ cells m := by
    have := ceLo_mono m he
    rw [ceLo_end] at this
    exact this
  have hx := (ceR_iff h hb hk hlt he').mp hin
  obtain ⟨-, hw, -⟩ := ce_win h hk
  have q0 : 8 * qn m ≠ 0 := by omega
  obtain ⟨-, -, qm, qnw, qg, -⟩ := qO.2 q0
  have hq : InRange B.Q (8 * qn m) p := by
    unfold NoWrap at qnw
    rw [inRange_iff qnw]
    omega
  exact ⟨hq, qO.none hq, fun hx' => apX qg qnw base_nw hq hx', mapAt qm hq⟩

/-- **Distinct ranges' outputs are apart.** -/
theorem ce_disj {m : MachineData} (h : Pre D TP m) {B : Bufs} {d : MachineData} (hb : BodyF D V m B d)
    {s1 e1 s2 e2 : Nat} (hle : e1 ≤ s2) (he : e2 ≤ nbCe m) {p : BitVec 64} (h1 : ceOut m B s1 e1 p)
    (h2 : ceOut m B s2 e2 p) : False := by
  obtain ⟨k1, hk1, i1⟩ := h1
  obtain ⟨k2, hk2, i2⟩ := h2
  have m1 := ceLo_mono m hle
  have he' : ceLo m e2 ≤ cells m := by
    have := ceLo_mono m he
    rw [ceLo_end] at this
    exact this
  have l1 : ceLo m s1 < ceLo m e1 := by unfold InRange at i1; omega
  have l2 : ceLo m s2 < ceLo m e2 := by unfold InRange at i2; omega
  have x1 := (ceR_iff h hb hk1 l1 (by omega)).mp i1
  have x2 := (ceR_iff h hb hk2 l2 he').mp i2
  by_cases hk : k1 = k2
  · subst hk
    omega
  · have nc := h.ck.nc
    obtain ⟨-, w1, n1⟩ := ce_win h hk1
    obtain ⟨-, w2, n2⟩ := ce_win h hk2
    exact win_disj (nv := nv m) (by rw [nc]; decide) h.ck.k4 (by rw [nc]; exact Nat.lt_trans hk1 (by decide))
      (by rw [nc]; exact Nat.lt_trans hk2 (by decide)) hk (winM m (by omega)) (winM m (by omega))
      (j := (p.toNat - B.Q.toNat) / 8) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩

end

end

end X86.Pilot.LayoutBuild
