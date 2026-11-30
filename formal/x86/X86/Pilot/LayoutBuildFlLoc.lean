module

public import X86.Pilot.LayoutBuildWinDisj
public import X86.Pilot.LayoutBuildFreeEnd

/-!
# `cpu::layout::build`: where the fill writes

Table `t`'s filled column `c` is global column `tbase t + lcol t c` (`tcol_of`, and every column of the table is one,
`tcol_inv`); its window is the height long (`Checks.cols`), so task `i`'s chunk, row `r` is word `4096 i + r` of the
window (`chunk_q`, `chunk_v`). `fl_word`: a byte the fill writes is a byte of such a word, in `q` or in `virt`.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel

@[expose] public section

/-- Range `s..e`'s chunks of table `t`: the fill's writes. -/
noncomputable def flOut (m : MachineData) (B : Bufs) (t s e : Nat) (p : BitVec 64) : Prop :=
  ∃ i, s ≤ i ∧ i < e ∧ ∃ c < tw t, InRange (chunkP m B t c i) (8 * chunkN m t i) p

theorem tcol_fin : ∀ t : Fin 6, ∀ c : Fin 92, c.val < tw t.val →
    (5 ≤ tbase t.val + lcol t.val c.val ∧ tableOf (tbase t.val + lcol t.val c.val) = t.val ∧
      ¬(skipS t.val ≤ localOf (tbase t.val + lcol t.val c.val) ∧
        localOf (tbase t.val + lcol t.val c.val) < skipE t.val)) ∧
    tbase t.val + lcol t.val c.val < 158 ∧ lcol t.val c.val < widths.getD t.val 0 ∧
    (lcol t.val c.val < skipS t.val ∨ skipE t.val ≤ lcol t.val c.val) ∧ bases.getD t.val 0 = tbase t.val := by
  decide +kernel

/-- **Filled column `c` of table `t`**: a column of the table, below 158, not skipped. -/
theorem tcol_of {t c : Nat} (ht : t < 6) (hc : c < tw t) :
    TCol t (tbase t + lcol t c) ∧ tbase t + lcol t c < 158 ∧ lcol t c < widths.getD t 0 ∧
      (lcol t c < skipS t ∨ skipE t ≤ lcol t c) ∧ bases.getD t 0 = tbase t := by
  have h92 : tw t ≤ 92 := (tw_fin ⟨t, ht⟩).2.1
  exact tcol_fin ⟨t, ht⟩ ⟨c, by omega⟩ hc

theorem tcol_inv_fin : ∀ t : Fin 6, ∀ g : Fin 158,
    (5 ≤ g.val ∧ tableOf g.val = t.val ∧ ¬(skipS t.val ≤ localOf g.val ∧ localOf g.val < skipE t.val)) →
    (if localOf g.val < skipS t.val then localOf g.val else localOf g.val - skl t.val) < tw t.val ∧
      g.val = tbase t.val + lcol t.val
        (if localOf g.val < skipS t.val then localOf g.val else localOf g.val - skl t.val) := by
  decide +kernel

/-- **Every column of table `t`** (below 158) is a filled column. -/
theorem tcol_inv {t g : Nat} (ht : t < 6) (hg : g < 158) (h : TCol t g) : ∃ c < tw t, g = tbase t + lcol t c :=
  ⟨_, tcol_inv_fin ⟨t, ht⟩ ⟨g, hg⟩ h⟩

theorem lcol_inj {t c c' : Nat} (ht : t < 6) (h : lcol t c = lcol t c') : c = c' := by
  have := (tw_fin ⟨t, ht⟩).2.2.2.1
  unfold lcol at h
  split at h <;> split at h <;> omega

/-- Two tables' columns differ. -/
theorem tcol_ne {t t' g : Nat} (h : TCol t g) (h' : TCol t' g) : t = t' := by
  rw [← h.2.1, h'.2.1]

/-! ## Words of the chunks -/

/-- Task `i`'s chunk, row `r`: word `4096 i + r` of the window. -/
theorem chunk_addr (m : MachineData) (B : Bufs) (t c i r : Nat) :
    chunkP m B t c i + BitVec.ofNat 64 (8 * r) =
      wptr m B (tbase t + lcol t c) + BitVec.ofNat 64 (8 * (4096 * i + r)) := by
  unfold chunkP
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 32768 * i + 8 * r = 8 * (4096 * i + r) by omega]

theorem wptr_q {m : MachineData} {B : Bufs} {g pos n : Nat} (hw : winOf m g = .q pos n) (x : Nat) :
    wptr m B g + BitVec.ofNat 64 (8 * x) = B.Q + BitVec.ofNat 64 (8 * (pos + x)) := by
  unfold wptr
  rw [hw]
  dsimp only
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * pos + 8 * x = 8 * (pos + x) by omega]

theorem wptr_v {m : MachineData} {B : Bufs} {g l : Nat} (hw : winOf m g = .virt l) (x : Nat) :
    wptr m B g + BitVec.ofNat 64 (8 * x) = B.P + BitVec.ofNat 64 (8 * (l * steps m + x)) := by
  unfold wptr
  rw [hw]
  dsimp only
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * (l * steps m) + 8 * x = 8 * (l * steps m + x) by omega]

/-- A virtual window is an output lane's. -/
theorem winV_iff {m : MachineData} {g l : Nat} (hw : winOf m g = .virt l) :
    outCol ≤ g ∧ g < outCol + lanes ∧ l = g - outCol := by
  unfold winOf win at hw
  split at hw
  · rename_i h1
    simp only [Win.virt.injEq] at hw
    exact ⟨h1.1, h1.2, hw.symm⟩
  · split at hw
    · exact absurd hw (by simp)
    · split at hw <;> exact absurd hw (by simp)

theorem winV_of {m : MachineData} {g : Nat} (h1 : outCol ≤ g) (h2 : g < outCol + lanes) :
    winOf m g = .virt (g - outCol) := by
  unfold winOf win
  simp only [h1, h2, and_self, ↓reduceIte]

/-- Rows of the chunks: task `i`'s row `r` is below the height, and every row is one. -/
theorem row_lt {m : MachineData} {t i r : Nat} (hr : r < chunkN m t i) : 4096 * i + r < ht m t := by
  unfold chunkN at hr
  omega

theorem row_of {m : MachineData} {t x : Nat} (hx : x < ht m t) :
    x / 4096 < nT m t ∧ x % 4096 < chunkN m t (x / 4096) ∧ 4096 * (x / 4096) + x % 4096 = x := by
  unfold nT nChunks chunk chunkN
  omega

/-- A byte of a word of a buffer: the word's index. -/
theorem inR8_iff {a p : BitVec 64} {j : Nat} (hj : 8 * j + 8 ≤ 2 ^ 64) :
    InRange (a + BitVec.ofNat 64 (8 * j)) 8 p ↔ (p - a).toNat / 8 = j := by
  unfold InRange
  have e : p - (a + BitVec.ofNat 64 (8 * j)) = (p - a) - BitVec.ofNat 64 (8 * j) := by
    apply BitVec.eq_of_toNat_eq
    have := a.isLt
    have := p.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [e, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 8 * j < 2 ^ 64 by omega)]
  have := (p - a).isLt
  constructor
  · intro h
    by_cases hl : 8 * j ≤ (p - a).toNat
    · rw [show 2 ^ 64 - 8 * j + (p - a).toNat = 2 ^ 64 + ((p - a).toNat - 8 * j) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)] at h
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h
      omega
  · intro h
    rw [show 2 ^ 64 - 8 * j + (p - a).toNat = 2 ^ 64 + ((p - a).toNat - 8 * j) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]
    omega

/-- A byte of `n` words at `a`: a byte of one of them. -/
theorem inR_split {a p : BitVec 64} {n : Nat} (h : InRange a (8 * n) p) :
    ∃ r < n, InRange (a + BitVec.ofNat 64 (8 * r)) 8 p := by
  have hp : (p - a).toNat < 8 * n := h
  have := (p - a).isLt
  exact ⟨(p - a).toNat / 8, by omega, (inR8_iff (by omega)).mpr rfl⟩

/-- A word of a buffer lies in it. -/
theorem inR8_sub {a p : BitVec 64} {j N : Nat} (hj : 8 * j + 8 ≤ N) (hN : N ≤ 2 ^ 64)
    (h : InRange (a + BitVec.ofNat 64 (8 * j)) 8 p) : InRange a N p := by
  have := (inR8_iff (by omega)).mp h
  unfold InRange
  omega

section
variable [AllocModel]

/-- **Filled column `c`'s window is the height long.** -/
theorem chunk_wl {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {t c : Nat} (t6 : t < 6)
    (hc : c < tw t) : wl m (tbase t + lcol t c) = ht m t := by
  obtain ⟨-, -, hw, hs, eb⟩ := tcol_of t6 hc
  have := h.ck.cols t t6 (lcol t c) hw hs
  rwa [eb] at this

/-- **A byte the fill writes**: a byte of a word of filled column `c`'s window, row `4096 i + r`, in `q` (the window
inside `q`) or in `virt` (an output lane's). -/
theorem fl_word {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {B : Bufs}
    (hpc : lanes * steps m ≤ B.Pc ∧ B.Pc * 8 < 2 ^ 63) {t s e : Nat} {p : BitVec 64} (t6 : t < 6)
    (hp : flOut m B t s e p) :
    ∃ i c r, s ≤ i ∧ i < e ∧ c < tw t ∧ r < chunkN m t i ∧
      ((∃ pos n, winOf m (tbase t + lcol t c) = .q pos n ∧ n = ht m t ∧ pos + n ≤ qn m ∧
          InRange (B.Q + BitVec.ofNat 64 (8 * (pos + (4096 * i + r)))) 8 p ∧
          (p - B.Q).toNat / 8 = pos + (4096 * i + r)) ∨
        (∃ l, winOf m (tbase t + lcol t c) = .virt l ∧ l < lanes ∧ ht m t = steps m ∧
          InRange (B.P + BitVec.ofNat 64 (8 * (l * steps m + (4096 * i + r)))) 8 p ∧
          (p - B.P).toNat / 8 = l * steps m + (4096 * i + r))) := by
  obtain ⟨i, h1, h2, c, hc, hin⟩ := hp
  obtain ⟨r, hr, hw⟩ := inR_split hin
  rw [chunk_addr] at hw
  have hrow := row_lt hr
  have hwl := chunk_wl h t6 hc
  obtain ⟨-, hg, -⟩ := tcol_of t6 hc
  have nc := h.ck.nc
  refine ⟨i, c, r, h1, h2, hc, hr, ?_⟩
  rcases hwin : winOf m (tbase t + lcol t c) with ⟨pos, n⟩ | l
  · have hn : n = ht m t := by unfold wl at hwl; rw [hwin] at hwl; exact hwl
    have hq := win_in_q h (by rw [nc]; exact hg) hwin
    have qs := h.ck.qSz
    rw [wptr_q hwin] at hw
    exact .inl ⟨pos, n, rfl, hn, hq, hw, (inR8_iff (by omega)).mp hw⟩
  · have hv := winV_iff hwin
    have hs : ht m t = steps m := by unfold wl at hwl; rw [hwin] at hwl; exact hwl.symm
    rw [wptr_v hwin] at hw
    have hl : l < lanes := by omega
    have e1 : l * steps m + (4096 * i + r) < lanes * steps m := by
      have := Nat.mul_le_mul_right (steps m) (Nat.succ_le_of_lt hl)
      rw [Nat.succ_mul] at this
      omega
    exact .inr ⟨l, rfl, hl, hs, hw, (inR8_iff (by omega)).mp hw⟩

end

end

end X86.Pilot.LayoutBuild
