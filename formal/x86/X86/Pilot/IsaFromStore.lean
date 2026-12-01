module

public import X86.Pilot.IsaFromGTurn

/-!
# `Program::from`: a store

From the store loop's head at column `j < 14` (`AtS`): the bounds check (refuted: the row is below `16 n`), the copy's
slot `j - 2` stored at `stacked[(3 + j - 2) n + pc]`, the head at `j + 1`. `M1.storeP`: `M1` through a store into
`stacked`'s block; `curF_store`: the model's next column.
-/

namespace X86.Pilot.IsaFrom

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Code.F.From_3aa22174

@[expose] public section

/-- Row `3 + w`, column `pc`, as the binary counts it. -/
theorem idx_eq (n pc w : Nat) : 3 * n + pc + w * n = pc + (3 + w) * n := by
  rw [Nat.add_mul]
  omega

theorem idx_mod {n pc r : Nat} (hpc : pc < n) : (pc + r * n) % n = pc ∧ (pc + r * n) / n = r := by
  have hn : 0 < n := by omega
  refine ⟨by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hpc], ?_⟩
  rw [Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hpc, Nat.zero_add]

theorem idx_uniq {n i pc r : Nat} (h1 : i % n = pc) (h2 : i / n = r) : i = pc + r * n := by
  have := Nat.mod_add_div i n
  rw [h1, h2, Nat.mul_comm] at this
  omega

section
variable [XHostV]

/-- **The model's next column**: column `w + 1` stores slot `w` of instruction `pc`'s tuple at its row. -/
theorem curF_store (m : MachineData) {pc w : Nat} (hpc : pc < nOf m) (hw : w < 13) :
    ∀ i, curF m pc (w + 1) i =
      if i = pc + (3 + w) * nOf m then (tupM m pc).getD w 0 else curF m pc w i := by
  intro i
  obtain ⟨h1, h2⟩ := idx_mod (r := 3 + w) hpc
  unfold curF
  by_cases hi : i = pc + (3 + w) * nOf m
  · subst hi
    simp only [h1, h2, ↓reduceIte]
    simp only [show ¬pc < pc by omega, false_or, show 3 + w < 3 + (w + 1) by omega, and_self, ↓reduceIte]
    unfold stv
    rw [h1, h2]
    simp only [show 3 ≤ 3 + w by omega, show 3 + w < 16 by omega, and_self, ↓reduceIte]
    rw [show 3 + w - 3 = w by omega]
    rfl
  · simp only [hi, ↓reduceIte]
    by_cases hc : i % nOf m = pc ∧ i / nOf m = 3 + w
    · exact absurd (idx_uniq hc.1 hc.2) hi
    · have : (i % nOf m < pc ∨ i % nOf m = pc ∧ i / nOf m < 3 + (w + 1)) ↔
          (i % nOf m < pc ∨ i % nOf m = pc ∧ i / nOf m < 3 + w) := by omega
      simp only [this]

end

section
variable [AllocModel] [XHostV]

/-- `stacked`'s word `idx`, as numbers. -/
def ER (P : BitVec 64) (idx : Nat) (q : BitVec 64) : Prop :=
  (P + BitVec.ofNat 64 (8 * idx)).toNat ≤ q.toNat ∧ q.toNat < (P + BitVec.ofNat 64 (8 * idx)).toNat + 8

omit [XHostV] in
/-- A byte of `stacked`'s word `idx` was not data memory at the entry. -/
theorem er_none {m d : MachineData} {P : BitVec 64} {cur : Nat → BitVec 64} (hM : M1 m P cur d) {idx : Nat}
    (hidx : idx < 16 * nOf m) {q : BitVec 64} (hq : ER P idx q) : m.dmem.get? q = none := by
  obtain ⟨fnw, ffr, -, -⟩ := hM.fresh
  unfold NoWrap at fnw
  have hA : (P + BitVec.ofNat 64 (8 * idx)).toNat = P.toNat + 8 * idx := toNat_add_ofNat _ _ (by omega)
  obtain ⟨h1, h2⟩ := hq
  rw [hA] at h1 h2
  have hq : q = P + BitVec.ofNat 64 (q.toNat - P.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  rw [hq]
  exact ffr _ (by omega)

/-- The caller's words miss `stacked`'s words. -/
theorem ws_notER {m d : MachineData} {P : BitVec 64} {cur : Nat → BitVec 64} (hpre : Pre m) (hM : M1 m P cur d)
    {idx : Nat} (hidx : idx < 16 * nOf m) :
    ∀ p ∈ ws1 m P, ∀ j < 8, ¬ER P idx (B G m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) := by
  intro p hp j hj hx
  obtain ⟨fM, -, -⟩ := Pre.fr0 hpre (Kept.refl m.dmem)
  have ho := ws1_off m P p hp
  have := er_none hM hidx hx
  rw [← add_ofNat_add] at this
  have h2 := fM (p.1 + j) (by omega)
  rw [this] at h2
  exact absurd h2 (by decide)

/-- **`M1` through writes in the stack and a store** of `v` into `stacked`'s word `idx`. -/
theorem M1.storeP {m d d' : MachineData} {P : BitVec 64} {cur : Nat → BitVec 64} (hpre : Pre m)
    (hM : M1 m P cur d) {idx : Nat} (hidx : idx < 16 * nOf m) {X : BitVec 64 → Prop}
    (hf : SameOutside d.dmem d'.dmem (fun q => X q ∨ ER P idx q))
    (hX : ∀ q, X q → InRange (K m) (stack + 1800) q) (hcf : CallFrame m (B G m) (ws1 m P) d')
    (hk : Kept d.dmem d'.dmem) {v : BitVec 64}
    (hv : _root_.X86.word d'.dmem (P + BitVec.ofNat 64 (8 * idx)) = v) {cur' : Nat → BitVec 64}
    (hc : ∀ i < 16 * nOf m, cur' i = if i = idx then v else cur i) : M1 m P cur' d' := by
  obtain ⟨fnw, ffr, fmap, fg⟩ := hM.fresh
  have pn := fnw
  unfold NoWrap at pn
  have hA : (P + BitVec.ofNat 64 (8 * idx)).toNat = P.toNat + 8 * idx := toNat_add_ofNat _ _ (by omega)
  have kg := hpre.kG
  have kn := hpre.kNw
  have b0 := base_nw (self := ‹AllocModel›)
  have g := fg
  unfold NoWrap at kn b0
  unfold Apart at kg g
  have hg : ∀ i < size, ¬(X (base + BitVec.ofNat 64 i) ∨ ER P idx (base + BitVec.ofNat 64 i)) :=
    fun i hi hx => by
      have hb : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := toNat_add_ofNat _ _ (by omega)
      rcases hx with hx | ⟨h1, h2⟩
      · have h1 := hX _ hx
        rw [inK_iff hpre, hb] at h1
        omega
      · rw [hA, hb] at h1 h2
        omega
  have hlv := MallocKit.live_eq hf hg
  refine ⟨hcf, (hM.fr.trans hf).mono fun q hq => hq.elim id fun hq => hq.elim (fun hq => .inl (hX q hq))
    fun hq => .inr (.inr (er_none hM hidx hq)), hM.p0, ⟨fnw, ffr, fmap.of_kept hk, fg⟩, by rw [hlv]; exact hM.lvP,
    fun i hi => ?_, fun q hq => by rw [hlv]; exact hM.lv q hq⟩
  rw [hc i hi]
  by_cases he : i = idx
  · subst he
    simp only [↓reduceIte]
    exact hv
  · simp only [he, ↓reduceIte]
    rw [hf.word fun j hj hx => ?_]
    · exact hM.cont i hi
    rw [← add_ofNat_add] at hx
    have hb : (P + BitVec.ofNat 64 (8 * i + j)).toNat = P.toNat + (8 * i + j) := toNat_add_ofNat _ _ (by omega)
    rcases hx with hx | ⟨h1, h2⟩
    · have := inK_data hpre (hX _ hx)
      rw [ffr _ (by omega)] at this
      exact absurd this (by decide)
    · rw [hA, hb] at h1 h2
      have : i < idx ∨ idx < i := by omega
      omega

end

end

end X86.Pilot.IsaFrom
