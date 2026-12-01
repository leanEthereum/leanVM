module

public import X86.Pilot.LayMem
public import X86.Pilot.LayP55

/-!
# `AdditiveNttF64::layers`: one pair's butterfly over a chunk, in the model

`butterfly` on runs `j` and `j + half`'s words of chunk `c` takes the runs from `RunsAt c p` to `RunsAt c (p + 1)`
(`runs_step`); the bytes it may write miss every other word (`notX`).
-/

namespace X86.Pilot.Lay

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.NttButterfly (fwdU fwdV)

@[expose] public section

theorem shl4 (j : Nat) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * j) := by
  rw [shl_i _ (by decide)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

section
variable [AllocModel] [XHostV]

/-- A pair's runs. -/
theorem pair_runs {m : MachineData} {p j hh : Nat} {t : BitVec 64} (h : Pre m) (hp : p < (P m).length)
    (hx : (P m)[p] = (j, hh, t)) : 1 ≤ hh ∧ j + hh < nOf m := by
  have hm := preP_mem (gOf m) (Nat.le_refl _) _ (List.getElem_mem hp)
  rw [hx] at hm
  exact ⟨hm.1, by rw [h.pw]; exact hm.2⟩


/-- A byte of run `k`'s word `w` is no byte the butterfly may write: runs `j`, `j'`'s words `[a, e)` and the push's
slot below the frame. -/
theorem notX {m : MachineData} (h : Pre m) {j j' k w a e i : Nat} (hj : j < nOf m) (hj' : j' < nOf m)
    (hk : k < nOf m) (hw : w < LOf m) (hi : i < 8) (ha : a < LOf m) (hae : a ≤ e) (he : e ≤ LOf m)
    (h1 : k ≠ j ∨ w < a ∨ e ≤ w)
    (h2 : k ≠ j' ∨ w < a ∨ e ≤ w) :
    ¬(InRange (rp m j + BitVec.ofNat 64 (8 * a)) (8 * (e - a)) (rp m k + BitVec.ofNat 64 (8 * w) + BitVec.ofNat 64 i) ∨
      InRange (rp m j' + BitVec.ofNat 64 (8 * a)) (8 * (e - a))
        (rp m k + BitVec.ofNat 64 (8 * w) + BitVec.ofNat 64 i) ∨
      InRange (B m - BitVec.ofNat 64 8) 8 (rp m k + BitVec.ofNat 64 (8 * w) + BitVec.ofNat 64 i)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have rk := h.runs k hk
  have rj := h.runs j hj
  have rj' := h.runs j' hj'
  have nk := rk.nw
  have nj := rj.nw
  have nj' := rj'.nw
  unfold NoWrap at nk nj nj'
  have ek : (rp m k + BitVec.ofNat 64 (8 * w + i)).toNat = (rp m k).toNat + (8 * w + i) :=
    toNat_add_ofNat _ _ (by omega)
  have ej : (rp m j + BitVec.ofNat 64 (8 * a)).toNat = (rp m j).toNat + 8 * a := toNat_add_ofNat _ _ (by omega)
  have ej' : (rp m j' + BitVec.ofNat 64 (8 * a)).toNat = (rp m j').toNat + 8 * a := toNat_add_ofNat _ _ (by omega)
  rintro (hx | hx | hx)
  · rw [inRange_iff (by rw [ej]; omega), ej, ek] at hx
    rcases Classical.em (k = j) with rfl | hne
    · omega
    · have d := h.disj k hk j hj hne
      unfold Apart at d
      omega
  · rw [inRange_iff (by rw [ej']; omega), ej', ek] at hx
    rcases Classical.em (k = j') with rfl | hne
    · omega
    · have d := h.disj k hk j' hj' hne
      unfold Apart at d
      omega
  · have g := h.geo
    have gw := g.w
    have gb := g.b
    have gl := g.lo
    have gt := g.top
    have eb : (B m - BitVec.ofNat 64 8).toNat = (B m).toNat - 8 := toNat_below (by omega_only [gb, gl])
    rw [inRange_iff (by rw [eb]; omega_only [gb, gl, gt]), eb, ek] at hx
    have aw := rk.w
    unfold Apart at aw
    omega_only [aw, hx, gw, gb, gl, gt, hw, hi]

omit [AllocModel] [XHostV] in
theorem val_in {P : List Pair} {v : Nat → Nat → BitVec 64} {L c q k w : Nat} (h1 : 128 * c ≤ w)
    (h2 : w < min (128 * c + 128) L) : val P v L c q k w = colF (P.take q) (fun k' => v k' w) k := by
  unfold val
  simp only [show ¬w < 128 * c by omega, h2, ↓reduceIte]

/-- **One pair's butterfly over chunk `c`.** -/
theorem runs_step {m : MachineData} {d d' : DataMem} {c p j hh : Nat} {t : BitVec 64} (h : Pre m)
    (hp : p < (P m).length) (hx : (P m)[p] = (j, hh, t)) (hc : c < ncOf m) (hr : RunsAt m d c p)
    (hv : ∀ i < eOf m c - 128 * c,
      word d' (rp m j + BitVec.ofNat 64 (8 * (128 * c + i))) =
          fwdU (word d (rp m j + BitVec.ofNat 64 (8 * (128 * c + i))))
            (word d (rp m (j + hh) + BitVec.ofNat 64 (8 * (128 * c + i)))) t ∧
        word d' (rp m (j + hh) + BitVec.ofNat 64 (8 * (128 * c + i))) =
          fwdV (word d (rp m j + BitVec.ofNat 64 (8 * (128 * c + i))))
            (word d (rp m (j + hh) + BitVec.ofNat 64 (8 * (128 * c + i)))) t)
    (hf : SameOutside d d' (fun q => InRange (rp m j + BitVec.ofNat 64 (8 * (128 * c))) (8 * (eOf m c - 128 * c)) q ∨
      InRange (rp m (j + hh) + BitVec.ofNat 64 (8 * (128 * c))) (8 * (eOf m c - 128 * c)) q ∨
        InRange (B m - BitVec.ofNat 64 8) 8 q)) : RunsAt m d' c (p + 1) := by
  intro k hk w hw
  obtain ⟨h1, h2⟩ := pair_runs h hp hx
  have hn1 : 128 * c < LOf m := by unfold ncOf at hc; omega
  have hae : 128 * c ≤ eOf m c := by unfold eOf; omega
  have heL : eOf m c ≤ LOf m := by unfold eOf; omega
  have hsame : ∀ k' < nOf m, (k' ≠ j ∨ w < 128 * c ∨ eOf m c ≤ w) → (k' ≠ j + hh ∨ w < 128 * c ∨ eOf m c ≤ w) →
      word d' (rp m k' + BitVec.ofNat 64 (8 * w)) = word d (rp m k' + BitVec.ofNat 64 (8 * w)) :=
    fun k' hk' a b => hf.word fun i hi => notX h (by omega) h2 hk' hw hi hn1 hae heL a b
  by_cases hin : 128 * c ≤ w ∧ w < eOf m c
  · obtain ⟨hi1, hi2⟩ := hin
    have hi2' : w < min (128 * c + 128) (LOf m) := hi2
    have hrv : ∀ k' < nOf m, word d (rp m k' + BitVec.ofNat 64 (8 * w)) =
        colF ((P m).take p) (fun k'' => v0 m k'' w) k' := fun k' hk' => (hr k' hk' w hw).trans (val_in hi1 hi2')
    rw [val_in hi1 hi2', colF_take_succ _ _ hp, hx]
    have hvw := hv (w - 128 * c) (by omega)
    rw [show 128 * c + (w - 128 * c) = w by omega] at hvw
    by_cases hkj : k = j
    · subst hkj
      rw [hvw.1, hrv _ (by omega), hrv _ h2]
      simp only [stepC, ↓reduceIte]
    · by_cases hkh : k = j + hh
      · subst hkh
        rw [hvw.2, hrv _ (by omega), hrv _ h2]
        simp only [stepC, show ¬j + hh = j by omega, ↓reduceIte]
      · rw [hsame k hk (.inl hkj) (.inl hkh), hrv k hk]
        simp only [stepC, hkj, hkh, ↓reduceIte]
  · have e : val (P m) (v0 m) (LOf m) c (p + 1) k w = val (P m) (v0 m) (LOf m) c p k w := by
      unfold val
      by_cases h3 : w < 128 * c
      · simp only [h3, ↓reduceIte]
      · simp only [h3, ↓reduceIte, show ¬w < min (128 * c + 128) (LOf m) by unfold eOf at hin; omega]
    rw [e, ← hr k hk w hw]
    exact hsame k hk (.inr (by omega)) (.inr (by omega))

end

end

end X86.Pilot.Lay
