module

public import X86.Pilot.NC39DKeep
public import X86.Pilot.NC39DWalks

/-!
# `eq_sums`' fold block task: a column's turn, the walk's environment

The regions of `w135` (`R135`: the frame, column `t`'s entry, `lo`, `hi`, `hi[h]`), their environment's `WF`
(`env135`), its loads as the entry's values (`ld135`) and the `Match` at 135 (`m135`).
-/

namespace X86.Pilot.NC39DEnv

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_08289a04 X86.Pilot.NC39Walks X86.Pilot.NC39Model
open X86.Pilot.NC39DKit X86.Pilot.NC39DKeep

@[expose] public section

/-- The walk's regions. -/
def R135 (m : MachineData) (t h : Nat) : List (BitVec 64 × Nat) :=
  [(G m, 336), (colP m + BitVec.ofNat 64 (16 * t), 16), (lP m, 24), (hP m, 24), (hiP m + BitVec.ofNat 64 (16 * h), 16)]

variable [AllocModel] [XHostV]

omit [AllocModel] [XHostV] in
/-- `h1 ≤ hi.len()`. -/
theorem h1_le (m : MachineData) (i : Nat) : h1 m i ≤ hiL m := by
  unfold h1 h1W hiL
  split
  · exact Nat.le_refl _
  · rename_i hn
    simp only [BitVec.lt_def, Nat.not_lt] at hn
    exact hn

/-- The places of `w135`'s regions, as numbers. -/
theorem geo135 {m : MachineData} (hpre : Pre m) {t h : Nat} (ht : t < colL m) (hh : h < hiL m) :
    (colP m + BitVec.ofNat 64 (16 * t)).toNat = (colP m).toNat + 16 * t ∧
      (hiP m + BitVec.ofNat 64 (16 * h)).toNat = (hiP m).toNat + 16 * h := by
  have hC := hpre.colC (Nat.zero_lt_of_lt ht)
  have c0 := hC.nw
  have h0 := hpre.hiC.nw
  unfold NoWrap at c0 h0
  exact ⟨toNat_add_ofNat _ _ (by omega_only [c0, ht]), toNat_add_ofNat _ _ (by omega_only [h0, hh])⟩

theorem env135 {m : MachineData} (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem) {t h : Nat}
    (ht : t < colL m) (hh : h < hiL m) (ret : BitVec 64) :
    (Env.ofMachine d (R135 m t h) (fun _ => 0) ret).WF := by
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  obtain ⟨e1, e2⟩ := geo135 hpre ht hh
  obtain ⟨hmG, hnG⟩ := mapG hpre hk
  have hC := hpre.colC (Nat.zero_lt_of_lt ht)
  have c0 := hC.nw
  have h0 := hpre.hiC.nw
  have k0 := hpre.kNw
  unfold NoWrap at c0 h0 k0
  have cK := hC.k
  have lK := hpre.lC.k
  have hK := hpre.hC.k
  have iK := hpre.hiC.k
  have a1 := hpre.coll
  have a2 := hpre.colh
  have a3 := hpre.colhi (Nat.zero_lt_of_lt ht)
  have a4 := hpre.lh
  have a5 := hpre.lhi
  have a6 := hpre.hhi
  unfold Apart at cK lK hK iK a1 a2 a3 a4 a5 a6
  obtain ⟨m1, n1⟩ := part_ok hC.map hC.nw hk (b := colP m + BitVec.ofNat 64 (16 * t)) (n := 16)
    (by omega_only [e1]) (by omega_only [e1, ht])
  obtain ⟨m4, n4⟩ := part_ok hpre.hiC.map hpre.hiC.nw hk (b := hiP m + BitVec.ofNat 64 (16 * h)) (n := 16)
    (by omega_only [e2]) (by omega_only [e2, hh])
  env_with [⟨hmG, hnG⟩, ⟨m1, n1⟩, ⟨hpre.lC.map.of_kept hk, hpre.lC.nw⟩, ⟨hpre.hC.map.of_kept hk, hpre.hC.nw⟩,
    ⟨m4, n4⟩] [g2, g4, k0, e1, e2, ht, hh, cK, lK, hK, iK, a1, a2, a3, a4, a5, a6] using [R135]

/-- The loads of `w135`'s environment: the frame's words, the column's entry, `lo`, `hi` and `hi[h]` as the entry
had them. -/
theorem ld135 {m : MachineData} (hpre : Pre m) {b : Nat} (hb : b ≤ eOf m) {d : MachineData} (hB : Bs m b d)
    {t h : Nat} (ht : t < colL m) (hh : h < hiL m) (ret : BitVec 64) :
    (∀ o, o + 8 ≤ 336 → (Env.ofMachine d (R135 m t h) (fun _ => 0) ret).load 0 o 8 = fwd m d o) ∧
    (Env.ofMachine d (R135 m t h) (fun _ => 0) ret).load 1 0 8 = cpt m t ∧
    (Env.ofMachine d (R135 m t h) (fun _ => 0) ret).load 1 8 8 =
      word m.dmem (colP m + BitVec.ofNat 64 (16 * t + 8)) ∧
    (Env.ofMachine d (R135 m t h) (fun _ => 0) ret).load 2 8 8 = loP m ∧
    (Env.ofMachine d (R135 m t h) (fun _ => 0) ret).load 2 16 8 = word m.dmem (lP m + BitVec.ofNat 64 16) ∧
    (Env.ofMachine d (R135 m t h) (fun _ => 0) ret).load 3 8 8 = hiP m ∧
    (Env.ofMachine d (R135 m t h) (fun _ => 0) ret).load 3 16 8 = hiLW m ∧
    (Env.ofMachine d (R135 m t h) (fun _ => 0) ret).load 4 0 8 = word m.dmem (hiP m + BitVec.ofNat 64 (16 * h)) ∧
    (Env.ofMachine d (R135 m t h) (fun _ => 0) ret).load 4 8 8 =
      word m.dmem (hiP m + BitVec.ofNat 64 (16 * h + 8)) := by
  have hk := hB.cf.kept
  obtain ⟨e1, e2⟩ := geo135 hpre ht hh
  obtain ⟨hmG, -⟩ := mapG hpre hk
  have hC := hpre.colC (Nat.zero_lt_of_lt ht)
  have c0 := hC.nw
  have h0 := hpre.hiC.nw
  unfold NoWrap at c0 h0
  obtain ⟨m1, -⟩ := part_ok hC.map hC.nw hk (b := colP m + BitVec.ofNat 64 (16 * t)) (n := 16)
    (by omega_only [e1]) (by omega_only [e1, ht])
  obtain ⟨m4, -⟩ := part_ok hpre.hiC.map hpre.hiC.nw hk (b := hiP m + BitVec.ofNat 64 (16 * h)) (n := 16)
    (by omega_only [e2]) (by omega_only [e2, hh])
  have mL := hpre.lC.map.of_kept hk
  have mH := hpre.hC.map.of_kept hk
  refine ⟨fun o ho => load_eq (r := 0) rfl hmG ho, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [load_eq (r := 1) rfl m1 (by decide), add_ofNat_zero,
      ro_word hpre hb hB.frame hC (o := 16 * t) (by omega_only [ht])]
    rfl
  · rw [load_eq (r := 1) rfl m1 (by decide), add_off,
      ro_word hpre hb hB.frame hC (o := 16 * t + 8) (by omega_only [ht])]
  · rw [load_eq (r := 2) rfl mL (by decide), ro_word hpre hb hB.frame hpre.lC (o := 8) (by decide)]
    rfl
  · rw [load_eq (r := 2) rfl mL (by decide), ro_word hpre hb hB.frame hpre.lC (o := 16) (by decide)]
  · rw [load_eq (r := 3) rfl mH (by decide), ro_word hpre hb hB.frame hpre.hC (o := 8) (by decide)]
    rfl
  · rw [load_eq (r := 3) rfl mH (by decide), ro_word hpre hb hB.frame hpre.hC (o := 16) (by decide)]
    rfl
  · rw [load_eq (r := 4) rfl m4 (by decide), add_ofNat_zero,
      ro_word hpre hb hB.frame hpre.hiC (o := 16 * h) (by omega_only [hh])]
  · rw [load_eq (r := 4) rfl m4 (by decide), add_off,
      ro_word hpre hb hB.frame hpre.hiC (o := 16 * h + 8) (by omega_only [hh])]

end

end X86.Pilot.NC39DEnv
