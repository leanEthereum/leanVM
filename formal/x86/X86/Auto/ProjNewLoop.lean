module

public import X86.Auto.ProjNewHead
public meta import X86.Auto.ProjNewHead
public meta import X86.Sym

/-!
# `Projection::new`: one turn of the loop, the run carved
-/

namespace X86.Auto.ProjNew

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot X86.Code.F.New_354f5ef1

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

omit [XHostV] in
theorem Core.congr {g g' : Nat → BitVec 64} {d : MachineData} (h23 : g' 23 = g 23) (h30 : g' 30 = g 30)
    (h20 : g' 20 = g 20) (h21 : g' 21 = g 21) (h : Core m g d) : Core m g' d := by
  unfold Core at h ⊢
  rw [h23, h30]
  obtain ⟨d1, h1, h⟩ := h
  exact ⟨d1, Inv1.congr h20 h21 h1, h⟩

omit [XHostV] in
theorem InvH.congr {g g' : Nat → BitVec 64} {d : MachineData} (h23 : g' 23 = g 23) (h24 : g' 24 = g 24)
    (h30 : g' 30 = g 30) (h20 : g' 20 = g 20) (h21 : g' 21 = g 21) (h : InvH m g d) : InvH m g' d := by
  unfold InvH at h ⊢
  rw [h23, h24]
  exact ⟨Core.congr h23 h30 h20 h21 h.1, h.2.1, h.2.2.1, h.2.2.2⟩

omit [XHostV] in
theorem heap5 (hp : PreV m) {g : Nat → BitVec 64} {d : MachineData} (hP : InvH m g d) :
    (g 30 * 3136#64).toNat = 3136 * rn m := by
  obtain ⟨⟨d1, h1, hnz, h30, -⟩, -⟩ := hP
  have hr := hp.rings
  rw [BitVec.toNat_mul, h30]
  show rn m * 3136 % 2 ^ 64 = _
  have e : (2 : Nat) ^ 64 = 18446744073709551616 := by decide +kernel
  rw [e]
  have hlt : rn m * 3136 < 18446744073709551616 := by omega_only [hr]
  rw [Nat.mod_eq_of_lt hlt]
  omega_only []

/-- The run carved (cut 6): the head's, and the element's base (ghost 26). -/
def InvC (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  InvH m g d ∧ g 26 = g 23 + (g 30 - g 24) * BitVec.ofNat 64 3136

theorem step5 (hp : PreV m) {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m 96 (allocO m 96 cW ++ J) c5 (InvH m) g st) :
    At2H k m 96 (allocO m 96 cW ++ J) c6 (InvC m) (carveG c5 c6 26 runX (c5.envAt k g st.data)) st := by
  have hP := hA.p
  have e23 : carveG c5 c6 26 runX (c5.envAt k g st.data) 23 = g 23 :=
    (At2H.g'_eq (v := .var 23) (by decide +kernel)).trans (by rw [ev_var]; rfl)
  have e24 : carveG c5 c6 26 runX (c5.envAt k g st.data) 24 = g 24 :=
    (At2H.g'_eq (v := .var 24) (by decide +kernel)).trans (by rw [ev_var]; rfl)
  have e30 : carveG c5 c6 26 runX (c5.envAt k g st.data) 30 = g 30 :=
    (At2H.g'_eq (v := .var 30) (by decide +kernel)).trans (by rw [ev_var]; rfl)
  have e20 : carveG c5 c6 26 runX (c5.envAt k g st.data) 20 = g 20 :=
    (At2H.g'_eq (v := .var 20) (by decide +kernel)).trans (by rw [ev_var]; rfl)
  have e21 : carveG c5 c6 26 runX (c5.envAt k g st.data) 21 = g 21 :=
    (At2H.g'_eq (v := .var 21) (by decide +kernel)).trans (by rw [ev_var]; rfl)
  have e26 : carveG c5 c6 26 runX (c5.envAt k g st.data) 26 = g 23 + (g 30 - g 24) * BitVec.ofNat 64 3136 := by
    refine (At2H.g'_eq (v := runX) (by decide +kernel)).trans ?_
    simp only [runX, ev_var, ev_bin, ev_lit, vars_envAt, ap_add, ap_sub, ap_mul]
  refine At2H.carveH hA 26 3136 0 runX (by decide +kernel) (y := (g 23, 3136 * rn m)) ?_ ?_
    ⟨hP.congr e23.symm e24.symm e30.symm e20.symm e21.symm, by rw [e26, e23, e24, e30]⟩
  · show (heapOf c5.heap (c5.envAt k g st.data))[0]? = _
    rw [show c5.heap = heapN by decide +kernel]
    simp only [heapN, heapOf, List.map_cons, List.map_nil, ev_var, ev_bin, ev_lit, vars_envAt, ap_mul,
      heap5 hp hP]
    rfl
  · rw [e26]
    obtain ⟨⟨d1, h1, hnz, h30, h23, hF, -⟩, hpos, hle, -⟩ := hP
    have hr := hp.rings
    have hN : (g 23).toNat + 3136 * rn m ≤ 2 ^ 64 := hF.1
    have e : (2 : Nat) ^ 64 = 18446744073709551616 := by decide +kernel
    rw [e] at hN
    have hsub : (g 30 - g 24).toNat = rn m - (g 24).toNat := by
      rw [BitVec.toNat_sub_of_le (x := g 30) (y := g 24) (by rw [BitVec.le_def]; omega_only [h30, hle]), h30]
    have hmul : ((g 30 - g 24) * BitVec.ofNat 64 3136).toNat = (rn m - (g 24).toNat) * 3136 := by
      rw [BitVec.toNat_mul, hsub, BitVec.toNat_ofNat, e]
      exact Nat.mod_eq_of_lt (by omega_only [hr, hle])
    have hadd : (g 23 + (g 30 - g 24) * BitVec.ofNat 64 3136).toNat =
        (g 23).toNat + (rn m - (g 24).toNat) * 3136 := by
      rw [BitVec.toNat_add, hmul, e]
      exact Nat.mod_eq_of_lt (by omega_only [hN, hle, hpos])
    unfold Within
    rw [hadd]
    constructor
    · omega_only []
    · omega_only [hle, hpos]

end

end

end X86.Auto.ProjNew
