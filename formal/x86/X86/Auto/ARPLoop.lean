module

public import X86.Auto.ARPEntry
public import X86.Auto.CallKit
public import X86.Auto.LinkCall
public import X86.Auto.ViewLoop
public meta import X86.Auto.ARPWalks
public meta import X86.Sym

/-!
# `add_round_poly`: the head's carve, the call, the join
-/

namespace X86.Auto.ARP

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Pilot.PushKit
  X86.Pilot.ProverTr X86.Auto.V X86.Code.F.Add_round_poly_7884dce4
open X86.Pilot.RoundPoly (selfOf xsP nOf vOf lenM capM ptrM blkM eqOf t0 Tr doneL fixOf geo)

@[expose] public section

section
variable [XHost] [AllocModel] {k : Nat} {m : MachineData}

/-- The coefficients' heap range at a cut with the named values. -/
theorem heapC (hv : PreV m) {c : Cut2H} (hh : c.heap = [(Sym.var 4, Sym.var 18)]) {J : List (BitVec 64 × Nat)}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k (E0 m) 48 (OA m ++ J) c P g st) (h18 : g 18 = BitVec.ofNat 64 (16 * nOf m)) :
    c.H k g st.data = [(xsP m, 16 * nOf m)] := by
  have hfit := hv.toClassic.fit
  have hb : 16 * nOf m < 2 ^ 64 := by omega_only [hfit]
  have e4 : g 4 = xsP m := Fixed.rsi (m0 := E0 m) hA.fixed
  unfold Cut2H.H heapOf
  rw [hh]
  show [((Sym.var 4).eval _, ((Sym.var 18).eval _).toNat)] = _
  rw [ev_var, vars_envAt, ev_var, vars_envAt, e4, h18, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]

/-- The carved element's address. -/
theorem carve21 {j l : Nat} {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k (E0 m) 48 (OA m ++ J) c1 (I m j l) g st) :
    carveG c1 c2 21 elemX (c1.envAt k g st.data) 21 = xsP m + BitVec.ofNat 64 (16 * j) := by
  obtain ⟨-, -, h20, -⟩ := id hA.p
  have e4 : g 4 = xsP m := Fixed.rsi (m0 := E0 m) hA.fixed
  rw [show carveG c1 c2 21 elemX (c1.envAt k g st.data) 21 = elemX.eval (c1.envAt k g st.data) from
    At2H.g'_eq (σ0 := [(21, elemX)]) (A := c1) (B := c2) (S := c1.toCut2.S) (by decide +kernel)]
  simp only [elemX, ev_bin, ev_var, vars_envAt, ap_add, e4, h20]

/-- **The head's carve**: coefficient `j` as an element of the coefficients. -/
theorem carve (hv : PreV m) {j l : Nat} {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k (E0 m) 48 (OA m ++ J) c1 (I m j l) g st) :
    At2H k (E0 m) 48 (OA m ++ J) c2 (I m j l) (carveG c1 c2 21 elemX (c1.envAt k g st.data)) st := by
  obtain ⟨h18, h19, h20, hj, htr⟩ := id hA.p
  have hcl := hv.toClassic
  obtain ⟨hW, h0, w0, wG, b0, s0, sW, sG, x0, xS, xW, xG, -⟩ := geo hcl
  have hfit := hcl.fit
  have hn : nOf m < 2 ^ 64 := by unfold nOf; exact (reg m .rdx).isLt
  have e4 : g 4 = xsP m := Fixed.rsi (m0 := E0 m) hA.fixed
  have e16 : (16 * j) < 2 ^ 64 := by omega_only [hj, hfit]
  have hb : 16 * nOf m < 2 ^ 64 := by omega_only [hfit]
  have e21 := carve21 hA
  refine At2H.carveH hA 21 16 0 elemX okC (y := (xsP m, 16 * nOf m)) ?_ ?_ ?_
  · rw [heapC hv (by decide +kernel) hA h18]
    rfl
  · rw [e21]
    unfold Within
    rw [toNat_add_ofNat _ _ (by omega_only [x0, hj, e16])]
    omega_only [hj]
  · obtain ⟨h18', h19', h20', hj', htr'⟩ := hA.p
    have kp : ∀ i, (infer [(21, elemX)] [] c1.toCut c2.toCut c1.toCut2.S).lookup i = some (Sym.var i) →
        carveG c1 c2 21 elemX (c1.envAt k g st.data) i = g i := fun i hi =>
      (At2H.g'_eq (σ0 := [(21, elemX)]) (A := c1) (B := c2) (S := c1.toCut2.S) hi).trans (by rw [ev_var, vars_envAt])
    refine ⟨(kp 18 (by decide +kernel)).trans h18', (kp 19 (by decide +kernel)).trans h19',
      (kp 20 (by decide +kernel)).trans h20', hj, htr⟩

end

end

end X86.Auto.ARP
