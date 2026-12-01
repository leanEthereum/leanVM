module

public import X86.Auto.PfxLeaf2
public import X86.Auto.ViewBytes
public import X86.Auto.ViewLoad
public meta import X86.Auto.PfxCuts
public meta import X86.Sym

/-!
# `path_fold`'s payload read by `leaf_bytes` (a measurement of `ViewBytes` against `PfxLeaf2.facts`)
-/

namespace X86.Auto.Pfx

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m d : MachineData} {g : Nat → BitVec 64} {st : MachineState}

/-- **The payload at the call**: the two children, in the order bit `z` of `e` gives. -/
theorem payloadV (hS : At2H k m 168 [(Wb m, 1288)] cS (InvS m) g st)
    (hm : Match (cS.envAt k g st.data) wS.S0 d) :
    bytesOf d.dmem (b0 m + BitVec.ofNat 64 48) 32 =
      dgB (kids (eOf m) (g 18).toNat (dgAt st.data.dmem (curOf m)) (sibOf m (g 18).toNat)).1 ++
      dgB (kids (eOf m) (g 18).toNat (dgAt st.data.dmem (curOf m)) (sibOf m (g 18).toNat)).2 := by
  have hz : (g 18).toNat < 16 := hS.p.1.1
  have hV0 : VP m st.data.dmem := hS.p.1.2.1
  have h3 : g 3 = m.regs.get64 .rdx := Fixed.rdx hS.fixed
  have h4 : g 4 = curOf m + BitVec.ofNat 64 0 := by rw [BitVec.add_zero]; exact Fixed.rsi hS.fixed
  have hcnd : cnd.eval (cS.envAt k g st.data) = !((eOf m).testBit (g 18).toNat) := by
    rw [cnd_eval (by rw [vars_envAt]; exact hz)]
    simp only [vars_envAt, h3]
    rfl
  have ldA := fun o (ho : o + 8 ≤ 16) => At2H.ldOwnW (k := k) (c := cS) hV0.sep (by simp [ownP]) (r := 1) rfl h4
    (Nat.le_refl _) ho
  have ldB := fun o (ho : o + 8 ≤ 16) => At2H.ldRoW (k := k) (c := cS) hV0 (l := 256) (by simp [roP]) (r := 3) rfl
    hS.p.2 (by omega) ho
  leaf_bytes hS hm [f1 := (0, 48, 8), f2 := (0, 56, 8), f3 := (0, 64, 8), f4 := (0, 72, 8)]
  rw [show g 17 = b0 m from Fixed.frame hS.fixed] at f1 f2 f3 f4
  rw [show (32 : Nat) = 8 + (8 + (8 + 8)) from rfl, bytesOf_append, bytesOf_append, bytesOf_append]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, f1, f2, f3, f4]
  simp only [Sym.eval]
  simp only [← cnd.eq_1, hcnd]
  simp only [ldA 0 (by omega), ldA 8 (by omega), ldB 0 (by omega), ldB 8 (by omega), kids, dgB, sibOf, dgAt,
    BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_zero, Nat.zero_add]
  by_cases hb : (eOf m).testBit (g 18).toNat <;> simp [hb]

end

end

end X86.Auto.Pfx
