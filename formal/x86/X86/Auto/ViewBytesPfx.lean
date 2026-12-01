module

public import X86.Auto.PfxLeaf2
public import X86.Auto.ViewBytes
public meta import X86.Auto.PfxCuts
public meta import X86.Sym

/-!
# `path_fold`'s payload read by `leaf_bytes` (a measurement of `ViewBytes` against `PfxLeaf2.facts`)
-/

namespace X86.Auto.Pfx

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot

@[expose] public section

section
variable [XHost] [AllocModel] {k : Nat} {m d : MachineData} {g : Nat → BitVec 64} {st : MachineState}

/-- **The payload at the call**: the two children, in the order bit `z` of `e` gives. -/
theorem payloadV (hpre : PreV m) (hS : At2H k m 168 [(Wb m, 1288)] cS (InvS m) g st)
    (hm : Match (cS.envAt k g st.data) wS.S0 d) :
    bytesOf d.dmem (b0 m + BitVec.ofNat 64 48) 32 =
      dgB (kids (eOf m) (g 18).toNat (dgAt st.data.dmem (curOf m)) (sibOf m (g 18).toNat)).1 ++
      dgB (kids (eOf m) (g 18).toNat (dgAt st.data.dmem (curOf m)) (sibOf m (g 18).toNat)).2 := by
  have hz : (g 18).toNat < 16 := hS.p.1.1
  have hV0 : VP m st.data.dmem := hS.p.1.2.1
  have h3 : g 3 = m.regs.get64 .rdx := Fixed.rdx hS.fixed
  have h4 : g 4 = curOf m := Fixed.rsi hS.fixed
  have h19 : g 19 = pathOf m + BitVec.ofNat 64 (16 * (g 18).toNat) := hS.p.2
  have hcm : Mapped st.data.dmem (g 4) 16 := by
    rw [h4]; exact hV0.sep.map (curOf m, 16) (List.mem_append_left _ (by simp [ownP]))
  have hpm : Mapped st.data.dmem (g 19) 16 := by
    rw [h19]
    have := hV0.sep.map (pathOf m, 256) (List.mem_append_right _ (by simp [roP]))
    exact this.shift (o := 16 * (g 18).toNat) (n' := 16) (by omega)
  have hcnd : cnd.eval (cS.envAt k g st.data) = !((eOf m).testBit (g 18).toNat) := by
    rw [cnd_eval (by rw [vars_envAt]; exact hz)]
    simp only [vars_envAt, h3]
    rfl
  have ldA : ∀ o, o + 8 ≤ 16 → (cS.envAt k g st.data).load 1 o 8 =
      word st.data.dmem (curOf m + BitVec.ofNat 64 o) := fun o ho =>
    (V.ev_loadN (k := k) (c := cS.toCut) (r := 1) (b := g 4) (n := 16) rfl hcm ho).trans (by rw [h4]; rfl)
  have ldB : ∀ o, o + 8 ≤ 16 → (cS.envAt k g st.data).load 3 o 8 =
      word m.dmem (pathOf m + BitVec.ofNat 64 (16 * (g 18).toNat + o)) := fun o ho => by
    refine (V.ev_loadN (k := k) (c := cS.toCut) (r := 3) (b := g 19) (n := 16) rfl hpm ho).trans ?_
    rw [h19, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hn := hpre.sep.nw (pathOf m, 256) (List.mem_append_right _ (by simp [roP]))
    exact (hV0.ro (pathOf m, 256) (by simp [roP])).word hn (o := 16 * (g 18).toNat + o) (by dsimp only; omega)
  leaf_bytes hS hm [f1 := (0, 48, 8), f2 := (0, 56, 8), f3 := (0, 64, 8), f4 := (0, 72, 8)]
  rw [show g 17 = b0 m from Fixed.frame hS.fixed] at f1 f2 f3 f4
  rw [show (32 : Nat) = 8 + (8 + (8 + 8)) from rfl, bytesOf_append, bytesOf_append, bytesOf_append]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, f1, f2, f3, f4]
  simp only [Sym.eval]
  simp only [← cnd.eq_1, hcnd]
  simp only [ldA 0 (by omega), ldA 8 (by omega), ldB 0 (by omega), ldB 8 (by omega), kids, dgB, sibOf, dgAt,
    BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_zero]
  by_cases hb : (eOf m).testBit (g 18).toNat <;> simp [hb]

end

end

end X86.Auto.Pfx
