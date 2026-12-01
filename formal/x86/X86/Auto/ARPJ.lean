module

public import X86.Auto.ARPLoop
public import X86.Auto.HintsVMov

/-!
# `add_round_poly`: bytes the calls may change, as outer ranges

A byte of the erased set or not data memory at the entry, outside the window, the registry and the coefficients, is
not data memory now or in the outer ranges `J` (`inJ_of_frame` over the cut's footprint).
-/

namespace X86.Auto.ARP

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Pilot.PushKit
  X86.Pilot.ProverTr X86.Auto.V X86.Code.F.Add_round_poly_7884dce4
open X86.Pilot.RoundPoly (selfOf xsP nOf vOf lenM capM ptrM blkM eqOf t0 Tr doneL fixOf geo)

@[expose] public section

section
variable [XHost] [AllocModel] {k : Nat} {m : MachineData}

/-- A byte of region 0's dirty bytes (the frame below the return slot) is in the window. -/
theorem inLimWin (hcl : RoundPoly.Pre m) {J : List (BitVec 64 × Nat)} {A : Cut2H}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k (E0 m) 48 (OA m ++ J) A P g st) (hr : A.rs[0]? = some (17, 56)) {a : BitVec 64}
    (h : InLim (A.envAt k g st.data) [(0, 0, 48)] a) : InRange (W 648 m) (stack + 656) a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  obtain rfl := List.mem_singleton.mp hq
  have hb' : (A.regions g)[0]? = some (b, sz) := hb
  rw [Cut.regions_get, hr] at hb'
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  have e := Fixed.frame hA.fixed
  obtain ⟨hW, h0, w0, -⟩ := geo hcl
  have hF : (rspOf m - BitVec.ofNat 64 48).toNat = (rspOf m).toNat - 48 := toNat_below (by omega_only [h0])
  have e' : (g 17).toNat = (rspOf m).toNat - 48 := by
    rw [show g 17 = rspOf m - BitVec.ofNat 64 48 from e, hF]
  rw [inRange_iff (by omega_only [w0])]
  dsimp only at h1 h2
  omega_only [h1, h2, e', hW, h0]

/-- **A byte the calls may change is not data memory or in `J`**: the erased set or not data memory at the entry,
outside the window (which holds the frame), the registry and the coefficients. -/
theorem jOr (hcl : RoundPoly.Pre m) {J : List (BitVec 64 × Nat)} {A : Cut2H}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k (E0 m) 48 (OA m ++ J) A P g st) (hr : A.rs[0]? = some (17, 56)) (hd : A.dirty = [(0, 0, 48)])
    (hH : A.H k g st.data = [(xsP m, 16 * nOf m)]) {a : BitVec 64} (he : XB m a ∨ m.dmem.get? a = none)
    (hW : ¬InRange (W 648 m) (stack + 656) a) (hG : ¬InRange base size a) (hX : ¬InRange (xsP m) (16 * nOf m) a) :
    st.data.dmem.get? a = none ∨ InOuter J a := by
  by_cases h : (st.data.dmem.get? a).isSome
  · refine .inr (inJ_of_frame (X := XB m) (R := fun a => InLim (A.envAt k g st.data) A.dirty a ∨
      InOuter (A.H k g st.data) a) (O := OA m) (hA.frame.mono fun a h => ?_) he h ?_ ?_)
    · rcases h with h | h | h
      · exact .inl (.inl h)
      · exact .inr h
      · exact .inl (.inr h)
    · rintro (h | ⟨o, ho, h⟩)
      · rw [hd] at h
        exact hW (inLimWin hcl hA hr h)
      · rw [hH, List.mem_singleton] at ho
        subst ho
        exact hX h
    · rintro ⟨o, ho, h⟩
      simp only [OA, allocO, winBase_eq, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      · apply hW
        obtain ⟨hW', h0, w0, -⟩ := geo hcl
        rw [inRange_iff (by omega_only [w0])] at h ⊢
        omega_only [h]
      · exact hG h
  · exact .inl (by simpa using h)

end

end

end X86.Auto.ARP
