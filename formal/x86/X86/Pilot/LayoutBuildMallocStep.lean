module

public import X86.Pilot.LayoutBuildEntry

/-!
# `cpu::layout::build`: `MallocOk`, the step

`afterM`: from `malloc`'s return (`afterMalloc`) by `wM` to block 6; `mallocOk`: the entry walk `wE`, its three
leaves (the count's trap, a zero count, `malloc`).
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.LayoutBuildWalks
open X86.Code.F.Layout_build_449cb0cf (code jumps)

@[expose] public section

theorem keepR' [Labels] {E : Env} {S : SState} {d : MachineData} (hm : Match E S d) {qs : List Reg64}
    (h : keeps S qs = true) {q : Reg64} (hq : q ∈ qs) : d.regs.get64 q = E.regs q :=
  hm.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp h q hq))

section
variable [AllocModel] [XHostV]

omit [XHostV] in
theorem fB {D : Nat} {m : MachineData} (hN : Nums D m) : B0 m + BitVec.ofNat 64 8 = F m :=
  (f_off hN 0 (by decide)).symm.trans (BitVec.add_zero _)

omit [AllocModel] [XHostV] in
/-- The frame's words lie in region 0, 8 bytes up at least. -/
theorem wsx_off {m : MachineData} : ∀ p ∈ wsx m, 16 ≤ p.1 ∧ p.1 ≤ 744 := by
  intro p hp
  simp only [wsx, ws, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl) <;> simp

omit [XHostV] in
/-- A frame word's byte: data memory at the entry, off the registry and `malloc`'s window. -/
theorem frameByte {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {o i : Nat}
    (ho : 16 ≤ o ∧ o ≤ 744) (hi : i < 8) :
    (m.dmem.get? (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 i)).isSome ∧
      ¬InRange base size (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∧
      ¬InRange (MallocKit.W 752 m) stack (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  have hN := nums h
  obtain ⟨b0m, b0n, b0g⟩ := reg0 h
  have e : F m + BitVec.ofNat 64 o + BitVec.ofNat 64 i = B0 m + BitVec.ofNat 64 (o + i + 8) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, f_off hN (o + i) (by omega)]
  have hj : o + i + 8 < 760 := by omega
  rw [e]
  refine ⟨b0m _ hj, not_inRange_of_apart b0g b0n base_nw hj, fun hx => ?_⟩
  have r0 := hN.r0
  have big := hN.big
  have top := hN.top
  have hb := hN.b0
  have wt : (MallocKit.W 752 m).toNat = (rspOf m).toNat - (stack + 752) := by
    unfold MallocKit.W
    exact toNat_below (by omega_only [r0, big])
  have nw : (MallocKit.W 752 m).toNat + stack ≤ 2 ^ 64 := by rw [wt]; omega_only [r0, big, top]
  have hx' := (inRange_iff nw).mp hx
  rw [wt, toNat_add_ofNat _ _ (by rw [hb]; omega_only [r0, big, top, hj]), hb] at hx'
  have h2 := hx'.2
  omega_only [h2, r0, big]

end

end

end X86.Pilot.LayoutBuild
