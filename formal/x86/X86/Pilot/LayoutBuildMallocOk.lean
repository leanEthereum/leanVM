module

public import X86.Pilot.LayoutBuildEntry

/-!
# `cpu::layout::build`: `MallocOk` proved

The entry walk `wE` and, past `malloc`, `wM`, to block 6 (`At6`).
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.LayoutBuildWalks
open X86.Code.F.Layout_build (code jumps)

@[expose] public section

section
variable [AllocModel]

/-- The entry's environment: the stack, the execution, the program. -/
def E0 (m : MachineData) (ret : BitVec 64) : Env :=
  Env.ofMachine m [(B0 m, 760), (execP m, 248), (progP m, 24)] (fun _ => 0) ret

/-- The headers the entry reads, and the environment's well-formedness. -/
theorem hdrOk {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) (ret : BitVec 64) :
    Mapped m.dmem (execP m) 248 ∧ Mapped m.dmem (progP m) 24 ∧ (E0 m ret).WF := by
  have hN := nums h
  obtain ⟨b0m, b0n, -⟩ := reg0 h
  have em : Mapped m.dmem (execP m) 248 := h.hMap (execP m, 248) (by simp [hdrs])
  have pm : Mapped m.dmem (progP m) 24 := h.hMap (progP m, 24) (by simp [hdrs])
  have en : NoWrap (execP m) 248 := h.hNw (execP m, 248) (by simp [hdrs])
  have pn : NoWrap (progP m) 24 := h.hNw (progP m, 24) (by simp [hdrs])
  have ew : Apart (execP m) 248 (W D m) (wN D + 8) := h.hW (execP m, 248) (by simp [hdrs])
  have pw : Apart (progP m) 24 (W D m) (wN D + 8) := h.hW (progP m, 24) (by simp [hdrs])
  have hAp := h.hAp
  rw [hdrs, List.pairwise_cons, List.pairwise_cons] at hAp
  have ape : Apart (progP m) 24 (execP m) 248 := hAp.2.1 (execP m, 248) (by simp)
  have r0 := hN.r0
  have big := hN.big
  have hw := hN.w
  have hb := hN.b0
  unfold Apart at ew pw
  rw [hw] at ew pw
  have a0e : Apart (B0 m) 760 (execP m) 248 := by
    unfold Apart
    rw [hb]
    omega_only [ew, r0, big]
  have a0p : Apart (B0 m) 760 (progP m) 24 := by
    unfold Apart
    rw [hb]
    omega_only [pw, r0, big]
  refine ⟨em, pm, Env.wf_of ⟨⟨b0m, b0n⟩, ⟨em, en⟩, ⟨pm, pn⟩, trivial⟩ ?_⟩
  refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_singleton _ _⟩⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact a0e
    · exact a0p
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact Or.symm ape

/-- The walk's writes: within the frame. -/
theorem keepOf {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {d : DataMem}
    (hf : SameOutside m.dmem d (InRange (B0 m) 752)) : Keep D m d := by
  have hN := nums h
  obtain ⟨-, b0n, b0g⟩ := reg0 h
  have r0 := hN.r0
  have big := hN.big
  have top := hN.top
  have hw := hN.w
  have hb := hN.b0
  have wnw := h.wNw
  have g0 : Apart base size (B0 m) 752 := Apart.mono (Or.symm b0g) (Nat.le_refl _) (by decide)
  refine ⟨hf.mono fun q hq => .inl ?_, fun q _ => live_eq hf (fun i hi hx =>
    not_inRange_of_apart g0 base_nw (b0n.mono (by decide)) hi hx) q⟩
  have hq' := (inRange_iff (b0n.mono (by decide))).mp hq
  rw [hb] at hq'
  refine (inRange_iff (wnw.mono (by omega))).mpr ?_
  rw [hw]
  have h1 := hq'.1
  have h2 := hq'.2
  omega_only [h1, h2, r0, big]

end

section
variable [XHost]

/-- `g_powers`' count in the entry's environment. -/
theorem gS_E {m : MachineData} {ret : BitVec 64} (em : Mapped m.dmem (execP m) 248)
    (pm : Mapped m.dmem (progP m) 24) : gS.eval (E0 m ret) = BitVec.ofNat 64 (gpn m) :=
  gS_eval (load_eq (r := 1) rfl em (by decide)) (load_eq (r := 2) rfl pm (by decide))
    (load_eq (r := 1) rfl em (by decide))

end

end

end X86.Pilot.LayoutBuild
