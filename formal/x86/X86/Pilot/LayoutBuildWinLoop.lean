module

public import X86.Pilot.LayoutBuildWinEntry

/-!
# `cpu::layout::build`: the windows' fill loop

`w106` from `At106 i`: entry `i` set to `(8, 0)`, to `At106 (i + 1)` or, past the last entry, to the split's outer
head at `MAX_STACKED_LOG` (the column count at 24, the trace at 208). `winOk`: `winEntry` and the loop.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit X86.Pilot.LayoutBuildGenWalks
open X86.Cfg
open X86.Code.F.Layout_build_449cb0cf (code jumps)

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- The windows' entry `c`: data memory, not wrapping, apart from the frame's region; the vector's facts. -/
theorem wpReg {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {G Q Wp : BitVec 64}
    {d : MachineData} (kk : MK D m G Q (bs3 m G Q Wp) d) {c : Nat} (hc : c < ncol m) :
    Mapped d.dmem (Wp + BitVec.ofNat 64 (16 * c)) 16 ∧ NoWrap (Wp + BitVec.ofNat 64 (16 * c)) 16 ∧
      Apart (B0 m) 760 (Wp + BitVec.ofNat 64 (16 * c)) 16 ∧ NoWrap Wp (16 * ncol m) ∧
      Own m d.dmem Wp (16 * ncol m) := by
  have nc := nc158 h
  obtain ⟨b0m, b0n, -⟩ := reg0 h
  have wO : Own m d.dmem Wp (16 * ncol m) := kk.own (Wp, 16 * ncol m) (by simp [bs3])
  obtain ⟨-, -, wm, wnw, -, wnone⟩ := wO.2 (by omega)
  have hA := fApart wnone wnw b0m (by omega) (by decide)
  have wnw' := wnw
  unfold NoWrap at wnw'
  have e : (Wp + BitVec.ofNat 64 (16 * c)).toNat = Wp.toNat + 16 * c := toNat_add_ofNat _ _ (by omega)
  obtain ⟨pm, pn⟩ := part_ok wm wnw (fun _ h => h) (b := Wp + BitVec.ofNat 64 (16 * c)) (n := 16) (by omega)
    (by omega)
  refine ⟨pm, pn, ?_, wnw, wO⟩
  unfold Apart at hA ⊢
  rw [e]
  omega

omit [AllocModel] [XHostV] in
theorem addL (W : BitVec 64) (a b : Nat) : BitVec.ofNat 64 a + (W + BitVec.ofNat 64 b) = W + BitVec.ofNat 64 (b + a) :=
  by rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- The buffers `G` and `Q` apart from the windows'. -/
theorem wpGQ {D : Nat} {m : MachineData} {G Q Wp : BitVec 64} {d : MachineData}
    (kk : MK D m G Q (bs3 m G Q Wp) d) :
    (16 * ncol m ≠ 0 → 8 * gpn m ≠ 0 → Apart Wp (16 * ncol m) G (8 * gpn m)) ∧
      (16 * ncol m ≠ 0 → 8 * qn m ≠ 0 → Apart Wp (16 * ncol m) Q (8 * qn m)) := by
  have dj := kk.dj
  simp only [Disj, bs3, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.Pairwise.nil, and_true] at dj
  exact ⟨fun a b => (dj.1.2 b a).symm, fun a b => (dj.2.1 b a).symm⟩

end

end

end X86.Pilot.LayoutBuild
