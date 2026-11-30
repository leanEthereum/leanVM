module

public import X86.Pilot.LayoutBuildSplitOuter

/-!
# `cpu::layout::build`: the split's inner environment

`w130`'s regions at column `c`: the frame, column `c`'s placement (its `n_vars` word), the layout's first 160 bytes,
the windows' entry `c` (`E130`, `e130_wf`); a header's bytes as at the entry (`hdrByte`); the loads (`e130_nv`,
`e130_tau`).
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit

@[expose] public section

section
variable [AllocModel]

/-- A header's byte, as at the entry. -/
theorem hdrByte {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {d : DataMem}
    (hkp : Keep D m d) {b : BitVec 64 × Nat} (hb : b ∈ hdrs m) {j : Nat} (hj : j < b.2) :
    d.get? (b.1 + BitVec.ofNat 64 j) = m.dmem.get? (b.1 + BitVec.ofNat 64 j) := by
  have lm := h.hMap b hb
  have ln := h.hNw b hb
  have lw := h.hW b hb
  have lg := h.hG b hb
  refine hkp.fr _ fun hx => ?_
  rcases hx with hx | hx | hx
  · exact not_inRange_of_apart (lw.mono (Nat.le_refl _) (Nat.le_add_right _ _)) ln (h.wNw.mono (by omega)) hj hx
  · exact not_inRange_of_apart lg ln base_nw hj hx
  · have := lm j hj
    rw [hx] at this
    exact absurd this (by decide)

/-- Column `c`'s placement word, as at the entry. -/
theorem nvWord {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {d : DataMem}
    (hkp : Keep D m d) {c : Nat} (hc : c < ncol m) :
    word d (plP m + BitVec.ofNat 64 (16 * c)) = BitVec.ofNat 64 (nv m c) := by
  rw [show BitVec.ofNat 64 (nv m c) = word m.dmem (plP m + BitVec.ofNat 64 (16 * c)) by
    unfold nv; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]]
  exact word_congr fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hdrByte h hkp (b := (plP m, 16 * ncol m)) (by simp [hdrs]) (by simp only; omega)

/-- `w130`'s environment at column `c`. -/
def E130 (m d : MachineData) (Wp : BitVec 64) (c : Nat) (ret : BitVec 64) : Env :=
  Env.ofMachine d [(B0 m, 760), (plP m + BitVec.ofNat 64 (16 * c), 8), (layP m, 160),
    (Wp + BitVec.ofNat 64 (16 * c), 16)] (fun _ => 0) ret

variable [XHost]

theorem e130_wf {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {G Q Wp : BitVec 64}
    {d : MachineData} (kk : MK D m G Q (bs3 m G Q Wp) d) {c : Nat} (hc : c < ncol m) (ret : BitVec 64) :
    (E130 m d Wp c ret).WF := by
  have hN := nums h
  have hk := kk.cf.kept
  obtain ⟨b0m, b0n, -⟩ := reg0 h
  obtain ⟨wm, wn, wa, wnw, wO⟩ := wpReg h kk hc
  obtain ⟨-, -, -, -, -, wnone⟩ := wO.2 (by have := nc158 h; omega)
  have pm : Mapped m.dmem (plP m) (16 * ncol m) := h.hMap (plP m, 16 * ncol m) (by simp [hdrs])
  have pn : NoWrap (plP m) (16 * ncol m) := h.hNw (plP m, 16 * ncol m) (by simp [hdrs])
  have pw : Apart (plP m) (16 * ncol m) (W D m) (wN D + 8) := h.hW (plP m, 16 * ncol m) (by simp [hdrs])
  have lm : Mapped m.dmem (layP m) 208 := h.hMap (layP m, 208) (by simp [hdrs])
  have ln : NoWrap (layP m) 208 := h.hNw (layP m, 208) (by simp [hdrs])
  have lw : Apart (layP m) 208 (W D m) (wN D + 8) := h.hW (layP m, 208) (by simp [hdrs])
  have lp : Apart (layP m) 208 (plP m) (16 * ncol m) := by
    have := h.hAp
    simp only [hdrs, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      List.Pairwise.nil, and_true] at this
    exact this.2.2.2.1
  have wpA := fApart wnone wnw pm (by have := nc158 h; omega) (by have := nc158 h; omega)
  have wlA := fApart wnone wnw lm (by have := nc158 h; omega) (by decide)
  have r0 := hN.r0
  have big := hN.big
  have hw := hN.w
  have hb := hN.b0
  have pn' := pn
  have ln' := ln
  have wnw' := wnw
  unfold NoWrap at pn' ln' wnw'
  unfold Apart at pw lw lp wpA wlA
  rw [hw] at pw lw
  have ep : (plP m + BitVec.ofNat 64 (16 * c)).toNat = (plP m).toNat + 16 * c := toNat_add_ofNat _ _ (by omega)
  have ew : (Wp + BitVec.ofNat 64 (16 * c)).toNat = Wp.toNat + 16 * c := toNat_add_ofNat _ _ (by omega)
  obtain ⟨pm', pn''⟩ := part_ok pm pn hk (b := plP m + BitVec.ofNat 64 (16 * c)) (n := 8) (by omega) (by omega)
  have kp : Mapped d.dmem (plP m + BitVec.ofNat 64 (16 * c)) 8 := fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hdrByte h kk.kp (b := (plP m, 16 * ncol m)) (by simp [hdrs])
      (by simp only; omega)]
    exact pm _ (by omega)
  have lmd : Mapped d.dmem (layP m) 160 := fun i hi => by
    rw [hdrByte h kk.kp (b := (layP m, 208)) (by simp [hdrs]) (by simp only; omega)]
    exact lm i (by omega)
  refine Env.wf_of ⟨⟨b0m.of_kept hk, b0n⟩, ⟨kp, pn''⟩, ⟨lmd, ln.mono (by decide : 160 ≤ 208)⟩, ⟨wm, wn⟩, trivial⟩ ?_
  simp only [E130, Env.ofMachine_regions, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
  refine ⟨⟨?_, ?_, wa⟩, ⟨?_, ?_⟩, ?_⟩ <;> unfold Apart
  · rw [hb, ep]; omega
  · rw [hb]; omega
  · rw [ep]; omega
  · rw [ep, ew]; omega
  · rw [ew]; omega

/-- The loads: column `c`'s `n_vars`, `taus[KECCAK]`. -/
theorem e130_loads {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {G Q Wp : BitVec 64}
    {d : MachineData} (kk : MK D m G Q (bs3 m G Q Wp) d) {c : Nat} (hc : c < ncol m) (ret : BitVec 64) :
    (E130 m d Wp c ret).load 1 0 8 = BitVec.ofNat 64 (nv m c) ∧
      (E130 m d Wp c ret).load 2 152 8 = BitVec.ofNat 64 (tau m 5) := by
  have hwf := e130_wf h kk hc ret
  have m1 := hwf.mapped 1 _ 8 rfl
  have m2 := hwf.mapped 2 _ 160 rfl
  refine ⟨?_, ?_⟩
  · unfold E130
    rw [load_eq (r := 1) rfl m1 (by decide), BitVec.add_zero]
    exact nvWord h kk.kp hc
  · unfold E130
    rw [load_eq (r := 2) rfl m2 (by decide)]
    rw [show BitVec.ofNat 64 (tau m 5) = lw m 152 by unfold tau; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]]
    exact word_congr fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hdrByte h kk.kp (b := (layP m, 208)) (by simp [hdrs]) (by simp only; omega)

end

end

end X86.Pilot.LayoutBuild
