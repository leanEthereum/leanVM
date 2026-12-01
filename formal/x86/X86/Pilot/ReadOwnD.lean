module

public import X86.Pilot.ReadOwnC

/-!
# `Mem::read` under `AtO`: the edge to the store when the reads have room

`leafA1`: the walk from `cA` with the cell not written and the vector not full reaches `cG` (`AtO.nextS`); `FG` with
`dA` the memory back from `at`.
-/

namespace X86.Pilot.ReadOwn

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Code.F.Read_e7b57311

@[expose] public section

variable [AllocModel] [XHostV] {k : Nat}

/-- The loads from `cA`'s regions. -/
theorem loadsA {m : MachineData} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtO k (m0' m) 48 (allocO (m0' m) 48 328) cA P g st) :
    (cA.envAt k g st.data).load 1 120 8 = word st.data.dmem (RV m + BitVec.ofNat 64 16) ∧
      (cA.envAt k g st.data).load 1 104 8 = word st.data.dmem (RV m) ∧
      (cA.envAt k g st.data).load 2 0 8 = word st.data.dmem (g 18) ∧
      (cA.envAt k g st.data).load 2 8 8 = word st.data.dmem (g 18 + BitVec.ofNat 64 8) ∧
      (cA.envAt k g st.data).load 2 20 1 = wordN st.data.dmem (g 18 + BitVec.ofNat 64 20) 1 := by
  have ca := ca_of hA
  have hR1 : (cA.regions g)[1]? = some (MOf m, 144) := by rw [ca.regs]; rfl
  have hR2 : (cA.regions g)[2]? = some (g 18, 21) := by rw [ca.regs]; rfl
  have hMm : Mapped st.data.dmem (MOf m) 144 := fun i hi => hA.wf.mapped 1 _ _ hR1 i hi
  refine ⟨?_, load_eq hR1 hMm (by decide), ?_, load_eq hR2 ca.cM (by decide), load_eqN hR2 ca.cM (by decide)⟩
  · refine (load_eq (off := 120) hR1 hMm (by decide)).trans ?_
    unfold RV
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  · refine (load_eq (off := 0) hR2 ca.cM (by decide)).trans ?_
    rw [BitVec.add_zero]

/-- **The direct edge**: the cell not written, the reads with room, at `cG`. -/
theorem leafA1 {m : MachineData} (hpre : Pre m) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : AtO k (m0' m) 48 (allocO (m0' m) 48 328) cA (FA m) g st)
    (hm : Match (cA.envAt k g st.data) wA.S1 st'.data) (hpc : st'.pc = Host.addrOf (k + cG.i))
    (hne : (cA.envAt k g st.data).load 1 120 8 ≠ (cA.envAt k g st.data).load 1 104 8)
    (hst : (cA.envAt k g st.data).load 2 20 1 ≠ BitVec.ofNat 64 2) :
    AtO k (m0' m) 48 (allocO (m0' m) 48 328) cG (FG m) (At2.g' [] cA cG wA.S1 (cA.envAt k g st.data)) st' := by
  have ca := ca_of hA
  obtain ⟨J, -, hA2⟩ := hA.at2
  obtain ⟨hhd, hel⟩ := keepRd hpre hA hm wwA.1 fitA.1 (by simp)
  have hinf := infA1
  simp only [infOk, Bool.and_eq_true, beq_iff_eq] at hinf
  obtain ⟨⟨⟨i18, i20⟩, i24⟩, i25⟩ := hinf
  obtain ⟨l120, l104, l0, l8, l20⟩ := loadsA hA
  obtain ⟨hw0, -, hl0⟩ := hdr_eq hA.p.hd
  obtain ⟨hw0', hp0', hl0'⟩ := hdr_eq hhd
  have hle := hpre.rv.le
  have hlt : lenAt m.dmem (RV m) < capAt m.dmem (RV m) := by
    have : lenAt m.dmem (RV m) ≠ capAt m.dmem (RV m) := fun h => hne (by
      rw [l120, l104, hl0, hw0]
      unfold lenAt capAt at h
      exact BitVec.eq_of_toNat_eq h)
    omega
  have hc : capAt m.dmem (RV m) ≠ 0 := by omega
  obtain ⟨p00, -, pmap, pnw, pG, -⟩ := hpre.rv.own hc
  have hblk : blkAt m.dmem (RV m) 4 = capAt m.dmem (RV m) * 4 := by unfold blkAt; simp [hc]
  have hcap' : capAt st'.data.dmem (RV m) = capAt m.dmem (RV m) := by unfold capAt; rw [hw0']
  have hlen' : lenAt st'.data.dmem (RV m) = lenAt m.dmem (RV m) := by unfold lenAt; rw [hl0']
  have hlv : live st'.data.dmem (ptrAt m.dmem (RV m)) = some (capAt m.dmem (RV m) * 4) :=
    (live_leaf hA2 (List.mem_append_left _ (reg_memO _ _ _)) hm wwA.1 fitA.1 _).trans (hA.p.lv hc)
  have g18 : At2.g' [] cA cG wA.S1 (cA.envAt k g st.data) 18 = g 18 := by
    show (sv _ 18).eval _ = _
    rw [i18]
    rfl
  refine AtO.nextS hA hm hpc okA1 (fresh2_none (Nat.le_refl _)) (fun r hr _ _ hb => (none_from hr hb).elim)
    (fun q hq => (by cases hq)) ⟨st.data.dmem, hA.p.af, by rw [g18]; exact hA.p.cell, ?_, ?_, ?_, ?_, ?_⟩
  · rw [g18]
    show (sv _ 24).eval _ = _
    rw [i24]
    exact l0
  · rw [g18]
    show (sv _ 25).eval _ = _
    rw [i25]
    exact l8
  · rw [g18, ← l20]
    exact hst
  · rw [g18]
    have h := Store.match_wordN hm hA.wf (r := 2) (o := 20) (w := 1) (b := g 18) (sz' := 21)
      (by rw [memA.2.2.1]; rfl) (by show (cA.regions g)[2]? = _; rw [ca.regs]; rfl) (by decide) (by decide)
    rw [h, memA.1]
    rfl
  · refine ⟨hlen', ?_, by rw [hcap']; exact hlt, by rw [hcap']; exact hpre.rv.capOk, by rw [hp0']; exact p00,
      by rw [hp0', hcap']; exact hlv, ?_, by rw [hp0', hcap']; exact pnw, by rw [hp0', hcap']; exact pG,
      fun j hj => ?_, fun q hq => ?_⟩
    · show (sv _ 20).eval _ = _
      rw [i20]
      show (cA.envAt k g st.data).load 1 120 8 = _
      rw [l120, hl0]
      unfold lenAt
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · rw [hp0', hcap']
      intro i hi
      rw [hel i (by rw [hblk]; exact hi)]
      exact pmap i hi
    · rw [hp0']
      unfold u32At
      exact wordN_congr fun i hi => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hel _ (by rw [hblk]; omega)
    · rw [hp0', hcap'] at hq
      refine ⟨blk_X hc hq, ?_⟩
      have h := blk_notRegs hpre hc (hA.p.bc hc) ca.cN q hq
      unfold rgs at h ⊢
      rw [g18]
      exact h

end

end X86.Pilot.ReadOwn
