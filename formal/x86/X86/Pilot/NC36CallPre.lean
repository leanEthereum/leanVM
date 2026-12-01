module

public import X86.Pilot.NC36Kit

/-!
# The claim blocks task: `eq_part`'s precondition

`envH` is the head walk's environment (the frame, `claims[i]`, `lane_vars`, the `StackClaim`); `preCall` gives
`eq_part`'s precondition at the call from the registers `w18` sets: the result's slot at 8 in the frame, the claim's
point (its slice from coordinate 6 a read-only input), its length and offset, `6..lane_vars`.
-/

namespace X86.Pilot.NC36Model

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.EqTableSerial (El eqT TblAt ofNatTo)

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- The head walk's environment. -/
theorem envH {m : MachineData} (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem) {i : Nat}
    (h1 : sOf m ≤ i) (h2 : i < eOf m) (ret : BitVec 64) :
    (Env.ofMachine d [(R 80 m, 88), (cP m + BitVec.ofNat 64 (8 * i), 8), (lvP m, 8), (clm m i, 32)]
      (fun _ => 0) ret).WF := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  obtain ⟨hFm, hFn⟩ := frame_ok hpre hk
  have cn := hpre.cA.nw
  unfold NoWrap at cn
  have ea : (cP m + BitVec.ofNat 64 (8 * i)).toNat = (cP m).toNat + 8 * i :=
    toNat_add_ofNat _ _ (by omega_only [cn, h2])
  have hcs := hpre.cs i h1 h2
  have a1 := hpre.cA.w
  have a2 := hpre.lvR.w
  have a3 := hcs.w
  have a4 := hpre.cl_lv
  have a5 := hpre.cs_c i h1 h2
  have a6 := hpre.cs_lv i h1 h2
  unfold Apart at a1 a2 a3 a4 a5 a6
  rw [g1] at a1 a2 a3
  env_with [⟨hFm, hFn⟩,
    ⟨(hpre.cA.map.shift (by omega)).of_kept hk, NoWrap.shift hpre.cA.nw (by omega) (by decide)⟩,
    ⟨hpre.lvR.map.of_kept hk, hpre.lvR.nw⟩, ⟨hcs.map.of_kept hk, hcs.nw⟩]
    [g0, g2, g3, ea, a1, a2, a3, a4, a5, a6, h2]

/-- **`eq_part`'s precondition** at the call. -/
theorem preCall {m : MachineData} (hpre : Pre m) {i : Nat} (h1 : sOf m ≤ i) (h2 : i < eOf m) {d1 : MachineData}
    (hkm : Kept m.dmem d1.dmem) (hfr : SameOutside m.dmem d1.dmem (XT m i)) (hdf : d1.df = m.df)
    (hsp : rspOf d1 = R 80 m) (hdi : reg d1 .rdi = R 80 m + BitVec.ofNat 64 8) (hsi : reg d1 .rsi = ptP m i)
    (hdx : reg d1 .rdx = word m.dmem (clm m i + BitVec.ofNat 64 16))
    (h8 : reg d1 .r8 = BitVec.ofNat 64 6) (h9 : reg d1 .r9 = word m.dmem (lvP m)) : BasisEq.Pre d1 := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have hs6 : BasisEq.sOf d1 = 6 := by unfold BasisEq.sOf; rw [h8]; rfl
  have he : BasisEq.eOf d1 = lv m := by unfold BasisEq.eOf; rw [h9]; rfl
  have hn : BasisEq.nOf d1 = plen m i := by unfold BasisEq.nOf; rw [hdx]; rfl
  have er : BasisEq.rS d1 = ptP m i + BitVec.ofNat 64 96 := by
    simp only [BasisEq.rS, BasisEq.pP, hsi, hs6]
  have ek : BasisEq.kOf d1 = kq m i := by simp only [BasisEq.kOf, BasisEq.midOf, hn, hs6, he, kq]
  have eW : (W 408 d1).toNat = (rspOf m).toNat - (stack + 488) := by
    unfold W
    rw [hsp, toNat_below (by omega_only [g0, g2]), g2]
    omega_only [g0]
  have eO : (R 80 m + BitVec.ofNat 64 8).toNat = (rspOf m).toNat - 72 := by
    rw [toNat_add_ofNat _ _ (by omega_only [g0, g2, g3]), g2]
    omega_only [g0]
  have wG := hpre.stk.wG
  unfold Apart at wG
  rw [g1] at wG
  have eo : BasisEq.outOf d1 = R 80 m + BitVec.ofNat 64 8 := hdi
  have tw := hpre.t.w
  unfold Apart at tw
  rw [g1] at tw
  have hT : ∀ o, o + 8 ≤ 16 → word d1.dmem (FieldMul.tableAddr + BitVec.ofNat 64 o) =
      word m.dmem (FieldMul.tableAddr + BitVec.ofNat 64 o) := fun o ho =>
    ro_word hpre (Nat.le_of_lt h2) hfr hpre.t ho
  obtain ⟨wM, wN⟩ := win_part hpre hkm (b := W 408 d1) (n := stack + 408 + 8) (by omega_only [eW, g0])
    (by omega_only [eW, g0])
  obtain ⟨oM, oN⟩ := win_part hpre hkm (b := R 80 m + BitVec.ofNat 64 8) (n := 24) (by omega_only [eO, g0])
    (by omega_only [eO, g0])
  refine ⟨⟨by rw [hsp, g2]; omega_only [g0], wM, wN, by unfold Apart; rw [eW]; omega_only [wG, g0],
      hdf.trans hpre.stk.df⟩, by rw [hsp, g2]; have := hpre.al; omega_only [this, g0],
    by rw [hs6, he]; exact hpre.l6, by rw [he]; exact hpre.l63, by rw [he, hs6]; have := hpre.l63; omega_only [this],
    fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun _ => hpre.e8, by rw [eo]; exact oM, by rw [eo]; exact oN,
    by rw [eo]; unfold Apart; rw [eO, eW]; omega_only [g0], by rw [eo]; unfold Apart; rw [eO]; omega_only [wG, g0],
    hpre.t.map.of_kept hkm, hpre.t.nw, hpre.tAl, ?_, (hT 8 (by decide)).trans hpre.t1,
    by unfold Apart; rw [eW]; omega_only [tw, g0], hpre.t.g⟩
  · rw [hs6, hn] at h
    rw [er, ek]
    exact (hpre.pt i h1 h2 h).map.of_kept hkm
  · rw [hs6, hn] at h
    rw [er, ek]
    exact (hpre.pt i h1 h2 h).nw
  · rw [hs6, hn] at h
    rw [er, ek]
    have a := (hpre.pt i h1 h2 h).w
    unfold Apart at a ⊢
    rw [eW]
    rw [g1] at a
    omega_only [a, g0]
  · rw [hs6, hn] at h
    rw [er, ek]
    exact (hpre.pt i h1 h2 h).g
  · have h := hT 0 (by decide)
    rw [BitVec.add_zero] at h
    exact h.trans hpre.t0

end

end

end X86.Pilot.NC36Model
