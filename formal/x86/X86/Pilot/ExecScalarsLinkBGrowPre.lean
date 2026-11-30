module

public import X86.Pilot.ExecScalarsLinkB1Inv
public import X86.Pilot.GrowNNOne

/-!
# `cpu::execute::execute_scalars`: `grow_one` on the chains or the edges, its precondition

`grow_pre`: `GrowPPre` (a call from the loop on the `Mem`'s `chains` or `edges`, full, its capacity a `u32`) gives
`GrowOne.PreNN 4 8`, the proved contract's precondition: `grow_one`'s window inside the loop's callee window
(`winG`, `win_part`), the vector's header within the `Mem`'s, its block one of the `Mem`'s.
-/

namespace X86.Pilot.ExecScalarsLink

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsCongr
open X86.Pilot.ExecScalarsRead X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsMemSpec

@[expose] public section

variable [AllocModel] {m : MachineData}

/-- `grow_one`'s window as numbers. -/
theorem growW_nat (hs : Stk (cStk - 8) m) : (GrowOne.W m).toNat = (rspOf m).toNat - (stack + 216) := by
  have hcs : cStk = 4096 := rfl
  have hsp := hs.sp
  exact toNat_below (by omega_only [hsp, hcs])

/-- A part of the loop's callee window: data memory, not wrapping, apart from the registry. -/
theorem win_part (hs : Stk (cStk - 8) m) {b : BitVec 64} {n : Nat} (h1 : (W (cStk - 8) m).toNat ≤ b.toNat)
    (h2 : b.toNat + n ≤ (W (cStk - 8) m).toNat + (stack + cStk)) :
    Mapped m.dmem b n ∧ NoWrap b n ∧ Apart b n base size := by
  have hcs : cStk = 4096 := rfl
  have e : stack + (cStk - 8) + 8 = stack + cStk := by omega
  have hm := hs.wMap
  have hn := hs.wNw
  have hg := hs.wG
  rw [e] at hm hn hg
  obtain ⟨h3, h4⟩ := part_ok hm hn (Kept.refl _) h1 h2
  refine ⟨h3, h4, ?_⟩
  unfold Apart at hg ⊢
  omega

/-- `grow_one`'s stack is in the loop's callee window. -/
theorem winG (hs : Stk (cStk - 8) m) {q : BitVec 64} (h : InRange (GrowOne.W m) (stack + 216) q) : Win m q := by
  have hcs : cStk = 4096 := rfl
  obtain ⟨hW, -⟩ := hs.nat
  have hsp := hs.sp
  have w0 := hs.wNw
  unfold NoWrap at w0
  have hW' := growW_nat hs
  have hr := (rspOf m).isLt
  unfold Win
  rw [X86.Sym.inRange_iff (by omega_only [hW', hsp, hcs, hr])] at h
  rw [X86.Sym.inRange_iff (by omega_only [w0, hcs])]
  omega_only [h, hW, hW', hsp, hcs]

/-- **`grow_one`'s precondition** from `GrowPPre`. -/
theorem grow_pre (h : GrowPPre m) : GrowOne.PreNN 4 8 m := by
  obtain ⟨M, o, ho, hdi, hc, -, hcap⟩ := h
  have hcs : cStk = 4096 := rfl
  obtain ⟨hW, -⟩ := hc.stk.nat
  have hsp := hc.stk.sp
  have hGW := growW_nat hc.stk
  have hsel : GrowOne.selfOf m = at' M o := hdi
  have hN := hc.hNw
  unfold NoWrap at hN
  have hMo : (at' M o).toNat = M.toNat + o := toNat_add_ofNat _ _ (by omega)
  obtain ⟨wM, wN, wG⟩ := win_part hc.stk (b := GrowOne.W m) (n := stack + 224)
    (by omega_only [hW, hGW, hsp, hcs]) (by omega_only [hW, hGW, hsp, hcs])
  have hv : VecAt m.dmem (at' M o) 8 := by
    rcases ho with rfl | rfl
    · exact hc.inv.chains
    · exact hc.inv.edges
  have hb : vblk m.dmem (at' M o) 8 ∈ memBlocks m.dmem M := by
    rcases ho with rfl | rfl
    · exact List.mem_of_getElem? (mb_ch _ _)
    · exact List.mem_of_getElem? (mb_ed _ _)
  have hcapE : GrowOne.capOf m = capAt m.dmem (at' M o) := by
    unfold GrowOne.capOf capAt
    rw [hsel]
  have hptrE : GrowOne.ptrOf m = ptrAt m.dmem (at' M o) := by
    unfold GrowOne.ptrOf ptrAt
    rw [hsel]
  have ho80 : o ≤ 80 := by omega
  refine ⟨⟨by rw [hcapE]; omega, by omega_only [hsp, hcs], hc.al, wM, wN, wG, ?_, ?_, ?_, ?_, ?_, hc.stk.df⟩, ?_⟩
  · rw [hsel]
    intro i hi
    unfold at'
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hc.hMap _ (by omega)
  · rw [hsel]
    unfold NoWrap
    rw [hMo]
    omega
  · rw [hsel]
    have := hc.hG
    unfold Apart at this ⊢
    rw [hMo]
    omega
  · rw [hsel]
    have := hc.hW
    unfold Apart at this ⊢
    rw [hMo, hGW]
    omega_only [this, hW, hsp, hcs, ho80]
  · intro h0
    rw [hcapE] at h0 ⊢
    rw [hptrE]
    obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hv.own h0
    have eb : blkAt m.dmem (at' M o) 8 = capAt m.dmem (at' M o) * 8 := by
      unfold blkAt
      simp [h0]
    have hbw := hc.win _ hb (by show blkAt _ _ _ ≠ 0; rw [eb]; omega)
    unfold vblk at hbw
    rw [eb] at hbw
    refine ⟨o1, o2, o3, o4, o5, ?_, by rw [hsel]; exact o6.mono (Nat.le_refl _) (by decide)⟩
    unfold Apart at hbw ⊢
    rw [hGW]
    omega_only [hbw, hW, hsp, hcs]
  · unfold GrowOne.newCap
    rw [hcapE]
    have e : GrowAmortized.minNZ 8 = 4 := rfl
    rw [e]
    omega

end

end X86.Pilot.ExecScalarsLink
