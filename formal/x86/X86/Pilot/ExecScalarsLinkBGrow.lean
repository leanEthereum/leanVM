module

public import X86.Pilot.ExecScalarsLinkBGrowPre
public import X86.Pilot.ExecScalarsMvKeep4

/-!
# `cpu::execute::execute_scalars`: `grow_one` on the chains or the edges, its effect

`grow_one'`: from `GrowOne.Post 4 8` on the `Mem`'s `chains` (`k = 2`, header at 56) or `edges` (`k = 3`, at 80),
full: the change is `OneB` (the vector's block moved, `GrowKit.Moved`), the vector after has room (`tvec`), its first
`len` pairs moved with it (`tpairs`), so the decoded `Mem` is kept. `grow_post`: `GrowPPost`.
-/

namespace X86.Pilot.ExecScalarsLink

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsCongr
open X86.Pilot.ExecScalarsRead X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsKeep
open X86.Pilot.GrowKit X86.Pilot.ExecScalarsMvKeep

@[expose] public section

variable [AllocModel] {m m' : MachineData}

omit [AllocModel] in
theorem ncap_ok {c : Nat} (hc : c < 2 ^ 32) : c < ncap 8 c ∧ ncap 8 c * 8 < 2 ^ 63 ∧ ncap 8 c ≠ 0 := by
  unfold ncap
  have e : GrowAmortized.minNZ 8 = 4 := rfl
  rw [e]
  omega

/-- **`grow_one`'s effect** on the `Mem`'s vector at `o` (`k` its block), full. -/
theorem grow_one' {M : BitVec 64} {o k : Nat} (hko : (k = 2 ∧ o = 56) ∨ (k = 3 ∧ o = 80)) (hc : MemCallAt m M)
    (hdi : reg m .rdi = at' M o) (hlc : lenAt m.dmem (at' M o) = capAt m.dmem (at' M o))
    (hcap : capAt m.dmem (at' M o) < 2 ^ 32) (hq : GrowOne.Post 4 8 m m') :
    MemEff m.dmem m'.dmem M (Win m) (memOf m.dmem M) ∧ lenAt m'.dmem (at' M o) < capAt m'.dmem (at' M o) ∧
      Regs m m' := by
  have hsel : GrowOne.selfOf m = at' M o := hdi
  have hcapE : GrowOne.capOf m = capAt m.dmem (at' M o) := by
    unfold GrowOne.capOf capAt
    rw [hsel]
  have hptrE : GrowOne.ptrOf m = ptrAt m.dmem (at' M o) := by
    unfold GrowOne.ptrOf ptrAt
    rw [hsel]
  have hoszE : GrowOne.osz 8 m = blkAt m.dmem (at' M o) 8 := by
    unfold GrowOne.osz blkAt
    rw [hcapE]
  have hnc : GrowOne.newCap 8 m = ncap 8 (capAt m.dmem (at' M o)) := by
    unfold GrowOne.newCap ncap
    rw [hcapE]
  obtain ⟨hcw, hmv, hsame, hsv⟩ := hq
  rw [hsel, hnc] at hcw
  rw [hsel, hptrE, hoszE, hnc] at hmv hsame
  rw [hptrE, hoszE] at hsv
  obtain ⟨n1, n2, n3⟩ := ncap_ok hcap
  have hN := hc.hNw
  unfold NoWrap at hN
  have ho : o = 56 ∨ o = 80 := by omega
  have hv : VecAt m.dmem (at' M o) 8 := by
    rcases ho with rfl | rfl
    · exact hc.inv.chains
    · exact hc.inv.edges
  have hb0 : (memBlocks m.dmem M)[lenAt m.dmem M + k]? = some (vblk m.dmem (at' M o) 8) := by
    rcases hko with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact mb_ch _ _
    · exact mb_ed _ _
  have hone : OneB m.dmem m'.dmem M k o 16 (vblk m.dmem (at' M o) 8)
      (ptrAt m'.dmem (at' M o), ncap 8 (capAt m.dmem (at' M o)) * 8) (InRange (GrowOne.W m) (stack + 216)) :=
    ⟨hc.inv, hc.hMap, hc.hNw, hc.hG, hc.hdr, by omega, hb0, hsame, fun q hq => win_near hc (winG hc.stk hq),
      fun i hi => by
        by_cases h1 : InRange (vblk m.dmem (at' M o) 8).1 (vblk m.dmem (at' M o) 8).2
          (ptrAt m'.dmem (at' M o) + BitVec.ofNat 64 i)
        · exact .inl h1
        · exact .inr (hmv.2.2.2.2.2.2.1 i hi h1),
      by show ncap 8 _ * 8 ≠ 0; omega, hmv.2.2.1, hmv.2.1, hmv.2.2.2.1, hmv.2.2.2.2.2.2.2.2.2.2, hsv.2.1⟩
  have hcap' : capAt m'.dmem (at' M o) = ncap 8 (capAt m.dmem (at' M o)) := by
    unfold capAt
    rw [hcw, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hlen' : lenAt m'.dmem (at' M o) = lenAt m.dmem (at' M o) := by
    unfold lenAt
    rw [show at' M o + BitVec.ofNat 64 16 = at' M (o + 16) from at_add M o 16,
      (hone.hdrAg (o' := o + 16) (l := 8) (by omega) (by omega)).wd (Nat.le_refl 8)]
  have hvb : vblk m'.dmem (at' M o) 8 = (ptrAt m'.dmem (at' M o), ncap 8 (capAt m.dmem (at' M o)) * 8) := by
    unfold vblk blkAt
    rw [hcap']
    simp [n3]
  have ht : (memBlocks m'.dmem M)[lenAt m'.dmem M + k]? =
      some (ptrAt m'.dmem (at' M o), ncap 8 (capAt m.dmem (at' M o)) * 8) := by
    rcases hko with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [mb_ch, hvb]
    · rw [mb_ed, hvb]
  -- the vector after: room, its block the new one
  have tvec : VecAt m'.dmem (at' M o) 8 := by
    refine ⟨by rw [hlen', hcap']; omega, by rw [hcap']; exact n2, fun _ => ?_⟩
    rw [hcap']
    refine ⟨hmv.1, hmv.2.2.2.2.2.2.2.2.1, hmv.2.2.1, hmv.2.1, hmv.2.2.2.1, ?_⟩
    have hMo : (at' M o).toNat = M.toNat + o := toNat_add_ofNat _ _ (by omega)
    refine apart_of_bytes (by omega) (by decide) fun q hq1 hq2 => ?_
    have hin : InRange M 144 q := inRange_sub hc.hNw (by omega) hq2
    have hs := some_of hc.hMap hin
    have hn0 : ¬InRange (vblk m.dmem (at' M o) 8).1 (vblk m.dmem (at' M o) 8).2 q := fun h2 =>
      nin (hc.hdr _ hone.b0mem (ne0 h2)) (hc.inv.own _ hone.b0mem (ne0 h2)).2 hc.hNw h2 hin
    exact hone.notB1 hs hn0 hq1
  -- its first `len` pairs moved with it
  have tpairs : pairAt m'.dmem (ptrAt m'.dmem (at' M o)) (lenAt m'.dmem (at' M o)) =
      pairAt m.dmem (ptrAt m.dmem (at' M o)) (lenAt m.dmem (at' M o)) := by
    funext i
    unfold pairAt
    rw [hlen']
    by_cases hi : i < lenAt m.dmem (at' M o)
    · simp only [hi, ↓reduceIte]
      have hc0 : capAt m.dmem (at' M o) ≠ 0 := by omega
      have eb : blkAt m.dmem (at' M o) 8 = capAt m.dmem (at' M o) * 8 := by
        unfold blkAt
        simp [hc0]
      have hbm : ∀ j < 8 * lenAt m.dmem (at' M o), m'.dmem.get? (ptrAt m'.dmem (at' M o) + BitVec.ofNat 64 j) =
          m.dmem.get? (ptrAt m.dmem (at' M o) + BitVec.ofNat 64 j) := fun j hj =>
        hmv.2.2.2.2.2.1 j (by rw [eb]; omega)
      have hmp : Mapped m.dmem (ptrAt m.dmem (at' M o)) (8 * lenAt m.dmem (at' M o)) :=
        (hv.own hc0).2.2.1.mono (by omega)
      rw [u32_moved hbm hmp (o := 8 * i) (by omega), u32_moved hbm hmp (o := 8 * i + 4) (by omega)]
    · simp only [hi, ↓reduceIte]
  obtain ⟨hlk, hmap, eN, eL⟩ := hone.links (by omega)
  have hhalf : GPowX.mN m'.dmem (at' M 24) ≠ 0 →
      2 ≤ GPowX.mN m'.dmem (at' M 24) ∧ GPowX.mL m'.dmem (at' M 24) < GPowX.mN m'.dmem (at' M 24) := by
    rw [eN, eL]
    exact hc.inv.half
  have hdi' : memOf m'.dmem M = memOf m.dmem M ∧ MemInv m'.dmem M := by
    rcases hko with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨p1, p2⟩ := hone.pairs hc.inv.edges (j := lenAt m.dmem M + 3) (by omega) (mb_ed _ _) (by decide)
        (by omega)
      exact ⟨memW_eq hone.cells hone.usedW hone.countsW hmap tpairs hlen' p1 p2 hone.unreadW,
        hone.memInv ht hlk tvec (hone.vec hc.inv.edges (by decide) (j := lenAt m.dmem M + 3) (by omega) (mb_ed _ _)
          (by decide) (by omega)) hhalf⟩
    · obtain ⟨p1, p2⟩ := hone.pairs hc.inv.chains (j := lenAt m.dmem M + 2) (by omega) (mb_ch _ _) (by decide)
        (by omega)
      exact ⟨memW_eq hone.cells hone.usedW hone.countsW hmap p1 p2 tpairs hlen' hone.unreadW,
        hone.memInv ht hlk (hone.vec hc.inv.chains (by decide) (j := lenAt m.dmem M + 2) (by omega) (mb_ch _ _)
          (by decide) (by omega)) tvec hhalf⟩
  exact ⟨hone.eff (fun q hq => winG hc.stk hq) ht hdi'.1 hdi'.2, by rw [hlen', hcap']; omega, hsv.1, hsv.2.2⟩

/-- **`grow_one`'s effect in the model's terms**, from the proved contract's postcondition. -/
theorem grow_post (h : GrowPPre m) (hq : GrowOne.Post 4 8 m m') : GrowPPost m m' := by
  intro M o ho hdi hc
  obtain ⟨M0, o0, -, hdi0, -, hlc, hcap⟩ := h
  have e0 : at' M0 o0 = at' M o := hdi0.symm.trans hdi
  rw [e0] at hlc hcap
  rcases ho with rfl | rfl
  · exact grow_one' (k := 2) (.inl ⟨rfl, rfl⟩) hc hdi hlc hcap hq
  · exact grow_one' (k := 3) (.inr ⟨rfl, rfl⟩) hc hdi hlc hcap hq

end

end X86.Pilot.ExecScalarsLink
