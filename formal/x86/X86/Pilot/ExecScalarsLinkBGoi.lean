module

public import X86.Pilot.ExecScalarsLinkBGoiM
public import X86.Pilot.ExecScalarsLinkBGrowPre
public import X86.Pilot.GetOrInsertNz

/-!
# `cpu::execute::execute_scalars`: `get_or_insert` on the links in the model's terms

`goi_pre`: `GoiPre` (a call from the loop on the `Mem`'s links) gives `GetOrInsert.Pre` (`GPowX.MapOk.pre`, the
window inside the loop's callee window). `goi_post`: `GetOrInsert.PostNz` gives `GoiPost`: the table moved by the
rehash or kept is `OneB` with `k = 1`, the map after the model's step (`mapOf_step`), the value the model's
(`valOut_congr`), the map's size at least 2 and above its length (`MemInv.half`: a map with no slots has length 0).
-/

namespace X86.Pilot.ExecScalarsLink

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsCongr
open X86.Pilot.ExecScalarsRead X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsMemSpec X86.Pilot.RustAllocKit
open X86.Pilot.GetOrInsert (Tbl view n1 grows newSize valOut lenOut)

@[expose] public section

theorem trunc32 {a : BitVec 64} (h : a.toNat < 2 ^ 32) : UnOp.apply .trunc .W32 a = a := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
  omega

variable [AllocModel] {m m' : MachineData}

/-- `get_or_insert`'s window as numbers. -/
theorem wr_nat (hs : Stk (cStk - 8) m) : (WR 160 m).toNat = (rspOf m).toNat - (stack + 192) := by
  have hcs : cStk = 4096 := rfl
  have hsp := hs.sp
  exact toNat_below (by omega_only [hsp, hcs])

/-- `get_or_insert`'s stack is in the loop's callee window. -/
theorem winR (hs : Stk (cStk - 8) m) {q : BitVec 64} (h : InRange (WR 160 m) (stack + 192) q) : Win m q := by
  have hcs : cStk = 4096 := rfl
  obtain ⟨hW, -⟩ := hs.nat
  have hsp := hs.sp
  have w0 := hs.wNw
  unfold NoWrap at w0
  have hW' := wr_nat hs
  have hr := (rspOf m).isLt
  unfold Win
  rw [X86.Sym.inRange_iff (by omega_only [hW', hsp, hcs, hr])] at h
  rw [X86.Sym.inRange_iff (by omega_only [w0, hcs])]
  omega_only [h, hW, hW', hsp, hcs]

/-- **`get_or_insert`'s precondition** from `GoiPre`. -/
theorem goi_pre (h : GoiPre m) : GetOrInsert.Pre m := by
  obtain ⟨M, hdi, hc, -, -, -, -⟩ := h
  have hsel : GetOrInsert.selfOf m = at' M 24 := hdi
  have hcs : cStk = 4096 := rfl
  obtain ⟨hW, -⟩ := hc.stk.nat
  have hsp := hc.stk.sp
  have hWR := wr_nat hc.stk
  obtain ⟨wM, wN, wG⟩ := win_part hc.stk (b := WR 160 m) (n := stack + 40 + 160)
    (by omega_only [hW, hWR, hsp, hcs]) (by omega_only [hW, hWR, hsp, hcs])
  have hN := hc.hNw
  unfold NoWrap at hN
  have hM24 : (at' M 24).toNat = M.toNat + 24 := toNat_add_ofNat _ _ (by omega)
  have hk : GPowX.MapOk m.dmem (GetOrInsert.selfOf m) := by
    rw [hsel]
    exact hc.inv.links
  refine GPowX.MapOk.pre hk ?_ ?_ ⟨by omega_only [hsp, hcs], wM, wN, wG, hc.stk.df⟩ hc.al
  · rw [hsel]
    have := hc.hW
    unfold Apart at this ⊢
    rw [hM24, hWR]
    omega_only [this, hW, hsp, hcs]
  · intro hn
    rw [hsel] at hn ⊢
    have hbw := hc.win _ (List.mem_of_getElem? (mb_lk m.dmem M)) (by show 24 * _ ≠ 0; omega)
    dsimp only at hbw
    unfold Apart at hbw ⊢
    rw [hWR]
    omega_only [hbw, hW, hsp, hcs]

/-- **`get_or_insert`'s effect in the model's terms**, from the proved contract's postcondition. -/
theorem goi_post (h : GoiPre m) (hq : GetOrInsert.PostNz m m') : GoiPost m m' := by
  intro M hdi hc
  have hpre := goi_pre h
  obtain ⟨M0, hdi0, -, -, hv32, hlen, hl0⟩ := h
  have e0 : at' M0 24 = at' M 24 := hdi0.symm.trans hdi
  have hL : GPowX.mL m.dmem (at' M 24) < 2 ^ 37 := by
    rw [← e0]
    exact hlen
  have hL0 : GPowX.mN m.dmem (at' M 24) = 0 → GPowX.mL m.dmem (at' M 24) = 0 := by
    rw [← e0]
    exact hl0
  have hsel : GetOrInsert.selfOf m = at' M 24 := hdi
  have hk : GPowX.MapOk m.dmem (GetOrInsert.selfOf m) := by
    rw [hsel]
    exact hc.inv.links
  obtain ⟨hlk, hIs⟩ := GPowX.MapOk.post hpre hq hk (by rw [hsel]; exact hL)
  obtain ⟨n2, npow, n63, -⟩ := GetOrInsert.nnOf_ok hpre
  obtain ⟨⟨-, -, -, hrax, -, -, hmap, hnw, hblk, hsame, hsv⟩, -⟩ := hq
  have hptrW : GetOrInsert.ptrW m = GPowX.mP m.dmem (at' M 24) := by
    unfold GetOrInsert.ptrW GPowX.mP
    rw [hsel]
  have hnO : GetOrInsert.nOf m = GPowX.mN m.dmem (at' M 24) := by
    unfold GetOrInsert.nOf GetOrInsert.nW GPowX.mN
    rw [hsel]
  have hlO : GetOrInsert.lenOf m = GPowX.mL m.dmem (at' M 24) := by
    unfold GetOrInsert.lenOf GetOrInsert.lenW GPowX.mL
    rw [hsel]
  have htO : GetOrInsert.tOf m = view m.dmem (GPowX.mP m.dmem (at' M 24)) := by
    unfold GetOrInsert.tOf
    rw [hptrW]
  have hnn : GetOrInsert.nnOf m = n1 (GPowX.mN m.dmem (at' M 24)) (GPowX.mL m.dmem (at' M 24)) := by
    unfold GetOrInsert.nnOf
    rw [hnO, hlO]
  have hgr : GetOrInsert.grOf m = grows (GPowX.mN m.dmem (at' M 24)) (GPowX.mL m.dmem (at' M 24)) := by
    unfold GetOrInsert.grOf
    rw [hnO, hlO]
  have hQ : GetOrInsert.qOut m m' = GPowX.mP m'.dmem (at' M 24) := by
    unfold GetOrInsert.qOut GPowX.mP
    rw [hsel]
  have hval : GetOrInsert.valOf m = BitVec.ofNat 64 (reg m .rdx).toNat := by
    unfold GetOrInsert.valOf
    rw [trunc32 hv32, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hkey : GetOrInsert.keyOf m = reg m .rsi := rfl
  rw [hsel] at hlk hIs
  rw [hval] at hIs
  rw [hnn] at n2 npow n63 hmap hnw
  rw [hQ] at hmap hnw
  unfold GetOrInsert.Wr at hsame
  rw [hQ, hptrW, hnO, hnn, hsel] at hsame
  unfold GetOrInsert.Blk at hblk
  rw [hQ, hptrW, hnO, hnn, hgr] at hblk
  rw [hptrW, hnO] at hsv
  have hNm : GPowX.mN m'.dmem (at' M 24) = n1 (GPowX.mN m.dmem (at' M 24)) (GPowX.mL m.dmem (at' M 24)) := hIs.1
  have hT := hc.inv.links.tbl
  have hone : OneB m.dmem m'.dmem M 1 24 32 (GPowX.mP m.dmem (at' M 24), 24 * GPowX.mN m.dmem (at' M 24))
      (GPowX.mP m'.dmem (at' M 24), 24 * n1 (GPowX.mN m.dmem (at' M 24)) (GPowX.mL m.dmem (at' M 24)))
      (InRange (WR 160 m) (stack + 192)) := by
    refine ⟨hc.inv, hc.hMap, hc.hNw, hc.hG, hc.hdr, by omega, mb_lk _ _, hsame,
      fun q hq => win_near hc (winR hc.stk hq), fun i hi => ?_, by show 24 * _ ≠ 0; omega, hmap, hnw, ?_,
      fun q h1 h2 => ?_, hsv.2.1⟩
    · by_cases hg : grows (GPowX.mN m.dmem (at' M 24)) (GPowX.mL m.dmem (at' M 24))
      · exact .inr ((hblk.1 hg).1.2.1 i hi)
      · obtain ⟨e1, -⟩ := hblk.2 hg
        have hn0 : GPowX.mN m.dmem (at' M 24) ≠ 0 := by
          unfold grows at hg
          omega
        have e2 : n1 (GPowX.mN m.dmem (at' M 24)) (GPowX.mL m.dmem (at' M 24)) = GPowX.mN m.dmem (at' M 24) := by
          unfold n1
          simp only [hg, ↓reduceIte]
        left
        dsimp only at hi ⊢
        rw [e1]
        rw [e2] at hi
        exact inRange_add (hT hn0).2.1 hi
    · by_cases hg : grows (GPowX.mN m.dmem (at' M 24)) (GPowX.mL m.dmem (at' M 24))
      · exact (hblk.1 hg).1.2.2.2
      · obtain ⟨e1, -⟩ := hblk.2 hg
        have hn0 : GPowX.mN m.dmem (at' M 24) ≠ 0 := by
          unfold grows at hg
          omega
        have e2 : n1 (GPowX.mN m.dmem (at' M 24)) (GPowX.mL m.dmem (at' M 24)) = GPowX.mN m.dmem (at' M 24) := by
          unfold n1
          simp only [hg, ↓reduceIte]
        dsimp only
        rw [e1, e2]
        exact (hT hn0).2.2.1
    · by_cases hg : grows (GPowX.mN m.dmem (at' M 24)) (GPowX.mL m.dmem (at' M 24))
      · refine (hblk.1 hg).2.2.2 q h2 ?_
        by_cases hn : GPowX.mN m.dmem (at' M 24) = 0
        · exact .inl hn
        · exact .inr (h1 (by show 24 * _ ≠ 0; omega))
      · exact (hblk.2 hg).2 q
  have ht : (memBlocks m'.dmem M)[lenAt m'.dmem M + 1]? =
      some (GPowX.mP m'.dmem (at' M 24), 24 * n1 (GPowX.mN m.dmem (at' M 24)) (GPowX.mL m.dmem (at' M 24))) := by
    rw [mb_lk, hNm]
  have hhalf : GPowX.mN m'.dmem (at' M 24) ≠ 0 →
      2 ≤ GPowX.mN m'.dmem (at' M 24) ∧ GPowX.mL m'.dmem (at' M 24) < GPowX.mN m'.dmem (at' M 24) := by
    have hLm : GPowX.mL m'.dmem (at' M 24) = lenOut (view m.dmem (GPowX.mP m.dmem (at' M 24)))
        (GPowX.mN m.dmem (at' M 24)) (GPowX.mL m.dmem (at' M 24)) (GetOrInsert.keyOf m) := hIs.2.1
    have hle := GPowX.lenOut_le (view m.dmem (GPowX.mP m.dmem (at' M 24))) (GPowX.mN m.dmem (at' M 24))
      (GPowX.mL m.dmem (at' M 24)) (GetOrInsert.keyOf m)
    have hh := hc.inv.half
    intro _
    rw [hNm, hLm]
    unfold n1
    by_cases hg : grows (GPowX.mN m.dmem (at' M 24)) (GPowX.mL m.dmem (at' M 24))
    · simp only [hg, ↓reduceIte]
      unfold newSize
      by_cases hn : GPowX.mN m.dmem (at' M 24) = 0
      · have := hL0 hn
        omega
      · have := hh hn
        omega
    · simp only [hg, ↓reduceIte]
      unfold grows at hg
      omega
  have hlinks : mapOf m'.dmem (at' M 24) =
      GPowX.stepM (mapOf m.dmem (at' M 24)) (reg m .rsi) (BitVec.ofNat 64 (reg m .rdx).toNat) :=
    mapOf_step hc.inv.links npow (by omega) (by omega) hIs
  obtain ⟨p1, p2⟩ := hone.pairs hc.inv.chains (j := lenAt m.dmem M + 2) (by omega) (mb_ch _ _) (by decide) (by omega)
  obtain ⟨p3, p4⟩ := hone.pairs hc.inv.edges (j := lenAt m.dmem M + 3) (by omega) (mb_ed _ _) (by decide) (by omega)
  have hdec : memOf m'.dmem M = { memOf m.dmem M with
      links := (mgoi (memOf m.dmem M).links (reg m .rsi) (reg m .rdx).toNat).2 } :=
    memW_eq hone.cells hone.usedW hone.countsW hlinks p1 p2 p3 p4 hone.unreadW
  have hinv : MemInv m'.dmem M :=
    hone.memInv ht hlk (hone.vec hc.inv.chains (by decide) (j := lenAt m.dmem M + 2) (by omega) (mb_ch _ _)
      (by decide) (by omega)) (hone.vec hc.inv.edges (by decide) (j := lenAt m.dmem M + 3) (by omega) (mb_ed _ _)
      (by decide) (by omega)) hhalf
  have hv' : valOut (mapOf m.dmem (at' M 24)).1 (GPowX.mN m.dmem (at' M 24)) (GPowX.mL m.dmem (at' M 24))
      (reg m .rsi) (BitVec.ofNat 64 (reg m .rdx).toNat) = valOut (view m.dmem (GPowX.mP m.dmem (at' M 24)))
      (GPowX.mN m.dmem (at' M 24)) (GPowX.mL m.dmem (at' M 24)) (reg m .rsi)
      (BitVec.ofNat 64 (reg m .rdx).toNat) :=
    valOut_congr hc.inv.links.pow (by have := hc.inv.links.big; omega) (fun j hj => by
      show (if j < GPowX.mN m.dmem (at' M 24) then _ else none) = _
      simp only [hj, ↓reduceIte]) _ _
  refine ⟨?_, hone.eff (fun q hq => winR hc.stk hq) ht hdec hinv, hsv.1, hsv.2.2⟩
  show (reg m' .rax).toNat = (valOut (mapOf m.dmem (at' M 24)).1 (GPowX.mN m.dmem (at' M 24))
    (GPowX.mL m.dmem (at' M 24)) (reg m .rsi) (BitVec.ofNat 64 (reg m .rdx).toNat)).toNat
  rw [hv', hrax, htO, hnO, hlO, hval, hkey]

end

end X86.Pilot.ExecScalarsLink
