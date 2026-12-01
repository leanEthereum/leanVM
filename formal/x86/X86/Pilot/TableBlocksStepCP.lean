module

public import X86.Pilot.TableBlocksStepPts
public import X86.Pilot.LeafCoordRec

/-!
# `cpu::layout::table_blocks`: `coord_at`'s precondition and value

At the call for coordinate `j` of flush `i` (RSP at `G + 8`): the tree decodes as at the entry (`dec_keepP`), its
stack (`64 d + 168` bytes below the return slot, `d ≤ D`) lies in the window, the row, the jump table and `g_pow`'s
tables keep their bytes (`rng_keep`), so `coord_at`'s precondition holds (`coordPre`) and its value is `val m i j`
(`coordVal`).
-/

namespace X86.Pilot.TableBlocks

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.CoordModel X86.Cfg

@[expose] public section

variable [AllocModel] [XHostV]

/-- `coord_at`'s numbers at the call: its stack inside the window. -/
theorem cnum {D : Nat} {m d : MachineData} (hpre : Pre D m) (hrsp : rspOf d = G m + BitVec.ofNat 64 8)
    (hdep : LeafCoord.dOf d ≤ D) :
    (rspOf d).toNat = (rspOf m).toNat - 208 ∧ LeafCoord.nF d ≤ (rspOf d).toNat ∧
      (LeafCoord.F d).toNat = (rspOf d).toNat - LeafCoord.nF d ∧ (X D m).toNat ≤ (LeafCoord.F d).toNat ∧
      (LeafCoord.F d).toNat + (LeafCoord.nF d + 8) ≤ (X D m).toNat + (xlo D + 16) := by
  obtain ⟨gx, gg, glo, gtop, -, -, -⟩ := hpre.geo
  have h216 : 216 ≤ xlo D := by unfold xlo; omega
  have hr : (rspOf d).toNat = (rspOf m).toNat - 208 := by
    rw [hrsp, toNat_add_ofNat _ _ (by omega), gg]
    omega
  have hn : LeafCoord.nF d ≤ (rspOf d).toNat := by unfold LeafCoord.nF; rw [hr]; unfold xlo at glo; omega
  refine ⟨hr, hn, LeafCoord.f_nat hn, ?_, ?_⟩ <;> rw [LeafCoord.f_nat hn, hr, gx] <;> unfold LeafCoord.nF <;>
    unfold xlo at glo ⊢ <;> omega

omit [AllocModel] [XHostV] in
/-- A byte in a part of a range is in the range. -/
theorem inRange_part {a b q : BitVec 64} {n k : Nat} (ha : NoWrap a n) (hb : NoWrap b k) (h1 : a.toNat ≤ b.toNat)
    (h2 : b.toNat + k ≤ a.toNat + n) (hq : InRange b k q) : InRange a n q := by
  unfold NoWrap at ha hb
  rw [inRange_iff hb] at hq
  rw [inRange_iff ha]
  omega

/-- **`coord_at`'s precondition** at the call for coordinate `j` of flush `i`. -/
theorem coordPre {D : Nat} {m d : MachineData} {ps : Nat → BitVec 64} {i j : Nat} {Z : BitVec 64 → Prop}
    (hpre : Pre D m) (hfr : Frame m d) (h : HeapP D m d.dmem ps i Z)
    (hZ : ∀ q, Z q → (m.dmem.get? q).isSome → InRange (ptrM m) (blkM m) q) (hi : i < fn m) (hj : j < hlen m i)
    (hrsp : rspOf d = G m + BitVec.ofNat 64 8) (hdi : reg d .rdi = cp m i j)
    (hsi : reg d .rsi = padP m) (hdx : reg d .rdx = reg m .r9) (hcx : reg d .rcx = baseOf m) :
    LeafCoord.Pre d ∧ LeafCoord.cOf d = cOf m i j := by
  have hdec : CoordAt d.dmem (Yt D m) (cp m i j) (cOf m i j) :=
    dec_keepP h hZ (fun _ h => h) (hpre.dec i hi j hj) (hpre.top i hi j hj)
  have hp : LeafCoord.pOf d = cp m i j := hdi
  have hc : LeafCoord.cOf d = cOf m i j := LeafCoord.cOf_eq (by rw [hp]; exact hdec)
  have hdep : LeafCoord.dOf d ≤ D := by unfold LeafCoord.dOf; rw [hc]; exact hpre.depth i hi j hj
  obtain ⟨hr, hn, hf, hx1, hx2⟩ := cnum hpre hrsp hdep
  obtain ⟨gx, gg, glo, gtop, -, -, gal⟩ := hpre.geo
  have h216 : 216 ≤ xlo D := by unfold xlo; omega
  have wN := hpre.wNw
  unfold NoWrap at wN
  have kN : NoWrap (LeafCoord.F d) (LeafCoord.nF d + 8) := by unfold NoWrap; omega
  have hlen : LeafCoord.lenOf d = padN m := by unfold LeafCoord.lenOf padN; rw [← hdx]
  have hrow : LeafCoord.rowOf d = padP m := hsi
  have hY : ∀ a, Yt D m a → LeafCoord.Ym d a := fun _ hy =>
    ⟨fun hq => hy.1 (inRange_part hpre.wNw kN hx1 hx2 hq), by rw [hrow, hlen]; exact hy.2.1, hy.2.2.1⟩
  have wM : Mapped d.dmem (X D m) (xlo D + 16) :=
    CallFrameOut.kept_of hfr hpre.wMap (oldOut hpre hpre.wNw fun hc => hpre.bW hc)
  have apF : ∀ {a : BitVec 64} {n : Nat}, Apart a n (X D m) (xlo D + 16) →
      Apart a n (LeafCoord.F d) (LeafCoord.nF d + 8) := fun ha => apart_sub ha hx1 hx2
  refine ⟨⟨?_, fun b hb => ?_, ?_, ?_, ?_, ?_, hn,
    ?_, ?_, kN, ?_, ?_, hpre.jNw, fun t ht => ?_, apF hpre.jW,
    ?_, ?_, hpre.lNw, ?_, hpre.gHNw, fun b hb => ?_, hpre.mNw,
    apF hpre.lW, apF hpre.gHW, apF hpre.mW, hpre.lh⟩, hc⟩
  · rw [hc, hp]; exact hdec.mono hY
  · rw [hp]; exact hY _ (hpre.top i hi j hj b hb)
  · rw [hp]; exact hpre.cNw i hi j hj
  · rw [hc, hlen]; unfold LeafCoord.baseOf; rw [← reg, hcx]; exact hpre.ok i hi j hj
  · rw [hrow, hlen]; exact CallFrameOut.kept_of hfr hpre.rMap (oldOut hpre hpre.rNw fun hc => (hpre.rB hc).symm)
  · rw [hrow, hlen]; exact hpre.rNw
  · rw [hr]; omega
  · exact (part_ok wM hpre.wNw (Kept.refl _) hx1 hx2).1
  · rw [hrow, hlen]; exact apF hpre.rW
  · exact CallFrameOut.kept_of hfr hpre.jMap (oldOut hpre hpre.jNw fun hc => (hpre.jB hc).symm)
  · rw [rng_keep hpre h hZ hpre.jMap hpre.jNw hpre.jO hpre.jB hpre.jG hpre.jW (by omega)]
    exact hpre.jt t ht
  · rw [hrow, hlen]; exact hpre.jR
  · exact CallFrameOut.kept_of hfr hpre.lMap (oldOut hpre hpre.lNw fun hc => (hpre.lB hc).symm)
  · exact CallFrameOut.kept_of hfr hpre.gHMap (oldOut hpre hpre.gHNw fun hc => (hpre.gHB hc).symm)
  · have hb8 : b < 8 := hb
    have hs : (m.dmem.get? (GPow.mT + BitVec.ofNat 64 b)).isSome := by rw [hpre.mAt b hb]; rfl
    rw [keepP h hZ hs (not_inRange_of_apart hpre.mO hpre.mNw hpre.oNw hb8)
      (oldOut hpre hpre.mNw (fun hc => (hpre.mB hc).symm) _ hb8)
      (not_inRange_of_apart hpre.mG hpre.mNw base_nw hb8) (notX (not_inRange_of_apart hpre.mW hpre.mNw hpre.wNw hb8))]
    exact hpre.mAt b hb

/-- **`coord_at`'s value** at the call is `val m i j`. -/
theorem coordVal {D : Nat} {m d : MachineData} {ps : Nat → BitVec 64} {i j : Nat} {Z : BitVec 64 → Prop}
    (hpre : Pre D m) (h : HeapP D m d.dmem ps i Z)
    (hZ : ∀ q, Z q → (m.dmem.get? q).isSome → InRange (ptrM m) (blkM m) q) (hi : i < fn m) (hj : j < hlen m i)
    (hc : LeafCoord.cOf d = cOf m i j) (hsi : reg d .rsi = padP m) (hcx : reg d .rcx = baseOf m) :
    LeafCoord.val d = val m i j := by
  unfold LeafCoord.val val
  rw [hc, show LeafCoord.baseOf d = baseOf m from hcx]
  refine LeafCoord.coordAt_congr (hpre.dec i hi j hj) (hpre.ok i hi j hj) (fun e he => ?_) fun x hx => ?_
  · have hl : ∀ y < 65536, GPow.gLo d y = GPow.gLo m y := fun y hy =>
      rng_keep hpre h hZ hpre.lMap hpre.lNw hpre.lO hpre.lB hpre.lG hpre.lW (by omega)
    have hh : ∀ y < 65536, GPow.gHi d y = GPow.gHi m y := fun y hy =>
      rng_keep hpre h hZ hpre.gHMap hpre.gHNw hpre.gHO hpre.gHB hpre.gHG hpre.gHW (by omega)
    unfold LeafCoord.gpw
    split
    · exact hl e (by omega)
    · rw [hl _ (Nat.mod_lt _ (by decide)), hh _ (by omega)]
  · unfold LeafCoord.rowAt
    rw [show LeafCoord.rowOf d = padP m from hsi]
    exact rng_keep hpre h hZ hpre.rMap hpre.rNw hpre.rO hpre.rB hpre.rG hpre.rW (by unfold padN at hx ⊢; omega)

end

end X86.Pilot.TableBlocks
