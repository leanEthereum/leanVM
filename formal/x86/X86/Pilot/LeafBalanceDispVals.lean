module

public import X86.Pilot.LeafBalanceDispDefs

/-!
# `prove_balance`: the pass's task's values at the call

`DV`: what `New_call_13`'s closure gives at the call's state `d1` (`dv d1`): the closure's and environments'
pointers in the frame, the tasks and blocks, the views' words, the trees' rows and `ones`, `chunk`, `span`, `eq`.
`dvOf`: `DV` from `P1095` and `Call1095`.
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer
open X86.Pilot.NC13Model
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)

@[expose] public section

theorem dv_dmem (d : MachineData) : (dv d).dmem = d.dmem := rfl

theorem dv_rdi (d : MachineData) : (dv d).regs.get64 .rdi = DispatchKit.dataOf d := by
  simp only [dv]
  rw [get64_set64_ne _ _ (by intro h; cases h), get64_set64_ne _ _ (by intro h; cases h), get64_set64_self]

theorem dv_rsi (d : MachineData) : (dv d).regs.get64 .rsi = 0#64 := by
  simp only [dv]
  rw [get64_set64_ne _ _ (by intro h; cases h), get64_set64_self]

theorem dv_rdx (d : MachineData) : (dv d).regs.get64 .rdx = BitVec.ofNat 64 (DispatchKit.nOf d) := by
  simp only [dv]
  rw [get64_set64_self]

/-- **The task's values at the call.** -/
structure DV (m : MachineData) (point : List V) (j : Nat) (L : LSt) (p : BitVec 64) (d0 d1 : MachineData) :
    Prop where
  n : DispatchKit.nOf d1 = blkN L
  cl : clP (dv d1) = fa m 672
  np : nP (dv d1) = fa m 656
  bp : bP (dv d1) = fa m 664
  fp : fP (dv d1) = fa m 1088
  ob : outB (dv d1) = p
  nt : nT (dv d1) = BitVec.ofNat 64 (mxN L)
  nbl : nBl (dv d1) = BitVec.ofNat 64 (blkN L)
  vp : viewsP (dv d1) = fa m 1568
  gp : gP (dv d1) = fa m 1688
  tp : treesP (dv d1) = fa m 400
  chp : chunkP (dv d1) = fa m 648
  spp : spanP (dv d1) = fa m 640
  rp : rP (dv d1) = fa m 1408
  epp : eqPP (dv d1) = fa m 632
  chv : chunkV (dv d1) = BitVec.ofNat 64 (chunkN (grps L 3))
  sp : span (dv d1) = 32#64
  es : eqS (dv d1) = eqRef m point j
  vw : ∀ t < 3, vw (dv d1) t 0 = ptrAt d0.dmem (fa m (544 + 24 * t)) ∧ vw (dv d1) t 8 = BitVec.ofNat 64 (widN L) ∧
    vw (dv d1) t 16 = BitVec.ofNat 64 (spLen L t) ∧ vw (dv d1) t 24 = BitVec.ofNat 64 (cntN L t)
  tw : ∀ t < 3, rowsP (dv d1) t = ptrAt d0.dmem (fa m (400 + 48 * t)) ∧
    rowsN (dv d1) t = word d0.dmem (fa m (416 + 48 * t)) ∧ onesP (dv d1) t = ptrAt d0.dmem (fa m (424 + 48 * t)) ∧
    onesN (dv d1) t = lenAt d0.dmem (fa m (424 + 48 * t))
  eqw : eqS (dv d1) ≠ 0 → ∀ o, o + 8 ≤ 56 → eqW (dv d1) o = word d0.dmem (fa m (1816 + o))

section
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K : Nat} {m : MachineData}

/-- A frame word the call's push misses. -/
theorem call_word (hK : 32 ≤ K) (hpre : Pre C I K m) {d0 d1 : MachineData} (hcl : Call1095 m d0 d1) {o : Nat}
    (ho : o + 8 ≤ 2368) : word d1.dmem (fa m o) = word d0.dmem (fa m o) := by
  obtain ⟨e0, eB⟩ := b0_toNat hpre hK
  obtain ⟨g1, g2, g3, -⟩ := geo hpre
  refine hcl.fr.word fun i hi hx => ?_
  have hB8 : (B m - 8#64).toNat = (B m).toNat - 8 := toNat_below (by omega)
  rw [X86.Sym.inRange_iff (by rw [hB8]; omega), hB8] at hx
  have e1 : (fa m o + BitVec.ofNat 64 i).toNat = (B m).toNat + o + i := by
    rw [fa_add, fa_toNat hpre (by omega)]; omega
  omega

/-- **`DV` at the call.** -/
theorem dvOf (hK : 32 ≤ K) (hpre : Pre C I K m) {al : List V} {be : V} {point : List V}
    {ls : List (List (List V × Ones))} {lam : V} {j : Nat} {r : Option V} {L : LSt} {chi : List V} {p : BitVec 64}
    {st0 : MachineState} {d1 : MachineData} (h : P1095 C I k K m al be point ls lam j r L chi p st0)
    (hcl : Call1095 m st0.data d1) : DV m point j L p st0.data d1 := by
  have W : ∀ q ∈ passWs st0.data.dmem m point j L p, word st0.data.dmem (fa m q.1) = q.2 := h.ws
  have A : ∀ o x, o + x + 8 ≤ 2368 → word d1.dmem (fa m o + BitVec.ofNat 64 x) = word st0.data.dmem (fa m (o + x)) :=
    fun o x hx => by rw [fa_add]; exact call_word hK hpre hcl hx
  have hdx : reg d1 .rdx = fa m 672 := (hcl.regs .rdx (by simp)).trans h.rdx
  have hcl' : clP (dv d1) = fa m 672 := (dv_rdi d1).trans hdx
  have cw' : ∀ o, 672 + o + 8 ≤ 2368 → cw (dv d1) o = word st0.data.dmem (fa m (672 + o)) := fun o ho => by
    unfold cw at8; rw [hcl', dv_dmem]; exact A 672 o ho
  have hnp : nP (dv d1) = fa m 656 := (cw' 8 (by decide)).trans (W (680, fa m 656) (by simp [passWs]))
  have hbp : bP (dv d1) = fa m 664 := (cw' 16 (by decide)).trans (W (688, fa m 664) (by simp [passWs]))
  have hfp : fP (dv d1) = fa m 1088 := (cw' 24 (by decide)).trans (W (696, fa m 1088) (by simp [passWs]))
  have atw : ∀ {q : BitVec 64} {o : Nat}, q = fa m o → ∀ x, o + x + 8 ≤ 2368 →
      at8 (dv d1) q x = word st0.data.dmem (fa m (o + x)) := fun hq x hx => by
    unfold at8; rw [hq, dv_dmem]; exact A _ x hx
  have hvp : viewsP (dv d1) = fa m 1568 := (atw hfp 0 (by decide)).trans (W (1088, fa m 1568) (by simp [passWs]))
  have hgp : gP (dv d1) = fa m 1688 := (atw hfp 8 (by decide)).trans (W (1096, fa m 1688) (by simp [passWs]))
  have gw' : ∀ o, 1688 + o + 8 ≤ 2368 → gw (dv d1) o = word st0.data.dmem (fa m (1688 + o)) := fun o ho =>
    atw hgp o ho
  have htp : treesP (dv d1) = fa m 400 := (gw' 0 (by decide)).trans (W (1688, fa m 400) (by simp [passWs]))
  have hchp : chunkP (dv d1) = fa m 648 := (gw' 8 (by decide)).trans (W (1696, fa m 648) (by simp [passWs]))
  have hspp : spanP (dv d1) = fa m 640 := (gw' 16 (by decide)).trans (W (1704, fa m 640) (by simp [passWs]))
  have hrp : rP (dv d1) = fa m 1408 := (gw' 24 (by decide)).trans (W (1712, fa m 1408) (by simp [passWs]))
  have hepp : eqPP (dv d1) = fa m 632 := (gw' 32 (by decide)).trans (W (1720, fa m 632) (by simp [passWs]))
  have mSp : ∀ q ∈ spWs st0.data.dmem m point j, q ∈ passWs st0.data.dmem m point j L p := fun q hq =>
    List.mem_append_left _ (List.mem_append_left _ hq)
  have hes : eqS (dv d1) = eqRef m point j := (atw hepp 0 (by decide)).trans (W (632, eqRef m point j)
    (mSp _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
  have h640 : word st0.data.dmem (fa m 640) = 32#64 := W (640, 32#64)
    (mSp _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
  refine ⟨?_, hcl', hnp, hbp, hfp, ?_,
    (atw hnp 0 (by decide)).trans (W (656, BitVec.ofNat 64 (mxN L)) (by simp [passWs])),
    (atw hbp 0 (by decide)).trans (W (664, BitVec.ofNat 64 (blkN L)) (by simp [passWs])), hvp, hgp, htp, hchp, hspp,
    hrp, hepp, (atw hchp 0 (by decide)).trans (W (648, BitVec.ofNat 64 (chunkN (grps L 3))) (by simp [passWs])),
    (atw hspp 0 (by decide)).trans h640, hes, fun t ht => ?_, fun t ht => ?_,
    fun hne o ho => ?_⟩
  · unfold DispatchKit.nOf
    rw [hcl.regs .rdi (by simp), h.rdi, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by unfold blkN; omega)
  · exact (cw' 32 (by decide)).trans (W (704, p) (by simp [passWs]))
  · have hv : ∀ q ∈ viewWs st0.data.dmem m L, word st0.data.dmem (fa m q.1) = q.2 := fun q hq =>
      W q (List.mem_append_right _ hq)
    have hm : ∀ q ∈ [(1568 + 32 * t, ptrAt st0.data.dmem (fa m (544 + 24 * t))),
        (1576 + 32 * t, BitVec.ofNat 64 (widN L)), (1584 + 32 * t, BitVec.ofNat 64 (spLen L t)),
        (1592 + 32 * t, BitVec.ofNat 64 (cntN L t))], word st0.data.dmem (fa m q.1) = q.2 := fun q hq =>
      hv q (List.mem_flatMap.mpr ⟨t, List.mem_range.mpr ht, hq⟩)
    have e : ∀ o, o < 32 → vw (dv d1) t o = word st0.data.dmem (fa m (1568 + 32 * t + o)) := fun o ho => by
      unfold vw; rw [atw hvp (32 * t + o) (by omega), Nat.add_assoc]
    have m0 := hm (1568 + 32 * t, ptrAt st0.data.dmem (fa m (544 + 24 * t))) (List.mem_cons_self ..)
    have m1 := hm (1576 + 32 * t, _) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have m2 := hm (1584 + 32 * t, _) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have m3 := hm (1592 + 32 * t, _)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
    have e0 := e 0 (by decide)
    have e8 := e 8 (by decide)
    have e16 := e 16 (by decide)
    have e24 := e 24 (by decide)
    rw [Nat.add_zero] at e0
    rw [show 1568 + 32 * t + 8 = 1576 + 32 * t by omega] at e8
    rw [show 1568 + 32 * t + 16 = 1584 + 32 * t by omega] at e16
    rw [show 1568 + 32 * t + 24 = 1592 + 32 * t by omega] at e24
    exact ⟨e0.trans m0, e8.trans m1, e16.trans m2, e24.trans m3⟩
  · have e : ∀ o, o < 48 → tw (dv d1) t o = word st0.data.dmem (fa m (400 + 48 * t + o)) := fun o ho => by
      unfold tw; rw [atw htp (48 * t + o) (by omega), Nat.add_assoc]
    refine ⟨?_, ?_, ?_, ?_⟩
    · show tw (dv d1) t 8 = _
      rw [e 8 (by decide)]; unfold ptrAt; rw [fa_add]
    · show tw (dv d1) t 16 = _
      rw [e 16 (by decide), show 400 + 48 * t + 16 = 416 + 48 * t by omega]
    · show tw (dv d1) t 32 = _
      rw [e 32 (by decide)]; unfold ptrAt; rw [fa_add, show 424 + 48 * t + 8 = 400 + 48 * t + 32 by omega]
    · show (tw (dv d1) t 40).toNat = _
      rw [e 40 (by decide)]; unfold lenAt; rw [fa_add, show 424 + 48 * t + 16 = 400 + 48 * t + 40 by omega]
  · have hs : eqS (dv d1) = fa m 1816 := by
      rw [hes]; unfold eqRef
      by_cases hj : j < point.length
      · simp [hj]
      · rw [hes] at hne; unfold eqRef at hne; simp [hj] at hne
    unfold eqW; exact atw hs o (by omega)

end

end

end X86.Pilot.LeafBalanceRound
