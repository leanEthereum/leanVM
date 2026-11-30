module

public import X86.Pilot.FvPHC11

/-!
# `leanvm_fv_prove`'s guest: back from `grow_one` on the groups' vector, `A296`

`post296`: from `w274`'s call point (`C296`) and `grow_one`'s contract, `A296` (the groups' buffer moved by
`hs_moveG`, the stored `RHint` and the frame kept).
-/

namespace X86.Pilot.FvPH

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees
open X86.Pilot.DropCoord (bufB szOf capOf ptrOf lenOf mem_buf SameB)
open X86.Pilot.NodeAggModel X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn
open X86.Pilot.FvPG (FW w1_nat)
open X86.Pilot.FvPHCWalks

@[expose] public section

section
variable [XHost] [AllocModel] {k K Kn : Nat} {M : Ms} {m : MachineData}

/-- **Back from `grow_one`** on the groups' full vector. -/
theorem post296 (hpre : Pre K Kn M m) {j : Nat} {hd : List Nat} {ops : List (List Nat)} {l : Nat}
    {hs : List (Nat × List HintV)} {rest : List UInt8} {pc : Nat} {h : HintV} {rest2 : List UInt8}
    {d0 : MachineData} {st : MachineState} (hA : A274 k K m j hd ops l hs rest pc h rest2 d0 st)
    {d1 : MachineData} (c : C296 m j hd ops l hs rest h rest2 st.data d1) {st2 : MachineState}
    (hpc2 : st2.pc = Host.addrOf (k + 296)) (hsp2 : rspOf st2.data = rspOf d1 + 8#64)
    (hpost : GrowOne.Post 8 32 d1 st2.data) : A296 k K m j hd ops l hs rest pc h rest2 st2 := by
  have K1 := c.K
  have hk1' : Kept m.dmem d1.dmem := hA.bd.kept.trans K1.kp
  obtain ⟨cap, ptr, hS1, htg1, hrb1⟩ := K1.vec
  have hh1 := K1.hl.hints
  have hc32 : capAt d1.dmem (fa m 6384) < 2 ^ 32 := by rw [← c.full]; exact len32 K1.hl
  obtain ⟨hfit, -, -, -, hwN, -, hvM, hvN, hvG, hvW, -⟩ := gG hpre hS1 hh1 hk1' c.sp hc32
  have hfull : lenAt d1.dmem (fa m 6384) = capAt d1.dmem (fa m 6384) := by rw [hh1.len]; exact c.full
  obtain ⟨hV2, hcap2, hlen2, -, hMv, hso, hsv⟩ := growPost c.di hh1.vec hfull hfit (by decide)
    (show (32 : Nat) = 8 * 4 from rfl) (by decide) hvM hvN hvG hvW hwN hpost
  have hso' : SameOutside d1.dmem st2.data.dmem (gxG m d1 st2.data) := hso
  have hk2 : Kept m.dmem st2.data.dmem := fun q hq => hsv.2.1 q (fun hin => by
    rw [gxG_fresh hS1 hh1 hk1' hMv (.inl hin)] at hq; cases hq) (hk1' q hq)
  have gf : ∀ o, o < 19608 → (o < 6384 ∨ 6400 ≤ o) → ¬gxG m d1 st2.data (fa m o) := fun o h1 h2 =>
    gxG_frame hpre hS1 hh1 hk1' c.sp hMv h1 h2
  have wk : ∀ o, o + 8 ≤ 19608 → (o + 8 ≤ 6384 ∨ 6400 ≤ o) →
      word st2.data.dmem (fa m o) = word d1.dmem (fa m o) :=
    fun o h1 h2 => hso'.word fun j hj => by rw [FvPNode.fa_add]; exact gf _ (by omega) (by omega)
  have wkN : ∀ o n, o + n ≤ 19608 → (o + n ≤ 6384 ∨ 6400 ≤ o) →
      wordN st2.data.dmem (fa m o) n = wordN d1.dmem (fa m o) n :=
    fun o n h1 h2 => wordN_congr fun j hj => hso' _ (by rw [FvPNode.fa_add]; exact gf _ (by omega) (by omega))
  have hgt : capAt d1.dmem (fa m 6384) < capAt st2.data.dmem (fa m 6384) := by
    rw [hcap2]; unfold ncap; omega
  have hM : MvG m d1.dmem st2.data.dmem := ⟨hV2, hlen2, hfull, hgt, by rw [hcap2]; exact hMv,
    hso.mono fun q hq => by
      rcases hq with h | h | h | h | h
      · exact .inr (.inr (.inr (gxG_data hpre c.sp (.inl h))))
      · exact .inl h
      · exact .inr (.inl (by rw [hcap2]; exact h))
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (gxG_data hpre c.sp (.inr h)))),
    wk 480 (by decide) (by decide), wk 488 (by decide) (by decide), hsv.2.1, hk1'⟩
  obtain ⟨hS2, hh2⟩ := hs_moveG hS1 hh1 hM
  obtain ⟨-, -, -, hlv, hsb, -⟩ := rest_ofG hS1 hh1 hM
  have hrb := gxG_rb hpre hS1 hh1 hM c.sp hcap2
  -- the stored `RHint`
  have hRm : (reg st.data .rax, 40) ∈ RbG m d1.dmem hs.length (vb d1.dmem cap ptr ++ [(reg st.data .rax, 40)]) := by
    unfold RbG; exact List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _))
  have hvbm : ∀ b ∈ vb d1.dmem cap ptr, b ∈ RbG m d1.dmem hs.length (vb d1.dmem cap ptr ++
      [(reg st.data .rax, 40)]) := fun b hb => by
    unfold RbG; exact List.mem_append_right _ (List.mem_append_left _ hb)
  have htg2 : Drop4.tg st2.data.dmem (reg st.data .rax) = h.w.getD 0 0 := by
    have e : wordN st2.data.dmem (reg st.data .rax) 4 = wordN d1.dmem (reg st.data .rax) 4 :=
      wordN_congr fun i hi => hsb _ hRm i (by dsimp only; omega)
    rw [← htg1]
    unfold Drop4.tg
    rw [e]
  have hrb2 : Drop4.rblk st2.data.dmem (reg st.data .rax) = vb d1.dmem cap ptr := by
    rw [← hrb1]
    exact Drop4.congrR (hsb _ hRm) fun b hb => hlv b (hvbm b (by rw [hrb1] at hb; exact hb))
  have hvb : vb st2.data.dmem cap ptr = vb d1.dmem cap ptr :=
    vb_eq fun b hb => hS2.own b (List.mem_append_right _ (List.mem_append_left _ hb))
  -- `Body`
  have hsp2' : rspOf st2.data = G m := by rw [hsp2, c.sp]; exact BitVec.sub_add_cancel _ _
  have g := FvPG.g16_nat hpre
  obtain ⟨n1, n2, -⟩ := nums hpre
  have hkl := hpre.kLo
  unfold frame at hkl
  obtain ⟨-, -, -, -, -, -, hR⟩ := hS1.own _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_singleton_self _)))
  have hB2 := FvPG.bodyX' hA.bd st2.pc hsp2' (hsv.2.2.trans c.df) (K1.so.trans hso') (fun q hq => by
    rcases hq with (hq | ⟨p, hp, a, b⟩) | hq
    · obtain ⟨i, hi, rfl⟩ := ByteVecKit.of_inRange hq
      exact FvPG.none_wr hpre (hR i hi)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      dsimp only at a b
      exact FvPG.win_q hpre (by omega) (by omega)
    · exact gxG_wr hpre hS1 hh1 hk1' c.sp hMv hq) hk2
  -- the loop's facts
  obtain ⟨hw, h112, h104⟩ := K1.hl.hd
  have hd2 : HdAt m st2.data.dmem hd := by
    refine ⟨hw.keep hso' fun p hp j hj hq => ?_, (wkN 112 4 (by decide) (by decide)).trans h112,
      (wkN 104 4 (by decide) (by decide)).trans h104⟩
    have hp1 : p.1 ≤ 264 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl
    exact gf (p.1 + j) (by omega) (by omega) (by rw [← FvPG.fa_eq]; exact hq)
  have hrd : RdAt m st2.data.dmem rest2 := by
    refine ⟨K1.rd.ws.keep hso' fun p hp j hj hq => ?_, K1.rd.le, K1.rd.sfx⟩
    have hp1 : 10608 ≤ p.1 ∧ p.1 ≤ 10616 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩
    exact gf (p.1 + j) (by omega) (by omega) (by rw [← FvPG.fa_eq]; exact hq)
  have hops := K1.hl.ops
  have hops2 : OpsAt st2.data.dmem (fa m 480) ops := by
    have hmem : capAt d1.dmem (fa m 480) ≠ 0 → (ptrAt d1.dmem (fa m 480), capAt d1.dmem (fa m 480) * 40) ∈
        RbG m d1.dmem hs.length (vb d1.dmem cap ptr ++ [(reg st.data .rax, 40)]) := fun h0 => by
      unfold RbG
      refine List.mem_append_left _ (List.mem_append_right _ ?_)
      rw [bufB480 hops h0]
      exact List.mem_singleton_self _
    exact ops_keepX hops hso' (fun i hi hq => gf (480 + i) (by omega) (by omega)
      (by rw [← FvPNode.fa_add]; exact hq)) (fun h0 i hi => hrb _ (hmem h0) i hi) fun h0 => hlv _ (hmem h0)
  have e14 : reg st2.data .r14 = reg st.data .rax := (hsv.1 .r14 rfl).trans c.r14
  refine ⟨hpc2, hB2, ⟨K1.hl.run, K1.hl.lt, hd2, hops2, hh2⟩, by rw [c.full]; exact hgt, hA.step, hrd,
    ((wkN 56 4 (by decide) (by decide)).trans (K1.wk 56 4 (by decide))).trans hA.s56,
    ((wkN 80 4 (by decide) (by decide)).trans (K1.wk 80 4 (by decide))).trans hA.s80, hA.pc32, hA.t16, hA.nw,
    ⟨cap, ptr, by rw [hvb, e14]; exact hS2, by rw [e14]; exact htg2, by rw [e14, hvb]; exact hrb2⟩,
    (hsv.1 .rbp rfl).trans c.rbp, (hsv.1 .r15 rfl).trans c.r15, ?_⟩
  rw [e14]
  refine rdec_shift K1.dec (fun i hi => hsb _ hRm i hi) fun b hb => ?_
  rw [hrb1] at hb
  exact ⟨hsb b (hvbm b hb), hlv b (hvbm b hb)⟩

end

end

end X86.Pilot.FvPH
