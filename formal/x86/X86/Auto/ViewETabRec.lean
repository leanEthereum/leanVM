module

public import X86.Auto.ETabRec
public import X86.Auto.ViewETab
public meta import X86.Auto.ETabWalks
public meta import X86.Sym

/-!
# `multilinear::eq_table`'s recursive call with views

`recStep`'s statement, proved with the view layer: the cut's cells (`sepF`, `low` fresh), the leaf's write of the
return slot (`At2H.leafEff0`), the callee's cells matched (`Sep.join`, `Sep.sub`, `preV`), its effect framed
(`postV`, `Sep.frame`), `high` fresh and live (`Sep.fresh`, `Live.adds`).
-/

namespace X86.Auto.ETab

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Auto.V
  X86.Code.F.Multilinear_eq_table_522dbc3e
open X86.Pilot.EqTableSerial (El mulEl eqT TblAt rP nOf rV lenOf szOf)
open X86.Pilot.EqTab (eqTab Z K Tbl)
open X86.End (numThreadsAddr inTaskAddr stackWin)

@[expose] public section

section
variable [XHost] [AllocModel] {k D : Nat} {m : MachineData}

/-- **The recursive call** (`recStep`'s statement). -/
theorem recStepV (hp : Placed code k) (hx : ExtFs) (hpre : Pre D m) (ha : Amb (Z D (nOf m)) m) (ih : IH D m)
    {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState} (hJ : J1 m J)
    (hJa : JAll m J st.data.dmem) (hA : At2H k m 96 (Ow D m ++ J) cA (InvA m) g st)
    (hfs : st.data.regs.fsBase = m.regs.fsBase) :
    Eventually (stepX) (fun st2 => ∃ J' g', J1 m J' ∧ JAll m J' st2.data.dmem ∧
      At2H k m 96 (Ow D m ++ J') cB (InvB m) g' st2) st := by
  obtain ⟨⟨h18, h19, h16⟩, q, hL, hR⟩ := id hA.p
  refine At2H.walkFs hx hp hA wA (by walk_ret) ⟨fun st1 hl hfs1 => ?_, trivial⟩
  have h := hpre.old
  have hm := hl.1
  -- the arguments and the numbers
  have hdi : EqTableSerial.outOf st1.data = Fb m + BitVec.ofNat 64 32 :=
    At2H.reg0 hA rfl hm (r := .rdi) 32 (by decide +kernel)
  have hrs : rspOf st1.data = Fb m := (At2H.reg0 hA rfl hm (r := .rsp) 0 (by decide +kernel)).trans (BitVec.add_zero _)
  have hsi : reg st1.data .rsi = reg m .rsi + BitVec.ofNat 64 160 :=
    (hm.regs .rsi (.bin .add .W64 (.lit 160) (.var 19)) (by decide +kernel)).trans
      (by rw [ev_bin, ev_var, ev_lit, vars_envAt, h19, ap_add, BitVec.add_comm])
  have hrP : rP st1.data = rP m + BitVec.ofNat 64 160 := hsi
  have hdx : reg st1.data .rdx = reg m .rdx + BitVec.ofNat 64 18446744073709551606 :=
    (hm.regs .rdx (.bin .add .W64 (.var 18) (.lit 18446744073709551606)) (by decide +kernel)).trans
      (by rw [ev_bin, ev_var, ev_lit, vars_envAt, h18, ap_add])
  have hn1 : nOf st1.data = nOf m - 10 := by
    unfold EqTableSerial.nOf at *
    rw [hdx, BitVec.toNat_add]
    unfold reg at *
    simp only [BitVec.toNat_ofNat]
    omega
  have hzr := EqTab.z_rec D (n := nOf m) (by omega)
  have hzc := z_eq D m
  have hK : (K D m).toNat = (rspOf m).toNat - Z D (nOf m) := toNat_below h.sp
  have hFb : (Fb m).toNat = (rspOf m).toNat - 96 := toNat_below (by have := h.sp; omega)
  have hwn := h.wNw
  unfold NoWrap at hwn
  have hn58 := h.n58
  have hal := h.al
  have hsp := h.sp
  have hia : inTaskAddr st1.data = inTaskAddr m := by unfold inTaskAddr; rw [hfs1, hfs]
  have hKd : (K D st1.data).toNat = (rspOf m).toNat - 96 - Z D (nOf m - 10) := by
    unfold K; rw [hn1, hrs, toNat_below (by rw [hFb]; omega), hFb]
  -- the views: the cut's, the leaf's (the return slot written), the window joined with the return slot
  have hS := Sep.fresh (sepF hpre) ((sepF hpre).kept hA.kept) hL.b.fr
  have hF1 : All2 (WIn (ownA D m q)) [1] [(fb m 96 + BitVec.ofNat 64 0, 8 - 0)] :=
    .cons ⟨_, rfl, wi_off (by show (Fb m).toNat + 8 ≤ 2 ^ 64; omega) (by decide) (by decide)⟩ .nil
  obtain ⟨hE, hE'⟩ := At2H.leafEff0 hA rfl hm (L := [(0, 0, 8)]) (by decide +kernel) (by decide)
  obtain ⟨hS1, hk1, -⟩ := hS.frame hE hF1
  have hLv : Live (live m.dmem) st1.data.dmem [(q, 16384)] := Live.leaf ⟨fun b hb => by
    rw [List.mem_singleton.mp hb]; exact hL.b.lv, fun p hp => hR p (by simpa using hp)⟩ hE' (hS.foot hF1)
  have hSj := Sep.join hS1 (by omega) (h.wG.mono (by omega) (Nat.le_refl _))
  have hwK : ∀ l ≤ 8, Wi (K D st1.data, Z D (nOf st1.data) + l) (K D m, stack + cw D m + 8) := fun l hl =>
    ⟨by dsimp only; omega, by dsimp only; rw [hn1]; omega⟩
  have hk := hA.kept.trans (hm.kept hA.wf)
  have hs := leafSame hA hJ (win hpre) rfl rfl rfl (by decide +kernel) (At2H.leafFoot hA hm)
  have hro := roSame hpre hs hk
  have ho1 : (K D m).toNat ≤ (EqTableSerial.outOf st1.data).toNat := by
    rw [hdi, toNat_add_ofNat _ _ (by omega)]; omega
  have ho2 : (EqTableSerial.outOf st1.data).toNat + 24 ≤ (K D m).toNat + (Z D (nOf m) + 8) := by
    rw [hdi, toNat_add_ofNat _ _ (by omega)]; omega
  refine (At2H.callOAt hA hJ (win hpre) ih recOk rfl (K := Z D (nOf st1.data))
    (by rw [hn1]; unfold cw; unfold Z at hzr ⊢; omega) hl (fun _ _ hdf _ _ _ _ _ => ⟨⟨preV
      (hSj.sub (I := [0, 2]) (J := [6, 7, 8, 9, 10]) (by decide)
        (.cons ⟨_, rfl, hwK 8 (Nat.le_refl _)⟩ (.cons ⟨_, rfl, by rw [hdi]; exact wi_refl _⟩ .nil))
        (.cons ⟨_, rfl, by rw [hrP, hn1]; exact wi_off h.rNw (by omega) (by omega)⟩
          (.cons ⟨_, rfl, wi_refl _⟩ (.cons ⟨_, rfl, wi_refl _⟩ (.cons ⟨_, rfl, wi_refl _⟩
            (.cons ⟨_, rfl, wi_refl _⟩ .nil))))) (by decide))
      (by rw [hrs, hn1, hFb]; omega) (by rw [hrs, hFb]; omega) (by rw [hn1]; omega) (by rw [hn1]; omega)
      (twAt hpre hro) (hdf.trans h.df) h.z32 (apart_in ha.numWin ho1 ho2)
      (by rw [hia]; exact fun hi => ha.inTaskWin ((inRange_iff hwn).mpr (by
        have := (inRange_iff (by unfold NoWrap at *; omega)).mp hi; omega)))
      (by rw [hia]; exact hpre.ti),
      ambAt hpre ha hs (hfs1.trans hfs) (fun x n hx => hLv.amb (fun b hb p hp => by
        rw [List.mem_singleton.mp hb] at hp; exact fresh_none hL.b.fr.1 hL.b.fr.2.1 hp) hx)
        (show (K D m).toNat ≤ (K D st1.data).toNat by rw [hKd]; omega)
        (show (K D st1.data).toNat + (Z D (nOf st1.data) + 8) ≤ (K D m).toNat + (Z D (nOf m) + 8) by
          rw [hKd, hn1]; omega)⟩, by rw [hn1]; omega⟩)
    (fun st2 _ hq => ?_)).mono fun st2 ⟨J', hJ', hJJ, hB⟩ =>
      ⟨J', _, hJ', jallCall hJa (leafNone hpre hA rfl rfl (by decide +kernel) hm) hJJ, hB⟩
  -- back: the frame rule, `high` fresh and live
  have hE2 := postV hq
  obtain ⟨hS3, hk3, -⟩ := hSj.frame hE2 (I := [2, 0])
    (.cons ⟨_, rfl, by rw [hdi]; exact wi_refl _⟩ (.cons ⟨_, rfl, by simpa using hwK 0 (by omega)⟩ .nil))
  have hS4 := Sep.fresh hSj hS3 hq.1.2.2.2.2.1
  have hLv2 := hLv.adds hq.2
  have hqh : Apart q 16384 (EqTableSerial.blk st1.data st2.data) (16 * hn m) := by
    have := (hS4.ap_own (i := 5) (j := 6) rfl rfl (by decide)).apart (by dsimp only; omega) (by
      unfold szOf lenOf; dsimp only; have := Nat.two_pow_pos (nOf st1.data); omega)
    unfold szOf lenOf at this; rw [hn1] at this; exact this
  have hne : EqTableSerial.blk st1.data st2.data ∉ [q] := fun e => by
    have := Nat.two_pow_pos (nOf m - 10)
    rw [List.mem_singleton.mp e] at hqh; unfold Apart hn at hqh; omega
  refine ⟨hE2.callO fun c hc a ha' => ?_, hq.1.2.2.2.2.2.2.2.2.2,
    ⟨⟨by auto_ghosts; exact h18, by auto_ghosts; exact h19, h16⟩, q, _,
      Low.keep hL ((hk1 2 _ rfl (by decide)).trans (hk3 1 _ rfl (by decide)))
        (by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega)
        ((hk1 6 _ rfl (by decide)).trans (hk3 5 _ rfl (by decide)))
        (hS4.cell (c := (q, 16384)) (by simp)).1
      (hLv2.blk (q, 16384) (by simp)), High.ofPost hpre hq hdi hn1 hrP h16 hk hro (hLv.rest _ (by simpa using hne)),
    hqh, fun p hp => hLv2.rest p (by simpa using hp)⟩⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact .inl (At2H.inLim0 hA rfl (lo := 32) (hi := 56) (List.mem_singleton_self _) (by decide)
      (by rw [hdi] at ha'; exact ha'))
  · exact .inr ha'

end

end

end X86.Auto.ETab
