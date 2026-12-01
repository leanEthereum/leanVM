module

public import X86.Auto.PfFT
public import X86.Auto.ViewLoop
public meta import X86.Auto.PfFCuts
public meta import X86.Sym

/-!
# `Keccak256_path_fold_ec9af614`: the turn's end and the return
-/

namespace X86.Auto.PfF

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot
open X86.Pilot.ADCallees (Strm vecV hPush)
open X86.Pilot.MallocKit (W)
open X86.Auto.Pfx (Dg dgAt dgB)
open X86.Auto.PfFC (cE cH cM cB cD cR cC cR2 cI named vH vB vP vC vI vT bornC)
open X86.Code.F.Keccak256_path_fold_ec9af614

@[expose] public section

section
variable [XHost] [AllocModel] {k : Nat} {hs : List Strm} {m : MachineData}

/-- The return address over the erased entry: the hints' cells miss its slot. -/
theorem retE0 (hp : PreV hs m) : X86.retOf (E0 hs m) = X86.retOf m := by
  have hn : (W FR m).toNat + (stack + 1312 + 8) ≤ 2 ^ 64 := hp.hv.sep.nw (W FR m, stack + FR + 8) (by simp [own])
  have h' : stack + 1312 ≤ (rspOf m).toNat := hp.sp
  have hX : ∀ i < 8, ¬ XH hs m (rspOf m + BitVec.ofNat 64 i) := fun i hi h =>
    hp.hv.outX (iH := 3) rfl (.inl ⟨0, rfl, by decide⟩) (c := (W FR m, stack + FR + 8))
      (a := rspOf m + BitVec.ofNat 64 i)
      (by
        show InRange (W FR m) (stack + 1312 + 8) _
        have e1 : (W FR m).toNat = (rspOf m).toNat - (stack + 1312) := toNat_below h'
        have e2 : (rspOf m + BitVec.ofNat 64 i).toNat = (rspOf m).toNat + i := toNat_add_ofNat _ _ (by
          omega_only [hn, e1, h', hi])
        rw [inRange_iff (by show (W FR m).toNat + (stack + 1312 + 8) ≤ 2 ^ 64; omega_only [hn])]
        show (W FR m).toNat ≤ _ ∧ _ < (W FR m).toNat + (stack + 1312 + 8)
        omega_only [e1, e2, h', hi]) h
  unfold X86.retOf
  change Int64.ofBitVec (BitVec.ofInt 64 ((Mem.loadInt (eraseM m (XH hs m)).dmem (rspOf m) 8).getD 0)) = _
  rw [loadInt_congr (fun i hi => eraseM_out (hX i hi))]

/-- The function's return. -/
def Ret (hs : List Strm) (m : MachineData) (st : MachineState) : Prop :=
  st.pc = X86.retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ PostV hs m st.data

/-- **The turn's end**: the next turn or the return. -/
theorem tailStep (hp : Placed code k) (hpre : PreV hs m) {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2H k (E0 hs m) 232 (allocO m 232 cW ++ J) PfFC.cT (IT hs m) g st) :
    Eventually (stepX) (fun st' => Ret hs m st' ∨ ∃ g', At2H k (E0 hs m) 232 (allocO m 232 cW ++ J) cH
      (InvH' hs m) g' st' ∧ (g' 18).toNat = (g 18).toNat + 1) st := by
  have hal : (rspOf (E0 hs m) - BitVec.ofNat 64 232).toNat % 2 ^ 4 = 0 := halF (m := m) hpre
  obtain ⟨hz, h19, h21, h22, h23, hV, hM, hcur, hK, h32, h34⟩ := id hA.p
  have hg32 : (g 32).toNat = 9 - (g 18).toNat := by
    rw [h32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hao : (BitVec.allOnes 64).toNat = 2 ^ 64 - 1 := by simp
  have hg1 : (g 18 + 1#64).toNat = (g 18).toNat + 1 := by
    have := (g 18).isLt
    exact toNat_add_ofNat _ _ (by omega)
  refine At2H.walkA hp hA rfl hal vT (by walk_ret) ?_
  auto_leaves
    (auto_retW hA [1, 2]
     conds hc []
     have hz9 : (g 18).toNat = 9 := by omega_only [hc, hg32, hao, hz]
     refine .inl ⟨h1.trans (retE0 hpre), h2, ?_⟩
     have hb2 : (PfFC.cT.envAt k g st.data).regions[2]? = some (g 5, 16) := by
       show (PfFC.cT.regions g)[2]? = _
       rw [Cut.regions_get, show PfFC.cT.rs[2]? = some (5, 16) from rfl]
       rfl
     have hb1 : (PfFC.cT.envAt k g st.data).regions[1]? = some (g 4, 16) := by
       show (PfFC.cT.regions g)[1]? = _
       rw [Cut.regions_get, show PfFC.cT.rs[1]? = some (4, 16) from rfl]
       rfl
     have e4 : g 4 = curOf m := Fixed.rsi (m0 := E0 hs m) hA.fixed
     have e5 : g 5 = outOf m := Fixed.rdi (m0 := E0 hs m) hA.fixed
     have hcm : Mapped st.data.dmem (g 4) 16 := by
       rw [e4]; exact hV.sep.map (curOf m, 16) (by simp [ownS, own])
     have hnwO : NoWrap (outOf m) 16 := hV.sep.nw (outOf m, 16) (by simp [ownS, own])
     have lim : limOf vT.S1 = [(2, 8, 16), (2, 0, 8)] := by decide +kernel
     have hw0 : word st'.data.dmem (outOf m) = word st.data.dmem (curOf m) := by
       have := V.wordN_leaf hm hA.wf hb2 (o := 0) (n := 8) (by omega) (by omega)
       rw [show loadSym vT.S1.mem 2 0 8 = .load 1 0 8 by decide +kernel,
         V.ev_loadN (k := k) (c := PfFC.cT.toCut) hb1 hcm (by omega), e5, e4,
         show BitVec.ofNat 64 0 = 0#64 from rfl] at this
       simp only [BitVec.add_zero] at this
       exact this
     have hw8 : word st'.data.dmem (outOf m + BitVec.ofNat 64 8) = word st.data.dmem (curOf m + BitVec.ofNat 64 8) := by
       have := V.wordN_leaf hm hA.wf hb2 (o := 8) (n := 8) (by omega) (by omega)
       rw [show loadSym vT.S1.mem 2 8 8 = .load 1 8 8 by decide +kernel,
         V.ev_loadN (k := k) (c := PfFC.cT.toCut) hb1 hcm (by omega), e5, e4] at this
       exact this
     have hs : SameOutside st.data.dmem st'.data.dmem (fun a => ∃ c ∈ [(outOf m, 16)], In c a) := by
       refine (hm.sameOutside_within hA.wf (writesWithin_limOf _)).mono fun a ⟨p, hp, b, sz, hb, h1, h2⟩ => ?_
       rw [lim] at hp
       simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
       refine ⟨(outOf m, 16), List.mem_singleton_self _, ?_⟩
       show InRange (outOf m) 16 a
       rw [inRange_iff hnwO, ← e5]
       rcases hp with rfl | rfl
       all_goals
         rw [hb2] at hb
         obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
         dsimp only at h1 h2
         omega
     have hcur9 : dgAt st.data.dmem (curOf m) = foldZ m 10 := by rw [hcur, hz9]
     have hF : All2 (WIn (ownS m)) [3] [(outOf m, 16)] := .cons ⟨_, rfl, wi_refl _⟩ .nil
     have hM1 := hM.mono (F' := Fw m ++ [(outOf m, 16)]) fun a ⟨c, hc, h⟩ => ⟨c, List.mem_append_left _ hc, h⟩
     obtain ⟨hV', hM', -, -, -⟩ := HintsV.leafM hV hM1 hF hs (hm.kept hA.wf) (iH := 4) rfl (by decide)
       (fun a ⟨c, hc, h⟩ => .inl ⟨c, List.mem_append_right _ hc, h⟩)
     rw [hz9] at hV' hM'
     refine ⟨?_, HintsEff.ofV hV' hM', fun r hr => h3.1 r hr, h3.2.2⟩
     unfold rootOf
     show dgAt st'.data.dmem (outOf m) = foldZ m 10
     rw [← hcur9]
     exact Prod.ext hw0 hw8)
    (refine leafToHD hA (σ0 := Skel.idσ [21, 22, 23]) (B := cH) (P' := InvH' hs m) (by decide +kernel)
       fun st' hm hc => ⟨fun q hq b n hb => ?_, ?_, fun hB => ?_⟩
     · conds hc []
       have h9 : (g 18).toNat + 1 < 10 := by omega_only [hc, hg32, hao, hz]
       have hr : (cH : Cut2H).hregs = [(4, 0), (5, 2), (6, 3)] := rfl
       rw [hr] at hq
       simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
       rcases hq with rfl | rfl | rfl <;> rw [Cut.regions_get] at hb <;>
         simp only [show (cH : Cut2H).rs = [(17, 240), (4, 16), (5, 16), (9, 24), (19, 16), (22, 8), (23, 8)] from rfl,
           List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
           Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb
       · refine ⟨(g 2, 160), rfl, ?_⟩
         unfold Within
         auto_ghosts
         have hn := hV.sep.nw (pathOf m, 160) (by simp [ownS, own])
         unfold NoWrap at hn
         rw [show g 2 = pathOf m from Fixed.rcx (m0 := E0 hs m) hA.fixed, h34, h19]
         dsimp only at hn ⊢
         bv_omega
       · refine ⟨(g 22, 8), rfl, ?_⟩
         unfold Within
         auto_ghosts
         exact ⟨Nat.le_refl _, Nat.le_refl _⟩
       · refine ⟨(g 23, 8), rfl, ?_⟩
         unfold Within
         auto_ghosts
         exact ⟨Nat.le_refl _, Nat.le_refl _⟩
     · conds hc []
       have h9 : (g 18).toNat + 1 < 10 := by omega_only [hc, hg32, hao, hz]
       have hd : st'.data.dmem = st.data.dmem := dmem_eq hm hA.wf (by decide +kernel)
       unfold InvH'
       rw [hd]
       auto_ghosts
       simp only [hg1]
       refine ⟨h9, by rw [h34, h19]; bv_omega, h21, h22, h23, hV, hM, hcur, hK, ?_⟩
       rw [h32]
       bv_omega
     · exact .inr ⟨_, hB, hg1⟩)
    (fail "no call")

/-- **The contract**: the entry, then ten turns (`malloc`, the block's writes, `Hints::push`, the address words,
`th`, the turn's end). -/
theorem spec (hp : Placed code k) (hlibc : Alloc.Libc)
    (hpush : ∀ hs' : List Strm, Spec (Labels.label X86.Code.F.Push_e369d0fd.sym) (HintsPush.PreV 1088 hs')
      (HintsPush.PostV 1088 hs'))
    (hth : Spec (Labels.label X86.Code.F.Hash_th_f887c0e6.sym) HashTh.Pre HashTh.Post) (hs : List Strm) :
    Spec (Host.addrOf k) (PreV hs) (PostV hs) := fun m hpre =>
  (entry' hp hpre).bind fun _ ⟨J, hJ, g, hH⟩ =>
  Sym.loop (Q := Ret hs m) (fun n st => ∃ J, J1 (E0 hs m) J ∧ ∃ g, n = 10 - (g 18).toNat ∧
      At2H k (E0 hs m) 232 (allocO m 232 cW ++ J) cH (InvH' hs m) g st)
    (fun _ _ ⟨J0, hJ0, g0, hn, hH0⟩ =>
      (stepM hp hpre hlibc hJ0 hH0).bind fun _ ⟨J1, hJ1, g1, hM, e1⟩ =>
      let ⟨g2, hB, e2⟩ := carveB hM
      (stepPush hp hpre hpush hJ1 hB).bind fun _ ⟨J2, hJ2, g3, hP, e3⟩ =>
      (toR hp hpre hJ2 hP).bind fun _ ⟨J3, hJ3, g4, hR, e4⟩ =>
      (toR2 hp hpre hR).bind fun _ ⟨g5, hR2, e5⟩ =>
      let ⟨g6, hI, e6⟩ := toI hR2
      (stepTh hp hpre hth hJ3 hI).bind fun _ ⟨J4, hJ4, g7, hT, e7⟩ =>
      (tailStep hp hpre hT).mono fun _ h => h.elim .inl fun ⟨g8, hH8, hi⟩ =>
        .inr ⟨10 - (g8 18).toNat, by
          have h0 := hH0.p.1
          have h1 : g7 18 = g0 18 := by rw [e7, e6, e5, e4, e3, e2, e1]
          rw [h1] at hi
          omega, J4, hJ4, g8, rfl, hH8⟩)
    ⟨_, hJ, g, rfl, hH⟩

end

end

end X86.Auto.PfF
