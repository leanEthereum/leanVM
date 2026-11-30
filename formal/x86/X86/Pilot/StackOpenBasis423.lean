module

public import X86.Pilot.StackOpenBasis423P
public import X86.Pilot.WdcRgKit
public import X86.Code.F.Grow_one_20

/-!
# `stack_open::open`'s basis: room for the new pattern (`h423`, 423 to 427; `h419`)

Walk `w423`: the count `L` below the patterns' capacity, to cut 427; or full, `grow_one(&frame 328)`: its
precondition by `PushKit.growPre` (`L ≤ c < 512`), back by `PushKit.growPost`, then `post427`. `h419` composes
`h419a` and `h423`.
-/

namespace X86.Pilot.StackOpenBasis

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.Reg0Alloc X86.Pilot.MallocKit
  X86.Pilot.GrowKit
  X86.Cfg X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenWalksN X86.Pilot.StackOpenWalksK X86.Code.F.Stack_open_open
  X86.Pilot.StackOpenHead X86.Pilot.StackOpenBasis309

@[expose] public section

section
variable [XHost] [AllocModel]

theorem h423 {C : Callees} {K k : Nat} (hp : Placed code k) (hK : 368 ≤ K)
    (hg : Spec (Labels.label X86.Code.F.Grow_one_20.sym) (GrowOne.PreNN 8 1048) (GrowOne.Post 8 1048)) {m : MachineData}
    (hpre : Pre C K m) {lam : V} {phi : List V} {c : Nat} {st : MachineState} (a : At423 C K k m lam phi c st) :
    Eventually stepX (At427 C K k m lam phi c) st := by
  have fx := a.f.fx
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨gM, gN, gA⟩ := stackPartE hpre (b := G m) (n := 5456) (by omega) (by omega)
  have hk := fx.bd.cf.kept
  have hal := hpre.al
  have hGa : (G m).toNat % 16 = 0 := by omega
  have ho := a.f.own
  have hcl := nt_le hpre
  have hc := a.f.lt
  have hL' : patL m c ≤ c := patsTo_len_le (claimsOf m) c
  have np : lenAt st.data.dmem (pH m) = patL m c := a.terms.np
  have hpl : lenAt st.data.dmem (pH m) ≤ capAt st.data.dmem (pH m) := ho.pats.vec.le
  have eP : pH m = at' (B m) 328 := at2 _ _ _
  have eH : (pH m).toNat = (rspOf m).toNat - 5416 + 328 := by rw [eP]; exact frame_nat' hpre (by decide)
  have eG : G m + BitVec.ofNat 64 360 = pH m := by rw [eP]; exact (aG hpre 328).symm
  let E := Env.ofMachine st.data [(G m, 5456)] (fun _ => 0) (Host.addrOf (k + 427)).toBitVec
  have hwf : E.WF := by env_with [⟨gM.of_kept hk, gN⟩] [hG, h0, h8]
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := fx.bd.rsp.trans (bG hpre)
  have hm : Match E SF st.data := by match_with using [SF] [hrsp] [hG, hal, h0, h8, hGa]
  have L360 : E.load 0 360 8 = word st.data.dmem (pH m) := by
    rw [load_eq (r := 0) rfl (gM.of_kept hk) (by decide), eG]
  have er14 : E.regs .r14 = BitVec.ofNat 64 (patL m c) := a.r14
  walk_keep hp w423 hwf a.pc hm as st1 hm1 hc1 hpc1
  all_goals cnd hc1
  · -- room
    ok_split w423_ok with kp0 sp0 mm0 kp1 di1 sp1 ra1 ww1 rg1
    have hww : writesWithin w423.S0 [] = true := by simp only [writesWithin, mm0, List.all_nil]
    have hd : st1.data.dmem = st.data.dmem :=
      dmem_ext fun q => (hm1.sameOutside_within hwf hww) q fun ⟨p, hp, _⟩ => by simp at hp
    have hsp : rspOf st1.data = rspOf st.data := by
      show st1.data.regs.get64 .rsp = _
      rw [reg_of hm1 sp0]
      exact (eval_ptr rfl 32).trans hrsp.symm
    have hne : patL m c ≠ capAt st.data.dmem (pH m) := fun h => hc1 (by
      rw [er14, L360, BitVec.toNat_ofNat, h]; exact Nat.mod_eq_of_lt (word _ _).isLt)
    obtain ⟨sb, hb, hnp⟩ := a.np
    have r15 : reg st1.data .r15 = reg st.data .r15 := reg_all hm1 kp0 (q := .r15) (by simp)
    refine .done _ ⟨hpc1, a.f.of_mem hd hsp hm1.df, by rw [hd]; exact a.terms, ?_, ?_, ?_, ?_, ?_,
      by rw [hd]; exact a.pi, a.ne, by rw [hd, r15]; exact a.cw,
      by rw [hd]; show patL m c < capAt st.data.dmem (pH m); omega,
      ⟨sb, hb.of_mem hd, by rw [hd, r15]; exact hnp⟩⟩
    · exact (reg_all hm1 kp0 (q := .rbx) (by simp)).trans a.rbx
    · exact (reg_all hm1 kp0 (q := .rbp) (by simp)).trans (by rw [hd]; exact a.rbp)
    · exact (reg_all hm1 kp0 (q := .r12) (by simp)).trans a.r12
    · exact (reg_all hm1 kp0 (q := .r13) (by simp)).trans a.r13
    · exact (reg_all hm1 kp0 (q := .r14) (by simp)).trans a.r14
  · -- full: `grow_one`
    ok_split w423_ok with kp0 sp0 mm0 kp1 di1 sp1 ra1 ww1 rg1
    have hfull : lenAt st.data.dmem (pH m) = capAt st.data.dmem (pH m) := by
      rw [er14, L360, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hc1
      rw [np]; exact hc1
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hf1' := soG hm1 hwf ww1 (g := G m) (sz := 5456) rfl rfl
    have hf1 : SameOutside st.data.dmem st1.data.dmem fun q => (G m).toNat + 24 ≤ q.toNat ∧
        q.toNat < (G m).toNat + 32 := hf1'.mono fun q ⟨p, hp, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact ⟨h1, h2⟩
    have hcf1 := cf_keepG hpre fx.bd.cf hf1' (by decide) hm1.df hk1
    have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 24 := by
      show st1.data.regs.get64 .rsp = _
      rw [reg_of hm1 sp1]; exact eval_ptr rfl 24
    have hs1 : (rspOf st1.data).toNat = (G m).toNat + 24 := by rw [hsp1, toNat_add_ofNat _ _ (by omega)]
    have hfS : SameOutside st.data.dmem st1.data.dmem (InStk K m) := hf1.mono fun q h =>
      stk_ofG hpre (lim := [(0, 24, 32)]) (by decide) q ⟨_, List.mem_singleton_self _, h⟩
    have hl1 := live_stk hpre hfS
    have hH1 : ∀ q, InRange (pH m) 24 q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq =>
        hf1 q fun h => by
      rw [inRange_iff (by rw [eH]; omega), eH] at hq; omega
    obtain ⟨hw1, hp1, hln1⟩ := hdr3 hH1
    have hc1' : capAt st1.data.dmem (pH m) = capAt st.data.dmem (pH m) := by unfold capAt; rw [hw1]
    have hb1 : blkAt st1.data.dmem (pH m) 1048 = blkAt st.data.dmem (pH m) 1048 := by unfold blkAt; rw [hc1']
    have hV1 : VecAt st1.data.dmem (pH m) 1048 := ho.pats.vec.keep hw1 hp1 hln1 hl1 hk1
    have hW : (GrowOne.W st1.data).toNat = (G m).toNat + 24 - (stack + 216) := by
      unfold GrowOne.W; rw [toNat_below (by omega), hs1]
    obtain ⟨wM, wN, wG⟩ := stackPartE hpre (b := GrowOne.W st1.data) (n := stack + 224) (by omega) (by omega)
    have hWS : ∀ q, InRange (GrowOne.W st1.data) (stack + 224) q → InStk K m q := fun q hq => by
      rw [inRange_iff wN] at hq
      exact ⟨by omega, by omega⟩
    have hv : reg st1.data .rdi = pH m := by
      show st1.data.regs.get64 .rdi = _
      rw [reg_of hm1 di1]; exact (eval_ptr rfl 360).trans eG
    have hmin : GrowAmortized.minNZ 1048 = 1 := by decide
    have hfit : ncap 1048 (capAt st1.data.dmem (pH m)) * 1048 ≤ 2 ^ 63 - 8 := by
      rw [hc1']; unfold ncap; rw [hmin]; omega
    obtain ⟨vM, vN, vG⟩ := stackPartE hpre (b := pH m) (n := 24) (by rw [eH]; omega) (by rw [eH]; omega)
    have hvW : Apart (pH m) 24 (GrowOne.W st1.data) (stack + 224) := by
      unfold Apart; rw [eH, hW]; omega
    have hkm1 := hk.trans hk1
    have hP : GrowOne.PreNN 8 1048 st1.data := growPre hv hV1 hfit (by omega) (by omega)
      (wM.of_kept hkm1) wN wG (vM.of_kept hkm1) vN vG hvW (fun h0' => by
        rw [hc1'] at h0'; rw [hc1', hp1]
        exact apart_nb (Nat.mul_pos (Nat.pos_of_ne_zero h0') (by decide)) (by omega) fun q h1 h2 => by
          have := inStk_mE hpre (hWS q h2)
          rw [(ho.pats.blk h1).2.1] at this; exact absurd this (by decide))
      (hm1.df.trans (fx.bd.cf.df.trans hpre.stk.df))
    have hgp := fun d' (hq : GrowOne.Post 8 1048 st1.data d') => growPost (w := 131) hv hV1
      (by rw [hln1, hc1']; exact hfull) hfit (by decide) rfl (by decide) (vM.of_kept hkm1) vN vG hvW wN hq
    have hXq : ∀ q, InStk K m q → (B m).toNat + 5368 ≤ q.toNat → ¬(InRange (pH m) 16 q ∨
        InRange (ptrAt st1.data.dmem (pH m)) (blkAt st1.data.dmem (pH m) 1048) q ∨ st1.data.dmem.get? q = none ∨
        InRange base size q ∨ InRange (GrowOne.W st1.data) (stack + 216) q) := fun q hs hq hx => by
      have hmE := inStk_mE hpre hs
      rcases hx with hx | hx | hx | hx | hx
      · rw [inRange_iff (by rw [eH]; omega), eH] at hx; omega
      · rw [hp1, hb1] at hx
        rw [(ho.pats.blk (inOld_blk hx)).2.1] at hmE; exact absurd hmE (by decide)
      · have := hkm1 q hmE; rw [hx] at this; exact absurd this (by decide)
      · exact inStk_base hpre hs hx
      · rw [inRange_iff (wN.mono (by omega))] at hx; omega
    refine CallFrame.free hcf1 hpc1 hg hP
      (X := fun q => InRange (pH m) 16 q ∨
        InRange (ptrAt st1.data.dmem (pH m)) (blkAt st1.data.dmem (pH m) 1048) q ∨ st1.data.dmem.get? q = none ∨
        InRange base size q ∨ InRange (GrowOne.W st1.data) (stack + 216) q)
      (Rf := InRange (ptrAt st1.data.dmem (pH m)) (blkAt st1.data.dmem (pH m) 1048)) (fun d' hq => ?_) ?_
      fun st2 hpc2 hsp2 hq hcfo hcs => ?_
    · obtain ⟨-, -, -, -, hMv, hF, hS⟩ := hgp d' hq
      refine ⟨hF.mono fun q hx => ?_, hS⟩
      rcases hx with hx | hx | hx | hx | hx
      · exact .inl hx
      · exact .inr (.inl hx)
      · by_cases ho' : InRange (ptrAt st1.data.dmem (pH m)) (blkAt st1.data.dmem (pH m) 1048) q
        · exact .inr (.inl ho')
        · have e : ptrAt d'.dmem (pH m) + BitVec.ofNat 64 (q - ptrAt d'.dmem (pH m)).toNat = q := by
            rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
          have hn := hMv.2.2.2.2.2.2.1 _ hx (by rw [e]; exact ho')
          rw [e] at hn
          exact .inr (.inr (.inl hn))
      · exact .inr (.inr (.inr (.inl hx)))
      · exact .inr (.inr (.inr (.inr hx)))
    · intro p hp i hi
      simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
      obtain ⟨o1, o2⟩ : 5368 ≤ p.1 ∧ p.1 ≤ 5416 := by
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      have hs := stkR hpre (o := p.1) (n := 8) (by omega) (inR hi)
      refine hXq _ hs ?_
      have e := frame_nat' hpre (o := p.1) (by omega)
      show (B m).toNat + 5368 ≤ (at' (B m) p.1 + BitVec.ofNat 64 i).toNat
      rw [toNat_add_ofNat _ _ (by omega), e]; omega
    · obtain ⟨hV2, hcap2, hlen2, -, hM2, hF2, hS2⟩ := hgp _ hq
      have hcap2' : capAt st.data.dmem (pH m) < capAt st2.data.dmem (pH m) := by
        rw [hcap2, hc1']; unfold ncap; omega
      rw [hp1, hb1, hc1', ← hc1', ← hcap2] at hM2
      rw [hp1, hb1] at hF2 hS2 hcfo
      rw [hc1', ← hc1', ← hcap2] at hF2
      exact .done _ (post427 hK hpre a hf1 hk1 hsp1 (reg_all hm1 kp1 (q := .rbx) (by simp))
        (reg_all hm1 kp1 (q := .rbp) (by simp)) (reg_all hm1 kp1 (q := .r12) (by simp))
        (reg_all hm1 kp1 (q := .r13) (by simp)) (reg_all hm1 kp1 (q := .r14) (by simp))
        (reg_all hm1 kp1 (q := .r15) (by simp)) hfull (by omega) hpc2 hsp2 hV2 hcap2' (by rw [hlen2, hln1]) hM2
        hF2 hS2.2.1 (regInv_grow (Reg0Alloc.regInv_same fx.bd.ri hl1 hk1) hP.pre hq (by decide)) hcfo hcs)

/-- **The block's word, `grow_one` of the patterns when full** (419 to 427). -/
theorem h419 {C : Callees} {K k : Nat} (hp : Placed code k) (hK : 368 ≤ K)
    (hg : Spec (Labels.label X86.Code.F.Grow_one_20.sym) (GrowOne.PreNN 8 1048) (GrowOne.Post 8 1048)) : H419 C K k :=
  fun _ hpre _ _ _ _ a => Eventually.bind (h419a hp hpre a) fun _ a1 => h423 hp hK hg hpre a1

end

end

end X86.Pilot.StackOpenBasis
