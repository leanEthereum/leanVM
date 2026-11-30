module

public import X86.Pilot.StackOpenBasis400P
public import X86.Pilot.WdcRgKit

/-!
# `stack_open::open`'s basis: a match (`h400`, 400 to 442)

Walk `w400` (pattern `j`'s claims' header at R15, region 1): room, to `At409`; or full, `grow_one(R15)`: its
precondition by `PushKit.growPre` (the length at most `c`: `patsTo_cl`), back by `PushKit.growPost`; the block moved
(`pat_grow`), `Fix353` from the base (`Fix353.moveF`); walk `w407` to `At409`. Then `h409`.
-/

namespace X86.Pilot.StackOpenBasis

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.Reg0Alloc X86.Pilot.MallocKit
  X86.Pilot.GrowKit
  X86.Cfg X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenWalksM X86.Code.F.Stack_open_open X86.Pilot.StackOpenHead
  X86.Pilot.StackOpenBasis309

@[expose] public section

/-- `RawVec<&MerklePath>::grow_one`, the copy for `Vec<usize>`. -/
def growML : Label :=
  "_RNvMs7_NtCsaWpKMZoDXGk_5alloc7raw_vecINtB5_6RawVecRNtNtCskJOmfFTGJj7_8verifier6merkle10MerklePathE8grow_oneBR_"

section
variable [XHost] [AllocModel]

theorem s400 {C : Callees} {K k : Nat} (hp : Placed code k) (hK : 368 ≤ K)
    (hg : Spec (Labels.label growML) (GrowOne.PreNN 8 8) (GrowOne.Post 8 8)) {m : MachineData} (hpre : Pre C K m)
    {lam : V} {phi : List V} {c j : Nat} {st : MachineState} (a : At400 C K k m lam phi c j st) :
    Eventually stepX (At409 C K k m lam phi c j) st := by
  have fx := a.f.fx
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨gM, gN, gA⟩ := stackPartE hpre (b := G m) (n := 5456) (by omega) (by omega)
  have hk := fx.bd.cf.kept
  have hal := hpre.al
  have hGa : (G m).toNat % 16 = 0 := by omega
  have hcl := nt_le hpre
  have hc := a.f.lt
  have hLc := patsTo_len_le (claimsOf m) c
  have hjL := a.jl
  have hL' : patL m c ≤ c := hLc
  have ho := a.f.own
  have np : lenAt st.data.dmem (at' (at' (B m) 304) 24) = patL m c := a.terms.np
  have hjP : j < lenAt st.data.dmem (at' (at' (B m) 304) 24) := by omega
  have hpl := ho.pats.vec.le
  have hcP : capAt st.data.dmem (at' (at' (B m) 304) 24) ≠ 0 := by omega
  obtain ⟨-, -, pM, pN, pA, -⟩ := ho.pats.vec.own hcP
  have pN' := pN
  unfold NoWrap at pN'
  have oJ : OwnV m st.data.dmem (patV st.data.dmem (at' (B m) 304) j) 8 := ho.patCl j hjP
  have hjl := oJ.vec.le
  have hjc := oJ.vec.capOk
  -- the length at most `c`
  have hLj : lenAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j) ≤ c := by
    have h1 := congrArg List.length (a.terms.pat j hjL).1
    simp only [List.length_map, vecW, wsAt, List.length_range] at h1
    have h2 := patsTo_cl (claimsOf m) c j hjL
    change lenAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j) = _ at h1
    simp only [tAt, termsAt] at h1
    omega
  have hpb : 1048 * j + 1048 ≤ capAt st.data.dmem (at' (at' (B m) 304) 24) * 1048 := by
    have := Nat.mul_le_mul_left 1048 (show j + 1 ≤ capAt st.data.dmem (at' (at' (B m) 304) 24) by omega); omega
  have ePV : (patV st.data.dmem (at' (B m) 304) j).toNat =
      (ptrAt st.data.dmem (at' (at' (B m) 304) 24)).toNat + 1048 * j := toNat_add_ofNat _ _ (by omega)
  obtain ⟨hM, hN⟩ := part_ok pM pN (Kept.refl _) (b := patV st.data.dmem (at' (B m) 304) j) (n := 24)
    (by omega) (by omega)
  have inH : ∀ q, InRange (patV st.data.dmem (at' (B m) 304) j) 24 q →
      InBlk st.data.dmem (at' (at' (B m) 304) 24) 1048 q := fun q hq =>
    inR_shift (o := 1048 * j) hq (by omega)
  have aG1 := apart_G hpre (a := patV st.data.dmem (at' (B m) 304) j) (n := 24) (by decide) fun q h hs => by
    have h1 := stack_mE hpre hs
    rw [(ho.pats.blk (inH q h)).2.1] at h1
    exact absurd h1 (by decide)
  unfold Apart at aG1
  let E := Env.ofMachine st.data [(G m, 5456), (patV st.data.dmem (at' (B m) 304) j, 24)] (fun _ => 0)
    (Host.addrOf (k + 407)).toBitVec
  have hwf : E.WF := by
    env_with [⟨gM.of_kept hk, gN⟩, ⟨hM, hN⟩] [hG, h0, h8, ePV, aG1]
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := fx.bd.rsp.trans (bG hpre)
  have e1 : E.base 1 = patV st.data.dmem (at' (B m) 304) j := Env.base_eq rfl
  have hr15 : reg st.data .r15 = patV st.data.dmem (at' (B m) 304) j := by
    rw [a.r15]; unfold patV; rw [patP]
  have hm : Match E S400 st.data := by
    match_with using [S400] [hrsp] [hG, hal, h0, h8, hGa, ePV]
  have L16 : E.load 1 16 8 = word st.data.dmem (patV st.data.dmem (at' (B m) 304) j + BitVec.ofNat 64 16) := by
    rw [load_eq (r := 1) rfl hM (by decide)]
  have L0 : E.load 1 0 8 = word st.data.dmem (patV st.data.dmem (at' (B m) 304) j) := by
    rw [load_eq (r := 1) rfl hM (by decide), show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  walk_keep hp w400 hwf a.pc hm as st1 hm1 hc1 hpc1
  all_goals cnd hc1
  · -- room: to 409
    ok_split w400_ok with kp0 r140 sp0 mm0 kp1 di1 r121 r131 r141 sp1 ra1 ww1 rg1
    have hww : writesWithin w400.S0 [] = true := by simp only [writesWithin, mm0, List.all_nil]
    have hd : st1.data.dmem = st.data.dmem :=
      dmem_ext fun q => (hm1.sameOutside_within hwf hww) q fun ⟨p, hp, _⟩ => by simp at hp
    have hsp : rspOf st1.data = rspOf st.data := by
      show st1.data.regs.get64 .rsp = _
      rw [reg_of hm1 sp0]
      exact (eval_ptr rfl 32).trans hrsp.symm
    have hne : lenAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j) ≠
        capAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j) := fun h => hc1 (by rw [L16, L0]; exact h)
    refine .done _ ⟨hpc1, a.f.of_mem hd hsp hm1.df, by rw [hd]; exact a.terms, ?_, ?_, ?_, ?_, ?_, ?_, hjL, a.ne,
      a.hit, by rw [hd]; omega⟩
    · exact (reg_all hm1 kp0 (q := .rbx) (by simp)).trans a.rg.rbx
    · exact (reg_all hm1 kp0 (q := .rbp) (by simp)).trans (by rw [hd]; exact a.rg.rbp)
    · exact (reg_all hm1 kp0 (q := .r12) (by simp)).trans (by rw [hd]; exact a.rg.r12)
    · exact (reg_all hm1 kp0 (q := .rdi) (by simp)).trans a.rg.rdi
    · exact (reg_all hm1 kp0 (q := .r15) (by simp)).trans (by rw [hd]; exact hr15)
    · show st1.data.regs.get64 .r14 = _
      rw [reg_of hm1 r140, hd]
      show E.load 1 16 8 = _
      rw [L16]; unfold lenAt; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · -- full: `grow_one`
    ok_split w400_ok with kp0 r140 sp0 mm0 kp1 di1 r121 r131 r141 sp1 ra1 ww1 rg1
    have hfull : lenAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j) =
        capAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j) := by rw [L16, L0] at hc1; exact hc1
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hf1' := soG' hm1 hwf ww1 (g := G m) (sz := 5456) rfl (by decide) rfl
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
    have hH1 : ∀ q, InRange (patV st.data.dmem (at' (B m) 304) j) 24 q →
        st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq => hfS q fun hs => by
      have := inStk_mE hpre hs
      rw [(ho.pats.blk (inH q hq)).2.1] at this; exact absurd this (by decide)
    obtain ⟨hw1, hp1, hln1⟩ := hdr3 hH1
    have hc1' : capAt st1.data.dmem (patV st.data.dmem (at' (B m) 304) j) =
        capAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j) := by unfold capAt; rw [hw1]
    have hb1 : blkAt st1.data.dmem (patV st.data.dmem (at' (B m) 304) j) 8 =
        blkAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j) 8 := by unfold blkAt; rw [hc1']
    have hV1 : VecAt st1.data.dmem (patV st.data.dmem (at' (B m) 304) j) 8 := oJ.vec.keep hw1 hp1 hln1 hl1 hk1
    have hW : (GrowOne.W st1.data).toNat = (G m).toNat + 24 - (stack + 216) := by
      unfold GrowOne.W; rw [toNat_below (by omega), hs1]
    obtain ⟨wM, wN, wG⟩ := stackPartE hpre (b := GrowOne.W st1.data) (n := stack + 224) (by omega) (by omega)
    have hWS : ∀ q, InRange (GrowOne.W st1.data) (stack + 224) q → InStk K m q := fun q hq => by
      rw [inRange_iff wN] at hq
      exact ⟨by omega, by omega⟩
    have hv : reg st1.data .rdi = patV st.data.dmem (at' (B m) 304) j := by
      show st1.data.regs.get64 .rdi = _
      rw [reg_of hm1 di1]; exact hr15
    have hmin : GrowAmortized.minNZ 8 = 4 := by decide
    have hfit : ncap 8 (capAt st1.data.dmem (patV st.data.dmem (at' (B m) 304) j)) * 8 ≤ 2 ^ 63 - 8 := by
      rw [hc1']; unfold ncap; rw [hmin]; omega
    have hvG : Apart (patV st.data.dmem (at' (B m) 304) j) 24 base size := by
      have := pA; unfold Apart at this ⊢; rw [ePV]; omega
    have hvW : Apart (patV st.data.dmem (at' (B m) 304) j) 24 (GrowOne.W st1.data) (stack + 224) :=
      apart_nb (by decide) (by omega) fun q h1 h2 => by
        have := inStk_mE hpre (hWS q h2)
        rw [(ho.pats.blk (inH q h1)).2.1] at this; exact absurd this (by decide)
    have hP : GrowOne.PreNN 8 8 st1.data := growPre hv hV1 hfit (by omega) (by rw [hs1]; omega)
      (wM.of_kept (hk.trans hk1)) wN wG (hM.of_kept hk1) hN hvG hvW (fun h0' => by
        rw [hc1'] at h0'; rw [hc1', hp1]
        exact apart_nb (Nat.mul_pos (Nat.pos_of_ne_zero h0') (by decide)) (by omega) fun q h1 h2 => by
          have := inStk_mE hpre (hWS q h2)
          rw [(oJ.blk h1).2.1] at this; exact absurd this (by decide))
      (hm1.df.trans (fx.bd.cf.df.trans hpre.stk.df))
    have hgp := fun d' (hq : GrowOne.Post 8 8 st1.data d') => growPost (w := 1) hv hV1 (by rw [hln1, hc1']; exact hfull)
      hfit (by decide) rfl (by decide) (hM.of_kept hk1) hN hvG hvW wN hq
    have hXq : ∀ q, InStk K m q → (B m).toNat + 8 ≤ q.toNat → ¬(InRange (patV st.data.dmem (at' (B m) 304) j) 16 q ∨
        InRange (ptrAt st1.data.dmem (patV st.data.dmem (at' (B m) 304) j))
          (blkAt st1.data.dmem (patV st.data.dmem (at' (B m) 304) j) 8) q ∨ st1.data.dmem.get? q = none ∨
        InRange base size q ∨ InRange (GrowOne.W st1.data) (stack + 216) q) := fun q hs hq hx => by
      have hmE := inStk_mE hpre hs
      rcases hx with hx | hx | hx | hx | hx
      · rw [(ho.pats.blk (inH q (inR_mono hx (by decide)))).2.1] at hmE; exact absurd hmE (by decide)
      · rw [hp1, hb1] at hx
        have hx' : InBlk st.data.dmem (patV st.data.dmem (at' (B m) 304) j) 8 q := by
          unfold blkAt at hx; split at hx
          · unfold InRange at hx; omega
          · exact hx
        rw [(oJ.blk hx').2.1] at hmE; exact absurd hmE (by decide)
      · have := hk1 q (hk q hmE); rw [hx] at this; exact absurd this (by decide)
      · exact inStk_base hpre hs hx
      · rw [inRange_iff (wN.mono (by omega))] at hx; omega
    refine CallFrame.free hcf1 hpc1 hg hP
      (X := fun q => InRange (patV st.data.dmem (at' (B m) 304) j) 16 q ∨
        InRange (ptrAt st1.data.dmem (patV st.data.dmem (at' (B m) 304) j))
          (blkAt st1.data.dmem (patV st.data.dmem (at' (B m) 304) j) 8) q ∨ st1.data.dmem.get? q = none ∨
        InRange base size q ∨ InRange (GrowOne.W st1.data) (stack + 216) q)
      (Rf := InRange (ptrAt st1.data.dmem (patV st.data.dmem (at' (B m) 304) j))
        (blkAt st1.data.dmem (patV st.data.dmem (at' (B m) 304) j) 8)) (fun d' hq => ?_) ?_
      fun st2 hpc2 hsp2 hq hcfo hcs => ?_
    · obtain ⟨-, -, -, -, hMv, hF, hS⟩ := hgp d' hq
      refine ⟨hF.mono fun q hx => ?_, hS⟩
      rcases hx with hx | hx | hx | hx | hx
      · exact .inl hx
      · exact .inr (.inl hx)
      · by_cases ho' : InRange (ptrAt st1.data.dmem (patV st.data.dmem (at' (B m) 304) j))
          (blkAt st1.data.dmem (patV st.data.dmem (at' (B m) 304) j) 8) q
        · exact .inr (.inl ho')
        · have e : ptrAt d'.dmem (patV st.data.dmem (at' (B m) 304) j) +
              BitVec.ofNat 64 (q - ptrAt d'.dmem (patV st.data.dmem (at' (B m) 304) j)).toNat = q := by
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
      show (B m).toNat + 8 ≤ (at' (B m) p.1 + BitVec.ofNat 64 i).toNat
      rw [toNat_add_ofNat _ _ (by omega), e]; omega
    · obtain ⟨hV2, hcap2, hlen2, -, hM2, hF2, hS2⟩ := hgp _ hq
      have hcap2' : capAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j) <
          capAt st2.data.dmem (patV st.data.dmem (at' (B m) 304) j) := by
        rw [hcap2, hc1']; unfold ncap; omega
      rw [hp1, hb1, hc1', ← hc1', ← hcap2] at hM2
      rw [hp1, hb1] at hF2 hS2 hcfo
      rw [hc1', ← hc1', ← hcap2] at hF2
      refine post407 hp hK hpre a hf1 hk1 hsp1 ((reg_all hm1 kp1 (q := .rbx) (by simp)).trans a.rg.rbx)
        ((reg_all hm1 kp1 (q := .rbp) (by simp)).trans a.rg.rbp) ?_ ?_ ?_
        ((reg_all hm1 kp1 (q := .r15) (by simp)).trans hr15)
        hfull (by omega) hpc2 hsp2 hV2 hcap2' (by rw [hlen2, hln1]) hM2 hF2 hS2.2.1
        (regInv_grow (Reg0Alloc.regInv_same fx.bd.ri hl1 hk1) hP.pre hq (by decide)) hcfo hcs
      · show st1.data.regs.get64 .r12 = _
        rw [reg_of hm1 r121]; exact a.rg.rdi
      · show st1.data.regs.get64 .r13 = _
        rw [reg_of hm1 r131]; exact a.rg.r12
      · show st1.data.regs.get64 .r14 = _
        rw [reg_of hm1 r141]
        show E.load 1 16 8 = _
        rw [L16]; unfold lenAt; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **A match**: `c` pushed on pattern `j`'s claims. -/
theorem h400 {C : Callees} {K k : Nat} (hp : Placed code k) (hK : 368 ≤ K)
    (hg : Spec (Labels.label growML) (GrowOne.PreNN 8 8) (GrowOne.Post 8 8)) : H400 C K k :=
  fun _ hpre _ _ _ _ _ a => Eventually.bind (s400 hp hK hg hpre a) fun _ a1 => h409 hp hpre a1

end

end

end X86.Pilot.StackOpenBasis
