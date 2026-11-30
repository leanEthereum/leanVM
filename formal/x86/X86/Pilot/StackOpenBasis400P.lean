module

public import X86.Pilot.StackOpenBasis409
public import X86.Pilot.StackOpenBasis400Grow
public import X86.Pilot.StackOpenBasis400Cl
public import X86.Pilot.StackOpenBasis369

/-!
# `stack_open::open`'s basis: back from `grow_one` on a matching pattern's claims (`post407`)

From the call's state `st1` (the return address written below the frame) and `grow_one`'s result (`PushKit.growPost`'s
form): walk `w407` to cut 409. The terms by `pat_grow`, `Fix353` from the base (`Fix353.moveF`).
-/

namespace X86.Pilot.StackOpenBasis

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.GrowKit
  X86.Cfg X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenWalksM X86.Code.F.Stack_open_open X86.Pilot.StackOpenHead
  X86.Pilot.StackOpenBasis309 X86.Pilot.StackOpenWalksK

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **Back from `grow_one`** to cut 409. -/
theorem post407 {C : Callees} {K k : Nat} (hp : Placed code k) (hK : 368 ≤ K) {m : MachineData} (hpre : Pre C K m)
    {lam : V}
    {phi : List V} {c j : Nat} {st st1 st2 : MachineState} (a : At400 C K k m lam phi c j st)
    (hf1 : SameOutside st.data.dmem st1.data.dmem fun q => (G m).toNat + 24 ≤ q.toNat ∧ q.toNat < (G m).toNat + 32)
    (hk1 : Kept st.data.dmem st1.data.dmem)
    (hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 24)
    (h1bx : reg st1.data .rbx = BitVec.ofNat 64 c) (h1bp : reg st1.data .rbp = slotP m st.data.dmem (c + 1))
    (h112 : reg st1.data .r12 = BitVec.ofNat 64 (c + 1)) (h113 : reg st1.data .r13 = word st.data.dmem (at' (B m) 336))
    (h114 : reg st1.data .r14 = BitVec.ofNat 64 (lenAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j)))
    (h115 : reg st1.data .r15 = patV st.data.dmem (at' (B m) 304) j)
    (hfull : lenAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j) =
      capAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j))
    (hW : (GrowOne.W st1.data).toNat + (stack + 216) = (G m).toNat + 24)
    (hpc2 : st2.pc = Host.addrOf (k + 407)) (hsp2 : rspOf st2.data = rspOf st1.data + 8#64)
    (hV2 : VecAt st2.data.dmem (patV st.data.dmem (at' (B m) 304) j) 8)
    (hcap2 : capAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j) <
      capAt st2.data.dmem (patV st.data.dmem (at' (B m) 304) j))
    (hlen2 : lenAt st2.data.dmem (patV st.data.dmem (at' (B m) 304) j) =
      lenAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j))
    (hM2 : Moved st1.data.dmem st2.data.dmem (ptrAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j))
      (blkAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j) 8)
      (ptrAt st2.data.dmem (patV st.data.dmem (at' (B m) 304) j))
      (capAt st2.data.dmem (patV st.data.dmem (at' (B m) 304) j) * 8) 8)
    (hF2 : SameOutside st1.data.dmem st2.data.dmem fun q => InRange (patV st.data.dmem (at' (B m) 304) j) 16 q ∨
      InRange (ptrAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j))
        (blkAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j) 8) q ∨
      InRange (ptrAt st2.data.dmem (patV st.data.dmem (at' (B m) 304) j))
        (capAt st2.data.dmem (patV st.data.dmem (at' (B m) 304) j) * 8) q ∨
      InRange base size q ∨ InRange (GrowOne.W st1.data) (stack + 216) q)
    (hS2 : ∀ q, ¬InRange (ptrAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j))
      (blkAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j) 8) q →
      (st1.data.dmem.get? q).isSome → (st2.data.dmem.get? q).isSome)
    (hri2 : Alloc.RegInv st2.data.dmem)
    (hcfo : CallFrameOut (mE m) (B m) (svWs m) (InRange (ptrAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j))
      (blkAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j) 8)) st2.data)
    (hcs : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r) :
    Eventually stepX (At409 C K k m lam phi c j) st2 := by
  have fx := a.f.fx
  obtain ⟨hB, hG, hS1, hS2', h0, h8⟩ := geo hpre
  obtain ⟨gM, gN, gA⟩ := stackPartE hpre (b := G m) (n := 5456) (by omega) (by omega)
  have hk := fx.bd.cf.kept
  have hal := hpre.al
  have hGa : (G m).toNat % 16 = 0 := by omega
  have hjL := a.jl
  have ho := a.f.own
  have np : lenAt st.data.dmem (at' (at' (B m) 304) 24) = patL m c := a.terms.np
  have hjP : j < lenAt st.data.dmem (at' (at' (B m) 304) 24) := by omega
  have oJ : OwnV m st.data.dmem (patV st.data.dmem (at' (B m) 304) j) 8 := ho.patCl j hjP
  have hpl := ho.pats.vec.le
  have hpb : 1048 * j + 1048 ≤ capAt st.data.dmem (at' (at' (B m) 304) 24) * 1048 := by
    have := Nat.mul_le_mul_left 1048 (show j + 1 ≤ capAt st.data.dmem (at' (at' (B m) 304) 24) by omega); omega
  obtain ⟨sb, hb⟩ := a.f.base
  have hpf := hb.pf
  -- the blocks' bytes are none of the erased entry; the stack's are
  have inH : ∀ q, InRange (patV st.data.dmem (at' (B m) 304) j) 24 q →
      InBlk st.data.dmem (at' (at' (B m) 304) 24) 1048 q := fun q hq =>
    inR_shift (o := 1048 * j) hq (by omega)
  have inOld : ∀ q, InRange (ptrAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j))
      (blkAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j) 8) q →
      InBlk st.data.dmem (patV st.data.dmem (at' (B m) 304) j) 8 q := fun q hq => by
    unfold blkAt at hq
    split at hq
    · unfold InRange at hq; omega
    · exact hq
  have stkD : ∀ q, InStk K m q → (st.data.dmem.get? q).isSome := fun q hs => hk q (inStk_mE hpre hs)
  -- the stack below the frame, the frame from `B + 8`
  have kFr : ∀ q, InStk K m q → (B m).toNat + 8 ≤ q.toNat → st2.data.dmem.get? q = st.data.dmem.get? q :=
    fun q hs hq => by
      have hmE := inStk_mE hpre hs
      have hd1 : (st1.data.dmem.get? q).isSome := hk1 q (stkD q hs)
      rw [hF2 q fun hx => ?_, hf1 q fun hx => by omega]
      rcases hx with hx | hx | hx | hx | hx
      · rw [(ho.pats.blk (inH q (inR_mono hx (by decide)))).2.1] at hmE; exact absurd hmE (by decide)
      · rw [(oJ.blk (inOld q hx)).2.1] at hmE; exact absurd hmE (by decide)
      · refine hM2.not_new hd1 (fun h => ?_) hx
        rw [(oJ.blk (inOld q h)).2.1] at hmE; exact absurd hmE (by decide)
      · exact inStk_base hpre hs hx
      · have wN : NoWrap (GrowOne.W st1.data) (stack + 216) := by unfold NoWrap; omega
        rw [inRange_iff wN] at hx; omega
  have kF : ∀ o, 8 ≤ o → o + 8 ≤ 5424 → word st2.data.dmem (at' (B m) o) = word st.data.dmem (at' (B m) o) :=
    fun o h1 h2 => word_congr fun i hi => by
      have hs := stkR hpre (o := o) (n := 8) h2 (inR hi)
      refine kFr _ hs ?_
      have e := frame_nat' hpre (o := o) (by omega)
      rw [toNat_add_ofNat _ _ (by omega), e]; omega
  -- the walk to 409
  have hsp2' : st2.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := by
    show rspOf st2.data = _
    rw [hsp2, hsp1, BitVec.add_assoc]; rfl
  have g2M : Mapped st2.data.dmem (G m) 5456 := hcfo.kept_of (gM.of_kept (Kept.refl _)) fun i hi h => by
    have h2 := gM i hi
    rw [(oJ.blk (inOld _ h)).2.1] at h2; exact absurd h2 (by decide)
  let E := Env.ofMachine st2.data [(G m, 5456)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨g2M, gN⟩] [hG, h0, h8]
  have hm : Match E SF st2.data := by match_with using [SF] [hsp2'] [hG, hal, h0, h8, hGa]
  walk_keep hp w407 hwf hpc2 hm as st3 hm3 hc3 hpc3
  ok_split w407_ok with kp3 di3 r123 sp3 mm3
  have hww : writesWithin w407.S0 [] = true := by simp only [writesWithin, mm3, List.all_nil]
  have hd3 : st3.data.dmem = st2.data.dmem :=
    dmem_ext fun q => (hm3.sameOutside_within hwf hww) q fun ⟨p, hp, _⟩ => by simp at hp
  have hsp3 : rspOf st3.data = B m := by
    show st3.data.regs.get64 .rsp = _
    rw [reg_of hm3 sp3]; exact (eval_ptr rfl 32).trans (bG hpre).symm
  -- the move, from `st`
  have hfS : SameOutside st.data.dmem st1.data.dmem (InStk K m) := hf1.mono fun q h =>
    stk_ofG hpre (lim := [(0, 24, 32)]) (by decide) q ⟨_, List.mem_singleton_self _, h⟩
  have hl1 := live_stk hpre hfS
  have hM : Moved st.data.dmem st2.data.dmem (ptrAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j))
      (blkAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j) 8)
      (ptrAt st2.data.dmem (patV st.data.dmem (at' (B m) 304) j))
      (capAt st2.data.dmem (patV st.data.dmem (at' (B m) 304) j) * 8) 8 :=
    hM2.pre hfS stkD hk1 hl1 fun i hi hs => by
      have h1 := inStk_mE hpre hs
      rw [(oJ.blk (inOld _ (inR hi))).2.1] at h1; exact absurd h1 (by decide)
  have hWS : ∀ q, InRange (GrowOne.W st1.data) (stack + 216) q → InStk K m q := fun q hq => by
    have wN : NoWrap (GrowOne.W st1.data) (stack + 216) := by unfold NoWrap; omega
    rw [inRange_iff wN] at hq
    exact ⟨by omega, by omega⟩
  have hF : SameOutside st.data.dmem st2.data.dmem fun q => InRange (patV st.data.dmem (at' (B m) 304) j) 16 q ∨
      InRange (ptrAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j))
        (blkAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j) 8) q ∨
      InRange (ptrAt st2.data.dmem (patV st.data.dmem (at' (B m) 304) j))
        (capAt st2.data.dmem (patV st.data.dmem (at' (B m) 304) j) * 8) q ∨
      (InRange base size q ∨ InRange (GrowOne.W st1.data) (stack + 216) q ∨
        ((G m).toNat + 24 ≤ q.toNat ∧ q.toNat < (G m).toNat + 32)) :=
    (hf1.trans hF2).mono fun q hx => by
      rcases hx with hx | hx | hx | hx | hx | hx
      · exact .inr (.inr (.inr (.inr (.inr hx))))
      · exact .inl hx
      · exact .inr (.inl hx)
      · exact .inr (.inr (.inl hx))
      · exact .inr (.inr (.inr (.inl hx)))
      · exact .inr (.inr (.inr (.inr (.inl hx))))
  have hZ : ∀ q, (InRange base size q ∨ InRange (GrowOne.W st1.data) (stack + 216) q ∨
      ((G m).toNat + 24 ≤ q.toNat ∧ q.toNat < (G m).toNat + 32)) →
      ((mE m).dmem.get? q).isSome ∨ InRange base size q := fun q hx => by
    rcases hx with hx | hx | hx
    · exact .inr hx
    · exact .inl (inStk_mE hpre (hWS q hx))
    · exact .inl (inStk_mE hpre (stk_ofG hpre (lim := [(0, 24, 32)]) (by decide) q ⟨_, List.mem_singleton_self _, hx⟩))
  have hA : ∀ q, InRange (at' (B m) 304) 80 q → st2.data.dmem.get? q = st.data.dmem.get? q := fun q hq => by
    refine kFr q (stkR hpre (o := 304) (n := 80) (by decide) hq) ?_
    have e := frame_nat' hpre (o := 304) (by decide)
    rw [inRange_iff (by omega)] at hq; omega
  have hmE : ∀ q, st.data.dmem.get? q = none → (mE m).dmem.get? q = none := fun q hn => by
    cases h : (mE m).dmem.get? q with
    | none => rfl
    | some v => have := hk q (by rw [h]; rfl); rw [hn] at this; exact absurd this (by decide)
  obtain ⟨hT, hO, hPF⟩ := pat_grow (d0 := sb.data.dmem) a.terms ho hpf (hb.clOld hpre) rfl hjL hb.since.kp hmE hZ hA
    hV2 hlen2 hM hF (fun q h hd => hS2 q h (hk1 q hd)) hcap2
  -- `Fix353` from the base
  have newN : ∀ q, InRange (ptrAt st2.data.dmem (patV st.data.dmem (at' (B m) 304) j))
      (capAt st2.data.dmem (patV st.data.dmem (at' (B m) 304) j) * 8) q →
      InRange (ptrAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j))
        (blkAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j) 8) q ∨ st.data.dmem.get? q = none :=
    fun q hq => by
      by_cases ho' : InRange (ptrAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j))
        (blkAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j) 8) q
      · exact .inl ho'
      · have e : ptrAt st2.data.dmem (patV st.data.dmem (at' (B m) 304) j) +
            BitVec.ofNat 64 (q - ptrAt st2.data.dmem (patV st.data.dmem (at' (B m) 304) j)).toNat = q := by
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
        have hn := hM.2.2.2.2.2.2.1 _ hq (by rw [e]; exact ho')
        rw [e] at hn
        exact .inr hn
  have oldSb : ∀ q, InRange (ptrAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j))
      (blkAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j) 8) q → sb.data.dmem.get? q = none :=
    fun q h => hpf.cl j hjP q (inOld q h)
  have hf3 : SameOutside st.data.dmem st3.data.dmem fun q => WrC K m st.data.dmem q ∨ sb.data.dmem.get? q = none := by
    rw [hd3]
    refine hF.mono fun q hx => ?_
    rcases hx with hx | hx | hx | hx | hx | hx
    · exact .inr (hpf.pats q (inH q (inR_mono hx (by decide))))
    · exact .inr (oldSb q hx)
    · rcases newN q hx with h | h
      · exact .inr (oldSb q h)
      · exact .inl (.inr (.inr h))
    · exact .inl (.inr (.inl hx))
    · exact .inl (.inl (hWS q hx))
    · exact .inl (.inl (stk_ofG hpre (lim := [(0, 24, 32)]) (by decide) q ⟨_, List.mem_singleton_self _, hx⟩))
  have notOld : ∀ q, (sb.data.dmem.get? q).isSome → ¬InRange (ptrAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j))
      (blkAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j) 8) q := fun q hs h => by
    rw [oldSb q h] at hs; exact absurd hs (by decide)
  have inS : ∀ {x : BitVec 64} {n : Nat}, 0 < n → InRange x n x := fun {x n} hn => by
    unfold InRange; rw [BitVec.sub_self]; exact hn
  have hl3 : ∀ q, (sb.data.dmem.get? q).isSome → live st3.data.dmem q = live st.data.dmem q := fun q hs => by
    rw [hd3]
    refine hM.2.2.2.2.2.2.2.2.2.2 q (fun h0 he => notOld q hs (by rw [he]; exact inS (Nat.pos_of_ne_zero h0)))
      fun he => hM.not_new (hb.since.kp q hs) (notOld q hs) (by rw [he]; exact inS (by omega))
  have hcf3 : CallFrame (mE m) (B m) (svWs m) st3.data := ⟨by rw [hd3]; exact hcfo.words,
    hm3.df.trans hcfo.df, by
      rw [hd3]
      exact fun q hq => hcfo.kept q (fun h => by rw [(oJ.blk (inOld q h)).2.1] at hq; exact absurd hq (by decide))
        hq⟩
  have kF3 : ∀ o, 8 ≤ o → o + 8 ≤ 5424 → word st3.data.dmem (at' (B m) o) = word st.data.dmem (at' (B m) o) :=
    fun o h1 h2 => by rw [hd3]; exact kF o h1 h2
  have f3 := Fix353.moveF hpre a.f hb hf3 (fun q hs hd => by rw [hd3]; exact hS2 q (notOld q hs) (hk1 q hd)) hl3
    hsp3 hcf3 (by rw [hd3]; exact hri2)
    (fun o ho' => kF3 o (by have := keepB_le ho'; omega) (by have := keepB_le ho'; omega))
    (kF3 8 (by decide) (by decide)) (kF3 136 (by decide) (by decide)) (kF3 624 (by decide) (by decide))
    (fun q hq => by
      rw [hd3]
      rcases hq with hq | hq | hq
      · refine kFr q (stkR hpre (o := 1128) (n := 24) (by decide) hq) ?_
        have e := frame_nat' hpre (o := 1128) (by decide)
        rw [inRange_iff (by omega)] at hq; omega
      · exact hA q (inR_mono hq (by decide))
      · exact hA q (inR_shift (a := at' (B m) 304) (o := 48) (m := 24) (by rw [atAdd]; exact hq) (by decide)))
    (by rw [hd3]; exact hO) (by rw [hd3]; exact hPF)
  have hpv : patV st3.data.dmem (at' (B m) 304) j = patV st.data.dmem (at' (B m) 304) j := by
    unfold patV; rw [patP, patP, kF3 336 (by decide) (by decide)]
  refine .done _ ⟨hpc3, f3, by rw [hd3]; exact hT, ?_, ?_, ?_, ?_, ?_, ?_, hjL, a.ne, a.hit, ?_⟩
  · exact (reg_all hm3 kp3 (q := .rbx) (by simp)).trans ((hcs .rbx rfl).trans h1bx)
  · refine (reg_all hm3 kp3 (q := .rbp) (by simp)).trans ((hcs .rbp rfl).trans (h1bp.trans ?_))
    unfold slotP; rw [kF3 296 (by decide) (by decide)]
  · show st3.data.regs.get64 .r12 = _
    rw [reg_of hm3 r123]
    exact (hcs .r13 rfl).trans (h113.trans (kF3 336 (by decide) (by decide)).symm)
  · show st3.data.regs.get64 .rdi = _
    rw [reg_of hm3 di3]
    exact (hcs .r12 rfl).trans h112
  · exact (reg_all hm3 kp3 (q := .r15) (by simp)).trans ((hcs .r15 rfl).trans (h115.trans hpv.symm))
  · refine (reg_all hm3 kp3 (q := .r14) (by simp)).trans ((hcs .r14 rfl).trans (h114.trans ?_))
    rw [hpv, hd3, hlen2]
  · rw [hpv, hd3, hlen2, hfull]; exact hcap2

end

end

end X86.Pilot.StackOpenBasis
