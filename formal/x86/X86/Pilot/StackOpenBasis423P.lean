module

public import X86.Pilot.StackOpenBasis419
public import X86.Pilot.StackOpenBasis423Grow

/-!
# `stack_open::open`'s basis: back from `grow_one` of the patterns (`post427`)

From the call's state `st1` (the return address written below the frame) and `grow_one`'s result (`PushKit.growPost`'s
form) on the patterns' header (frame 328): cut 427. The terms by `pats_grow`, `Fix353` from the base
(`Fix353.moveF`), the new claims' block by `NewP.grow`.
-/

namespace X86.Pilot.StackOpenBasis

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.GrowKit
  X86.Cfg X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenHead X86.Pilot.StackOpenBasis309

@[expose] public section

/-- The patterns' header. -/
abbrev pH (m : MachineData) : BitVec 64 := at' (at' (B m) 304) 24

section
variable [XHost] [AllocModel]

/-- **Back from `grow_one`** of the patterns, cut 427. -/
theorem post427 {C : Callees} {K k : Nat} (hK : 368 ≤ K) {m : MachineData} (hpre : Pre C K m) {lam : V}
    {phi : List V} {c : Nat} {st st1 st2 : MachineState} (a : At423 C K k m lam phi c st)
    (hf1 : SameOutside st.data.dmem st1.data.dmem fun q => (G m).toNat + 24 ≤ q.toNat ∧ q.toNat < (G m).toNat + 32)
    (hk1 : Kept st.data.dmem st1.data.dmem) (hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 24)
    (h1bx : reg st1.data .rbx = reg st.data .rbx) (h1bp : reg st1.data .rbp = reg st.data .rbp)
    (h112 : reg st1.data .r12 = reg st.data .r12) (h113 : reg st1.data .r13 = reg st.data .r13)
    (h114 : reg st1.data .r14 = reg st.data .r14) (h115 : reg st1.data .r15 = reg st.data .r15)
    (hfull : lenAt st.data.dmem (pH m) = capAt st.data.dmem (pH m))
    (hW : (GrowOne.W st1.data).toNat + (stack + 216) = (G m).toNat + 24)
    (hpc2 : st2.pc = Host.addrOf (k + 427)) (hsp2 : rspOf st2.data = rspOf st1.data + 8#64)
    (hV2 : VecAt st2.data.dmem (pH m) 1048) (hcap2 : capAt st.data.dmem (pH m) < capAt st2.data.dmem (pH m))
    (hlen2 : lenAt st2.data.dmem (pH m) = lenAt st.data.dmem (pH m))
    (hM2 : Moved st1.data.dmem st2.data.dmem (ptrAt st.data.dmem (pH m)) (blkAt st.data.dmem (pH m) 1048)
      (ptrAt st2.data.dmem (pH m)) (capAt st2.data.dmem (pH m) * 1048) 8)
    (hF2 : SameOutside st1.data.dmem st2.data.dmem fun q => InRange (pH m) 16 q ∨
      InRange (ptrAt st.data.dmem (pH m)) (blkAt st.data.dmem (pH m) 1048) q ∨
      InRange (ptrAt st2.data.dmem (pH m)) (capAt st2.data.dmem (pH m) * 1048) q ∨
      InRange base size q ∨ InRange (GrowOne.W st1.data) (stack + 216) q)
    (hS2 : ∀ q, ¬InRange (ptrAt st.data.dmem (pH m)) (blkAt st.data.dmem (pH m) 1048) q →
      (st1.data.dmem.get? q).isSome → (st2.data.dmem.get? q).isSome)
    (hri2 : Alloc.RegInv st2.data.dmem)
    (hcfo : CallFrameOut (mE m) (B m) (svWs m)
      (InRange (ptrAt st.data.dmem (pH m)) (blkAt st.data.dmem (pH m) 1048)) st2.data)
    (hcs : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r) :
    At427 C K k m lam phi c st2 := by
  have fx := a.f.fx
  obtain ⟨hB, hG, hS1, hS2', h0, h8⟩ := geo hpre
  have hk := fx.bd.cf.kept
  have ho := a.f.own
  obtain ⟨sb, hb, np⟩ := a.np
  have hpf := hb.pf
  have eP : pH m = at' (B m) 328 := at2 _ _ _
  have eH : (pH m).toNat = (rspOf m).toNat - 5416 + 328 := by
    show (at' (at' (B m) 304) 24).toNat = _; rw [at2]; exact frame_nat' hpre (by decide)
  have oldE : ∀ q, InRange (ptrAt st.data.dmem (pH m)) (blkAt st.data.dmem (pH m) 1048) q →
      (mE m).dmem.get? q = none := fun q h => (ho.pats.blk (inOld_blk h)).2.1
  have stkD : ∀ q, InStk K m q → (st.data.dmem.get? q).isSome := fun q hs => hk q (inStk_mE hpre hs)
  have hWS : ∀ q, InRange (GrowOne.W st1.data) (stack + 216) q → InStk K m q := fun q hq => by
    have wN : NoWrap (GrowOne.W st1.data) (stack + 216) := by unfold NoWrap; omega
    rw [inRange_iff wN] at hq
    exact ⟨by omega, by omega⟩
  -- the frame from `B + 8` but the header's first 16 bytes
  have kFr : ∀ q, InStk K m q → (B m).toNat + 8 ≤ q.toNat → ¬InRange (pH m) 16 q →
      st2.data.dmem.get? q = st.data.dmem.get? q := fun q hs hq hv => by
    have hmE := inStk_mE hpre hs
    have hd1 : (st1.data.dmem.get? q).isSome := hk1 q (stkD q hs)
    rw [hF2 q fun hx => ?_, hf1 q fun hx => by omega]
    rcases hx with hx | hx | hx | hx | hx
    · exact hv hx
    · rw [oldE q hx] at hmE; exact absurd hmE (by decide)
    · exact hM2.not_new hd1 (fun h => by rw [oldE q h] at hmE; exact absurd hmE (by decide)) hx
    · exact inStk_base hpre hs hx
    · have wN : NoWrap (GrowOne.W st1.data) (stack + 216) := by unfold NoWrap; omega
      rw [inRange_iff wN] at hx; omega
  have kR : ∀ o n, 8 ≤ o → o + n ≤ 5424 → (o + n ≤ 328 ∨ 344 ≤ o) → ∀ q,
      InRange (at' (B m) o) n q →
      st2.data.dmem.get? q = st.data.dmem.get? q := fun o n h1 h2 h3 q hq => by
    have hn0 : 0 < n := by unfold InRange at hq; omega
    have e := frame_nat' hpre (o := o) (by omega)
    have hs := stkR hpre h2 hq
    rw [inRange_iff (by rw [e]; omega), e] at hq
    refine kFr q hs (by omega) fun hv => ?_
    rw [inRange_iff (by rw [eH]; omega), eH] at hv
    omega
  have kF : ∀ o, 8 ≤ o → o + 8 ≤ 5424 → (o + 8 ≤ 328 ∨ 344 ≤ o) →
      word st2.data.dmem (at' (B m) o) = word st.data.dmem (at' (B m) o) :=
    fun o h1 h2 h3 => word_congr fun i hi => kR o 8 h1 h2 h3 _ (inR hi)
  -- the move, from `st`
  have hfS : SameOutside st.data.dmem st1.data.dmem (InStk K m) := hf1.mono fun q h =>
    stk_ofG hpre (lim := [(0, 24, 32)]) (by decide) q ⟨_, List.mem_singleton_self _, h⟩
  have hl1 := live_stk hpre hfS
  have hM : Moved st.data.dmem st2.data.dmem (ptrAt st.data.dmem (pH m)) (blkAt st.data.dmem (pH m) 1048)
      (ptrAt st2.data.dmem (pH m)) (capAt st2.data.dmem (pH m) * 1048) 8 :=
    hM2.pre hfS stkD hk1 hl1 fun i hi hs => by
      have h1 := inStk_mE hpre hs
      rw [oldE _ (inR hi)] at h1; exact absurd h1 (by decide)
  have hF : SameOutside st.data.dmem st2.data.dmem fun q => InRange (pH m) 16 q ∨
      InRange (ptrAt st.data.dmem (pH m)) (blkAt st.data.dmem (pH m) 1048) q ∨
      InRange (ptrAt st2.data.dmem (pH m)) (capAt st2.data.dmem (pH m) * 1048) q ∨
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
  have hZS : ∀ q, (InRange base size q ∨ InRange (GrowOne.W st1.data) (stack + 216) q ∨
      ((G m).toNat + 24 ≤ q.toNat ∧ q.toNat < (G m).toNat + 32)) → InRange base size q ∨ InStk K m q :=
    fun q hx => by
      rcases hx with hx | hx | hx
      · exact .inl hx
      · exact .inr (hWS q hx)
      · exact .inr (stk_ofG hpre (lim := [(0, 24, 32)]) (by decide) q ⟨_, List.mem_singleton_self _, hx⟩)
  have hmE : ∀ q, st.data.dmem.get? q = none → (mE m).dmem.get? q = none := fun q hn => by
    cases h : (mE m).dmem.get? q with
    | none => rfl
    | some v => have := hk q (by rw [h]; rfl); rw [hn] at this; exact absurd this (by decide)
  have hH : ∀ q, InRange (pH m) 16 q → ((mE m).dmem.get? q).isSome := fun q hq =>
    inStk_mE hpre (stkR hpre (o := 328) (n := 16) (by decide) (by rw [← eP]; exact hq))
  have hkO : ∀ q, ¬InRange (ptrAt st.data.dmem (pH m)) (blkAt st.data.dmem (pH m) 1048) q →
      (st.data.dmem.get? q).isSome → (st2.data.dmem.get? q).isSome := fun q h hd => hS2 q h (hk1 q hd)
  obtain ⟨hT, hO, hPF, hbl⟩ := pats_grow (d0 := sb.data.dmem) a.terms ho hpf (hb.clOld hpre) rfl hb.since.kp hmE hH
    (fun q hx => (hZS q hx).elim .inr fun h => .inl (inStk_mE hpre h))
    (kR 304 24 (by decide) (by decide) (by decide))
    (fun q hq => kR 352 32 (by decide) (by decide) (by decide) q (by rw [at2] at hq; exact hq))
    hfull hV2 hlen2 hcap2 hM hF hkO
  -- `Fix353` from the base
  have oldSb : ∀ q, InRange (ptrAt st.data.dmem (pH m)) (blkAt st.data.dmem (pH m) 1048) q →
      sb.data.dmem.get? q = none := fun q h => hpf.pats q (inOld_blk h)
  have notOld : ∀ q, (sb.data.dmem.get? q).isSome →
      ¬InRange (ptrAt st.data.dmem (pH m)) (blkAt st.data.dmem (pH m) 1048) q := fun q hs h => by
    rw [oldSb q h] at hs; exact absurd hs (by decide)
  have hf3 : SameOutside st.data.dmem st2.data.dmem fun q => WrC K m st.data.dmem q ∨ sb.data.dmem.get? q = none :=
    hF.mono fun q hx => by
      rcases hx with hx | hx | hx | hx
      · exact .inl (.inl (stkR hpre (o := 328) (n := 16) (by decide) (by rw [← eP]; exact hx)))
      · exact .inr (oldSb q hx)
      · by_cases ho' : InRange (ptrAt st.data.dmem (pH m)) (blkAt st.data.dmem (pH m) 1048) q
        · exact .inr (oldSb q ho')
        · have e : ptrAt st2.data.dmem (pH m) + BitVec.ofNat 64 (q - ptrAt st2.data.dmem (pH m)).toNat = q := by
            rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
          have hn := hM.2.2.2.2.2.2.1 _ hx (by rw [e]; exact ho')
          rw [e] at hn
          exact .inl (.inr (.inr hn))
      · rcases hZS q hx with h | h
        · exact .inl (.inr (.inl h))
        · exact .inl (.inl h)
  have hl3 : ∀ q, (sb.data.dmem.get? q).isSome → live st2.data.dmem q = live st.data.dmem q := fun q hs =>
    hM.2.2.2.2.2.2.2.2.2.2 q (fun h0 he => notOld q hs (by rw [he]; exact inS_self (Nat.pos_of_ne_zero h0)))
      fun he => hM.not_new (hb.since.kp q hs) (notOld q hs) (by
        rw [he]; exact inS_self (Nat.mul_pos (by omega) (by decide)))
  have hcf3 : CallFrame (mE m) (B m) (svWs m) st2.data :=
    ⟨hcfo.words, hcfo.df, fun q hq => hcfo.kept q (fun h => by rw [oldE q h] at hq; exact absurd hq (by decide)) hq⟩
  have hsp3 : rspOf st2.data = B m := by rw [hsp2, hsp1, BitVec.add_assoc, bG hpre]; rfl
  have hkb : ∀ o ∈ kbO, o + 8 ≤ 328 ∨ 344 ≤ o := by decide
  have kw : ∀ o, KeepB o → word st2.data.dmem (at' (B m) o) = word st.data.dmem (at' (B m) o) := fun o ho' => by
    have h1 := keepB_le ho'
    refine kF o (by omega) (by omega) ?_
    rcases ho' with ho' | ho'
    · exact hkb o ho'
    · omega
  have kb : ∀ q, InRange (at' (B m) 1128) 24 q ∨ InRange (at' (B m) 304) 24 q ∨ InRange (at' (B m) 352) 24 q →
      st2.data.dmem.get? q = st.data.dmem.get? q := fun q hq => by
    rcases hq with hq | hq | hq
    · exact kR 1128 24 (by decide) (by decide) (by decide) q hq
    · exact kR 304 24 (by decide) (by decide) (by decide) q hq
    · exact kR 352 24 (by decide) (by decide) (by decide) q hq
  have hk3 : ∀ q, (sb.data.dmem.get? q).isSome → (st.data.dmem.get? q).isSome → (st2.data.dmem.get? q).isSome :=
    fun q hs hd => hkO q (notOld q hs) hd
  have f3 := Fix353.moveF hpre a.f hb hf3 hk3 hl3 hsp3 hcf3 hri2 kw (kF 8 (by decide) (by decide) (by decide))
    (kF 136 (by decide) (by decide) (by decide)) (kF 624 (by decide) (by decide) (by decide)) kb hO hPF
  have s3 := hb.since.step hf3 hk3 hl3 (fun o ho' _ _ => kw o ho') (kF 136 (by decide) (by decide) (by decide))
    (kF 624 (by decide) (by decide) (by decide)) kb
  -- the new claims' block
  have er15 : reg st2.data .r15 = reg st.data .r15 := (hcs .r15 rfl).trans h115
  have hP8 : ∀ q, InRange (reg st.data .r15) 8 q → st2.data.dmem.get? q = st.data.dmem.get? q := fun q hq =>
    hF q fun hx => by
      rcases hx with hx | hx | hx | hx
      · have := hH q hx; rw [np.eN q hq] at this; exact absurd this (by decide)
      · exact np.pP q hq (inOld_blk hx)
      · exact hM.not_new (mp_in np.mp hq) (fun h => np.pP q hq (inOld_blk h)) hx
      · rcases hZS q hx with h | h
        · exact notIn_of_apart np.ag np.nw base_nw hq h
        · have := inStk_mE hpre h; rw [np.eN q hq] at this; exact absurd this (by decide)
  have hLc : lenAt st.data.dmem (pH m) = patL m c := a.terms.np
  refine ⟨hpc2, f3, hT, ?_, ?_, ?_, ?_, ?_, ?_, a.ne, ?_, ?_, ⟨sb, ⟨hb.fx, hb.own, s3, hPF⟩, ?_⟩⟩
  · exact (hcs .rbx rfl).trans (h1bx.trans a.rbx)
  · refine (hcs .rbp rfl).trans (h1bp.trans (a.rbp.trans ?_))
    unfold slotP; rw [kF 296 (by decide) (by decide) (by decide)]
  · exact (hcs .r12 rfl).trans (h112.trans a.r12)
  · exact (hcs .r13 rfl).trans (h113.trans a.r13)
  · exact (hcs .r14 rfl).trans (h114.trans a.r14)
  · rw [← a.pi]
    refine esAt_congr fun o ho' => ?_
    rw [atAdd]
    exact word_congr fun i hi => kR (1264 + o) 8 (by omega) (by omega) (by omega) _ (inR hi)
  · rw [er15, word_congr fun i hi => hP8 _ (inR hi)]; exact a.cw
  · show patL m c < capAt st2.data.dmem (pH m)
    omega
  · rw [er15]
    exact np.grow hM hkO hlen2 (Nat.lt_of_le_of_lt (Nat.zero_le _) hcap2) hbl

end

end

end X86.Pilot.StackOpenBasis
