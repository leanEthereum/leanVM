module

public import X86.Pilot.StackOpenBasis415Defs
public import X86.Pilot.StackOpenBasis400Kit
public import X86.Pilot.StackOpenWalksN
public import X86.Pilot.StackOpenBasis309Dat

/-!
# `stack_open::open`'s basis: `malloc(8)` for a new pattern's claims (`h415a`, 415 to 419)

Walk `w415`: R12 `c + 1`, `malloc(8)` by libc's contract (it returns only on success). The block is fresh: none of
the data memory at 415, hence of the base's and the entry's, apart from the patterns' blocks. The writes (the return
slot, the allocator's window, the registry, the block) are `WrC`: `Fix353.moveC`; the base by `Since.step`.
-/

namespace X86.Pilot.StackOpenBasis

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenWalksN X86.Pilot.StackOpenWalksK X86.Code.F.Stack_open_open
  X86.Pilot.StackOpenHead X86.Pilot.StackOpenBasis309

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **`malloc(8)`**, to cut 419. -/
theorem h415a {C : Callees} {K k : Nat} (hp : Placed code k) (hK : 368 ≤ K)
    (hml : Spec (Labels.label "malloc") MallocPre (Success MallocPost)) : H415a C K k := by
  intro m hpre lam phi c st a
  have fx := a.f.fx
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨gM, gN, gA⟩ := stackPartE hpre (b := G m) (n := 5456) (by omega) (by omega)
  have hk := fx.bd.cf.kept
  have hal := hpre.al
  have hGa : (G m).toNat % 16 = 0 := by omega
  let E := Env.ofMachine st.data [(G m, 5456)] (fun _ => 0) (Host.addrOf (k + 419)).toBitVec
  have hwf : E.WF := by env_with [⟨gM.of_kept hk, gN⟩] [hG, h0, h8]
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := fx.bd.rsp.trans (bG hpre)
  have hm : Match E SF st.data := by match_with using [SF] [hrsp] [hG, hal, h0, h8, hGa]
  walk_keep hp w415 hwf a.pc hm as st1 hm1 hc1 hpc1
  ok_split w415_ok with kp di r12 sp ra ww rg
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hk01 : Kept (mE m).dmem st1.data.dmem := hk.trans hk1
  have hf1 := soG hm1 hwf ww rfl rfl
  have hcf1 := cf_keepG hpre fx.bd.cf hf1 (by decide) hm1.df hk1
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 24 := by
    show st1.data.regs.get64 .rsp = _
    rw [reg_of hm1 sp]
    exact eval_ptr rfl 24
  have hs1 : (rspOf st1.data).toNat = (rspOf m).toNat - 5424 := by
    rw [hsp1, toNat_add_ofNat _ _ (by omega), hG]; omega
  have hn1 : (reg st1.data .rdi).toNat = 8 := by
    show (st1.data.regs.get64 .rdi).toNat = _
    rw [reg_of hm1 di]; rfl
  have hwin : (win st1.data).toNat = (rspOf m).toNat - 5424 - stack := by
    unfold win; rw [toNat_below (by omega), hs1]
  obtain ⟨wM, wN, wG⟩ := stackPartE hpre (b := win st1.data) (n := stack + 8) (by omega) (by omega)
  have hP : MallocPre st1.data :=
    ⟨by omega, wM.of_kept hk01, wN, wG, hm1.df.trans (fx.bd.cf.df.trans hpre.stk.df)⟩
  let X : BitVec 64 → Prop := fun q =>
    st1.data.dmem.get? q = none ∨ InRange base size q ∨ InRange (win st1.data) stack q
  -- a byte from frame 0 on is no write of the call
  have hBX : ∀ q, InStk K m q → (B m).toNat ≤ q.toNat → ¬X q := fun q hs hq h => by
    rcases h with h | h | h
    · have := hk01 q (inStk_mE hpre hs); rw [h] at this; exact absurd this (by decide)
    · exact inStk_base hpre hs h
    · rw [inRange_iff (wN.mono (by omega)), hwin] at h; omega
  refine CallFrame.step hcf1 hpc1 hml hP (X := X) (fun d' hq => ⟨?_, hq.1.2.2⟩) ?_
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  · obtain ⟨⟨-, hok, -⟩, hnz⟩ := hq
    obtain ⟨hF, -, -, hfr⟩ := hok hnz
    exact hfr.mono fun q h => by
      rcases h with h | h | h
      · exact .inl (fresh_none hF h)
      · exact .inr (.inl h)
      · exact .inr (.inr h)
  · intro p hp j hj
    simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
    obtain ⟨o1, o2⟩ : 5368 ≤ p.1 ∧ p.1 ≤ 5416 := by
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have e := frame_nat' hpre (o := p.1 + j) (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine hBX _ (stkR hpre (o := p.1 + j) (n := 1) (by omega) (by
      have := inR (a := at' (B m) (p.1 + j)) (o := 0) (n := 1) (by decide)
      rwa [show at' (B m) (p.1 + j) + BitVec.ofNat 64 0 = at' (B m) (p.1 + j) from BitVec.add_zero _] at this)) ?_
    show (B m).toNat ≤ (at' (B m) (p.1 + j)).toNat
    rw [e]; omega
  obtain ⟨⟨-, hok, hsv⟩, hnz⟩ := hq
  obtain ⟨hF, -, hadd, hfr2⟩ := hok hnz
  rw [hn1] at hF hadd hfr2
  have hk2 : Kept st1.data.dmem st2.data.dmem := hsv.2.1
  have hk12 : Kept st.data.dmem st2.data.dmem := hk1.trans hk2
  have hf2 : SameOutside st1.data.dmem st2.data.dmem X := hfr2.mono fun q h => by
    rcases h with h | h | h
    · exact .inl (fresh_none hF h)
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  have hin1 := stk_ofG hpre (lim := [(0, 24, 32)]) (by decide)
  have hl1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_stk hpre (hf1.mono hin1)
  have hf12 : SameOutside st.data.dmem st2.data.dmem (WrC K m st.data.dmem) := (hf1.trans hf2).mono fun q h => by
    rcases h with h | h | h | h
    · exact .inl (hin1 q h)
    · exact .inr (.inr (WdcKit.none_of_kept hk1 h))
    · exact .inr (.inl h)
    · rw [inRange_iff (wN.mono (by omega)), hwin] at h; exact .inl ⟨by omega, by omega⟩
  have hnP : ∀ q, InRange (reg st2.data .rax) 8 q → st.data.dmem.get? q = none := fun q hq =>
    WdcKit.none_of_kept hk1 (fresh_none hF hq)
  have hl : ∀ q, (st.data.dmem.get? q).isSome → live st2.data.dmem q = live st.data.dmem q := fun q hq => by
    have hne : q ≠ reg st2.data .rax := by
      rintro rfl
      have h0' := hF.2.1 0 (by omega)
      rw [BitVec.add_zero] at h0'
      have := hk1 _ hq
      rw [h0'] at this
      exact absurd this (by decide)
    rw [hadd.keep q hne]
    exact hl1 q
  have hri : Alloc.RegInv st2.data.dmem :=
    Reg0Alloc.regInv_adds (Reg0Alloc.regInv_same fx.bd.ri hl1 hk1) hk2 (by omega) hF hadd
  -- the frame kept
  have kFr : ∀ q, InStk K m q → (B m).toNat ≤ q.toNat → st2.data.dmem.get? q = st.data.dmem.get? q :=
    fun q hs hq => (hf1.trans hf2) q fun h => by
      rcases h with ⟨p, hp', h1, h2⟩ | h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
        subst hp'
        dsimp only at h1 h2
        omega
      · exact hBX q hs hq h
  have kR : ∀ o n, o + n ≤ 5424 → ∀ q, InRange (at' (B m) o) n q →
      st2.data.dmem.get? q = st.data.dmem.get? q :=
    fun o n hn q hq => by
      refine kFr q (stkR hpre hn hq) ?_
      have hn0 : 0 < n := by unfold InRange at hq; omega
      have e := frame_nat' hpre (o := o) (by omega)
      rw [inRange_iff (by rw [e]; omega), e] at hq
      omega
  have kF : ∀ o, o + 8 ≤ 5424 → word st2.data.dmem (at' (B m) o) = word st.data.dmem (at' (B m) o) :=
    fun o ho => word_congr fun i hi => kR o 8 ho _ (inR hi)
  have hsp : rspOf st2.data = B m := by rw [hsp2, hsp1, BitVec.add_assoc, bG hpre]; rfl
  obtain ⟨f2, t2⟩ := Fix353.moveC hpre a.f a.terms hf12 hk12 hsp hcf2 hl hri
    (fun o ho => have h := keepB_le ho; kF o (by omega)) (kF 8 (by decide)) (kF 136 (by decide))
    (kF 624 (by decide)) (kR 1128 24 (by decide)) (kR 304 80 (by decide))
  -- the base
  obtain ⟨sb, hb⟩ := a.f.base
  have ho := a.f.own
  have hpl := ho.pats.vec.le
  have hpB : ∀ q, InBlk st.data.dmem (at' (at' (B m) 304) 24) 1048 q →
      st2.data.dmem.get? q = st.data.dmem.get? q := fun q hq => hf12 q fun h => by
    obtain ⟨b1, b2, b3⟩ := ho.pats.blk hq
    rcases h with h | h | h
    · have := inStk_mE hpre h; rw [b2] at this; exact absurd this (by decide)
    · exact b3 h
    · rw [h] at b1; exact absurd b1 (by decide)
  have h24 : ∀ q, InRange (at' (at' (B m) 304) 24) 24 q → st2.data.dmem.get? q = st.data.dmem.get? q :=
    fun q hq => kR 328 24 (by decide) q (by rw [at2] at hq; exact hq)
  have pf2 := hb.pf.keep ho.pats.vec h24 hpB
  have s2 := hb.since.step (hf12.mono fun q h => .inl h) (fun q _ h => hk12 q h) (fun q hs => hl q (hb.since.kp q hs))
    (fun o ho' _ _ => have h := keepB_le ho'; kF o (by omega)) (kF 136 (by decide)) (kF 624 (by decide))
    (fun q hq => by
      rcases hq with hq | hq | hq
      · exact kR 1128 24 (by decide) q hq
      · exact kR 304 24 (by decide) q hq
      · exact kR 352 24 (by decide) q hq)
  -- the block apart from the patterns' blocks
  obtain ⟨hwP, hpP, hlP⟩ := hdr3 h24
  have hbl : InBlk st2.data.dmem (at' (at' (B m) 304) 24) 1048 = InBlk st.data.dmem (at' (at' (B m) 304) 24) 1048 := by
    unfold InBlk capAt; rw [hpP, hwP]
  have hpv : ∀ p, patV st2.data.dmem (at' (B m) 304) p = patV st.data.dmem (at' (B m) 304) p := fun p => by
    unfold patV; rw [hpP]
  have np : NewP m sb.data.dmem st2.data.dmem (at' (B m) 304) (reg st2.data .rax) := by
    refine ⟨hnz, hadd.new, hF.2.2.1, hF.1, hF.2.2.2, fun q hq => WdcKit.none_of_kept hk (hnP q hq),
      fun q hq => WdcKit.none_of_kept hb.since.kp (hnP q hq), fun q hq hx => ?_, fun p hp q hq hx => ?_⟩
    · rw [hbl] at hx
      have := (ho.pats.blk hx).1
      rw [hnP q hq] at this; exact absurd this (by decide)
    · rw [hlP] at hp
      have hpb : ∀ q, InRange (patV st.data.dmem (at' (B m) 304) p) 24 q →
          st2.data.dmem.get? q = st.data.dmem.get? q := fun q' hq' => hpB q' (inR_shift (o := 1048 * p) (by
        unfold patV at hq'; exact hq') (by
          have := Nat.mul_le_mul_left 1048 (show p + 1 ≤ capAt st.data.dmem (at' (at' (B m) 304) 24) by omega)
          omega))
      obtain ⟨hw0, hp0, -⟩ := hdr3 hpb
      have hx' : InBlk st.data.dmem (patV st.data.dmem (at' (B m) 304) p) 8 q := by
        unfold InBlk capAt at hx ⊢; rw [hpv, hp0, hw0] at hx; exact hx
      have := ((ho.patCl p hp).blk hx').1
      rw [hnP q hq] at this; exact absurd this (by decide)
  have e296 := kF 296 (by decide)
  refine ⟨hpc2, f2, t2, ?_, ?_, ?_, ?_, ?_, ?_, a.ne, ⟨sb, ⟨hb.fx, hb.own, s2, pf2⟩, np⟩⟩
  · exact (hcs2 .rbx rfl).trans ((reg_all hm1 kp (q := .rbx) (by simp)).trans a.rg.rbx)
  · refine (hcs2 .rbp rfl).trans ((reg_all hm1 kp (q := .rbp) (by simp)).trans (a.rg.rbp.trans ?_))
    unfold slotP; rw [e296]
  · refine (hcs2 .r12 rfl).trans ?_
    show st1.data.regs.get64 .r12 = _
    rw [reg_of hm1 r12]
    exact a.rg.rdi
  · exact (hcs2 .r13 rfl).trans ((reg_all hm1 kp (q := .r13) (by simp)).trans a.rg.r13)
  · exact (hcs2 .r14 rfl).trans ((reg_all hm1 kp (q := .r14) (by simp)).trans a.rg.r14)
  · rw [← a.pi]
    refine esAt_congr fun o ho' => ?_
    rw [atAdd]
    exact word_congr fun i hi => kR (1264 + o) 8 (by omega) _ (inR hi)

end

end

end X86.Pilot.StackOpenBasis
