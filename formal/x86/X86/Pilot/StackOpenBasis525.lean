module

public import X86.Pilot.StackOpenBasis519

/-!
# `stack_open::open`'s basis: `free(gamma)` after claim `c`'s lanes (`h525a`)

Walk `StackOpenWalksO.w525`: capacity zero straight to 530, else `free` of `gamma`'s block (frame 40). The block was
none at the base, apart from `A`'s and from `lambda_c`'s bytes: `FixB` and the terms from the base, `A`, the frame
words and `lambda_c` kept. Cut `At530`: the table with claim `c`'s row, the frame words, the base.
-/

namespace X86.Pilot.StackOpenBasis

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenWalksO X86.Pilot.StackOpenWalksK X86.Code.F.Stack_open_open
  X86.Pilot.StackOpenHead X86.Pilot.StackOpenBasis309

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **Cut 530**, `gamma` freed: the table with claim `c`'s row, the frame words, the base. -/
structure At530 (C : Callees) (K k : Nat) (m : MachineData) (lam : V) (phi : List V) (c : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 530)
  fx : FixB C K m lam phi st
  tb : TabR m lam c 64 st.data.dmem
  lt : c < clN m + 1
  rw : RowW m c st.data.dmem
  base : ∃ sb, BaseA C K m lam phi sb st

theorem BaseA.of_mem {C : Callees} {K : Nat} {m : MachineData} {lam : V} {phi : List V} {sb st st' : MachineState}
    (h : BaseA C K m lam phi sb st) (hd : st'.data.dmem = st.data.dmem) : BaseA C K m lam phi sb st' :=
  ⟨h.fx, h.terms, h.own, h.since.of_mem hd, by rw [hd]; exact h.kt, by rw [hd]; exact h.aF⟩

/-- **`free(gamma)`** when its capacity is nonzero. -/
theorem h525a {C : Callees} {K k : Nat} (hp : Placed code k)
    (hfree : Spec (Labels.label "free") FreePre FreePost) {m : MachineData} (hpre : Pre C K m) {lam : V}
    {phi : List V} {c : Nat} {st : MachineState} (a : At525 C K k m lam phi c st) :
    Eventually stepX (At530 C K k m lam phi c) st := by
  have fx := a.fx
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨gM, gN, gA⟩ := stackPartE hpre (b := G m) (n := 5456) (by omega) (by omega)
  have hk := fx.bd.cf.kept
  have hal := hpre.al
  have hGa : (G m).toNat % 16 = 0 := by omega
  let E := Env.ofMachine st.data [(G m, 5456)] (fun _ => 0) (Host.addrOf (k + 530)).toBitVec
  have hwf : E.WF := by env_with [⟨gM.of_kept hk, gN⟩] [hG, h0, h8]
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := fx.bd.rsp.trans (bG hpre)
  have hm : Match E SF st.data := by match_with using [SF] [hrsp] [hG, hal, h0, h8, hGa]
  have L104 : E.load 0 104 8 = word st.data.dmem (at' (B m) 688) := by
    rw [load_eq rfl (gM.of_kept hk) (by decide), show G m + BitVec.ofNat 64 104 = at' (B m) 72 from
      (aG hpre 72).symm, a.w72]
  walk_keep hp w525 hwf a.pc hm as st1 hm1 hc1 hpc1
  all_goals cnd hc1
  · -- capacity zero: no `free`
    ok_split w525_ok with kp0 sp0 mm0 kp1 di1 sp1 ra1 ww1 rg1
    have hww : writesWithin w525.S0 [] = true := by simp only [writesWithin, mm0, List.all_nil]
    have hd : st1.data.dmem = st.data.dmem :=
      dmem_ext fun q => (hm1.sameOutside_within hwf hww) q fun ⟨p, hp, _⟩ => by simp at hp
    have hsp : rspOf st1.data = rspOf st.data := by
      show st1.data.regs.get64 .rsp = _
      rw [reg_of hm1 sp0]
      exact (eval_ptr rfl 32).trans hrsp.symm
    obtain ⟨sb, hb, -⟩ := a.base
    exact .done _ ⟨hpc1, fx.of_mem hd hsp hm1.df, by rw [hd]; exact a.tb, a.lt, by rw [hd]; exact a.rw,
      ⟨sb, hb.of_mem hd⟩⟩
  -- `free`
  ok_split w525_ok with kp0 sp0 mm0 kp1 di1 sp1 ra1 ww1 rg1
  have hcap : capAt st.data.dmem (at' (B m) 688) ≠ 0 := fun h => hc1 (by rw [L104]; exact h)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 := soG hm1 hwf ww1 rfl rfl
  have hcf1 := cf_keepG hpre fx.bd.cf hf1 (by decide) hm1.df hk1
  have eG : ∀ o, o < 5456 → (G m + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 5448 + o := fun o ho => by
    rw [toNat_add_ofNat _ _ (by omega), hG]
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 24 := by
    show st1.data.regs.get64 .rsp = _
    rw [reg_of hm1 sp1]; exact eval_ptr rfl 24
  have hs1 : (rspOf st1.data).toNat = (rspOf m).toNat - 5424 := by rw [hsp1, eG 24 (by decide)]; omega
  have hfS : SameOutside st.data.dmem st1.data.dmem (InStk K m) :=
    hf1.mono (stk_ofG hpre (lim := [(0, 24, 32)]) (by decide))
  have hl1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_stk hpre hfS
  -- the block
  have gO := a.gO
  obtain ⟨bnz, blv, bM, bN, bA, -⟩ := gO.vec.own hcap
  have hN0 : 0 < capAt st.data.dmem (at' (B m) 688) * 16 := by omega
  have hnS : ∀ q, InRange (ptrAt st.data.dmem (at' (B m) 688)) (capAt st.data.dmem (at' (B m) 688) * 16) q →
      ¬InStk K m q := fun q hq hs => by
    have h1 := inStk_mE hpre hs
    rw [gO.fr hcap q hq] at h1
    exact absurd h1 (by decide)
  have hrdi : reg st1.data .rdi = ptrAt st.data.dmem (at' (B m) 688) := by
    show st1.data.regs.get64 .rdi = _
    rw [reg_of hm1 di1]
    show E.load 0 72 8 = _
    rw [load_eq rfl (gM.of_kept hk) (by decide), show G m + BitVec.ofNat 64 72 = at' (B m) 40 from
      (aG hpre 40).symm, a.w40]
  have hWin : (win st1.data).toNat = (rspOf m).toNat - 5424 - stack := by
    unfold win; rw [toNat_below (by omega), hs1]
  obtain ⟨wM, wN, wG⟩ := stackPartE hpre (b := win st1.data) (n := stack + 8) (by omega_only [hWin, h0])
    (by omega_only [hWin, h0])
  have hP : FreePre st1.data := by
    refine ⟨⟨by omega, wM.of_kept (hk.trans hk1), wN, wG, hm1.df.trans (fx.bd.cf.df.trans hpre.stk.df)⟩,
      .inr ⟨capAt st.data.dmem (at' (B m) 688) * 16, ?_⟩⟩
    rw [hrdi]
    refine ⟨by rw [hl1]; exact blv, bM.of_kept hk1, bN, bA, apart_nb hN0 (by omega) fun q h1 h2 => hnS q h1 ?_⟩
    rw [inRange_iff wN, hWin] at h2
    exact ⟨by omega, by omega⟩
  have hlive1 : live st1.data.dmem (reg st1.data .rdi) = some (capAt st.data.dmem (at' (B m) 688) * 16) := by
    rw [hrdi, hl1]; exact blv
  have hne0 : reg st1.data .rdi ≠ 0 := by rw [hrdi]; exact bnz
  let X : BitVec 64 → Prop := fun q =>
    InRange (ptrAt st.data.dmem (at' (B m) 688)) (capAt st.data.dmem (at' (B m) 688) * 16) q ∨
      InRange base size q ∨ InRange (win st1.data) stack q
  refine CallFrame.free hcf1 hpc1 hfree hP (X := X)
    (Rf := InRange (ptrAt st.data.dmem (at' (B m) 688)) (capAt st.data.dmem (at' (B m) 688) * 16))
    (fun d' hq => by
      obtain ⟨-, -, -, haf, hso⟩ := hq.2 _ hlive1 hne0
      rw [hrdi] at haf hso
      exact ⟨haf, hso⟩) ?_ fun st2 hpc2 hsp2 hq hcf2 hcs2 => ?_
  · intro p hp j hj hx
    simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
    obtain ⟨o1, o2⟩ : 5368 ≤ p.1 ∧ p.1 ≤ 5416 := by
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, bG hpre, BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    have eo := eG (32 + (p.1 + j)) (by omega)
    rcases hx with h | h | h
    · exact hnS _ h ⟨by omega, by omega⟩
    · exact not_inRange_of_apart gA gN base_nw (by omega) h
    · rw [inRange_iff (wN.mono (by omega)), hWin, eo] at h; omega
  obtain ⟨-, -, hlv2, haf, hso⟩ := hq.2 _ hlive1 hne0
  rw [hrdi] at hlv2 haf hso
  have hcf : CallFrame (mE m) (B m) (svWs m) st2.data := ⟨hcf2.words, hcf2.df, fun q hq => hcf2.kept q (fun hr => by
    rw [gO.fr hcap q hr] at hq; exact absurd hq (by decide)) hq⟩
  have hf12 := hf1.trans haf
  -- the frame's bytes kept
  have hFr : ∀ o n, o + n ≤ 5424 → 0 < n → ∀ q, InRange (at' (B m) o) n q →
      st2.data.dmem.get? q = st.data.dmem.get? q := fun o n h1 hn q hq => hf12 q fun h => by
    obtain ⟨fM, fN, fA⟩ := frameP hpre (o := o) (n := n) h1 hn
    have e := frame_nat' hpre (o := o) (by omega)
    have hq' := hq
    rw [inRange_iff fN, e] at hq'
    rcases h with ⟨p, hp, hp1, hp2⟩ | h | h | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      dsimp only at hp1 hp2
      omega
    · exact hnS q h (stkR hpre h1 hq)
    · exact notIn_of_apart fA fN base_nw hq h
    · rw [inRange_iff (wN.mono (by omega)), hWin] at h; omega
  have kZ : ∀ o, o + 8 ≤ 5424 → word st2.data.dmem (at' (B m) o) = word st.data.dmem (at' (B m) o) := fun o h => by
    obtain ⟨-, fN, -⟩ := frameP hpre (o := o) (n := 8) h (by decide)
    exact word_congr fun j hj => hFr o 8 h (by decide) _ (inRange_add fN hj)
  -- from the base
  obtain ⟨sb, hb, hg⟩ := a.base
  have hPs : ∀ q, InRange (ptrAt st.data.dmem (at' (B m) 688)) (capAt st.data.dmem (at' (B m) 688) * 16) q →
      sb.data.dmem.get? q = none := fun q hq => hg q hq
  have hl2 : ∀ q, (sb.data.dmem.get? q).isSome → live st2.data.dmem q = live st.data.dmem q := fun q hs => by
    have hne : q ≠ ptrAt st.data.dmem (at' (B m) 688) := fun he => by
      have h0' := hPs _ (Reg0Alloc.inRange_add (ptrAt st.data.dmem (at' (B m) 688)) hN0)
      rw [BitVec.add_zero, ← he] at h0'
      rw [h0'] at hs
      exact absurd hs (by decide)
    exact (hlv2 q hne).trans (hl1 q)
  have kb : ∀ q, InRange (at' (B m) 1128) 24 q ∨ InRange (at' (B m) 304) 24 q ∨ InRange (at' (B m) 352) 24 q →
      st2.data.dmem.get? q = st.data.dmem.get? q := fun q hq => by
    rcases hq with hq | hq | hq
    · exact hFr 1128 24 (by decide) (by decide) q hq
    · exact hFr 304 24 (by decide) (by decide) q hq
    · exact hFr 352 24 (by decide) (by decide) q hq
  have s2 := hb.since.step (hf12.mono fun q h => by
      rcases h with ⟨p, hp, hp1, hp2⟩ | h | h | h
      · exact .inl (.inl (stk_ofG hpre (lim := [(0, 24, 32)]) (by decide) q ⟨p, hp, hp1, hp2⟩))
      · exact .inr (hPs q h)
      · exact .inl (.inr (.inl h))
      · rw [inRange_iff (wN.mono (by omega)), hWin] at h; exact .inl (.inl ⟨by omega, by omega⟩))
    (fun q hs h1 => hso.2.1 q (fun hr => by rw [hPs q hr] at hs; exact absurd hs (by decide)) (hk1 q h1))
    hl2 (fun o ho _ _ => kZ o (by have := keepB_le ho; omega)) (kZ 136 (by decide)) (kZ 624 (by decide)) kb
  have hri : Alloc.RegInv st2.data.dmem := Reg0Alloc.regInv_free (Reg0Alloc.regInv_same fx.bd.ri hl1 hk1) hP hq
  have hsp : rspOf st2.data = B m := by rw [hsp2, hsp1, BitVec.add_assoc, bG hpre]; rfl
  have fx2 := FixB.moveW hpre hb.fx s2.fr s2.kp hsp hcf s2.lv hri s2.kw s2.k136 s2.k624
    fun q hq => s2.kb q (.inl hq)
  have kt2 : ∀ q, InRange (at' (B m) 304) 80 q → st2.data.dmem.get? q = sb.data.dmem.get? q := fun q hq =>
    (hFr 304 80 (by decide) (by decide) q hq).trans (hb.kt q hq)
  obtain ⟨own2, t2⟩ := terms_keepC hpre hb.own hb.terms rfl s2.fr s2.kp s2.lv kt2
  -- heap bytes outside the freed block and the registry
  have kH : ∀ q, (mE m).dmem.get? q = none → ¬InRange (ptrAt st.data.dmem (at' (B m) 688))
      (capAt st.data.dmem (at' (B m) 688) * 16) q → ¬InRange base size q →
      st2.data.dmem.get? q = st.data.dmem.get? q := fun q hn hr hg' => hf12 q fun h => by
    rcases h with ⟨p, hp, hp1, hp2⟩ | h | h | h
    · have := inStk_mE hpre (stk_ofG hpre (lim := [(0, 24, 32)]) (by decide) q ⟨p, hp, hp1, hp2⟩)
      rw [hn] at this; exact absurd this (by decide)
    · exact hr h
    · exact hg' h
    · rw [inRange_iff (wN.mono (by omega)), hWin] at h
      have := inStk_mE hpre (q := q) ⟨by omega, by omega⟩
      rw [hn] at this; exact absurd this (by decide)
  -- `A`
  have h560 := hFr 560 24 (by decide) (by decide)
  obtain ⟨p560, l560⟩ := hdr_in (a := at' (B m) 560) (o := 0) (by decide) h560
  rw [show at' (at' (B m) 560) 0 = at' (B m) 560 from BitVec.add_zero _] at p560 l560
  have aO := a.tb.aO
  have aEl : ∀ q, InBlk st.data.dmem (at' (B m) 560) 16 q → st2.data.dmem.get? q = st.data.dmem.get? q := fun q hq => by
    have h0 : capAt st.data.dmem (at' (B m) 560) ≠ 0 := fun h0 => by
      unfold InBlk at hq; rw [h0, Nat.zero_mul] at hq; unfold InRange at hq; omega
    obtain ⟨-, -, -, oN, oA, -⟩ := aO.vec.own h0
    exact kH q (aO.fr h0 q hq) (fun hr => a.gA q hr hq) (notIn_of_apart oA oN base_nw hq)
  have aO2 : OwnV m st2.data.dmem (at' (B m) 560) 16 := aO.keepH h560 (fun h0 => by
      have hne' : ptrAt st.data.dmem (at' (B m) 560) ≠ ptrAt st.data.dmem (at' (B m) 688) := fun he =>
        a.gA _ (gO.self (by decide) hcap) (by rw [← he]; exact aO.self (by decide) h0)
      exact (hlv2 _ hne').trans (hl1 _))
    fun h0 q hq => by
      obtain ⟨-, -, aM, -, -, -⟩ := aO.vec.own h0
      rw [aEl q hq]; exact mapped_get aM hq
  -- `lambda_c`
  obtain ⟨-, lS⟩ := lam_sb hb a.lt
  obtain ⟨-, -, lE, lA⟩ := lam_blk fx a.lt
  obtain ⟨-, lN, -, -⟩ := lam_blk fx a.lt
  have hl0 : word st2.data.dmem (lamP m st.data.dmem c) = word st.data.dmem (lamP m st.data.dmem c) :=
    word_congr fun j hj => by
      have hq := inRange_add lN (show j < 16 by omega)
      exact kH _ (lE _ hq) (fun hr => by have := lS _ hq; rw [hPs _ hr] at this; exact absurd this (by decide))
        (notIn_of_apart lA lN base_nw hq)
  have bA : InBlk st2.data.dmem (at' (B m) 560) 16 = InBlk st.data.dmem (at' (B m) 560) 16 := by
    unfold InBlk capAt; rw [p560, kZ 560 (by decide)]
  obtain ⟨p1128, -⟩ := hdr_in (a := at' (B m) 1128) (o := 0) (by decide) (hFr 1128 24 (by decide) (by decide))
  rw [show at' (at' (B m) 1128) 0 = at' (B m) 1128 from BitVec.add_zero _] at p1128
  exact .done _ ⟨hpc2, fx2, ⟨t2, own2, (vecE_keep aO.vec h560 aEl).trans a.tb.aV, aO2,
    (kZ 80 (by decide)).trans a.tb.w80⟩, a.lt, a.rw.keep (fun o _ => kZ o (by omega)) p1128 p560 l560 hl0,
    ⟨sb, ⟨hb.fx, hb.terms, hb.own, s2, kt2, fun q hq => hb.aF q (by rw [← bA]; exact hq)⟩⟩⟩

end

end

end X86.Pilot.StackOpenBasis
