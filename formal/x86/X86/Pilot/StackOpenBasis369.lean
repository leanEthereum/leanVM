module

public import X86.Pilot.StackOpenBasis353P

/-!
# `stack_open::open`'s basis: `free(gamma.ptr)` (`h369`)

Walk `StackOpenWalksK.w369`: with capacity zero straight to 373 (no memory written), else `free` of `pi`'s block (R15).
The block is owned (no byte of the erased entry, so no stack byte) and was not data memory at claim `c`'s cut 353
(`Prev353.blk`): `Fix353` and the terms move from that state (`Fix353.moveC`), the whole change since being the stack,
the registry and bytes not data memory then.
-/

namespace X86.Pilot.StackOpenBasis

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenWalksK X86.Code.F.Stack_open_open X86.Pilot.StackOpenHead
  X86.Pilot.StackOpenBasis309

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **`free(gamma.ptr)`** when its capacity is nonzero. -/
theorem h369 {C : Callees} {K k : Nat} (hp : Placed code k)
    (hfree : Spec (Labels.label "free") FreePre FreePost) : H369 C K k := by
  intro m hpre lam phi c st a
  have fx := a.f.fx
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨gM, gN, gA⟩ := stackPartE hpre (b := G m) (n := 5456) (by omega) (by omega)
  have hk := fx.bd.cf.kept
  have hal := hpre.al
  have hGa : (G m).toNat % 16 = 0 := by omega
  let E := Env.ofMachine st.data [(G m, 5456)] (fun _ => 0) (Host.addrOf (k + 373)).toBitVec
  have hwf : E.WF := by env_with [⟨gM.of_kept hk, gN⟩] [hG, h0, h8]
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := fx.bd.rsp.trans (bG hpre)
  have hm : Match E SF st.data := by match_with using [SF] [hrsp] [hG, hal, h0, h8, hGa]
  have L720 : E.load 0 720 8 = word st.data.dmem (at' (B m) 688) := by
    rw [load_eq rfl (gM.of_kept hk) (by decide), show G m + BitVec.ofNat 64 720 = at' (B m) 688 from
      (aG hpre 688).symm]
  walk_keep hp w369 hwf a.pc hm as st1 hm1 hc1 hpc1
  all_goals cnd hc1
  · -- capacity zero: no `free`
    ok_split w369_ok with kp0 sp0 mm0 kp1 di1 sp1 ra1 ww1
    have hww : writesWithin w369.S0 [] = true := by simp only [writesWithin, mm0, List.all_nil]
    have hd : st1.data.dmem = st.data.dmem :=
      dmem_ext fun q => (hm1.sameOutside_within hwf hww) q fun ⟨p, hp, _⟩ => by simp at hp
    have hsp : rspOf st1.data = rspOf st.data := by
      show st1.data.regs.get64 .rsp = _
      rw [reg_of hm1 sp0]
      exact (eval_ptr rfl 32).trans hrsp.symm
    refine .done _ ⟨hpc1, a.f.of_mem hd hsp hm1.df, by rw [hd]; exact a.terms, ?_, ?_, ?_, by rw [hd]; exact a.pi⟩
    · exact (reg_all hm1 kp0 (q := .rbx) (by simp)).trans a.rbx
    · exact (reg_all hm1 kp0 (q := .rbp) (by simp)).trans (by rw [hd]; exact a.rbp)
    · exact (reg_all hm1 kp0 (q := .r12) (by simp)).trans (by rw [hd]; exact a.r12)
  -- `free`
  ok_split w369_ok with kp0 sp0 mm0 kp1 di1 sp1 ra1 ww1
  have hcap : capAt st.data.dmem (at' (B m) 688) ≠ 0 := fun h => hc1 (by rw [L720]; exact h)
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
    exact a.r15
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
  -- from claim `c`'s cut 353
  obtain ⟨s0, p⟩ := a.prev
  have hPs0 : ∀ q, InRange (ptrAt st.data.dmem (at' (B m) 688)) (capAt st.data.dmem (at' (B m) 688) * 16) q →
      s0.data.dmem.get? q = none := p.blk
  have hfW : SameOutside s0.data.dmem st2.data.dmem (WrC K m s0.data.dmem) := (p.fr.trans hf12).mono fun q h => by
    rcases h with h | ⟨p', hp', hp1, hp2⟩ | h | h | h
    · exact h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      subst hp'
      dsimp only at hp1 hp2
      exact .inl ⟨by omega, by omega⟩
    · exact .inr (.inr (hPs0 q h))
    · exact .inr (.inl h)
    · rw [inRange_iff (wN.mono (by omega)), hWin] at h; exact .inl ⟨by omega, by omega⟩
  have hk02 : Kept s0.data.dmem st2.data.dmem := fun q hs =>
    hso.2.1 q (fun hb => by rw [hPs0 q hb] at hs; exact absurd hs (by decide)) (hk1 q (p.kp q hs))
  have hl02 : ∀ q, (s0.data.dmem.get? q).isSome → live st2.data.dmem q = live s0.data.dmem q := fun q hs => by
    have hne : q ≠ ptrAt st.data.dmem (at' (B m) 688) := fun he => by
      have h0' := hPs0 _ (Reg0Alloc.inRange_add (ptrAt st.data.dmem (at' (B m) 688)) hN0)
      rw [BitVec.add_zero, ← he, ] at h0'
      rw [h0'] at hs
      exact absurd hs (by decide)
    exact (hlv2 q hne).trans ((hl1 q).trans (p.lv q hs))
  have hri : Alloc.RegInv st2.data.dmem := Reg0Alloc.regInv_free (Reg0Alloc.regInv_same fx.bd.ri hl1 hk1) hP hq
  have hsp : rspOf st2.data = B m := by rw [hsp2, hsp1, BitVec.add_assoc, bG hpre]; rfl
  have kw2 : ∀ o, o + 8 ≤ 5424 → (o + 8 ≤ 688 ∨ 712 ≤ o) → (o + 8 ≤ 1264 ∨ 2288 ≤ o) →
      word st2.data.dmem (at' (B m) o) = word s0.data.dmem (at' (B m) o) := fun o h1 h2 h3 =>
    (kZ o h1).trans (p.kw o h1 h2 h3)
  obtain ⟨f2, t2⟩ := Fix353.moveC hpre p.f p.terms hfW hk02 hsp hcf hl02 hri
    (fun o ho => have h := keepB_le ho; kw2 o (by omega) (keepB_688 ho) (by omega))
    (kw2 8 (by decide) (by decide) (by decide)) (kw2 136 (by decide) (by decide) (by decide))
    (kw2 624 (by decide) (by decide) (by decide))
    (fun q hq => (hFr 1128 24 (by decide) (by decide) q hq).trans (p.kb q (.inr hq)))
    (fun q hq => (hFr 304 80 (by decide) (by decide) q hq).trans (p.kb q (.inl hq)))
  refine .done _ ⟨hpc2, f2, t2, (hcs2 .rbx rfl).trans ((reg_all hm1 kp1 (q := .rbx) (by simp)).trans a.rbx), ?_,
    (hcs2 .r12 rfl).trans ((reg_all hm1 kp1 (q := .r12) (by simp)).trans (a.r12.trans (kZ 336 (by decide)).symm)),
    ?_⟩
  · refine (hcs2 .rbp rfl).trans ((reg_all hm1 kp1 (q := .rbp) (by simp)).trans (a.rbp.trans ?_))
    unfold slotP; rw [kZ 296 (by decide)]
  · rw [← a.pi]
    exact esAt_congr fun o ho => by rw [atAdd]; exact kZ _ (by omega)

end

end

end X86.Pilot.StackOpenBasis
