module

public import X86.Pilot.StackOpenBasis353Kit
public import X86.Pilot.Memcpy

/-!
# `stack_open::open`'s basis: `pi` copied to the frame (`h362`)

Walk `StackOpenWalksK.w362`: the length check (`try_into` of 64 elements; the panic refuted by `At362.gLen`), R15
`pi`'s block, `memcpy(&frame 1264, pi, 1024)`. Only the stack is written: `Fix353.moveC`.
-/

namespace X86.Pilot.StackOpenBasis

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenWalksK X86.Code.F.Stack_open_open X86.Pilot.StackOpenHead

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **The length check and `memcpy`.** -/
theorem h362 {C : Callees} {K k : Nat} (hp : Placed code k)
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) : H362 C K k := by
  intro m hpre lam phi c st a
  have fx := a.f.fx
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨gM, gN, -⟩ := stackPartE hpre (b := G m) (n := 5456) (by omega) (by omega)
  have hk := fx.bd.cf.kept
  have hal := hpre.al
  have hGa : (G m).toNat % 16 = 0 := by omega
  let E := Env.ofMachine st.data [(G m, 5456)] (fun _ => 0) (Host.addrOf (k + 369)).toBitVec
  have hwf : E.WF := by env_with [⟨gM.of_kept hk, gN⟩] [hG, h0, h8]
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := fx.bd.rsp.trans (bG hpre)
  have hm : Match E SF st.data := by match_with using [SF] [hrsp] [hG, hal, h0, h8, hGa]
  have ld : ∀ o, o + 8 ≤ 5456 → E.load 0 o 8 = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq rfl (gM.of_kept hk) ho
  have eBo : ∀ o, o < 5424 → (at' (B m) o).toNat = (rspOf m).toNat - 5416 + o := fun o ho => by
    simp only [at']; rw [toNat_add_ofNat _ _ (by omega), hB]
  have eBj : ∀ o j, o + j < 5424 → (at' (B m) o + BitVec.ofNat 64 j).toNat = (rspOf m).toNat - 5416 + o + j :=
    fun o j h => by rw [toNat_add_ofNat _ _ (by rw [eBo o (by omega)]; omega), eBo o (by omega)]
  have hlen : (word st.data.dmem (at' (B m) 704)).toNat = 64 := by
    have := a.gLen
    unfold lenAt at this
    rw [atAdd] at this
    exact this
  walk_keep hp w362 hwf a.pc hm as st1 hm1 hc1 hpc1
  all_goals cnd hc1
  · exfalso
    rw [ld 736 (by decide), show G m + BitVec.ofNat 64 736 = at' (B m) 704 from (aG hpre 704).symm] at hc1
    exact hc1 hlen
  ok_split w362_ok with kp dx si di sp r15 ra ww rg
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 := soG hm1 hwf ww rfl rfl
  have hcf1 := cf_keepG hpre fx.bd.cf hf1 (by decide) hm1.df hk1
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 24 := by
    show st1.data.regs.get64 .rsp = _
    rw [reg_of hm1 sp]
    exact eval_ptr rfl 24
  have hs1 : (rspOf st1.data).toNat = (rspOf m).toNat - 5424 := by
    rw [hsp1, toNat_add_ofNat _ _ (by omega), hG]; omega
  -- `pi`'s block
  have gO := a.gO
  have hcap : 64 ≤ capAt st.data.dmem (at' (B m) 688) := a.gLen ▸ gO.vec.le
  obtain ⟨-, -, bM, bN, -, -⟩ := gO.vec.own (by omega)
  have bN' := bN
  unfold NoWrap at bN'
  have hsrcW : word st.data.dmem (at' (B m) 696) = ptrAt st.data.dmem (at' (B m) 688) := by
    unfold ptrAt; rw [atAdd]
  have hdst : Memcpy.dst st1.data = at' (B m) 1264 := by
    show st1.data.regs.get64 .rdi = _
    rw [reg_of hm1 di]
    exact (eval_ptr rfl 1296).trans (aG hpre 1264).symm
  have hsrc : Memcpy.src st1.data = ptrAt st.data.dmem (at' (B m) 688) := by
    show st1.data.regs.get64 .rsi = _
    rw [reg_of hm1 si]
    show E.load 0 728 8 = _
    rw [ld 728 (by decide), show G m + BitVec.ofNat 64 728 = at' (B m) 696 from (aG hpre 696).symm, hsrcW]
  have hln : Memcpy.len st1.data = 1024 := by
    show (st1.data.regs.get64 .rdx).toNat = _
    rw [reg_of hm1 dx]
    rfl
  have hz : (Memcpy.zone st1.data).toNat = (rspOf m).toNat - 5464 := by
    unfold Memcpy.zone; rw [toNat_below (by omega), hs1]; omega
  have hkm1 := hk.trans hk1
  obtain ⟨dM, dN, -⟩ := stackPartE hpre (b := at' (B m) 1264) (n := 1024) (by rw [eBo 1264 (by decide)]; omega)
    (by rw [eBo 1264 (by decide)]; omega)
  obtain ⟨zM, zN, -⟩ := stackPartE hpre (b := Memcpy.zone st1.data) (n := 48) (by rw [hz]; omega)
    (by rw [hz]; omega)
  obtain ⟨sM, sN⟩ := part_ok bM bN hk1 (b := ptrAt st.data.dmem (at' (B m) 688)) (n := 1024) (by omega) (by omega)
  -- the block is no stack byte
  have hnS : ∀ q, InRange (ptrAt st.data.dmem (at' (B m) 688)) 1024 q → ¬InStk K m q := fun q hq hs => by
    have h1 := inStk_mE hpre hs
    rw [gO.fr (by omega) q (inR_mono hq (by omega))] at h1
    exact absurd h1 (by decide)
  have aSD : Apart (ptrAt st.data.dmem (at' (B m) 688)) 1024 (at' (B m) 1264) 1024 :=
    apart_nb (by decide) (by decide) fun q h1 h2 => hnS q h1 (by
      rw [inRange_iff dN, eBo 1264 (by decide)] at h2; exact ⟨by omega, by omega⟩)
  have aSZ : Apart (ptrAt st.data.dmem (at' (B m) 688)) 1024 (Memcpy.zone st1.data) 48 :=
    apart_nb (by decide) (by decide) fun q h1 h2 => hnS q h1 (by
      rw [inRange_iff zN, hz] at h2; exact ⟨by omega, by omega⟩)
  have hP : Memcpy.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, zM.of_kept hkm1, zN, ?_, ?_, by omega,
      hm1.df.trans (fx.bd.cf.df.trans hpre.stk.df)⟩
    all_goals try rw [hdst]
    all_goals try rw [hsrc]
    all_goals try rw [hln]
    · exact dM.of_kept hkm1
    · exact dN
    · exact sM
    · exact sN
    · exact aSD.symm
    · unfold Apart; rw [eBo 1264 (by decide), hz]; omega
    · exact aSZ
  have svX : ∀ (Y : BitVec 64 → Prop), (∀ q, Y q → q.toNat < (rspOf m).toNat - 48) →
      ∀ p ∈ svWs m, ∀ j < 8, ¬Y (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) := fun Y hY p hp j hj h => by
    simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
    obtain ⟨o1, o2⟩ : 5368 ≤ p.1 ∧ p.1 ≤ 5416 := by
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have := hY _ h
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega), hB] at this
    omega
  refine CallFrame.step hcf1 hpc1 hmc hP
    (X := fun q => InRange (Memcpy.dst st1.data) (Memcpy.len st1.data) q ∨ InRange (Memcpy.zone st1.data) 40 q)
    (fun d' hq => ⟨hq.2.2.1, hq.2.2.2⟩) ?_ fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  · refine svX (fun q => InRange (Memcpy.dst st1.data) (Memcpy.len st1.data) q ∨
        InRange (Memcpy.zone st1.data) 40 q) fun q h => ?_
    rw [hdst, hln] at h
    rcases h with h | h
    · rw [inRange_iff dN, eBo 1264 (by decide)] at h; omega
    · rw [inRange_iff (zN.mono (by decide)), hz] at h; omega
  -- the step's writes as numbers
  let Z : BitVec 64 → Prop := fun q => ((rspOf m).toNat - 5464 ≤ q.toNat ∧ q.toNat < (rspOf m).toNat - 5416) ∨
    ((rspOf m).toNat - 5416 + 1264 ≤ q.toNat ∧ q.toNat < (rspOf m).toNat - 5416 + 2288)
  have hfZ : SameOutside st.data.dmem st2.data.dmem Z := (hf1.trans hq.2.2.1).mono fun q h => by
    rcases h with ⟨p, hp', h1, h2⟩ | h | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      subst hp'
      dsimp only at h1 h2
      exact .inl ⟨by omega, by omega⟩
    · rw [hdst, hln, inRange_iff dN, eBo 1264 (by decide)] at h; exact .inr ⟨by omega, by omega⟩
    · rw [inRange_iff (zN.mono (by decide)), hz] at h; exact .inl ⟨by omega, by omega⟩
  have hfS : SameOutside st.data.dmem st2.data.dmem (InStk K m) := hfZ.mono fun q h => by
    rcases h with h | h <;> exact ⟨by omega, by omega⟩
  have hk12 : Kept st.data.dmem st2.data.dmem := hk1.trans hq.2.2.2.2.1
  have hsp2' : rspOf st2.data = B m := by rw [hsp2, hsp1, BitVec.add_assoc, bG hpre]; rfl
  have hl2 := live_stk hpre hfS
  have kZ : ∀ o, o + 8 ≤ 5424 → (o + 8 ≤ 1264 ∨ 2288 ≤ o) →
      word st2.data.dmem (at' (B m) o) = word st.data.dmem (at' (B m) o) := fun o h1 h2 =>
    hfZ.word fun j hj h => by
      simp only [Z] at h
      rw [eBj o j (by omega)] at h
      omega
  have kR : ∀ o n, o + n ≤ 1264 → ∀ q, InRange (at' (B m) o) n q →
      st2.data.dmem.get? q = st.data.dmem.get? q :=
    fun o n hn q hq => hfZ q fun h => by
      have hn0 : 0 < n := by unfold InRange at hq; omega
      obtain ⟨-, oN, -⟩ := stackPartE hpre (b := at' (B m) o) (n := n) (by rw [eBo o (by omega)]; omega)
        (by rw [eBo o (by omega)]; omega)
      rw [inRange_iff oN, eBo o (by omega)] at hq
      simp only [Z] at h
      omega
  obtain ⟨f2, t2⟩ := Fix353.moveC hpre a.f a.terms (hfS.mono fun q h => .inl h) hk12 hsp2' hcf2
    (fun q _ => hl2 q) (Reg0Alloc.regInv_same fx.bd.ri hl2 hk12)
    (fun o ho => have h := keepB_le ho; kZ o (by omega) (by omega)) (kZ 8 (by decide) (by decide))
    (kZ 136 (by decide) (by decide)) (kZ 624 (by decide) (by decide)) (kR 1128 24 (by decide))
    (kR 304 80 (by decide))
  obtain ⟨gO2, gE⟩ := OwnV.keepC hpre gO (by decide) (hfS.mono fun q h => .inl h) hk12 (fun q _ => hl2 q)
    (kR 688 24 (by decide))
  -- the copy
  have hb := hq.1
  rw [hdst, hsrc, hln] at hb
  have hpi : esAt st2.data.dmem (at' (B m) 1264) 64 = piOf m c := by
    rw [← a.gam]
    unfold vecE
    rw [show lenAt st.data.dmem (at' (B m) 688) = 64 from a.gLen]
    refine esAt_move fun o ho => ?_
    rw [word_of_bytesOf hb sM (dM.of_kept (hkm1.trans hq.2.2.2.2.1)) (by omega)]
    exact word_congr fun i hi => hf1 _ fun ⟨p, hp', h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      subst hp'
      dsimp only at h1 h2
      refine hnS (ptrAt st.data.dmem (at' (B m) 688) + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ?_
        ⟨by omega, by omega⟩
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inR (by omega)
  have e296 := kZ 296 (by decide) (by decide)
  have e336 := kZ 336 (by decide) (by decide)
  have e696 := kZ 696 (by decide) (by decide)
  refine ⟨hpc2, f2, t2, ?_, ?_, ?_, ?_, gO2, hpi, ?_⟩
  · exact (hcs2 .rbx rfl).trans ((reg_all hm1 kp (q := .rbx) (by simp)).trans a.rbx)
  · refine (hcs2 .rbp rfl).trans ((reg_all hm1 kp (q := .rbp) (by simp)).trans (a.rbp.trans ?_))
    unfold slotP; rw [e296]
  · exact (hcs2 .r12 rfl).trans ((reg_all hm1 kp (q := .r12) (by simp)).trans (a.r12.trans e336.symm))
  · refine (hcs2 .r15 rfl).trans ?_
    show st1.data.regs.get64 .r15 = _
    rw [reg_of hm1 r15]
    show E.load 0 728 8 = _
    rw [ld 728 (by decide), show G m + BitVec.ofNat 64 728 = at' (B m) 696 from (aG hpre 696).symm, hsrcW]
    unfold ptrAt
    rw [atAdd]
    exact e696.symm
  · obtain ⟨s0, p⟩ := a.prev
    refine ⟨s0, p.f, p.terms, (p.fr.trans hfS).mono fun q h => ?_, p.kp.trans hk12,
      fun q hq => (hl2 q).trans (p.lv q hq), fun o h1 h2 h3 => (kZ o h1 h3).trans (p.kw o h1 h2 h3),
      fun q h => ?_, fun q hq => p.blk q ?_⟩
    · rcases h with h | h
      · exact h
      · exact .inl h
    · rcases h with h | h
      · exact (kR 304 80 (by decide) q h).trans (p.kb q (.inl h))
      · exact (kR 1128 24 (by decide) q h).trans (p.kb q (.inr h))
    · have ep : ptrAt st2.data.dmem (at' (B m) 688) = ptrAt st.data.dmem (at' (B m) 688) := by
        unfold ptrAt; rw [atAdd]; exact e696
      have ec : capAt st2.data.dmem (at' (B m) 688) = capAt st.data.dmem (at' (B m) 688) := by
        unfold capAt; rw [kZ 688 (by decide) (by decide)]
      rwa [ep, ec] at hq

end

end

end X86.Pilot.StackOpenBasis
