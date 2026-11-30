module

public import X86.Pilot.StackOpenBasis288
public import X86.Pilot.DispatchView
public import X86.Pilot.StackOpenBasisBase

/-!
# `stack_open::open`'s basis: the `Terms` (`b331`, cut 331 to 353)

Walk `w331b`: the `Terms` at frame 304 (the claims' blocks `Vec { n + 1, RBX, n + 1 }`, empty patterns and rings,
`lane_vars`), RBP the claims' `Vec<&StackClaim>`, frame 8 its end, RBX 0, R12 8 (the empty branch at 449 refuted by
`n + 1 ≠ 0`). The claims' blocks and each `gamma` kept (not stack bytes), so `TermsAt` of `tAt m 0 0` and
`TermsOwn`; the rest by `Fix281.moveC`, `FixB.of281`.
-/

namespace X86.Pilot.StackOpenBasis

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenWalksB X86.Code.F.Stack_open_open X86.Pilot.StackOpenHead

@[expose] public section

theorem at2 (x : BitVec 64) (a b : Nat) : at' (at' x a) b = at' x (a + b) := by
  simp only [at']; rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem getD_map_lt {α β : Type} {l : List α} {f : α → β} {c : Nat} (h : c < l.length) (d : β) (d' : α) :
    (l.map f).getD c d = f (l.getD c d') := by
  simp [List.getD_eq_getElem?_getD, h]

section
variable [XHost] [AllocModel]

/-- **`FixB` from `Fix281`**, the powers and the program from `lambda`. -/
theorem FixB.of281 {C : Callees} {K : Nat} {m : MachineData} {lam : V} {phi : List V} {st : MachineState}
    (h : Fix281 K m phi st) (hl : Lam309 m lam st)
    (hc : Cont (whole C m) (psOf m.dmem (psP m)) (afterLam C m phi lam) (psOf st.data.dmem (psP m))) :
    FixB C K m lam phi st :=
  ⟨h.bd, h.cfg, h.clv, h.sep, fun p hp => h.fw p (by
      unfold basWs at hp
      unfold frameWs
      rcases List.mem_append.mp hp with hp | hp
      · exact List.mem_append_left _ hp
      · exact List.mem_append_right _ (List.mem_of_mem_drop hp)),
    h.phiAt, hl.w624, hl.lams, hl.lamO, hl.w136, hc⟩

/-- **The `Terms`**, to the patterns' loop. -/
theorem b331 {C : Callees} {K k : Nat} (hp : Placed code k) : B331 C K k := by
  intro m hpre phi lam st a
  have fx := a.fx
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨gM, gN, gA⟩ := stackPartE hpre (b := G m) (n := 5456) (by omega) (by omega)
  have hk := fx.bd.cf.kept
  have hal := hpre.al
  have hGa : (G m).toNat % 16 = 0 := by omega
  let E := Env.ofMachine st.data [(G m, 5456)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨gM.of_kept hk, gN⟩] [hG, h0, h8]
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := fx.bd.rsp.trans (bG hpre)
  have hr12 : st.data.regs.get64 .r12 = G m + BitVec.ofNat 64 656 := a.r12.trans (aG hpre 624)
  have hm : Match E S331b st.data := by match_with using [S331b] [hrsp, hr12] [hG, hal, h0, h8, hGa]
  have ld : ∀ o, o + 8 ≤ 5456 → E.load 0 o 8 = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq rfl (gM.of_kept hk) ho
  have hcl := nt_le hpre
  have hlog := hpre.sh
  have h13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (clN m) := a.r13
  have T3 : (BinOp.apply .add .W64 (BitVec.ofNat 64 (clN m)) 1#64).toNat = clN m + 1 := by
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, addN, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hn1 : BinOp.apply .add .W64 (E.regs .r13) 1#64 = BitVec.ofNat 64 (clN m + 1) := by
    rw [show E.regs .r13 = BitVec.ofNat 64 (clN m) from h13]; exact addN _ _
  walk_keep hp w331b hwf a.pc hm as st1 hm1 hc1 hpc1
  · exfalso
    cnd hc1
    rw [hn1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show clN m + 1 < 2 ^ 64 by omega)] at hc1
    omega
  ok_split w331b_ok with kp ax bx bp sp r12 m40 m400 m392 m384 m376 m368 m360 m352 m344 m336 m408 ww rg
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 := soG hm1 hwf ww rfl rfl
  have hin1 := stk_ofG hpre (lim := [(0, 40, 48), (0, 336, 416)]) (by decide)
  have hfS : SameOutside st.data.dmem st1.data.dmem (InStk K m) := hf1.mono hin1
  have hcf1 := cf_keepG hpre fx.bd.cf hf1 (by decide) hm1.df hk1
  have hsp1 : rspOf st1.data = B m := by
    show st1.data.regs.get64 .rsp = _
    rw [reg_of hm1 sp]
    exact (eval_ptr rfl 32).trans (bG hpre).symm
  have hl1 := live_stk hpre hfS
  have hw1 : ∀ o, o + 8 ≤ 5456 →
      word st1.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym w331b.S1.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 5456) (by rw [rg]; rfl) rfl ho
  have eG : ∀ o, o < 5456 → (G m + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 5448 + o := fun o ho => by
    rw [toNat_add_ofNat _ _ (by omega), hG]
  have kG : ∀ o, 32 ≤ o → o + 8 ≤ 5456 → (o + 8 ≤ 40 ∨ 48 ≤ o) → (o + 8 ≤ 336 ∨ 416 ≤ o) →
      word st1.data.dmem (G m + BitVec.ofNat 64 o) = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o h1 h2 h3 h4 => hf1.word fun j hj h => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
      obtain ⟨p, hp, hp1, hp2⟩ := h
      rw [eG _ (by omega)] at hp1 hp2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> dsimp only at hp1 hp2 <;> omega
  have hkb : ∀ o ∈ kbO, (o + 8 ≤ 8 ∨ 16 ≤ o) ∧ (o + 8 ≤ 304 ∨ 384 ≤ o) := by decide
  have kw : ∀ o, KeepB o → word st1.data.dmem (at' (B m) o) = word st.data.dmem (at' (B m) o) := fun o ho => by
    have h1 := keepB_le ho
    have h2 : (o + 8 ≤ 8 ∨ 16 ≤ o) ∧ (o + 8 ≤ 304 ∨ 384 ≤ o) := by
      rcases ho with ho | ho
      · exact hkb o ho
      · omega
    rw [aG hpre]
    exact kG _ (by omega) (by omega) (by omega) (by omega)
  obtain ⟨f2, hps⟩ := Fix281.moveC hpre fx (hfS.mono fun q h => .inl h) hk1 hsp1 hcf1 (fun q _ => hl1 q)
    (Reg0Alloc.regInv_same fx.bd.ri hl1 hk1) kw
  -- the powers
  have hO : (at' (B m) 1128).toNat = (rspOf m).toNat - 5416 + 1128 := by
    simp only [at']; rw [toNat_add_ofNat _ _ (by omega), hB]
  obtain ⟨-, oN, -⟩ := stackPartE hpre (b := at' (B m) 1128) (n := 24) (by omega) (by omega)
  have h24 : ∀ q, InRange (at' (B m) 1128) 24 q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq =>
    hf1 q fun ⟨p, hp, hp1, hp2⟩ => by
      rw [inRange_iff oN, hO] at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> dsimp only at hp1 hp2 <;> omega
  obtain ⟨lo1, -⟩ := OwnV.keepC hpre a.lm.lamO (by decide) (hfS.mono fun q h => .inl h) hk1 (fun q _ => hl1 q) h24
  have hlm : Lam309 m lam st1 := by
    refine ⟨?_, lo1, ?_, ?_, (reg_all hm1 kp (q := .r14) (by simp)).trans a.lm.r14⟩
    · obtain ⟨-, hel⟩ := OwnV.keepC hpre a.lm.lamO (by decide) (hfS.mono fun q h => .inl h) hk1
        (fun q _ => hl1 q) h24
      exact (vecE_keep a.lm.lamO.vec h24 hel).trans a.lm.lams
    · rw [show at' (B m) 624 = G m + BitVec.ofNat 64 656 from aG hpre 624, kG _ (by decide) (by decide) (by decide)
        (by decide), ← aG hpre 624]
      exact a.lm.w624
    · rw [show at' (B m) 136 = G m + BitVec.ofNat 64 168 from aG hpre 136, kG _ (by decide) (by decide) (by decide)
        (by decide), ← aG hpre 136, a.lm.w136]
      exact (word_in (a := at' (B m) 1128) (o := 8) (by decide) h24).symm
  -- the claims' blocks
  have hblk : ∀ q, InRange (reg st.data .rbx) (40 * (clN m + 1)) q → st1.data.dmem.get? q = st.data.dmem.get? q :=
    fun q hq => hfS q fun hs => by
      have := inStk_mE hpre hs
      rw [a.fr q hq] at this
      exact absurd this (by decide)
  have aT : ∀ o n, 336 + o = n → n + 8 ≤ 5456 →
      word st1.data.dmem (at' (B m) 304 + BitVec.ofNat 64 o) = (loadSym w331b.S1.mem 0 n 8).eval E :=
    fun o n hn hn' => by
      rw [atAdd, aG hpre, show 32 + (304 + o) = n by omega]
      exact hw1 n hn'
  have W0 : word st1.data.dmem (at' (B m) 304) = BitVec.ofNat 64 (clN m + 1) := by
    have := aT 0 336 rfl (by decide)
    rw [BitVec.add_zero, m336] at this
    rw [this]
    exact a.r15
  have W8 : word st1.data.dmem (at' (B m) 304 + BitVec.ofNat 64 8) = reg st.data .rbx := by
    rw [aT 8 344 rfl (by decide), m344]; rfl
  have W16 : word st1.data.dmem (at' (B m) 304 + BitVec.ofNat 64 16) = BitVec.ofNat 64 (clN m + 1) := by
    rw [aT 16 352 rfl (by decide), m352]
    exact hn1
  have W72 : word st1.data.dmem (at' (B m) 304 + BitVec.ofNat 64 72) = BitVec.ofNat 64 (lvOf m) := by
    rw [aT 72 408 rfl (by decide), m408]
    show E.load 0 656 8 = _
    rw [ld 656 (by decide), ← aG hpre 624]
    exact a.lm.w624
  have Wz : ∀ o n, 336 + o = n → loadSym w331b.S1.mem 0 n 8 = .lit 0 → n + 8 ≤ 5456 →
      word st1.data.dmem (at' (B m) 304 + BitVec.ofNat 64 o) = 0 := fun o n hn hz hn' => by
    rw [aT o n hn hn', hz]; rfl
  have hA : ∀ o j, at' (at' (B m) 304) o + BitVec.ofNat 64 j = at' (B m) 304 + BitVec.ofNat 64 (o + j) :=
    fun o j => by simp only [at']; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hcap24 : capAt st1.data.dmem (at' (at' (B m) 304) 24) = 0 := by
    unfold capAt; rw [Wz 24 360 rfl m360 (by decide)]; rfl
  have hlen24 : lenAt st1.data.dmem (at' (at' (B m) 304) 24) = 0 := by
    unfold lenAt; rw [hA, Wz _ 376 rfl m376 (by decide)]; rfl
  have hcap48 : capAt st1.data.dmem (at' (at' (B m) 304) 48) = 0 := by
    unfold capAt; rw [Wz 48 384 rfl m384 (by decide)]; rfl
  have hlen48 : lenAt st1.data.dmem (at' (at' (B m) 304) 48) = 0 := by
    unfold lenAt; rw [hA, Wz _ 400 rfl m400 (by decide)]; rfl
  have hptr : ptrAt st1.data.dmem (at' (B m) 304) = reg st.data .rbx := W8
  have hlen : lenAt st1.data.dmem (at' (B m) 304) = clN m + 1 := by
    unfold lenAt; rw [W16, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hcap : capAt st1.data.dmem (at' (B m) 304) = clN m + 1 := by
    unfold capAt; rw [W0, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hcbs : ∀ c < clN m + 1, let e := at' (reg st.data .rbx) (40 * c)
      let cb := claimBlocks (lvOf m) ((claimsOf m).getD c ⟨0, []⟩)
      vecE st1.data.dmem e = cb.gamma ∧ (word st1.data.dmem (at' e 24)).toNat = cb.rs ∧
        (word st1.data.dmem (at' e 32)).toNat = cb.re ∧ OwnV m st1.data.dmem e 16 := fun c hc => by
    obtain ⟨g1, g2, g3, g4⟩ := a.cbs c hc
    have he : ∀ q, InRange (at' (reg st.data .rbx) (40 * c)) 24 q → st1.data.dmem.get? q = st.data.dmem.get? q :=
      fun q hq => hblk q (inR_shift (o := 40 * c) hq (by omega))
    obtain ⟨o1, hel⟩ := OwnV.keepC hpre g4 (by decide) (hfS.mono fun q h => .inl h) hk1 (fun q _ => hl1 q) he
    refine ⟨(vecE_keep g4.vec he hel).trans g1, ?_, ?_, o1⟩
    · rw [at2, word_in (a := reg st.data .rbx) (o := 40 * c + 24) (n := 40 * (clN m + 1)) (by omega) hblk, ← at2]
      exact g2
    · rw [at2, word_in (a := reg st.data .rbx) (o := 40 * c + 32) (n := 40 * (clN m + 1)) (by omega) hblk, ← at2]
      exact g3
  have hgc : ∀ c < clN m + 1, (tAt m 0 0).claims.getD c ⟨[], 0, 0⟩ =
      claimBlocks (lvOf m) ((claimsOf m).getD c ⟨0, []⟩) := fun c hc =>
    getD_map_lt (by rw [claimsOf_len]; exact hc) _ _
  have hnc : (tAt m 0 0).claims.length = clN m + 1 := by
    simp only [tAt, termsAt, List.length_map, claimsOf_len]
  have hS : ∀ q, InRange (at' (B m) 304) 24 q → ((mE m).dmem.get? q).isSome := fun q hq => by
    have e304 : (at' (B m) 304).toNat = (rspOf m).toNat - 5416 + 304 := by
      simp only [at']; rw [toNat_add_ofNat _ _ (by omega), hB]
    obtain ⟨-, tN, -⟩ := stackPartE hpre (b := at' (B m) 304) (n := 24) (by omega) (by omega)
    rw [inRange_iff tN, e304] at hq
    exact inStk_mE hpre ⟨by omega, by omega⟩
  have hter : TermsAt st1.data.dmem (at' (B m) 304) (tAt m 0 0) := by
    refine ⟨?_, by rw [hlen, hnc], by rw [hlen24]; rfl, by rw [hlen48]; rfl, fun c hc => ?_, fun p hp => ?_,
      fun b hb => ?_⟩
    · show (word st1.data.dmem (at' (B m) 304 + BitVec.ofNat 64 72)).toNat = lvOf m
      rw [W72, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by unfold lvOf; omega)
    · rw [hnc] at hc
      obtain ⟨g1, g2, g3, -⟩ := hcbs c hc
      simp only
      rw [hptr, hgc c hc]
      exact ⟨g1, g2, g3⟩
    · exact absurd hp (by simp [tAt, termsAt, patsTo])
    · exact absurd hb (by simp [tAt, termsAt])
  have hown : TermsOwn m st1.data.dmem (at' (B m) 304) := by
    refine ⟨⟨⟨by rw [hlen, hcap]; exact Nat.le_refl _, by rw [hcap]; omega, fun _ => ?_⟩, fun _ q hq => ?_⟩,
      fun c hc => ?_, ⟨⟨by rw [hlen24, hcap24]; exact Nat.le_refl _, by rw [hcap24]; decide,
        fun h => absurd hcap24 h⟩, fun h => absurd hcap24 h⟩, fun p hp => absurd hp (by rw [hlen24]; omega),
      ⟨⟨by rw [hlen48, hcap48]; exact Nat.le_refl _, by rw [hcap48]; decide, fun h => absurd hcap48 h⟩,
        fun h => absurd hcap48 h⟩, fun b hb => absurd hb (by rw [hlen48]; omega),
      fun b hb => absurd hb (by rw [hlen48]; omega), fun b hb => absurd hb (by rw [hlen48]; omega)⟩
    · rw [hptr, hcap, Nat.mul_comm]
      refine ⟨a.nz, (hl1 _).trans a.rbx, a.mp.of_kept hk1, a.nw, a.ag, ?_⟩
      refine DispatchKit.apart_of_notIn (by omega) (by decide) fun q hq hq' => ?_
      have := hS q hq'
      rw [a.fr q hq] at this
      exact absurd this (by decide)
    · rw [hptr, hcap, Nat.mul_comm] at hq
      exact a.fr q hq
    · rw [hlen] at hc
      rw [hptr]
      exact (hcbs c hc).2.2.2
  have fxB := FixB.of281 (C := C) f2 hlm (by rw [hps]; exact a.cont)
  refine .done _ ⟨hpc1, fxB, by omega, ?_, ?_, ?_, ?_, ?_, hter, hown, ⟨st1, BaseB.refl fxB hown hcap24 hlen24⟩⟩
  · show st1.data.regs.get64 .rbp = word st1.data.dmem (at' (B m) 296) + BitVec.ofNat 64 (8 * 0)
    rw [reg_of hm1 bp, BitVec.add_zero, kw 296 (.inl (by decide)), aG hpre]
    exact ld 328 (by decide)
  · exact reg_of hm1 bx
  · show st1.data.regs.get64 .r12 = _
    rw [reg_of hm1 r12, show at' (B m) 336 = G m + BitVec.ofNat 64 368 from aG hpre 336, hw1 368 (by decide), m368]
    exact a.lm.r14.symm
  · rw [show at' (B m) 8 = G m + BitVec.ofNat 64 40 from aG hpre 8, hw1 40 (by decide), m40,
      kw 296 (.inl (by decide)), aG hpre]
    simp only [Sym.eval]
    rw [hn1, ld 328 (by decide), show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, mulN]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [Nat.mul_comm]
  · exact f2.fw (96, _) (by unfold frameWs loopWs; exact List.mem_append_right _ (.tail _ (.head _)))

end

end

end X86.Pilot.StackOpenBasis
