module

public import X86.Pilot.StackOpenBasis353C
public import X86.Pilot.BasisEqRgEq
public import X86.Pilot.AllocZeroed

/-!
# `stack_open::open`'s basis: claim `c`'s `eq_part` (`h353`)

`post353`: from the machine at the call (`C353`), `eq_part`'s contract (`BasisEq.PostRg`): `pi` at frame 688 in a fresh
owned block of 64 elements, `resT` read back as `eqPart point offset 0 6` (`eqPart_resAs`, the point's bytes as at the
entry); everything else by `Fix353.moveC` (its writes: frame 688, the window below the return address, the registry,
bytes not data memory).
-/

namespace X86.Pilot.StackOpenBasis

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenHead X86.Pilot.StackOpenBasis309 X86.Code.F.Stack_open_open
open X86.Pilot.NC36Model (resA ptA resT_eq resA_congr)

@[expose] public section

/-- The frame words the basis keeps miss frame 688 to 712. -/
theorem keepB_688 {o : Nat} (h : KeepB o) : o + 8 ≤ 688 ∨ 712 ≤ o := by
  rcases h with h | h
  · simp only [kbO, fwO, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
    omega
  · omega

theorem midN_le (n : Nat) : BasisEq.midN n 0 6 ≤ n := by
  unfold BasisEq.midN; split
  · omega
  · split <;> omega

section
variable [XHost] [AllocModel]

/-- **Back from claim `c`'s `eq_part`.** -/
theorem post353 {C : Callees} {K k : Nat} (hK : 368 ≤ K)
    (heq : Spec (Labels.label NC36Model.eqPL) BasisEq.Pre BasisEq.PostRg) {m : MachineData} (hpre : Pre C K m)
    {lam : V} {phi : List V} {c : Nat} {st : MachineState} (a : At353 C K k m lam phi c st) (st1 : MachineState)
    (cc : C353 m c st st1.data)
    (hpc : st1.pc = Labels.label NC36Model.eqPL ∧ retOf st1.data = Host.addrOf (k + 362)) :
    Eventually stepX (At362 C K k m lam phi c) st1 := by
  have fx := a.fx
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨gM, gN, gA⟩ := stackPartE hpre (b := G m) (n := 5456) (by omega) (by omega)
  have hk := fx.bd.cf.kept
  have hk1 := cc.kp
  have hkm1 : Kept (mE m).dmem st1.data.dmem := hk.trans hk1
  have hal := hpre.al
  have eG : ∀ o, o < 5456 → (G m + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 5448 + o := fun o ho => by
    rw [toNat_add_ofNat _ _ (by omega), hG]
  have hs1 : (rspOf st1.data).toNat = (rspOf m).toNat - 5424 := by rw [cc.rsp, eG 24 (by decide)]; omega
  obtain ⟨-, zN, -⟩ := stackPartE hpre (b := G m + BitVec.ofNat 64 24) (n := 8) (by rw [eG 24 (by decide)]; omega)
    (by rw [eG 24 (by decide)]; omega)
  have hin24 : ∀ q, InRange (G m + BitVec.ofNat 64 24) 8 q → InStk K m q := fun q h => by
    rw [inRange_iff zN, eG 24 (by decide)] at h
    exact ⟨by omega, by omega⟩
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 24) 8) := fun q h => cc.fb q h
  have hl1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_stk hpre (hf1.mono hin24)
  have rget : ∀ {a : BitVec 64} {n : Nat}, RO K m a n → (∀ q, InRange a n q → st.data.dmem.get? q = m.dmem.get? q) →
      ∀ q, InRange a n q → st1.data.dmem.get? q = m.dmem.get? q :=
    fun hro hst q hq => (cc.fb q fun h => roNS hpre hro hq (hin24 q h)).trans (hst q hq)
  -- `eq_part`'s arguments
  have hs0 : BasisEq.sOf st1.data = 0 := (congrArg BitVec.toNat cc.r8).trans rfl
  have he6 : BasisEq.eOf st1.data = 6 := (congrArg BitVec.toNat cc.r9).trans rfl
  have hn : BasisEq.nOf st1.data = lenAt m.dmem (clE m c) := congrArg BitVec.toNat cc.rdx
  have hoff : BasisEq.offOf st1.data = (word m.dmem (at' (clE m c) 24)).toNat := congrArg BitVec.toNat cc.rcx
  have hpP : BasisEq.pP st1.data = ptrAt m.dmem (clE m c) := cc.rsi
  have eR : BasisEq.rS st1.data = ptrAt m.dmem (clE m c) + BitVec.ofNat 64 0 := by
    unfold BasisEq.rS; rw [hpP, hs0] <;> rfl
  have ek : BasisEq.kOf st1.data = BasisEq.midN (lenAt m.dmem (clE m c)) 0 6 := by
    simp only [BasisEq.kOf, BasisEq.midOf, hn, hs0, he6, Nat.sub_zero]
  have eO : BasisEq.outOf st1.data = at' (B m) 688 := cc.rdi
  have hmid := midN_le (lenAt m.dmem (clE m c))
  -- the point
  have hpt := ptO_ro hpre c
  rw [ptO_fst, ptO_snd] at hpt
  have hpG := rget hpt fun q hq => ptO_get hpre fx.bd (by rw [ptO_fst, ptO_snd]; exact hq)
  have hro := ro_part hpt (o := 0) (k := 16 * BasisEq.midN (lenAt m.dmem (clE m c)) 0 6) (by omega)
  obtain ⟨pM, pN, pS, pA, -⟩ := hpt
  have pM1 : Mapped st1.data.dmem (ptrAt m.dmem (clE m c)) (16 * lenAt m.dmem (clE m c)) := fun i hi => by
    rw [hpG _ (inRange_add pN hi)]; exact pM i hi
  -- the table
  have tG := rget hpre.eT fun q hq =>
    roK_get hpre fx.bd hpre.eT (fun q hq => ⟨(hpre.eTB q hq).2, (hpre.eTB q hq).1⟩) hq
  obtain ⟨tM, tN, tS, tA, -⟩ := hpre.eT
  -- the window
  have hW : (MallocKit.W 408 st1.data).toNat = (rspOf m).toNat - 5424 - (stack + 408) := by
    unfold MallocKit.W; rw [toNat_below (by omega), hs1]
  obtain ⟨wM, wN, wG⟩ := stackPartE hpre (b := MallocKit.W 408 st1.data) (n := stack + 408 + 8)
    (by omega_only [hW, hK, h0, h8]) (by omega_only [hW, h0])
  have hO := frame_nat' hpre (o := 688) (by decide)
  obtain ⟨oM, oN, oG⟩ := frameP hpre (o := 688) (n := 24) (by decide) (by decide)
  have hP : BasisEq.Pre st1.data := by
    have pS' := hro.2.2.1
    have tS' := tS
    unfold Apart at pS' tS'
    rw [hS1, hS2] at pS' tS'
    refine ⟨⟨by omega, wM.of_kept hkm1, wN, wG, cc.df.trans (fx.bd.cf.df.trans hpre.stk.df)⟩, by rw [hs1]; omega,
      by rw [hs0, he6]; decide, by rw [he6]; decide, by rw [he6, hs0]; decide, fun _ => ?_, fun _ => ?_, fun _ => ?_,
      fun _ => ?_, fun _ => hpre.e8, by rw [eO]; exact oM.of_kept hkm1, by rw [eO]; exact oN, ?_, by rw [eO]; exact oG,
      fun i hi => by rw [tG _ (inRange_add tN hi)]; exact tM i hi, tN, hpre.eTa, ?_, ?_, ?_, tA⟩
    · rw [eR, ek]; exact pM1.shift (by omega)
    · rw [eR, ek]; exact hro.2.1
    · rw [eR, ek]; unfold Apart; rw [hW]; omega
    · rw [eR, ek]; exact hro.2.2.2.1
    · rw [eO]; unfold Apart; rw [hO, hW]; omega
    · exact (show word st1.data.dmem EqTableSerial.T = word m.dmem EqTableSerial.T from
        word_congr fun j hj => tG _ (inRange_add tN (by omega))).trans hpre.eT0
    · refine (show word st1.data.dmem (EqTableSerial.T + BitVec.ofNat 64 8) =
        word m.dmem (EqTableSerial.T + BitVec.ofNat 64 8) from word_congr fun j hj => by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact tG _ (inRange_add tN (by omega))).trans hpre.eT1
    · unfold Apart; rw [hW]; omega
  -- `eq_part`'s writes
  let X : BitVec 64 → Prop := fun q => InRange (BasisEq.outOf st1.data) 24 q ∨ InRange base size q ∨
    InRange (MallocKit.W 408 st1.data) (stack + 408) q ∨ st1.data.dmem.get? q = none
  have hGX : ∀ o, 32 ≤ o → o < 5456 → (o + 1 ≤ 720 ∨ 744 ≤ o) → ¬X (G m + BitVec.ofNat 64 o) :=
    fun o h1 h2 h3 => by
    have eo := eG o h2
    rintro (h | h | h | h)
    · rw [eO, inRange_iff oN, hO, eo] at h; omega
    · exact not_inRange_of_apart gA gN base_nw h2 h
    · rw [inRange_iff (wN.mono (by omega)), hW, eo] at h; omega
    · have := gM.of_kept hkm1 o h2; rw [h] at this; exact absurd this (by decide)
  refine CallFrame.step cc.cf (env := Env.ofMachine st1.data [] (fun _ => 0) 0)
    (show Sym.Stop.Ok _ k st1 (.call NC36Model.eqPL 362) from hpc) heq hP (X := X)
    (fun _ hq => ⟨hq.1.2.2.2.2.2.2.2.2.1, hq.1.2.2.2.2.2.2.2.2.2⟩) ?_
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  · intro p hp j hj
    simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
    obtain ⟨o1, o2⟩ : 5368 ≤ p.1 ∧ p.1 ≤ 5416 := by
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, bG hpre, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hGX _ (by omega) (by omega) (by omega)
  obtain ⟨⟨hlen, hcl', hc63, hp0, hF, hlp, htb, hlv', hfr2, hsv⟩, hrg⟩ := hq
  have hk2 : Kept st1.data.dmem st2.data.dmem := hsv.2.1
  have hk12 : Kept st.data.dmem st2.data.dmem := hk1.trans hk2
  have hlenR : BasisEq.lenR st1.data = 64 := by unfold BasisEq.lenR; rw [he6, hs0] <;> rfl
  rw [hlenR] at hlen hcl' htb
  have hn0 : 0 < BasisEq.capO st1.data st2.data * 16 := by omega
  have hf12 : SameOutside st.data.dmem st2.data.dmem (fun q => InRange (G m + BitVec.ofNat 64 24) 8 q ∨ X q) :=
    hf1.trans hfr2
  -- bytes and words of the frame outside 688 to 712
  have kR : ∀ o n, o + n ≤ 5424 → 0 < n → (o + n ≤ 688 ∨ 712 ≤ o) → ∀ q, InRange (at' (B m) o) n q →
      st2.data.dmem.get? q = st.data.dmem.get? q := fun o n h1 hn0 h2 q hq => hf12 q fun h => by
    obtain ⟨fM, fN, fA⟩ := frameP hpre (o := o) (n := n) h1 hn0
    have e := frame_nat' hpre (o := o) (by omega)
    have hq' := hq
    rw [inRange_iff fN, e] at hq'
    rcases h with h | h | h | h | h
    · rw [inRange_iff zN, eG 24 (by decide)] at h; omega
    · rw [eO, inRange_iff oN, hO] at h; omega
    · exact notIn_of_apart fA fN base_nw hq h
    · rw [inRange_iff (wN.mono (by omega)), hW] at h; omega
    · have := mapped_get (fM.of_kept hkm1) hq; rw [h] at this; exact absurd this (by decide)
  have kZ : ∀ o, o + 8 ≤ 5424 → (o + 8 ≤ 688 ∨ 712 ≤ o) →
      word st2.data.dmem (at' (B m) o) = word st.data.dmem (at' (B m) o) := fun o h1 h2 => by
    obtain ⟨-, fN, -⟩ := frameP hpre (o := o) (n := 8) h1 (by decide)
    exact word_congr fun j hj => kR o 8 h1 (by decide) h2 _ (inRange_add fN hj)
  have hne : ∀ q, (st.data.dmem.get? q).isSome → q ≠ BasisEq.ptrO st1.data st2.data := fun q hq he => by
    have h0' := hF.2.1 0 hn0
    rw [BitVec.add_zero, ← he] at h0'
    have := hk1 _ hq
    rw [h0'] at this
    exact absurd this (by decide)
  have hl : ∀ q, (st.data.dmem.get? q).isSome → live st2.data.dmem q = live st.data.dmem q := fun q hq =>
    (hlv' q (hne q hq) (hk1 _ hq)).trans (hl1 q)
  have hri : Alloc.RegInv st2.data.dmem := hrg (Reg0Alloc.regInv_same fx.bd.ri hl1 hk1)
  have hsp : rspOf st2.data = B m := by rw [hsp2, cc.rsp, BitVec.add_assoc, bG hpre]; rfl
  have hfW : SameOutside st.data.dmem st2.data.dmem (WrC K m st.data.dmem) := hf12.mono fun q h => by
    rcases h with h | h | h | h | h
    · exact .inl (hin24 q h)
    · rw [eO] at h; exact .inl (stkR hpre (o := 688) (n := 24) (by decide) h)
    · exact .inr (.inl h)
    · rw [inRange_iff (wN.mono (by omega)), hW] at h; exact .inl ⟨by omega, by omega⟩
    · exact .inr (.inr (WdcKit.none_of_kept hk1 h))
  obtain ⟨f2, t2⟩ := Fix353.moveC hpre ⟨a.fx, a.lt, a.w8, a.w96, a.own, a.base⟩ a.terms hfW hk12 hsp hcf2 hl hri
    (fun o ho => have h := keepB_le ho; kZ o (by omega) (keepB_688 ho)) (kZ 8 (by decide) (by decide))
    (kZ 136 (by decide) (by decide)) (kZ 624 (by decide) (by decide)) (kR 1128 24 (by decide) (by decide) (by decide))
    (kR 304 80 (by decide) (by decide) (by decide))
  -- `pi`'s vector
  have e16 : at' (B m) 688 + BitVec.ofNat 64 16 = BasisEq.outOf st1.data + BitVec.ofNat 64 16 := by rw [eO] <;> rfl
  have e8 : ptrAt st2.data.dmem (at' (B m) 688) = BasisEq.ptrO st1.data st2.data := by
    unfold ptrAt BasisEq.ptrO; rw [eO] <;> rfl
  have ec : capAt st2.data.dmem (at' (B m) 688) = BasisEq.capO st1.data st2.data := by
    unfold capAt BasisEq.capO; rw [eO]
  have gLen : lenAt st2.data.dmem (at' (B m) 688) = 64 := by
    unfold lenAt; rw [e16, hlen] <;> rfl
  have hpt2 : ∀ j < BasisEq.midN (lenAt m.dmem (clE m c)) 0 6 - 0,
      ptA st1.data.dmem (ptrAt m.dmem (clE m c) + BitVec.ofNat 64 (16 * 0)) j =
        ptA m.dmem (ptrAt m.dmem (clE m c) + BitVec.ofNat 64 (16 * 0)) j := fun j hj => by
    have hw : ∀ o, o + 8 ≤ 16 * lenAt m.dmem (clE m c) →
        word st1.data.dmem (ptrAt m.dmem (clE m c) + BitVec.ofNat 64 o) =
          word m.dmem (ptrAt m.dmem (clE m c) + BitVec.ofNat 64 o) := fun o ho =>
      word_congr fun i hi => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hpG _ (inRange_add pN (by omega))
    unfold ptA
    rw [BitVec.add_assoc (ptrAt m.dmem (clE m c)), ← BitVec.ofNat_add, BitVec.add_assoc (ptrAt m.dmem (clE m c)),
      ← BitVec.ofNat_add, hw (16 * 0 + 16 * j) (by omega), hw (16 * 0 + 16 * j + 8) (by omega)]
  have gam : vecE st2.data.dmem (at' (B m) 688) = piOf m c := by
    unfold vecE piOf
    rw [gLen, e8, esAt_tbl htb, claimsOf_getD a.lt]
    unfold claimAt vecE
    dsimp only
    rw [eqPart_resAs _ _ _ _ 0 6 (by decide), resT_eq, hpP, hn, hoff, hs0, he6,
      show 2 ^ (6 - 0) = 64 from rfl]
    exact List.map_congr_left fun j _ => by simp only [Function.comp, resA_congr hpt2 j]
  have hcap : 64 ≤ capAt st2.data.dmem (at' (B m) 688) := by rw [ec]; exact hcl'
  refine ⟨hpc2, f2, t2, (hcs2 .rbx rfl).trans (cc.rbx.trans a.rbx), ?_,
    (hcs2 .r12 rfl).trans (cc.r12.trans (a.r12.trans (kZ 336 (by decide) (by decide)).symm)), gLen, gam,
    ⟨⟨by rw [gLen]; exact hcap, by rw [ec]; exact hc63, fun _ => ?_⟩, fun _ q hq => ?_⟩,
    ⟨st, ⟨a.fx, a.lt, a.w8, a.w96, a.own, a.base⟩, a.terms, hfW, hk12, hl, fun o h1 h2 _ => kZ o h1 h2,
      fun q h => h.elim (kR 304 80 (by decide) (by decide) (by decide) q) (kR 1128 24 (by decide) (by decide)
        (by decide) q), fun q hq => ?_⟩⟩
  · refine (hcs2 .rbp rfl).trans (cc.rbp.trans (a.rbp.trans ?_))
    unfold slotP; rw [kZ 296 (by decide) (by decide)]
  · rw [e8, ec]
    refine ⟨hp0, hlp, hF.2.2.1, hF.1, hF.2.2.2, ?_⟩
    exact AllocZeroed.fresh_apart hF hn0 (oM.of_kept hkm1) (by decide) oN
  · rw [e8, ec] at hq
    exact WdcKit.none_of_kept hkm1 (fresh_none hF hq)
  · rw [e8, ec] at hq
    exact WdcKit.none_of_kept hk1 (fresh_none hF hq)

/-- **`eq_part(point, offset, 0..6)`.** -/
theorem h353 {C : Callees} {K k : Nat} (hp : Placed code k) (hK : 368 ≤ K)
    (heq : Spec (Labels.label NC36Model.eqPL) BasisEq.Pre BasisEq.PostRg) : H353 C K k :=
  fun _ hpre _ _ _ _ a => walk353 hp hpre a fun st1 cc hpc => post353 hK heq hpre a st1 cc hpc

end

end

end X86.Pilot.StackOpenBasis
