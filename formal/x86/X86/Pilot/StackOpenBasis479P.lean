module

public import X86.Pilot.StackOpenBasis479C
public import X86.Pilot.StackOpenBasis353P
public import X86.Pilot.StackOpenBasisBase

/-!
# `stack_open::open`'s basis: claim `c`'s rows' `eq_part` (`h479`)

`post479`: from the machine at the call (`C479`), `eq_part`'s contract (`BasisEq.PostRg`) with `lane_vars..log_n`:
`gamma` at frame 688 in a fresh owned block of 64 elements, `gamC m c` (`eqPart_resAs`); `FixB` by `FixB.moveW`, the
terms and `A` kept (`WrC` writes), the base by `Since.step`, `gamma`'s block none at the call hence at the base and
apart from `A`'s.
-/

namespace X86.Pilot.StackOpenBasis

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenHead X86.Pilot.StackOpenBasis309 X86.Code.F.Stack_open_open
open X86.Pilot.NC36Model (resA ptA resT_eq resA_congr)

@[expose] public section

/-- The frame words the basis keeps but 64 miss 8 to 16, 56 to 64 and 688 to 712. -/
theorem keepB_479 {o : Nat} (h : KeepB o) : 16 ≤ o ∧ 64 ≤ o ∧ (o + 8 ≤ 688 ∨ 712 ≤ o) := by
  rcases h with h | h
  · simp only [kbO, fwO, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
    omega
  · omega

theorem midN_le' {n s e : Nat} (h : s ≤ n) : BasisEq.midN n s e ≤ n := by
  unfold BasisEq.midN; split
  · omega
  · split <;> omega


section
variable [XHost] [AllocModel]

/-- **Back from claim `c`'s rows' `eq_part`.** -/
theorem post479 {C : Callees} {K k : Nat} (hK : 368 ≤ K)
    (heq : Spec (Labels.label NC36Model.eqPL) BasisEq.Pre BasisEq.PostRg) {m : MachineData} (hpre : Pre C K m)
    {lam : V} {phi : List V} {c : Nat} {st : MachineState} (a : At479 C K k m lam phi c st) (st1 : MachineState)
    (cc : C479 K m c st st1.data)
    (hpc : st1.pc = Labels.label NC36Model.eqPL ∧ retOf st1.data = Host.addrOf (k + 496)) :
    Eventually stepX (At496 C K k m lam phi c) st1 := by
  have fx := a.fx
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨gM, gN, gA⟩ := stackPartE hpre (b := G m) (n := 5456) (by omega) (by omega)
  have hk := fx.bd.cf.kept
  have hk1 := cc.kp
  have hkm1 : Kept (mE m).dmem st1.data.dmem := hk.trans hk1
  have hal := hpre.al
  have hsh := hpre.sh
  have hlt := a.lt
  have eG : ∀ o, o < 5456 → (G m + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 5448 + o := fun o ho => by
    rw [toNat_add_ofNat _ _ (by omega), hG]
  have hs1 : (rspOf st1.data).toNat = (rspOf m).toNat - 5424 := by rw [cc.rsp, eG 24 (by decide)]; omega
  have hin : ∀ q, (InRange (G m + BitVec.ofNat 64 24) 8 q ∨ InRange (G m + BitVec.ofNat 64 40) 8 q ∨
      InRange (G m + BitVec.ofNat 64 88) 8 q) → InStk K m q := fun q h => by
    rcases h with h | h | h <;> rw [inRange_add_iff (by omega)] at h <;> exact ⟨by omega, by omega⟩
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InStk K m) := cc.fb.mono hin
  have hl1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_stk hpre hf1
  have rget : ∀ {a : BitVec 64} {n : Nat}, RO K m a n → (∀ q, InRange a n q → st.data.dmem.get? q = m.dmem.get? q) →
      ∀ q, InRange a n q → st1.data.dmem.get? q = m.dmem.get? q :=
    fun hro hst q hq => (hf1 q fun h => roNS hpre hro hq h).trans (hst q hq)
  -- `eq_part`'s arguments
  have hlv : lvOf m = logN m - 6 := rfl
  have hsL : BasisEq.sOf st1.data = lvOf m := by
    show (st1.data.regs.get64 .r8).toNat = _
    rw [show st1.data.regs.get64 .r8 = _ from cc.r8, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (show lvOf m < 2 ^ 64 by unfold lvOf; omega)
  have heL : BasisEq.eOf st1.data = logN m := by
    show (st1.data.regs.get64 .r9).toNat = _
    rw [show st1.data.regs.get64 .r9 = _ from cc.r9, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (show logN m < 2 ^ 64 by omega)
  have hn : BasisEq.nOf st1.data = lenAt m.dmem (clE m c) := congrArg BitVec.toNat cc.rdx
  have hoff : BasisEq.offOf st1.data = (word m.dmem (at' (clE m c) 24)).toNat := congrArg BitVec.toNat cc.rcx
  have hpP : BasisEq.pP st1.data = ptrAt m.dmem (clE m c) := cc.rsi
  have eR : BasisEq.rS st1.data = ptrAt m.dmem (clE m c) + BitVec.ofNat 64 (16 * lvOf m) := by
    unfold BasisEq.rS; rw [hpP, hsL]
  have ek : BasisEq.kOf st1.data = BasisEq.midN (lenAt m.dmem (clE m c)) (lvOf m) (logN m) - lvOf m := by
    simp only [BasisEq.kOf, BasisEq.midOf, hn, hsL, heL]
  have eO : BasisEq.outOf st1.data = at' (B m) 688 := cc.rdi
  -- the point
  have hpt := ptO_ro hpre c
  rw [ptO_fst, ptO_snd] at hpt
  have hpG := rget hpt fun q hq => ptO_get hpre fx.bd (by rw [ptO_fst, ptO_snd]; exact hq)
  have hro : lvOf m ≤ lenAt m.dmem (clE m c) → RO K m (ptrAt m.dmem (clE m c) + BitVec.ofNat 64 (16 * lvOf m))
      (16 * (BasisEq.midN (lenAt m.dmem (clE m c)) (lvOf m) (logN m) - lvOf m)) := fun hs =>
    ro_part hpt (by
      have h1 := midN_le' (e := logN m) hs
      have h2 := (BasisEq.mid_le (n := lenAt m.dmem (clE m c)) (show lvOf m ≤ logN m by unfold lvOf; omega)).1
      omega)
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
    have tS' := tS
    unfold Apart at tS'
    rw [hS1, hS2] at tS'
    refine ⟨⟨by omega, wM.of_kept hkm1, wN, wG, cc.df.trans (fx.bd.cf.df.trans hpre.stk.df)⟩, by rw [hs1]; omega,
      by rw [hsL, heL]; omega, by rw [heL]; omega, by rw [heL, hsL]; omega, fun hs => ?_, fun hs => ?_,
      fun hs => ?_, fun hs => ?_, fun _ => hpre.e8, by rw [eO]; exact oM.of_kept hkm1, by rw [eO]; exact oN, ?_,
      by rw [eO]; exact oG, fun i hi => by rw [tG _ (inRange_add tN hi)]; exact tM i hi, tN, hpre.eTa, ?_, ?_, ?_,
      tA⟩
    all_goals first
      | (rw [hsL, hn] at hs; rw [eR, ek]
         have := midN_le' (e := logN m) hs
         first
           | exact pM1.shift (by omega)
           | exact (hro hs).2.1
           | (have pS' := (hro hs).2.2.1; unfold Apart at pS' ⊢; rw [hS1, hS2] at pS'; rw [hW]; omega)
           | exact (hro hs).2.2.2.1)
      | (rw [eO]; unfold Apart; rw [hO, hW]; omega)
      | exact (show word st1.data.dmem EqTableSerial.T = word m.dmem EqTableSerial.T from
          word_congr fun j hj => tG _ (inRange_add tN (by omega))).trans hpre.eT0
      | (refine (show word st1.data.dmem (EqTableSerial.T + BitVec.ofNat 64 8) =
          word m.dmem (EqTableSerial.T + BitVec.ofNat 64 8) from word_congr fun j hj => by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact tG _ (inRange_add tN (by omega))).trans hpre.eT1)
      | (unfold Apart; rw [hW]; omega)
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
    (show Sym.Stop.Ok _ k st1 (.call NC36Model.eqPL 496) from hpc) heq hP (X := X)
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
  have h6 : logN m - lvOf m = 6 := by unfold lvOf; omega
  have hlenR : BasisEq.lenR st1.data = 64 := by unfold BasisEq.lenR; rw [heL, hsL, h6]
  rw [hlenR] at hlen hcl' htb
  have hn0 : 0 < BasisEq.capO st1.data st2.data * 16 := by omega
  -- bytes and words of the frame
  have kR2 : ∀ o n, o + n ≤ 5424 → 0 < n → (o + n ≤ 688 ∨ 712 ≤ o) → ∀ q, InRange (at' (B m) o) n q →
      st2.data.dmem.get? q = st1.data.dmem.get? q := fun o n h1 hn0 h2 q hq => hfr2 q fun h => by
    obtain ⟨fM, fN, fA⟩ := frameP hpre (o := o) (n := n) h1 hn0
    have e := frame_nat' hpre (o := o) (by omega)
    have hq' := hq
    rw [inRange_iff fN, e] at hq'
    rcases h with h | h | h | h
    · rw [eO, inRange_iff oN, hO] at h; omega
    · exact notIn_of_apart fA fN base_nw hq h
    · rw [inRange_iff (wN.mono (by omega)), hW] at h; omega
    · have := mapped_get (fM.of_kept hkm1) hq; rw [h] at this; exact absurd this (by decide)
  have kR : ∀ o n, o + n ≤ 5424 → 0 < n → (o + n ≤ 8 ∨ 16 ≤ o) → (o + n ≤ 56 ∨ 64 ≤ o) → (o + n ≤ 688 ∨ 712 ≤ o) →
      ∀ q, InRange (at' (B m) o) n q → st2.data.dmem.get? q = st.data.dmem.get? q :=
    fun o n h1 hn0 h2 h3 h4 q hq => (kR2 o n h1 hn0 h4 q hq).trans (cc.fb q fun h => by
      obtain ⟨-, fN, -⟩ := frameP hpre (o := o) (n := n) h1 hn0
      have e := frame_nat' hpre (o := o) (by omega)
      rw [inRange_iff fN, e] at hq
      rcases h with h | h | h <;> rw [inRange_add_iff (by omega)] at h <;> omega)
  have kZ : ∀ o, o + 8 ≤ 5424 → (o + 8 ≤ 8 ∨ 16 ≤ o) → (o + 8 ≤ 56 ∨ 64 ≤ o) → (o + 8 ≤ 688 ∨ 712 ≤ o) →
      word st2.data.dmem (at' (B m) o) = word st.data.dmem (at' (B m) o) := fun o h1 h2 h3 h4 => by
    obtain ⟨-, fN, -⟩ := frameP hpre (o := o) (n := 8) h1 (by decide)
    exact word_congr fun j hj => kR o 8 h1 (by decide) h2 h3 h4 _ (inRange_add fN hj)
  have kZ2 : ∀ o, o + 8 ≤ 5424 → (o + 8 ≤ 688 ∨ 712 ≤ o) →
      word st2.data.dmem (at' (B m) o) = word st1.data.dmem (at' (B m) o) := fun o h1 h2 => by
    obtain ⟨-, fN, -⟩ := frameP hpre (o := o) (n := 8) h1 (by decide)
    exact word_congr fun j hj => kR2 o 8 h1 (by decide) h2 _ (inRange_add fN hj)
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
  have hfW : SameOutside st.data.dmem st2.data.dmem (WrC K m st.data.dmem) := (cc.fb.trans hfr2).mono fun q h => by
    rcases h with h | h | h | h | h
    · exact .inl (hin q h)
    · rw [eO] at h; exact .inl (stkR hpre (o := 688) (n := 24) (by decide) h)
    · exact .inr (.inl h)
    · rw [inRange_iff (wN.mono (by omega)), hW] at h; exact .inl ⟨by omega, by omega⟩
    · exact .inr (.inr (WdcKit.none_of_kept hk1 h))
  have kw : ∀ o, KeepB o → o ≠ 64 → o ≠ 96 → word st2.data.dmem (at' (B m) o) = word st.data.dmem (at' (B m) o) :=
    fun o ho _ _ => by
    have h := keepB_479 ho
    have h' := keepB_le ho
    exact kZ o (by omega) (by omega) (by omega) h.2.2
  have k1128 := kR 1128 24 (by decide) (by decide) (by decide) (by decide) (by decide)
  have k560 := kR 560 24 (by decide) (by decide) (by decide) (by decide) (by decide)
  have fx2 := FixB.moveW hpre fx hfW hk12 hsp hcf2 hl hri kw (kZ 136 (by decide) (by decide) (by decide) (by decide))
    (kZ 624 (by decide) (by decide) (by decide) (by decide)) k1128
  obtain ⟨own2, t2⟩ := terms_keepC hpre a.tb.own a.tb.terms rfl hfW hk12 hl
    (kR 304 80 (by decide) (by decide) (by decide) (by decide) (by decide))
  obtain ⟨aO2, hel⟩ := OwnV.keepC hpre a.tb.aO (by decide) hfW hk12 hl k560
  obtain ⟨p1128, -⟩ := hdr_in (a := at' (B m) 1128) (o := 0) (by decide) k1128
  obtain ⟨p560, l560⟩ := hdr_in (a := at' (B m) 560) (o := 0) (by decide) k560
  rw [show at' (at' (B m) 1128) 0 = at' (B m) 1128 from BitVec.add_zero _] at p1128
  rw [show at' (at' (B m) 560) 0 = at' (B m) 560 from BitVec.add_zero _] at p560 l560
  have c560 : capAt st2.data.dmem (at' (B m) 560) = capAt st.data.dmem (at' (B m) 560) := by
    unfold capAt; rw [kZ 560 (by decide) (by decide) (by decide) (by decide)]
  -- `lambda_c`'s bytes
  obtain ⟨lM, lN, lE, lA⟩ := lam_blk fx hlt
  have lamB : ∀ q, InRange (lamP m st.data.dmem c) 16 q → st2.data.dmem.get? q = st.data.dmem.get? q :=
    fun q hq => hfW q fun h => by
    rcases h with h | h | h
    · have := inStk_mE hpre h; rw [lE q hq] at this; exact absurd this (by decide)
    · exact notIn_of_apart lA lN base_nw hq h
    · have := mapped_get lM hq; rw [h] at this; exact absurd this (by decide)
  have lamW : ∀ o, o + 8 ≤ 16 → word st2.data.dmem (at' (lamP m st.data.dmem c) o) =
      word st.data.dmem (at' (lamP m st.data.dmem c) o) := fun o ho => word_congr fun j hj => lamB _ (by
    rw [show at' (lamP m st.data.dmem c) o + BitVec.ofNat 64 j = lamP m st.data.dmem c + BitVec.ofNat 64 (o + j) by
      simp only [at']; rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
    exact inRange_add lN (by omega))
  have eL : at' (ptrAt st2.data.dmem (at' (B m) 1128)) (16 * (nPts m + c)) = lamP m st.data.dmem c := by
    rw [p1128]; rfl
  -- `gamma`'s vector
  have e16 : at' (B m) 688 + BitVec.ofNat 64 16 = BasisEq.outOf st1.data + BitVec.ofNat 64 16 := by rw [eO] <;> rfl
  have e8 : ptrAt st2.data.dmem (at' (B m) 688) = BasisEq.ptrO st1.data st2.data := by
    unfold ptrAt BasisEq.ptrO; rw [eO] <;> rfl
  have ec : capAt st2.data.dmem (at' (B m) 688) = BasisEq.capO st1.data st2.data := by
    unfold capAt BasisEq.capO; rw [eO]
  have gLen : lenAt st2.data.dmem (at' (B m) 688) = 64 := by
    unfold lenAt; rw [e16, hlen] <;> rfl
  have hpt2 : ∀ j < BasisEq.midN (lenAt m.dmem (clE m c)) (lvOf m) (logN m) - lvOf m,
      ptA st1.data.dmem (ptrAt m.dmem (clE m c) + BitVec.ofNat 64 (16 * lvOf m)) j =
        ptA m.dmem (ptrAt m.dmem (clE m c) + BitVec.ofNat 64 (16 * lvOf m)) j := fun j hj => by
    have hs : lvOf m ≤ lenAt m.dmem (clE m c) := by
      rcases Nat.lt_or_ge (lenAt m.dmem (clE m c)) (lvOf m) with hs | hs
      · have : BasisEq.midN (lenAt m.dmem (clE m c)) (lvOf m) (logN m) = lvOf m := by
          unfold BasisEq.midN; rw [ite_eq_left_of_eq_true _ _ (eq_true hs)]
        omega
      · exact hs
    have hm := midN_le' (e := logN m) hs
    have hw : ∀ o, o + 8 ≤ 16 * lenAt m.dmem (clE m c) →
        word st1.data.dmem (ptrAt m.dmem (clE m c) + BitVec.ofNat 64 o) =
          word m.dmem (ptrAt m.dmem (clE m c) + BitVec.ofNat 64 o) := fun o ho =>
      word_congr fun i hi => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hpG _ (inRange_add pN (by omega))
    unfold ptA
    rw [BitVec.add_assoc (ptrAt m.dmem (clE m c)), ← BitVec.ofNat_add, BitVec.add_assoc (ptrAt m.dmem (clE m c)),
      ← BitVec.ofNat_add, hw (16 * lvOf m + 16 * j) (by omega), hw (16 * lvOf m + 16 * j + 8) (by omega)]
  have gam : vecE st2.data.dmem (at' (B m) 688) = gamC m c := by
    unfold vecE gamC
    rw [gLen, e8, esAt_tbl htb, claimsOf_getD a.lt]
    unfold claimAt vecE
    dsimp only
    rw [eqPart_resAs _ _ _ _ (lvOf m) (logN m) (by unfold lvOf; omega), resT_eq, hpP, hn, hoff, hsL, heL, h6,
      show 2 ^ 6 = 64 from rfl]
    exact List.map_congr_left fun j _ => by simp only [Function.comp, resA_congr hpt2 j]
  have hcap : 64 ≤ capAt st2.data.dmem (at' (B m) 688) := by rw [ec]; exact hcl'
  have gFr : ∀ q, InBlk st2.data.dmem (at' (B m) 688) 16 q → st.data.dmem.get? q = none := fun q hq => by
    unfold InBlk at hq
    rw [e8, ec] at hq
    exact WdcKit.none_of_kept hk1 (fresh_none hF hq)
  have bA : InBlk st2.data.dmem (at' (B m) 560) 16 = InBlk st.data.dmem (at' (B m) 560) 16 := by
    unfold InBlk; rw [p560, c560]
  obtain ⟨sb, hb⟩ := a.base
  have kb : ∀ q, InRange (at' (B m) 1128) 24 q ∨ InRange (at' (B m) 304) 24 q ∨ InRange (at' (B m) 352) 24 q →
      st2.data.dmem.get? q = st.data.dmem.get? q := fun q hq => by
    rcases hq with hq | hq | hq
    · exact k1128 q hq
    · exact kR 304 24 (by decide) (by decide) (by decide) (by decide) (by decide) q hq
    · exact kR 352 24 (by decide) (by decide) (by decide) (by decide) (by decide) q hq
  have s2 := hb.since.step (hfW.mono fun q h => .inl h) (fun q _ h => hk12 q h)
    (fun q hq => hl q (hb.since.kp q hq)) kw (kZ 136 (by decide) (by decide) (by decide) (by decide))
    (kZ 624 (by decide) (by decide) (by decide) (by decide)) kb
  refine ⟨hpc2, fx2, ⟨t2, own2, ?_, aO2, ?_⟩, hlt, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, gLen, gam,
    ⟨⟨by rw [gLen]; exact hcap, by rw [ec]; exact hc63, fun _ => ?_⟩, fun _ q hq => ?_⟩,
    ⟨sb, ⟨hb.fx, hb.terms, hb.own, s2, fun q hq => (kR 304 80 (by decide) (by decide) (by decide) (by decide)
      (by decide) q hq).trans (hb.kt q hq), fun q hq => hb.aF q (by rw [← bA]; exact hq)⟩,
      fun q hq => WdcKit.none_of_kept hb.since.kp (gFr q hq)⟩, fun q hq hA => ?_⟩
  · rw [vecE_keep a.tb.aO.vec k560 hel, a.tb.aV, aRows_zero h6 lam phi (by omega)]
  · rw [kZ 80 (by decide) (by decide) (by decide) (by decide)]; exact a.tb.w80
  · rw [kZ 128 (by decide) (by decide) (by decide) (by decide), a.w128, p1128]
  · rw [kZ 48 (by decide) (by decide) (by decide) (by decide)]; exact a.w48
  · rw [kZ 64 (by decide) (by decide) (by decide) (by decide), a.w64, p560]
  · rw [kZ 24 (by decide) (by decide) (by decide) (by decide), a.w24, l560]
  · rw [kZ 16 (by decide) (by decide) (by decide) (by decide)]; exact a.w16
  · rw [kZ 96 (by decide) (by decide) (by decide) (by decide)]; exact a.w96
  · rw [kZ2 56 (by decide) (by decide)]; exact cc.w56
  · rw [kZ2 8 (by decide) (by decide), cc.w8, eL]
    have := (lamW 0 (by decide)).symm
    rwa [show at' (lamP m st.data.dmem c) 0 = lamP m st.data.dmem c from BitVec.add_zero _] at this
  · refine (hcs2 .r15 rfl).trans (cc.r15.trans ?_)
    rw [← at2, eL]
    exact (lamW 8 (by decide)).symm
  · rw [e8, ec]
    refine ⟨hp0, hlp, hF.2.2.1, hF.1, hF.2.2.2, ?_⟩
    exact AllocZeroed.fresh_apart hF hn0 (oM.of_kept hkm1) (by decide) oN
  · rw [e8, ec] at hq
    exact WdcKit.none_of_kept hkm1 (fresh_none hF hq)
  · have h1 := gFr q hq
    rw [bA] at hA
    unfold InBlk at hA
    have h0 : capAt st.data.dmem (at' (B m) 560) ≠ 0 := fun h0 => by
      rw [h0, Nat.zero_mul] at hA; unfold InRange at hA; omega
    obtain ⟨-, -, aM, -, -, -⟩ := a.tb.aO.vec.own h0
    have := mapped_get aM hA
    rw [h1] at this
    exact absurd this (by decide)

/-- **`eq_part(point, offset, lane_vars..log_n)`** and `lambda_c`. -/
theorem h479 {C : Callees} {K k : Nat} (hp : Placed code k) (hK : 368 ≤ K)
    (heq : Spec (Labels.label NC36Model.eqPL) BasisEq.Pre BasisEq.PostRg) : H479 C K k :=
  fun _ hpre _ _ _ _ a => walk479 hp hpre a fun st1 cc hpc => post479 hK heq hpre a st1 cc hpc

end

end

end X86.Pilot.StackOpenBasis
