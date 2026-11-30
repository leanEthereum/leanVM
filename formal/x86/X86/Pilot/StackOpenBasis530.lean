module

public import X86.Pilot.StackOpenBasis525

/-!
# `stack_open::open`'s basis: after claim `c`'s row (`h530`, `h525`)

Walk `StackOpenWalksO.w530` from cut 530: frame 48 `+ 1`, frame 64 `+ 16`; the next claim (cut 479 with `c + 1`), or
after the last no ring (cut 733) or the rings' loop (cut 547, frame 64 and 48 `A`'s pointer and length). The writes are
below frame 80 (`rk_stk0`). `h525` composes `h525a` and `h530`.
-/

namespace X86.Pilot.StackOpenBasis

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenWalksO X86.Pilot.StackOpenWalksK X86.Code.F.Stack_open_open
  X86.Pilot.StackOpenHead X86.Pilot.StackOpenBasis309

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **The table's cuts' memory through a step writing stack bytes below frame 80.** -/
theorem rk_stk0 {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {lam : V} {phi : List V} {c l : Nat}
    {st st1 : MachineState} (fx : FixB C K m lam phi st) (tb : TabR m lam c l st.data.dmem)
    (base : ∃ sb, BaseA C K m lam phi sb st)
    (hf : SameOutside st.data.dmem st1.data.dmem (InStk K m)) (hk : Kept st.data.dmem st1.data.dmem)
    (hsp : rspOf st1.data = B m) (hcf : CallFrame (mE m) (B m) (svWs m) st1.data)
    (kF : ∀ q, InRange (at' (B m) 80) 5344 q → st1.data.dmem.get? q = st.data.dmem.get? q) :
    FixB C K m lam phi st1 ∧ TabR m lam c l st1.data.dmem ∧
      ptrAt st1.data.dmem (at' (B m) 560) = ptrAt st.data.dmem (at' (B m) 560) ∧
      lenAt st1.data.dmem (at' (B m) 560) = lenAt st.data.dmem (at' (B m) 560) ∧
      ptrAt st1.data.dmem (at' (B m) 1128) = ptrAt st.data.dmem (at' (B m) 1128) ∧
      (∃ sb, BaseA C K m lam phi sb st1) := by
  have hl1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_stk hpre hf
  have hfW : SameOutside st.data.dmem st1.data.dmem (WrC K m st.data.dmem) := hf.mono fun q h => .inl h
  have hri : Alloc.RegInv st1.data.dmem := Reg0Alloc.regInv_same fx.bd.ri hl1 hk
  have kB : ∀ o n, 80 ≤ o → o + n ≤ 5424 → ∀ q, InRange (at' (B m) o) n q →
      st1.data.dmem.get? q = st.data.dmem.get? q := fun o n h1 h2 q hq => kF q (inR80 h1 h2 hq)
  have kZ : ∀ o, 80 ≤ o → o + 8 ≤ 5424 → word st1.data.dmem (at' (B m) o) = word st.data.dmem (at' (B m) o) :=
    fun o h1 h2 => by
    obtain ⟨-, fN, -⟩ := frameP hpre (o := o) (n := 8) h2 (by decide)
    exact word_congr fun j hj => kB o 8 h1 h2 _ (inRange_add fN hj)
  have kw : ∀ o, KeepB o → o ≠ 64 → o ≠ 96 → word st1.data.dmem (at' (B m) o) = word st.data.dmem (at' (B m) o) :=
    fun o ho h64 _ => by
    have h := keepB_ex ho h64
    have h' := keepB_le ho
    exact kZ o (by omega) (by omega)
  have k1128 := kB 1128 24 (by decide) (by decide)
  have k560 := kB 560 24 (by decide) (by decide)
  have fx1 := FixB.moveW hpre fx hfW hk hsp hcf (fun q _ => hl1 q) hri kw (kZ 136 (by decide) (by decide))
    (kZ 624 (by decide) (by decide)) k1128
  obtain ⟨own1, t1⟩ := terms_keepC hpre tb.own tb.terms rfl hfW hk (fun q _ => hl1 q)
    (kB 304 80 (by decide) (by decide))
  obtain ⟨aO1, ael⟩ := OwnV.keepC hpre tb.aO (by decide) hfW hk (fun q _ => hl1 q) k560
  obtain ⟨p1128, -⟩ := hdr_in (a := at' (B m) 1128) (o := 0) (by decide) k1128
  obtain ⟨p560, l560⟩ := hdr_in (a := at' (B m) 560) (o := 0) (by decide) k560
  rw [show at' (at' (B m) 1128) 0 = at' (B m) 1128 from BitVec.add_zero _] at p1128
  rw [show at' (at' (B m) 560) 0 = at' (B m) 560 from BitVec.add_zero _] at p560 l560
  have bA : InBlk st1.data.dmem (at' (B m) 560) 16 = InBlk st.data.dmem (at' (B m) 560) 16 := by
    unfold InBlk capAt; rw [p560, kZ 560 (by decide) (by decide)]
  obtain ⟨sb, hb⟩ := base
  have kb : ∀ q, InRange (at' (B m) 1128) 24 q ∨ InRange (at' (B m) 304) 24 q ∨ InRange (at' (B m) 352) 24 q →
      st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq => by
    rcases hq with hq | hq | hq
    · exact k1128 q hq
    · exact kB 304 24 (by decide) (by decide) q hq
    · exact kB 352 24 (by decide) (by decide) q hq
  have s1 := hb.since.step (hfW.mono fun q h => .inl h) (fun q _ h => hk q h) (fun q _ => hl1 q) kw
    (kZ 136 (by decide) (by decide)) (kZ 624 (by decide) (by decide)) kb
  exact ⟨fx1, ⟨t1, own1, (vecE_keep tb.aO.vec k560 ael).trans tb.aV, aO1, (kZ 80 (by decide) (by decide)).trans
    tb.w80⟩, p560, l560, p1128,
    ⟨sb, hb.fx, hb.terms, hb.own, s1, fun q hq => (kB 304 80 (by decide) (by decide) q hq).trans (hb.kt q hq),
      fun q hq => hb.aF q (by rw [← bA]; exact hq)⟩⟩

/-- **After claim `c`'s row**: the next claim, the rings or cut 733. -/
theorem h530 {C : Callees} {K k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre C K m) {lam : V}
    {phi : List V} {c : Nat} {st : MachineState} (a : At530 C K k m lam phi c st) :
    Eventually stepX (fun st' => At479 C K k m lam phi (c + 1) st' ∨ At547 C K k m lam phi 0 st' ∨
      At733 C K k m lam phi st') st := by
  have fx := a.fx
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨gM, gN, -⟩ := stackPartE hpre (b := G m) (n := 5456) (by omega) (by omega)
  have hk := fx.bd.cf.kept
  have hal := hpre.al
  have hGa : (G m).toNat % 16 = 0 := by omega
  have hcl := clN_lt hpre
  have hnt := nt_le hpre
  have hlt := a.lt
  let E := Env.ofMachine st.data [(G m, 5456)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨gM.of_kept hk, gN⟩] [hG, h0, h8]
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := fx.bd.rsp.trans (bG hpre)
  have hm : Match E SF st.data := by match_with using [SF] [hrsp] [hG, hal, h0, h8, hGa]
  have ld : ∀ o, o + 8 ≤ 5456 → E.load 0 o 8 = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq rfl (gM.of_kept hk) ho
  have L88 : E.load 0 88 8 = BitVec.ofNat 64 c := by
    rw [ld 88 (by decide), show G m + BitVec.ofNat 64 88 = at' (B m) 56 from (aG hpre 56).symm]; exact a.rw.w56
  have L128 : E.load 0 128 8 = BitVec.ofNat 64 (clN m) := by
    rw [ld 128 (by decide), show G m + BitVec.ofNat 64 128 = at' (B m) 96 from (aG hpre 96).symm]; exact a.rw.w96
  have L144 : E.load 0 144 8 = BitVec.ofNat 64 (nPts m) := by
    rw [ld 144 (by decide), show G m + BitVec.ofNat 64 144 = at' (B m) 112 from (aG hpre 112).symm]
    exact fx.ws (112, BitVec.ofNat 64 (lenAt m.dmem (rgP m))) (List.mem_append_right _ (by simp [loopWs]))
  have L608 : E.load 0 608 8 = BitVec.ofNat 64 (lenAt st.data.dmem (at' (B m) 560)) := by
    rw [ld 608 (by decide), show G m + BitVec.ofNat 64 608 = at' (B m) 576 from (aG hpre 576).symm]
    unfold lenAt
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, atAdd]
  have h6 : logN m - lvOf m = 6 := by unfold lvOf; have := hpre.sh; omega
  have kO : ∀ {st1 : MachineState}, SameOutside st.data.dmem st1.data.dmem
      (fun q => ∃ p ∈ [((0 : Nat), (80 : Nat), (88 : Nat)), (0, 96, 104)],
        (G m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (G m).toNat + p.2.2) →
      ∀ o n, o + n ≤ 5424 → 0 < n → (o + n ≤ 48 ∨ 56 ≤ o) → (o + n ≤ 64 ∨ 72 ≤ o) →
      ∀ q, InRange (at' (B m) o) n q → st1.data.dmem.get? q = st.data.dmem.get? q :=
    fun hf1 o n h1 hn h2 h3 q hq => hf1 q fun ⟨p, hp, hp1, hp2⟩ => by
      obtain ⟨-, fN, -⟩ := frameP hpre (o := o) (n := n) h1 hn
      have e := frame_nat' hpre (o := o) (by omega)
      rw [inRange_iff fN, e] at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> dsimp only at hp1 hp2 <;> omega
  have kW : ∀ {st1 : MachineState}, SameOutside st.data.dmem st1.data.dmem
      (fun q => ∃ p ∈ [((0 : Nat), (80 : Nat), (88 : Nat)), (0, 96, 104)],
        (G m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (G m).toNat + p.2.2) →
      ∀ o, o + 8 ≤ 5424 → (o + 8 ≤ 48 ∨ 56 ≤ o) → (o + 8 ≤ 64 ∨ 72 ≤ o) →
      word st1.data.dmem (at' (B m) o) = word st.data.dmem (at' (B m) o) := fun hf1 o h1 h2 h3 => by
    obtain ⟨-, fN, -⟩ := frameP hpre (o := o) (n := 8) h1 (by decide)
    exact word_congr fun j hj => kO hf1 o 8 h1 (by decide) h2 h3 _ (inRange_add fN hj)
  walk_keep hp w530 hwf a.pc hm as st1 hm1 hc1 hpc1
  all_goals cnd hc1
  all_goals ok_split w530_ok with k0 a0 d0 s0 m80 m96 w0 g0 k1 r9 r14 s1 w1 g1 k2 d2 r13 r15 s2 n80 n96 w2 g2
  all_goals
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  · -- the next claim
    have hf1 := soG hm1 hwf w0 rfl rfl
    have hcf1 := cf_keepG hpre fx.bd.cf hf1 (by decide) hm1.df hk1
    have hfS := hf1.mono (stk_ofG hpre (lim := [(0, 80, 88), (0, 96, 104)]) (by decide))
    have hsp : rspOf st1.data = B m := by
      show st1.data.regs.get64 .rsp = _
      rw [reg_of hm1 s0, bG hpre]; exact eval_ptr rfl 32
    obtain ⟨fx1, tb1, pA, lA, pL, base1⟩ := rk_stk0 hpre fx a.tb a.base hfS hk1 hsp hcf1
      fun q hq => kO hf1 80 5344 (by decide) (by decide) (by decide) (by decide) q hq
    have hw1 : ∀ o, o + 8 ≤ 5456 → word st1.data.dmem (G m + BitVec.ofNat 64 o) =
        (loadSym w530.S0.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (sz := 5456) (by rw [g0]; rfl) rfl ho
    have hne : c ≠ clN m := fun he => hc1 (by rw [L88, L128, he])
    refine .done _ (.inl ⟨hpc1, fx1, ⟨tb1.terms, tb1.own, by rw [tb1.aV, aRows_full h6 lam phi hlt], tb1.aO, tb1.w80⟩,
      by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, base1⟩)
    · show st1.data.regs.get64 .rdx = _
      rw [reg_of hm1 d0]
      show BinOp.apply .add .W64 (E.load 0 88 8) (BitVec.ofNat 64 1) = _
      rw [L88, addN]
    · rw [kW hf1 128 (by decide) (by decide) (by decide), a.rw.w128, pL]
    · rw [aG hpre, show 32 + 48 = 80 from rfl, hw1 80 (by decide), m80]
      show BinOp.apply .add .W64 (E.load 0 80 8) (BitVec.ofNat 64 1) = _
      rw [ld 80 (by decide), show G m + BitVec.ofNat 64 80 = at' (B m) 48 from (aG hpre 48).symm, a.rw.w48, addN]
      rfl
    · rw [aG hpre, show 32 + 64 = 96 from rfl, hw1 96 (by decide), m96, pA]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (E.load 0 96 8) = _
      rw [ld 96 (by decide), show G m + BitVec.ofNat 64 96 = at' (B m) 64 from (aG hpre 64).symm, a.rw.w64]
      simp only [BinOp.apply, low_W64, ext_W64, at']
      rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add, show 16 * c + 8 + 16 = 16 * (c + 1) + 8 by omega]
    · rw [kW hf1 24 (by decide) (by decide) (by decide), a.rw.w24, lA]
    · rw [kW hf1 16 (by decide) (by decide) (by decide)]; exact a.rw.w16
    · rw [kW hf1 96 (by decide) (by decide) (by decide)]; exact a.rw.w96
  · -- no ring: cut 733
    have hf1 := soG hm1 hwf w1 rfl rfl
    have hcf1 := cf_keepG hpre fx.bd.cf hf1 (by decide) hm1.df hk1
    have hfS := hf1.mono (stk_ofG hpre (lim := [(0, 80, 88), (0, 96, 104)]) (by decide))
    have hsp : rspOf st1.data = B m := by
      show st1.data.regs.get64 .rsp = _
      rw [reg_of hm1 s1, bG hpre]; exact eval_ptr rfl 32
    obtain ⟨fx1, tb1, pA, lA, pL, base1⟩ := rk_stk0 hpre fx a.tb a.base hfS hk1 hsp hcf1
      fun q hq => kO hf1 80 5344 (by decide) (by decide) (by decide) (by decide) q hq
    obtain ⟨hp0, hcN⟩ := hc1
    rw [L144, BitVec.toNat_ofNat] at hp0
    rw [L88, L128, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hcN
    have hn0 : nPts m = 0 := by omega
    have hc : c = clN m := by omega
    subst hc
    refine .done _ (.inr (.inr ⟨hpc1, fx1, ⟨?_, tb1.own, ?_, tb1.aO, tb1.w80⟩, ?_, ?_⟩))
    · rw [hn0]; exact tb1.terms
    · rw [tb1.aV, aRows_full h6 lam phi hlt, hn0]
    · show st1.data.regs.get64 .r9 = _
      rw [reg_of hm1 r9, lA]; exact L608
    · show st1.data.regs.get64 .r14 = _
      rw [reg_of hm1 r14, hn0]
      show E.load 0 400 8 = _
      have hnr := a.tb.terms.nr
      unfold lenAt at hnr
      rw [ld 400 (by decide), show G m + BitVec.ofNat 64 400 = at' (at' (B m) 304) 48 + BitVec.ofNat 64 16 by
        rw [at2, atAdd, aG hpre]]
      exact BitVec.eq_of_toNat_eq (by rw [hnr]; rfl)
  · -- the rings
    have hf1 := soG hm1 hwf w2 rfl rfl
    have hcf1 := cf_keepG hpre fx.bd.cf hf1 (by decide) hm1.df hk1
    have hfS := hf1.mono (stk_ofG hpre (lim := [(0, 80, 88), (0, 96, 104)]) (by decide))
    have hsp : rspOf st1.data = B m := by
      show st1.data.regs.get64 .rsp = _
      rw [reg_of hm1 s2, bG hpre]; exact eval_ptr rfl 32
    obtain ⟨fx1, tb1, pA, lA, pL, base1⟩ := rk_stk0 hpre fx a.tb a.base hfS hk1 hsp hcf1
      fun q hq => kO hf1 80 5344 (by decide) (by decide) (by decide) (by decide) q hq
    have hw1 : ∀ o, o + 8 ≤ 5456 → word st1.data.dmem (G m + BitVec.ofNat 64 o) =
        (loadSym w530.S2.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (sz := 5456) (by rw [g2]; rfl) rfl ho
    obtain ⟨hp0, hcN⟩ := hc1
    rw [L144, BitVec.toNat_ofNat] at hp0
    rw [L88, L128, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hcN
    have hn0 : 0 < nPts m := by
      rcases Nat.eq_zero_or_pos (nPts m) with h | h
      · exfalso; apply hp0; rw [h]
      · exact h
    have hc : c = clN m := by omega
    subst hc
    refine .done _ (.inr (.inl ⟨hpc1, fx1, ⟨tb1.terms, tb1.own, by rw [tb1.aV, aRows_full h6 lam phi hlt], tb1.aO,
      tb1.w80⟩, hn0, ?_, ?_, ?_, ?_, ?_⟩))
    · show st1.data.regs.get64 .rdx = _
      rw [reg_of hm1 d2]; rfl
    · show st1.data.regs.get64 .r13 = _
      rw [reg_of hm1 r13, aG hpre]; exact eval_ptr rfl 720
    · show st1.data.regs.get64 .r15 = _
      rw [reg_of hm1 r15]
      show E.load 0 152 8 = _
      rw [ld 152 (by decide), show G m + BitVec.ofNat 64 152 = at' (B m) 120 from (aG hpre 120).symm]
      exact fx.ws (120, word m.dmem (at' (rgP m) 24)) (List.mem_append_right _ (by simp [loopWs]))
    · rw [aG hpre, show 32 + 64 = 96 from rfl, hw1 96 (by decide), n96, pA]
      show E.load 0 600 8 = _
      rw [ld 600 (by decide), show G m + BitVec.ofNat 64 600 = at' (B m) 568 from (aG hpre 568).symm]
      unfold ptrAt; rw [atAdd]
    · rw [aG hpre, show 32 + 48 = 80 from rfl, hw1 80 (by decide), n80, lA]
      exact L608

/-- **`free(gamma)`**, the next claim or the rings or cut 733. -/
theorem h525 {C : Callees} {K k : Nat} (hp : Placed code k)
    (hfree : Spec (Labels.label "free") FreePre FreePost) : H525 C K k :=
  fun _ hpre _ _ _ _ a => Eventually.bind (h525a hp hfree hpre a) fun _ a1 => h530 hp hpre a1

end

end

end X86.Pilot.StackOpenBasis
