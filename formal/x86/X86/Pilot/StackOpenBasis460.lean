module

public import X86.Pilot.StackOpenBasis442

/-!
# `stack_open::open`'s basis: the claims' rows' loop's frame words (`h460`, `h442`)

Walk `StackOpenWalksL.w460` from cut 460: the empty-terms branch (R12 zero) refuted; frame 128 the claims' powers
(`powers + 16 p`), 24 `A`'s length, 64 its pointer plus 8, 16 `16 n_terms`, 48 `!(n + 128 p)`, RDX 0: cut 479. Only
the frame below 136 is written (`FixB.moveW`). `h442` composes `h442a` and `h460`.
-/

namespace X86.Pilot.StackOpenBasis

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenWalksL X86.Pilot.StackOpenWalksK X86.Code.F.Stack_open_open
  X86.Pilot.StackOpenHead X86.Pilot.StackOpenBasis309

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **To the claims' rows' loop.** -/
theorem h460 {C : Callees} {K k : Nat} (hp : Placed code k) :
    ∀ m, Pre C K m → ∀ lam phi st, At460 C K k m lam phi st → Eventually stepX (At479 C K k m lam phi 0) st := by
  intro m hpre lam phi st a
  have fx := a.fx
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨gM, gN, -⟩ := stackPartE hpre (b := G m) (n := 5456) (by omega) (by omega)
  have hk := fx.bd.cf.kept
  have hal := hpre.al
  have hGa : (G m).toNat % 16 = 0 := by omega
  have hcl := clN_lt hpre
  have hnt : ntOf m ≤ 65536 := by unfold ntOf; have := nt_le hpre; omega
  let E := Env.ofMachine st.data [(G m, 5456)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨gM.of_kept hk, gN⟩] [hG, h0, h8]
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := fx.bd.rsp.trans (bG hpre)
  have hm : Match E SF st.data := by match_with using [SF] [hrsp] [hG, hal, h0, h8, hGa]
  have ld : ∀ o, o + 8 ≤ 5456 → E.load 0 o 8 = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq rfl (gM.of_kept hk) ho
  have er12 : E.regs .r12 = BitVec.ofNat 64 (clN m + 1) := a.r12
  have e12 : (BitVec.ofNat 64 (clN m + 1)).toNat = clN m + 1 := by rw [BitVec.toNat_ofNat]; omega
  walk_keep hp w460 hwf a.pc hm as st1 hm1 hc1 hpc1
  all_goals cnd hc1
  · exfalso
    rw [er12, e12] at hc1
    omega
  ok_split w460_ok with kp0 sp0 mm0 kp1 dx1 sp1 m80 m48 m96 m56 m160 ww1 rg1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 := soG hm1 hwf ww1 rfl rfl
  have hcf1 := cf_keepG hpre fx.bd.cf hf1 (by decide) hm1.df hk1
  have hfS : SameOutside st.data.dmem st1.data.dmem (InStk K m) :=
    hf1.mono (stk_ofG hpre (lim := [(0, 48, 64), (0, 80, 88), (0, 96, 104), (0, 160, 168)]) (by decide))
  have hl1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_stk hpre hfS
  have hsp : rspOf st1.data = B m := by
    show st1.data.regs.get64 .rsp = _
    rw [reg_of hm1 sp1, bG hpre]; exact eval_ptr rfl 32
  have hw1 : ∀ o, o + 8 ≤ 5456 → word st1.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym w460.S1.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 5456) (by rw [rg1]; rfl) rfl ho
  -- the frame outside 16 to 32, 48, 64 and 128
  have kR : ∀ o n, o + n ≤ 5424 → 0 < n → (o + n ≤ 16 ∨ 32 ≤ o) → (o + n ≤ 48 ∨ 56 ≤ o) → (o + n ≤ 64 ∨ 72 ≤ o) →
      (o + n ≤ 128 ∨ 136 ≤ o) → ∀ q, InRange (at' (B m) o) n q → st1.data.dmem.get? q = st.data.dmem.get? q :=
    fun o n h1 hn h2 h3 h4 h5 q hq => hf1 q fun ⟨p, hp, hp1, hp2⟩ => by
      obtain ⟨-, fN, -⟩ := frameP hpre (o := o) (n := n) h1 hn
      have e := frame_nat' hpre (o := o) (by omega)
      rw [inRange_iff fN, e] at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> dsimp only at hp1 hp2 <;> omega
  have kZ : ∀ o, o + 8 ≤ 5424 → (o + 8 ≤ 16 ∨ 32 ≤ o) → (o + 8 ≤ 48 ∨ 56 ≤ o) → (o + 8 ≤ 64 ∨ 72 ≤ o) →
      (o + 8 ≤ 128 ∨ 136 ≤ o) → word st1.data.dmem (at' (B m) o) = word st.data.dmem (at' (B m) o) :=
    fun o h1 h2 h3 h4 h5 => by
    obtain ⟨-, fN, -⟩ := frameP hpre (o := o) (n := 8) h1 (by decide)
    exact word_congr fun j hj => kR o 8 h1 (by decide) h2 h3 h4 h5 _ (inRange_add fN hj)
  have k1128 := kR 1128 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have k560 := kR 560 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hfW : SameOutside st.data.dmem st1.data.dmem (WrC K m st.data.dmem) := hfS.mono fun q h => .inl h
  have hri : Alloc.RegInv st1.data.dmem := Reg0Alloc.regInv_same fx.bd.ri hl1 hk1
  have fx1 := FixB.moveW hpre fx hfW hk1 hsp hcf1 (fun q _ => hl1 q) hri
    (fun o ho h64 _ => have h := keepB_ex ho h64; have h' := keepB_le ho; kZ o (by omega) (by omega) (by omega)
      (by omega) h.2.1)
    (kZ 136 (by decide) (by decide) (by decide) (by decide) (by decide))
    (kZ 624 (by decide) (by decide) (by decide) (by decide) (by decide)) k1128
  obtain ⟨own1, t1⟩ := terms_keepC hpre a.tb.own a.tb.terms rfl hfW hk1 (fun q _ => hl1 q)
    (kR 304 80 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  obtain ⟨aO1, hel⟩ := OwnV.keepC hpre a.tb.aO (by decide) hfW hk1 (fun q _ => hl1 q) k560
  obtain ⟨p1128, -⟩ := hdr_in (a := at' (B m) 1128) (o := 0) (by decide) k1128
  obtain ⟨p560, l560⟩ := hdr_in (a := at' (B m) 560) (o := 0) (by decide) k560
  rw [show at' (at' (B m) 1128) 0 = at' (B m) 1128 from BitVec.add_zero _] at p1128
  rw [show at' (at' (B m) 560) 0 = at' (B m) 560 from BitVec.add_zero _] at p560 l560
  -- the loads
  have L112 : E.load 0 112 8 = BitVec.ofNat 64 (ntOf m) := by
    rw [ld 112 (by decide), show G m + BitVec.ofNat 64 112 = at' (B m) 80 from (aG hpre 80).symm]; exact a.tb.w80
  have L128 : E.load 0 128 8 = BitVec.ofNat 64 (clN m) := by
    rw [ld 128 (by decide), show G m + BitVec.ofNat 64 128 = at' (B m) 96 from (aG hpre 96).symm]; exact a.w96
  have L144 : E.load 0 144 8 = BitVec.ofNat 64 (nPts m) := by
    rw [ld 144 (by decide), show G m + BitVec.ofNat 64 144 = at' (B m) 112 from (aG hpre 112).symm]
    exact fx.ws (112, BitVec.ofNat 64 (lenAt m.dmem (rgP m))) (List.mem_append_right _ (by simp [loopWs]))
  have L168 : E.load 0 168 8 = ptrAt st.data.dmem (at' (B m) 1128) := by
    rw [ld 168 (by decide), show G m + BitVec.ofNat 64 168 = at' (B m) 136 from (aG hpre 136).symm]; exact fx.w136
  have L600 : E.load 0 600 8 = ptrAt st.data.dmem (at' (B m) 560) := by
    rw [ld 600 (by decide), show G m + BitVec.ofNat 64 600 = at' (B m) 568 from (aG hpre 568).symm]
    unfold ptrAt; rw [atAdd]
  have L608 : E.load 0 608 8 = word st.data.dmem (at' (B m) 576) := by
    rw [ld 608 (by decide), show G m + BitVec.ofNat 64 608 = at' (B m) 576 from (aG hpre 576).symm]
  have ebx : E.regs .rbx = BitVec.ofNat 64 (nPts m * 2 ^ 7) := a.rbx
  refine .done _ ⟨hpc1, fx1, ⟨t1, own1, (vecE_keep a.tb.aO.vec k560 hel).trans a.tb.aV, aO1,
    (kZ 80 (by decide) (by decide) (by decide) (by decide) (by decide)).trans a.tb.w80⟩,
    Nat.succ_pos _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show st1.data.regs.get64 .rdx = _
    rw [reg_of hm1 dx1]; rfl
  · rw [aG hpre, show 32 + 128 = 160 from rfl, hw1 160 (by decide), m160, p1128]
    show BinOp.apply .add .W64 (E.load 0 168 8) (BinOp.apply .shl .W64 (E.load 0 144 8) (BitVec.ofNat 64 4)) = _
    rw [L168, L144, NewCall0XChKit.shlN _ (by decide)]
    simp only [BinOp.apply, low_W64, ext_W64, at']
    rw [show nPts m * 2 ^ 4 = 16 * nPts m by rw [Nat.mul_comm]]
  · rw [aG hpre, show 32 + 48 = 80 from rfl, hw1 80 (by decide), m80]
    show UnOp.apply .not .W64 (BinOp.apply .add .W64 (E.load 0 128 8) (E.regs .rbx)) = _
    rw [L128, ebx, addN]
    apply BitVec.eq_of_toNat_eq
    simp only [UnOp.apply, low_W64, ext_W64, BitVec.toNat_not, BitVec.toNat_ofNat]
    unfold ntOf
    rw [show (2 : Nat) ^ 7 = 128 from rfl]
    unfold ntOf at hnt
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [aG hpre, show 32 + 64 = 96 from rfl, hw1 96 (by decide), m96, p560]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (E.load 0 600 8) = _
    rw [L600]
    simp only [BinOp.apply, low_W64, ext_W64, at']
    rw [BitVec.add_comm]
  · rw [aG hpre, show 32 + 24 = 56 from rfl, hw1 56 (by decide), m56, l560]
    show E.load 0 608 8 = _
    rw [L608]
    unfold lenAt
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, atAdd]
  · rw [aG hpre, show 32 + 16 = 48 from rfl, hw1 48 (by decide), m48]
    show BinOp.apply .shl .W64 (E.load 0 112 8) (BitVec.ofNat 64 4) = _
    rw [L112, NewCall0XChKit.shlN _ (by decide), show ntOf m * 2 ^ 4 = 16 * ntOf m by rw [Nat.mul_comm]]
  · rw [kZ 96 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact a.w96
  · obtain ⟨sb, hb⟩ := a.base
    have kb : ∀ q, InRange (at' (B m) 1128) 24 q ∨ InRange (at' (B m) 304) 24 q ∨ InRange (at' (B m) 352) 24 q →
        st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq => by
      rcases hq with hq | hq | hq
      · exact k1128 q hq
      · exact kR 304 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) q hq
      · exact kR 352 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) q hq
    have kw : ∀ o, KeepB o → o ≠ 64 → o ≠ 96 → word st1.data.dmem (at' (B m) o) = word st.data.dmem (at' (B m) o) :=
      fun o ho h64 _ => by
      have h := keepB_ex ho h64
      have h' := keepB_le ho
      exact kZ o (by omega) (by omega) (by omega) (by omega) h.2.1
    have hc : capAt st1.data.dmem (at' (B m) 560) = capAt st.data.dmem (at' (B m) 560) := by
      unfold capAt; rw [kZ 560 (by decide) (by decide) (by decide) (by decide) (by decide)]
    refine ⟨sb, hb.fx, hb.terms, hb.own, hb.since.step (hfW.mono fun q h => .inl h) (fun q _ h => hk1 q h)
      (fun q _ => hl1 q) kw (kZ 136 (by decide) (by decide) (by decide) (by decide) (by decide))
      (kZ 624 (by decide) (by decide) (by decide) (by decide) (by decide)) kb,
      fun q hq => (kR 304 80 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) q hq).trans
        (hb.kt q hq), fun q hq => hb.aF q ?_⟩
    unfold InBlk at hq ⊢
    rw [hc, p560] at hq
    exact hq

/-- **The next claim, or `A` and the rows' loop.** -/
theorem h442 {C : Callees} {K k : Nat} (hp : Placed code k) (hK : 368 ≤ K)
    (hfe : Spec (Labels.label NC35BodyWalks.feL) FromElemF128.Pre X86.Pilot.FeRg) : H442 C K k :=
  fun m hpre lam phi c st a => Eventually.bind (h442a hp hK hfe m hpre lam phi c st a) fun st' h => h.elim
    (fun h => .done _ (.inl h)) fun h => (h460 hp m hpre lam phi st' h).mono fun _ h => .inr h

end

end

end X86.Pilot.StackOpenBasis
