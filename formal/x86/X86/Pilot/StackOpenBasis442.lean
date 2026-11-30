module

public import X86.Pilot.StackOpenBasisKitW
public import X86.Pilot.StackOpenBasis353C
public import X86.Pilot.StackOpenWalksL
public import X86.Pilot.FromElemRgProgram
public import X86.Pilot.NewCall0XChKit
public import X86.Pilot.StackOpenBasis283
public import X86.Pilot.AllocZeroed

/-!
# `stack_open::open`'s basis: the patterns' loop's exit (`h442a`, cut 442 to 353 or 460)

Walk `StackOpenWalksL.w442`: RBX `c + 1`; with a next claim (RBP not frame 8) cut 353, else `A`'s
`from_elem(&frame 560, n_terms << (log_n - lane_vars))` (frame 80 `n_terms`), its contract `FeRg`: `A` owned, all
zeros, of length `64 n_terms` (`aOf .. 0 0`). Cut 460 (`At460`) is the call's return.
-/

namespace X86.Pilot.StackOpenBasis

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenWalksL X86.Pilot.StackOpenWalksK X86.Code.F.Stack_open_open
  X86.Pilot.StackOpenHead X86.Pilot.StackOpenBasis309

@[expose] public section

/-- The frame words the basis keeps but 64 miss frame 80, 128 and 560 to 584 and the rows' loop's words. -/
theorem keepB_ex {o : Nat} (h : KeepB o) (h64 : o ≠ 64) :
    88 ≤ o ∧ (o + 8 ≤ 128 ∨ 136 ≤ o) ∧ (o + 8 ≤ 560 ∨ 584 ≤ o) := by
  rcases h with h | h
  · simp only [kbO, fwO, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
    omega
  · omega

/-- `log_n - lane_vars` in 32 bits. -/
theorem sub32 : ∀ L < 31, 16 ≤ L →
    BinOp.apply .sub .W32 (BitVec.ofNat 64 L) (BitVec.ofNat 64 (L - 6)) = BitVec.ofNat 64 6 := by decide

section
variable [XHost] [AllocModel]

/-- **Cut 460**, back from `from_elem`: the terms with every claim's pattern, `A` zero (`TabB .. 0 0`), R12 `n + 1`,
RBX `128 p`, frame 96 `n`; the base (the last claim's cut-442 state). -/
structure At460 (C : Callees) (K k : Nat) (m : MachineData) (lam : V) (phi : List V) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 460)
  fx : FixB C K m lam phi st
  tb : TabB m lam phi 0 0 st.data.dmem
  r12 : reg st.data .r12 = BitVec.ofNat 64 (clN m + 1)
  rbx : reg st.data .rbx = BitVec.ofNat 64 (nPts m * 2 ^ 7)
  w96 : word st.data.dmem (at' (B m) 96) = BitVec.ofNat 64 (clN m)
  base : ∃ sb, BaseA C K m lam phi sb st

omit [AllocModel] in
/-- `A` all zero is `aOf .. 0 0`. -/
theorem aOf_zero {m : MachineData} (hpre6 : 6 ≤ logN m) {lam : V} {phi : List V} {d : DataMem} {p : BitVec 64}
    (hz : ∀ t < ntOf m * 2 ^ 6, word d (p + BitVec.ofNat 64 (16 * t)) = 0 ∧
      word d (p + BitVec.ofNat 64 (16 * t + 8)) = 0) :
    esAt d p (ntOf m * 2 ^ 6) = aOf m lam phi 0 0 := by
  have e6 : logN m - lvOf m = 6 := by unfold lvOf; omega
  unfold aOf aAt esAt
  rw [claimsOf_len, ringOf_len, e6]
  refine List.map_congr_left fun j hj => ?_
  have hj := List.mem_range.mp hj
  obtain ⟨h1, h2⟩ := hz j (by unfold ntOf at hj ⊢; exact hj)
  unfold eAt
  rw [h1, h2]
  simp only [Nat.not_lt_zero, ite_false, ite_self]
  rfl

/-- **The next claim, or `A`'s `from_elem`.** -/
theorem h442a {C : Callees} {K k : Nat} (hp : Placed code k) (hK : 368 ≤ K)
    (hfe : Spec (Labels.label NC35BodyWalks.feL) FromElemF128.Pre X86.Pilot.FeRg) :
    ∀ m, Pre C K m → ∀ lam phi c st, At442 C K k m lam phi c st →
      Eventually stepX (fun st' => At353 C K k m lam phi (c + 1) st' ∨ At460 C K k m lam phi st') st := by
  intro m hpre lam phi c st a
  have fx := a.f.fx
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨gM, gN, gA⟩ := stackPartE hpre (b := G m) (n := 5456) (by omega) (by omega)
  have hk := fx.bd.cf.kept
  have hal := hpre.al
  have hGa : (G m).toNat % 16 = 0 := by omega
  have hcl := clN_lt hpre
  have hlt := a.f.lt
  let E := Env.ofMachine st.data [(G m, 5456)] (fun _ => 0) (Host.addrOf (k + 460)).toBitVec
  have hwf : E.WF := by env_with [⟨gM.of_kept hk, gN⟩] [hG, h0, h8]
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := fx.bd.rsp.trans (bG hpre)
  have hm : Match E SF st.data := by match_with using [SF] [hrsp] [hG, hal, h0, h8, hGa]
  have ld : ∀ o, o + 8 ≤ 5456 → E.load 0 o 8 = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq rfl (gM.of_kept hk) ho
  have L40 : E.load 0 40 8 = slotP m st.data.dmem (clN m + 1) := by
    rw [ld 40 (by decide), show G m + BitVec.ofNat 64 40 = at' (B m) 8 from (aG hpre 8).symm]; exact a.f.w8
  have ebp : E.regs .rbp = slotP m st.data.dmem (c + 1) := a.rbp
  walk_keep hp w442 hwf a.pc hm as st1 hm1 hc1 hpc1
  all_goals cnd hc1
  · -- the next claim
    ok_split w442_ok with kp0 bx0 sp0 mm0 kp1 bx1 cx1 dx1 si1 di1 sp1 r121 ra1 m112 ww1 rg1
    have hww : writesWithin w442.S0 [] = true := by simp only [writesWithin, mm0, List.all_nil]
    have hd : st1.data.dmem = st.data.dmem :=
      dmem_ext fun q => (hm1.sameOutside_within hwf hww) q fun ⟨p, hp, _⟩ => by simp at hp
    have hsp : rspOf st1.data = rspOf st.data := by
      show st1.data.regs.get64 .rsp = _
      rw [reg_of hm1 sp0]
      exact (eval_ptr rfl 32).trans hrsp.symm
    have hne : c ≠ clN m := fun he => by
      have heq : E.regs .rbp = E.load 0 40 8 := by rw [L40, ebp, he]
      exact hc1 (by first | exact heq | exact congrArg BitVec.toNat heq | simp [CmpOp.apply, heq])
    refine .done _ (.inl ⟨hpc1, fx.of_mem hd hsp hm1.df, by omega, ?_, ?_, ?_, by rw [hd]; exact a.f.w8,
      by rw [hd]; exact a.f.w96, by rw [hd]; exact a.terms, by rw [hd]; exact a.f.own,
      a.f.base.elim fun sb hb => ⟨sb, hb.of_mem hd⟩⟩)
    · exact (reg_all hm1 kp0 (q := .rbp) (by simp)).trans (by rw [hd]; exact a.rbp)
    · show st1.data.regs.get64 .rbx = _
      rw [reg_of hm1 bx0]
      exact a.rdi
    · exact (reg_all hm1 kp0 (q := .r12) (by simp)).trans (by rw [hd]; exact a.r12)
  -- the last claim: `A`
  ok_split w442_ok with kp0 bx0 sp0 mm0 kp1 bx1 cx1 dx1 si1 di1 sp1 r121 ra1 m112 ww1 rg1
  have heq : E.regs .rbp = E.load 0 40 8 := by
    first | exact hc1 | exact BitVec.eq_of_toNat_eq hc1 | simpa [CmpOp.apply] using hc1
  have hcN : c = clN m := by
    have h1 := congrArg BitVec.toNat heq
    rw [L40, ebp] at h1
    have := at_inj (P := word st.data.dmem (at' (B m) 296)) (by omega) (by omega) h1
    omega
  have ht : TermsAt st.data.dmem (at' (B m) 304) (tAt m (clN m + 1) 0) := hcN ▸ a.terms
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 := soG hm1 hwf ww1 rfl rfl
  have hcf1 := cf_keepG hpre fx.bd.cf hf1 (by decide) hm1.df hk1
  have hkm1 : Kept (mE m).dmem st1.data.dmem := hk.trans hk1
  have eG : ∀ o, o < 5456 → (G m + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 5448 + o := fun o ho => by
    rw [toNat_add_ofNat _ _ (by omega), hG]
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 24 := by
    show st1.data.regs.get64 .rsp = _
    rw [reg_of hm1 sp1]; exact eval_ptr rfl 24
  have hs1 : (rspOf st1.data).toNat = (rspOf m).toNat - 5424 := by rw [hsp1, eG 24 (by decide)]; omega
  have hl1 : ∀ q, live st1.data.dmem q = live st.data.dmem q :=
    live_stk hpre (hf1.mono (stk_ofG hpre (lim := [(0, 24, 32), (0, 112, 120)]) (by decide)))
  -- the values
  have hsh := hpre.sh
  have hnt : ntOf m ≤ 65536 := by unfold ntOf; have := nt_le hpre; omega
  have L128 : E.load 0 128 8 = BitVec.ofNat 64 (clN m) := by
    rw [ld 128 (by decide), show G m + BitVec.ofNat 64 128 = at' (B m) 96 from (aG hpre 96).symm]; exact a.f.w96
  have L144 : E.load 0 144 8 = BitVec.ofNat 64 (nPts m) := by
    rw [ld 144 (by decide), show G m + BitVec.ofNat 64 144 = at' (B m) 112 from (aG hpre 112).symm]
    exact fx.ws (112, BitVec.ofNat 64 (lenAt m.dmem (rgP m))) (List.mem_append_right _ (by simp [loopWs]))
  have L120 : E.load 0 120 8 = BitVec.ofNat 64 (logN m) := by
    rw [ld 120 (by decide), show G m + BitVec.ofNat 64 120 = at' (B m) 88 from (aG hpre 88).symm,
      fx.ws (88, word m.dmem (at' (comP m) 96)) (List.mem_append_left _ (by simp [headWs]))]
    unfold logN
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have L656 : E.load 0 656 8 = BitVec.ofNat 64 (logN m - 6) := by
    rw [ld 656 (by decide), show G m + BitVec.ofNat 64 656 = at' (B m) 624 from (aG hpre 624).symm]; exact fx.w624
  have hcx : (Sym.bin .sub .W32 (.load 0 120 8) (.load 0 656 8)).eval E = BitVec.ofNat 64 6 := by
    show BinOp.apply .sub .W32 (E.load 0 120 8) (E.load 0 656 8) = _
    rw [L120, L656]; exact sub32 _ (by omega) (by omega)
  have hdx : (Sym.bin .add .W64 (.bin .add .W64 (.load 0 128 8) (.lit 1))
      (.bin .shl .W64 (.load 0 144 8) (.lit 7))).eval E = BitVec.ofNat 64 (ntOf m) := by
    show BinOp.apply .add .W64 (BinOp.apply .add .W64 (E.load 0 128 8) (BitVec.ofNat 64 1))
      (BinOp.apply .shl .W64 (E.load 0 144 8) (BitVec.ofNat 64 7)) = _
    rw [L128, L144, addN, NewCall0XChKit.shlN _ (by decide), addN]
    unfold ntOf
    rw [show (2 : Nat) ^ 7 = 128 from rfl, Nat.mul_comm (nPts m)]
  have hrsi : reg st1.data .rsi = BitVec.ofNat 64 (ntOf m * 2 ^ 6) := by
    show st1.data.regs.get64 .rsi = _
    rw [reg_of hm1 si1]
    show BinOp.apply .shl .W64 ((Sym.bin .add .W64 (.bin .add .W64 (.load 0 128 8) (.lit 1))
      (.bin .shl .W64 (.load 0 144 8) (.lit 7))).eval E)
      ((Sym.bin .sub .W32 (.load 0 120 8) (.load 0 656 8)).eval E) = _
    rw [hdx, hcx]
    exact NewCall0XChKit.shlN _ (by decide)
  have h64 : ntOf m * 2 ^ 6 = 64 * ntOf m := by rw [Nat.mul_comm]
  have hrdi : FromElemF128.outOf st1.data = at' (B m) 560 := by
    show st1.data.regs.get64 .rdi = _
    rw [reg_of hm1 di1, aG hpre]; exact eval_ptr rfl 592
  have hnO : FromElemF128.nOf st1.data = ntOf m * 2 ^ 6 := by
    unfold FromElemF128.nOf
    rw [hrsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have w80 : word st1.data.dmem (at' (B m) 80) = BitVec.ofNat 64 (ntOf m) := by
    rw [aG hpre, show 32 + 80 = 112 from rfl, hm1.word hwf (r := 0) (sz := 5456) (by rw [rg1]; rfl) rfl
      (by decide), m112]
    exact hdx
  -- `from_elem`
  have hW : (FromElemF128.W st1.data).toNat = (rspOf m).toNat - 5424 - (stack + 296) := by
    unfold FromElemF128.W; rw [toNat_below (by omega), hs1]
  obtain ⟨wM, wN, wG⟩ := stackPartE hpre (b := FromElemF128.W st1.data) (n := stack + 304)
    (by omega_only [hW, hK, h0, h8]) (by omega_only [hW, h0])
  have hO := frame_nat' hpre (o := 560) (by decide)
  obtain ⟨oM, oN, oG⟩ := frameP hpre (o := 560) (n := 24) (by decide) (by decide)
  have hP : FromElemF128.Pre st1.data :=
    ⟨by omega_only [hs1, h0, hK], by rw [hs1]; omega_only [hal, h0], wM.of_kept hkm1, wN, wG,
      by rw [hrdi]; exact oM.of_kept hkm1, by rw [hrdi]; exact oN,
      by rw [hrdi]; unfold Apart; rw [hO, hW]; omega_only [h0, hK], by rw [hrdi]; exact oG,
      by rw [hnO, h64]; omega_only [hnt], hm1.df.trans (fx.bd.cf.df.trans hpre.stk.df)⟩
  let X : BitVec 64 → Prop := fun q => InRange (FromElemF128.outOf st1.data) 24 q ∨ InRange base size q ∨
    InRange (FromElemF128.W st1.data) (stack + 296) q ∨ st1.data.dmem.get? q = none
  refine CallFrame.step hcf1 hpc1 hfe hP (X := X)
    (fun _ hq => ⟨hq.1.1.2.2.2.2.2.2.1, hq.1.1.2.2.2.2.2.2.2⟩) ?_
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ (.inr ?_)
  · intro p hp j hj hx
    simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
    obtain ⟨o1, o2⟩ : 5368 ≤ p.1 ∧ p.1 ≤ 5416 := by
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, bG hpre, BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    have eo := eG (32 + (p.1 + j)) (by omega)
    rcases hx with h | h | h | h
    · rw [hrdi, inRange_iff oN, hO, eo] at h; omega
    · exact not_inRange_of_apart gA gN base_nw (by omega) h
    · rw [inRange_iff (wN.mono (by omega)), hW, eo] at h; omega
    · have := gM.of_kept hkm1 _ (show 32 + (p.1 + j) < 5456 by omega); rw [h] at this; exact absurd this (by decide)
  obtain ⟨⟨⟨hlen, hle, hc63, hown, hz, -, hfr2, hsv⟩, hlvF⟩, hrg⟩ := hq
  have hk2 : Kept st1.data.dmem st2.data.dmem := hsv.2.1
  have hk12 := hk1.trans hk2
  rw [hnO] at hz
  rw [hnO, h64] at hle
  have hnt1 : 1 ≤ ntOf m := by unfold ntOf; omega
  have hc0 : FromElemF128.capO st1.data st2.data ≠ 0 := by omega
  obtain ⟨hp0, hF, hlp⟩ := hown hc0
  have hN0 : 0 < FromElemF128.capO st1.data st2.data * 16 := by omega
  -- the frame's bytes through `from_elem`, then through the walk
  have kR2 : ∀ o n, o + n ≤ 5424 → 0 < n → (o + n ≤ 560 ∨ 584 ≤ o) → ∀ q, InRange (at' (B m) o) n q →
      st2.data.dmem.get? q = st1.data.dmem.get? q := fun o n h1 hn h2 q hq => hfr2 q fun h => by
    obtain ⟨fM, fN, fA⟩ := frameP hpre (o := o) (n := n) h1 hn
    have e := frame_nat' hpre (o := o) (by omega)
    have hq' := hq
    rw [inRange_iff fN, e] at hq'
    rcases h with h | h | h | h
    · rw [hrdi, inRange_iff oN, hO] at h; omega
    · exact notIn_of_apart fA fN base_nw hq h
    · rw [inRange_iff (wN.mono (by omega)), hW] at h; omega
    · have := mapped_get (fM.of_kept hkm1) hq; rw [h] at this; exact absurd this (by decide)
  have kR1 : ∀ o n, o + n ≤ 5424 → 0 < n → (o + n ≤ 80 ∨ 88 ≤ o) → ∀ q, InRange (at' (B m) o) n q →
      st1.data.dmem.get? q = st.data.dmem.get? q := fun o n h1 hn h2 q hq => hf1 q fun ⟨p, hp, hp1, hp2⟩ => by
    obtain ⟨-, fN, -⟩ := frameP hpre (o := o) (n := n) h1 hn
    have e := frame_nat' hpre (o := o) (by omega)
    rw [inRange_iff fN, e] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> dsimp only at hp1 hp2 <;> omega
  have kR : ∀ o n, o + n ≤ 5424 → 0 < n → (o + n ≤ 80 ∨ 88 ≤ o) → (o + n ≤ 560 ∨ 584 ≤ o) →
      ∀ q, InRange (at' (B m) o) n q → st2.data.dmem.get? q = st.data.dmem.get? q :=
    fun o n h1 hn h2 h3 q hq => (kR2 o n h1 hn h3 q hq).trans (kR1 o n h1 hn h2 q hq)
  have kZ : ∀ o, o + 8 ≤ 5424 → (o + 8 ≤ 80 ∨ 88 ≤ o) → (o + 8 ≤ 560 ∨ 584 ≤ o) →
      word st2.data.dmem (at' (B m) o) = word st.data.dmem (at' (B m) o) := fun o h1 h2 h3 => by
    obtain ⟨-, fN, -⟩ := frameP hpre (o := o) (n := 8) h1 (by decide)
    exact word_congr fun j hj => kR o 8 h1 (by decide) h2 h3 _ (inRange_add fN hj)
  have hne : ∀ q, (st1.data.dmem.get? q).isSome → q ≠ FromElemF128.ptrO st1.data st2.data := fun q hq he => by
    have h0' := hF.2.1 0 hN0
    rw [BitVec.add_zero, ← he, ] at h0'
    rw [h0'] at hq
    exact absurd hq (by decide)
  have hl : ∀ q, (st.data.dmem.get? q).isSome → live st2.data.dmem q = live st.data.dmem q := fun q hq =>
    (hlvF q (fun _ => hne q (hk1 q hq)) (hk1 q hq)).trans (hl1 q)
  have hri : Alloc.RegInv st2.data.dmem := hrg (Reg0Alloc.regInv_same fx.bd.ri hl1 hk1)
  have hsp : rspOf st2.data = B m := by rw [hsp2, hsp1, BitVec.add_assoc, bG hpre]; rfl
  have hfW : SameOutside st.data.dmem st2.data.dmem (WrC K m st.data.dmem) := (hf1.trans hfr2).mono fun q h => by
    rcases h with ⟨p, hp, hp1, hp2⟩ | h | h | h | h
    · exact .inl (stk_ofG hpre (lim := [(0, 24, 32), (0, 112, 120)]) (by decide) q ⟨p, hp, hp1, hp2⟩)
    · rw [hrdi] at h; exact .inl (stkR hpre (o := 560) (n := 24) (by decide) h)
    · exact .inr (.inl h)
    · rw [inRange_iff (wN.mono (by omega)), hW] at h; exact .inl ⟨by omega, by omega⟩
    · exact .inr (.inr (WdcKit.none_of_kept hk1 h))
  have fx2 := FixB.moveW hpre fx hfW hk12 hsp hcf2 hl hri
    (fun o ho h64' _ => have h := keepB_ex ho h64'; have h' := keepB_le ho; kZ o (by omega) (by omega) h.2.2)
    (kZ 136 (by decide) (by decide) (by decide)) (kZ 624 (by decide) (by decide) (by decide))
    (kR 1128 24 (by decide) (by decide) (by decide) (by decide))
  obtain ⟨own2, t2⟩ := terms_keepC hpre a.f.own ht rfl hfW hk12 hl (kR 304 80 (by decide) (by decide) (by decide)
    (by decide))
  -- `A`
  have ec : capAt st2.data.dmem (at' (B m) 560) = FromElemF128.capO st1.data st2.data := by
    rw [show at' (B m) 560 = FromElemF128.outOf st1.data from hrdi.symm]; rfl
  have ep : ptrAt st2.data.dmem (at' (B m) 560) = FromElemF128.ptrO st1.data st2.data := by
    rw [show at' (B m) 560 = FromElemF128.outOf st1.data from hrdi.symm]; rfl
  have el : lenAt st2.data.dmem (at' (B m) 560) = ntOf m * 2 ^ 6 := by
    unfold lenAt
    rw [show at' (B m) 560 + BitVec.ofNat 64 16 = FromElemF128.outOf st1.data + BitVec.ofNat 64 16 by rw [hrdi],
      hlen, hrsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have aV : vecE st2.data.dmem (at' (B m) 560) = aOf m lam phi 0 0 := by
    unfold vecE
    rw [el, ep]
    exact aOf_zero (by omega) hz
  refine ⟨hpc2, fx2, ⟨t2, own2, aV, ⟨⟨by rw [el, ec, h64]; exact hle, by rw [ec]; exact hc63, fun _ => ?_⟩,
    fun _ q hq => ?_⟩, ?_⟩, ?_, ?_, ?_, ⟨st, fx, ht, a.f.own, ⟨hfW, hk12, hl, fun o ho h64' _ => ?_,
      kZ 136 (by decide) (by decide) (by decide), kZ 624 (by decide) (by decide) (by decide), fun q hq => ?_⟩,
      kR 304 80 (by decide) (by decide) (by decide) (by decide), fun q hq => ?_⟩⟩
  · rw [ep, ec]
    exact ⟨hp0, hlp, hF.2.2.1, hF.1, hF.2.2.2, AllocZeroed.fresh_apart hF hN0 (oM.of_kept hkm1) (by decide) oN⟩
  · rw [ep, ec] at hq
    exact WdcKit.none_of_kept hkm1 (fresh_none hF hq)
  · rw [← w80]
    obtain ⟨-, fN, -⟩ := frameP hpre (o := 80) (n := 8) (by decide) (by decide)
    exact word_congr fun j hj => kR2 80 8 (by decide) (by decide) (by decide) _ (inRange_add fN hj)
  · refine (hcs2 .r12 rfl).trans ?_
    show st1.data.regs.get64 .r12 = _
    rw [reg_of hm1 r121]
    show BinOp.apply .add .W64 (E.load 0 128 8) (BitVec.ofNat 64 1) = _
    rw [L128, addN]
  · refine (hcs2 .rbx rfl).trans ?_
    show st1.data.regs.get64 .rbx = _
    rw [reg_of hm1 bx1]
    show BinOp.apply .shl .W64 (E.load 0 144 8) (BitVec.ofNat 64 7) = _
    rw [L144]
    exact NewCall0XChKit.shlN _ (by decide)
  · rw [kZ 96 (by decide) (by decide) (by decide)]; exact a.f.w96
  · have h := keepB_ex ho h64'
    have h' := keepB_le ho
    exact kZ o (by omega) (by omega) h.2.2
  · rcases hq with hq | hq | hq
    · exact kR 1128 24 (by decide) (by decide) (by decide) (by decide) q hq
    · exact kR 304 24 (by decide) (by decide) (by decide) (by decide) q hq
    · exact kR 352 24 (by decide) (by decide) (by decide) (by decide) q hq
  · unfold InBlk at hq
    rw [ep, ec] at hq
    exact WdcKit.none_of_kept hk1 (fresh_none hF hq)

end

end

end X86.Pilot.StackOpenBasis
