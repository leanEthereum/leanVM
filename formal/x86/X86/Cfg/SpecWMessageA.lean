module

public import X86.Cfg.SpecWMessageKit

/-!
# The pool task of `constraints::message_joined`, every step's writes confined: the items

The pilot's `entry`, `exit`, `hstep`, `bstep`, `ostep` over `wstep (Wt m)`: the walks write the pushes (`covSA`), the
frame (`covF`) and output slot `i` (`covO`), `block` nothing.
-/

namespace X86.Pilot.MessageSteps

open X86.Sym X86.Code.F.New_call_9c1f59df X86.Pilot.MessageWalks X86.Pilot.MessageModel

@[expose] public section

section
variable [XHostV]

/-- **The exit**: the pushes popped, the return. -/
theorem exitW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState) (hX : X483 k m st) :
    Eventually (wstep (Wt m)) (Ret m) st := by
  obtain ⟨_, h1, h2, h3, h4, h5⟩ := gp hpre
  have hmS : Mapped st.data.dmem (SA m) 56 :=
    (mapped_sub hpre.kMap hpre.kNw (by omega) (by omega)).of_kept hX.cf.kept
  let E := Env.ofMachine st.data [(SA m, 56)] (fun _ => 0) 0
  have hnS : NoWrap (SA m) 56 := by unfold NoWrap; omega
  have hwf : E.WF := Env.wf_of ⟨⟨hmS, hnS⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SX st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hX.rbp.trans (eval_ptr rfl 40).symm, trivial⟩ trivial trivial trivial
  ok_split wX_0 with hsp hpop hmem
  refine walk_thenW hp wX hwf (by walk_ret)
    (allWithin_cov wX wX_w nofun) hX.pc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem
  have hcf := hX.cf
  refine ⟨exit_ret (r := 0) rfl hmS (o := 48) (by decide) (hcf.word_at (by simp [ws])) hpc',
    exit_rsp hm' rfl hsp (k := 56) (by rw [← sa48 m, BitVec.add_assoc, ← BitVec.ofNat_add]),
    fun i h1 h2 => hd ▸ hX.done i h1 h2, hd ▸ hX.frame,
    exit_saved hm' rfl hmS hpop (fun p hp => ?_) (fun q hq hn => ?_), hd ▸ hcf.kept, hm'.df.trans hcf.df⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ⟨by decide, hcf.word_at (by simp [ws])⟩
  · have := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd (by simp) hn

/-- **The prologue**: the pushes, the aligned frame, the closure's words; the first item's head, or the exit. -/
theorem entryW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (wstep (Wt m)) (fun st => H22 k m (sOf m) st ∨ X483 k m st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  obtain ⟨hsa, hg, ht⟩ := geo hpre.kLo
  have hmS : Mapped m.dmem (SA m) 56 := mapped_sub hpre.kMap hpre.kNw (b := SA m) (n' := 56) (by omega) (by omega)
  have hnS : NoWrap (SA m) 56 := by unfold NoWrap; omega
  let E0 := Env.ofMachine m [(SA m, 56)] (fun _ => 0) 0
  have hwf0 : E0.WF := Env.wf_of ⟨⟨hmS, hnS⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match E0 SE m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 48).trans (sa48 m)).symm, trivial⟩ trivial trivial trivial
  ok_split wE_ok with hsp1 hbp1 hrg3 hsv1 hww1 hrg1
  refine walk_thenW hp wE hwf0 (by walk_ret)
    (allWithin_box wE wE_w (r := 0) (lo := 0) (hi := 48) rfl (by decide) (covSA hpre)) rfl hm0 ⟨fun st1 ⟨hm1, _, hpc1⟩
        => ?_, trivial⟩
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (SA m) 48) := by
    have h := hm1.sameOutside_range hwf0 hww1 (r := 0) (sz := 56) (lo := 0) (hi := 48) rfl
      (by unfold NoWrap; omega) (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf0
  have hrsp1 : rspOf st1.data = G m + BitVec.ofNat 64 160 := by
    rw [show rspOf st1.data = _ from hm1.regs .rsp _ hsp1]
    show BinOp.apply .sub .W64 (BinOp.apply .and .W64 ((Sym.ptr 0 0).eval E0) (BitVec.ofNat 64 18446744073709551584))
      (BitVec.ofNat 64 1984) = _
    rw [show (Sym.ptr 0 0).eval E0 = SA m from (eval_ptr rfl 0).trans (BitVec.add_zero _)]
    simp only [BinOp.apply, low_W64, ext_W64]
    unfold G
    apply BitVec.eq_of_toNat_eq
    have ha := and_m32 (SA m)
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
    rw [ha]
    omega
  have hreg1 : ∀ q ∈ [Reg64.rdi, .rsi, .rdx], st1.data.regs.get64 q = m.regs.get64 q := fun q hq =>
    hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hrg3 q hq))
  have hrbp1 : st1.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40 := (hm1.regs .rbp _ hbp1).trans (eval_ptr rfl 40)
  have hcf1 : CallFrame m (SA m) (ws m) st1.data := by
    refine ⟨fun p hp => ?_, hm1.df, hk1⟩
    have hsv : ∀ i < 6, word st1.data.dmem (SA m + BitVec.ofNat 64 (8 * i)) =
        m.regs.get64 ([Reg64.rbx, .r12, .r13, .r14, .r15, .rbp].getD i .rax) := fun i hi => by
      rw [hm1.word hwf0 (r := 0) (o := 8 * i) (sz := 56) (by rw [hrg1]; rfl) rfl (by omega),
        beq_iff_eq.mp (List.all_eq_true.mp hsv1 i (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))]
      rfl
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hsv 0 (by decide)
    · exact hsv 1 (by decide)
    · exact hsv 2 (by decide)
    · exact hsv 3 (by decide)
    · exact hsv 4 (by decide)
    · exact hsv 5 (by decide)
    · show word st1.data.dmem (SA m + BitVec.ofNat 64 48) = _
      rw [sa48, hf1.word fun j hj h => by
        rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h; omega]
  have cK := hpre.cl.k
  have c0 := hpre.cl.nw
  unfold Apart at cK
  unfold NoWrap at c0
  have hcl1 : ∀ o, o + 8 ≤ 40 → word st1.data.dmem (clOf m + BitVec.ofNat 64 o) = cw m o :=
    fun o ho => hf1.word fun j hj h => by
      rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
        toNat_add_ofNat _ _ (by omega)] at h
      omega
  obtain ⟨hmG, hnG⟩ := mapG hpre hk1
  let EP := Env.ofMachine st1.data [(G m, 2144), (clOf m, 40)] (fun _ => 0) 0
  have hmC := hpre.cl.map.of_kept hk1
  have a1 : Apart (G m) 2144 (clOf m) 40 := by unfold Apart; omega
  have hwfP : EP.WF := Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmC, hpre.cl.nw⟩, trivial⟩ (by simp [EP, a1])
  have hl1 : ∀ o, o + 8 ≤ 40 → (Sym.load 1 o 8).eval EP = cw m o :=
    fun o ho => (load_eq (r := 1) rfl hmC ho).trans (hcl1 o ho)
  have hmP : Match EP SP st1.data := by
    have h0 : Match EP (init [2144, 40] [(.rsp, .ptr 0 160), (.rdi, .ptr 1 0)]) st1.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hrsp1.trans (eval_ptr rfl 160).symm,
        (hreg1 .rdi (by simp)).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 2144) rfl]; omega)
  have hfr1 : ∀ p, InRange (SA m) 48 p → InRange (T m) 2224 p := fun p h => by
    rw [inRange_iff (by omega)] at h ⊢
    omega
  have hcond : ∀ b : Bool, cR.eval EP = b → (b = true ↔ eOf m ≤ sOf m) := by
    intro b hb
    simp only [cR, SBool.eval, CmpOp.apply, low_W64, BitVec.ult] at hb
    rw [← hb, show (Sym.reg .rsi).eval EP = _ from hreg1 .rsi (by simp),
      show (Sym.reg .rdx).eval EP = _ from hreg1 .rdx (by simp)]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
    rfl
  have cf2 : ∀ (st2 : MachineState) (lim : List (Nat × Nat)), SameOutside st1.data.dmem st2.data.dmem (FrL m lim) →
      inFr lim = true → st2.data.df = st1.data.df → Kept st1.data.dmem st2.data.dmem →
      CallFrame m (SA m) (ws m) st2.data ∧ SameOutside m.dmem st2.data.dmem (InRange (T m) 2224) := by
    intro st2 lim hf hin hdf hk
    refine ⟨hcf1.keep hf (fun p hp j hj hx => ?_) hdf hk,
      (hf1.trans hf).mono fun p h => h.elim (hfr1 p) (frL_T hpre hin)⟩
    have := ws_le p hp
    have hm := inFr_mem hin hx
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hm
    omega
  refine walk_thenW hp wP hwfP (by walk_ret)
    (allWithin_box wP wP_w (r := 0) (lo := 0) (hi := 2144) rfl (by decide) (covF hpre)) hpc1 hmP ⟨fun st2 ⟨hm2, hc2,
        hpc2⟩ => .done _ (.inr ?_),
    fun st2 ⟨hm2, hc2, hpc2⟩ => .done _ (.inl ?_), trivial⟩
  · ok_split wP_0 with hsp0 hbp0 h288 hww0 hrg0
    have hes := (hcond _ hc2.1).mp rfl
    have hf2 := frL_walk hm2 hwfP hww0 (m := m) rfl rfl
    obtain ⟨hcf, hfr⟩ := cf2 st2 _ hf2 (by decide) hm2.df (hm2.kept hwfP)
    exact ⟨hpc2, hcf, done_le hes, hfr.mono fun p h => .inr h,
      (hm2.regs .rbp _ (beq_iff_eq.mp hbp0)).trans hrbp1⟩
  · ok_split wP_1 with hsp1' hbp1' hcx h288 hcs hww1' hrg1'
    have hlt : sOf m < eOf m := by
      have := hcond _ hc2.1
      simp only [Bool.false_eq_true, false_iff, Nat.not_le] at this
      exact this
    have hf2 := frL_walk hm2 hwfP hww1' (m := m) rfl rfl
    obtain ⟨hcf, hfr⟩ := cf2 st2 _ hf2 (by decide) hm2.df (hm2.kept hwfP)
    have hw : ∀ o, o + 8 ≤ 2144 → word st2.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wP.S1.mem 0 o 8).eval EP :=
      fun o ho => hm2.word hwfP (r := 0) (sz := 2144) (by rw [hrg1']; rfl) rfl ho
    refine ⟨hpc2, Nat.le_refl _, hlt, ⟨hcf, fun p hp => ?_, done_le (Nat.le_refl _), hfr.mono fun p h => .inr h,
      (hm2.regs .rbp _ (beq_iff_eq.mp hbp1')).trans hrbp1⟩, (hm2.regs .rsp _ hsp1').trans (eval_ptr rfl 160),
      (hm2.regs .rcx _ hcx).trans ((hreg1 .rsi (by simp)).trans (toN _))⟩
    have hc := fun q (hq : q ∈ cstSlots) => beq_iff_eq.mp (List.all_eq_true.mp hcs q hq)
    simp only [cstW, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · rw [hw 288 (by decide), h288]; exact hreg1 .rdx (by simp)
    · rw [hw 264 (by decide), hc (264, 32) (by simp [cstSlots])]; exact hl1 32 (by decide)
    · rw [hw 280 (by decide), hc (280, 8) (by simp [cstSlots])]; exact hl1 8 (by decide)
    · rw [hw 272 (by decide), hc (272, 16) (by simp [cstSlots])]; exact hl1 16 (by decide)
    · rw [hw 200 (by decide), hc (200, 24) (by simp [cstSlots])]; exact hl1 24 (by decide)

end

end

end X86.Pilot.MessageSteps

namespace X86.Pilot.MessageSteps2

open X86.Sym X86.Code.F.New_call_9c1f59df X86.Pilot.MessageWalks X86.Pilot.MessageModel X86.Pilot.MessageSteps

@[expose] public section

section
variable [XHostV]

/-- **An item's head**: the sums zeroed, `block(i, n, blocks)`. -/
theorem hstepW {k : Nat} (hp : Placed code k) (hbl : SpecW (Labels.label blockL) Block.Pre Block.Wt Block.Post)
    {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState) (hH : H22 k m i st) :
    Eventually (wstep (Wt m)) (A34 k m i) st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hi : i ≤ eOf m := Nat.le_of_lt hH.lt
  have hB := hH.bs
  obtain ⟨hmG, hnG⟩ := mapG hpre hB.cf.kept
  have hmN := ro_map hB hpre.nC
  have hmK := ro_map hB hpre.bC
  have aN := ro_apart hpre hpre.nC
  have aK := ro_apart hpre hpre.bC
  have aNK := hpre.nb
  let E := Env.ofMachine st.data [(G m, 2144), (cw m 8, 8), (cw m 16, 8)] (fun _ => 0) (Host.addrOf (k + 34)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmN, hpre.nC.nw⟩, ⟨hmK, hpre.bC.nw⟩, trivial⟩ (by simp [E, aN, aK, aNK])
  have hm : Match E SH st.data := by
    have h0 : Match E (init [2144, 8, 8] [(.rsp, .ptr 0 160)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 160).symm, trivial⟩ trivial trivial trivial
    refine ((h0.withAlias ?_).withAlias ?_).withAlign (r := 0) (k := 5)
      (by rw [Env.base_eq (b := G m) (n := 2144) rfl]; omega)
    · exact alias_ld (r0 := 0) (r := 1) rfl hmG (by decide) rfl (hB.cst (280, cw m 8) (by simp [cstW]))
    · exact alias_ld (r0 := 0) (r := 2) rfl hmG (by decide) rfl (hB.cst (272, cw m 16) (by simp [cstW]))
  ok_split wH_0 with hdi hsi hdx hsp hbp h296 hz hww hrg
  refine walk_thenW hp wH hwf (by walk_ret)
    (allWithin_box wH wH_w (r := 0) (lo := 0) (hi := 2144) rfl (by decide) (covF hpre)) hH.pc hm ⟨fun st1 ⟨hm1, _,
        hpc1⟩ => ?_, trivial⟩
  have hf1 := frL_walk hm1 hwf hww (m := m) rfl rfl
  have hB1 := bs_keep hpre hi hB hf1 (by decide) (by decide) (hm1.regs .rbp _ (beq_iff_eq.mp hbp)) hm1.df (hm1.kept hwf)
  have hw : ∀ o, o + 8 ≤ 2144 → word st1.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wH.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 2144) (by rw [hrg]; rfl) rfl ho
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 152 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 152)
  have hrsi : st1.data.regs.get64 .rsi = nW m := by
    have h0 := ro_word hpre hi hB hpre.nC (o := 0) (by decide)
    simp only [BitVec.add_zero] at h0
    rw [hm1.regs .rsi _ hsi, show (Sym.load 1 0 8).eval E = E.load 1 0 8 from rfl, load_eq rfl hmN (by decide),
      BitVec.add_zero, h0]
    rfl
  have hrdx : st1.data.regs.get64 .rdx = bkW m := by
    have h0 := ro_word hpre hi hB hpre.bC (o := 0) (by decide)
    simp only [BitVec.add_zero] at h0
    rw [hm1.regs .rdx _ hdx, show (Sym.load 2 0 8).eval E = E.load 2 0 8 from rfl, load_eq rfl hmK (by decide),
      BitVec.add_zero, h0]
    rfl
  have hrdi : st1.data.regs.get64 .rdi = BitVec.ofNat 64 i := (hm1.regs .rdi _ hdi).trans hH.rcx
  have hP : Block.Pre st1.data := by
    refine ⟨by rw [hrdx]; exact hpre.bk, ?_, ?_⟩
    · rw [hsp1]; exact (mapped_sub hmG hnG (by rw [g_add hpre (by decide)]; omega)
        (by rw [g_add hpre (by decide)]; omega)).of_kept (hm1.kept hwf)
    · unfold NoWrap; rw [hsp1, g_add hpre (by decide)]; omega
  refine CallFrame.stepW hB1.cf hpc1 hbl hP
    (fun _ h => h.elim) (X := fun _ => False) (fun d' hq => ⟨fun p _ => by rw [hq.2.2.1], hq.2.2.2⟩)
    (fun _ _ _ _ h => h) fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hax, hdx2, hd2, hsv2⟩ := hq
  have hB2 := bs_eqd hpre hi hB1 hd2 (hcs2 .rbp rfl) hsv2.2.2
  refine ⟨hpc2, hH.ge, hH.lt, hB2, by rw [rsp_back hsp1 hsp2], ?_, ?_, ?_, fun e he c hc => ?_⟩
  · rw [hax, hrsi, hrdi, hrdx]; rfl
  · rw [hdx2, hrsi, hrdi, hrdx]; rfl
  · rw [hd2, hw 296 (by decide), h296]; exact hH.rcx
  · rw [hd2, hw (384 + 16 * e + 8 * c) (by omega)]
    have := List.all_eq_true.mp hz (2 * e + c) (by simp; omega)
    rw [show 384 + 8 * (2 * e + c) = 384 + 16 * e + 8 * c by omega] at this
    rw [beq_iff_eq.mp this]
    rfl

/-- **Back from `block`**: the first task's head, or past the item when it has no tasks. -/
theorem bstepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hA : A34 k m i st) : Eventually (wstep (Wt m)) (fun st' => T52 k m i (loT m i) st' ∨ O467 k m i st') st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hi : i ≤ eOf m := Nat.le_of_lt hA.lt
  have hB := hA.bs
  obtain ⟨hmG, hnG⟩ := mapG hpre hB.cf.kept
  have hmS := ro_map hB hpre.svC
  have hmC := ro_map hB hpre.chC
  have hmV := ro_map hB hpre.vC
  have a1 := ro_apart hpre hpre.svC
  have a2 := ro_apart hpre hpre.chC
  have a3 := ro_apart hpre hpre.vC
  have a4 := hpre.sch
  have a5 := hpre.svv
  have a6 := hpre.chv
  let E := Env.ofMachine st.data [(G m, 2144), (svP m, 24), (sv m 0, 8), (sv m 8, 8)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmS, hpre.svC.nw⟩, ⟨hmC, hpre.chC.nw⟩, ⟨hmV, hpre.vC.nw⟩, trivial⟩
    (by simp [E, a1, a2, a3, a4, a5, a6])
  have hsv : ∀ o, o + 8 ≤ 24 → word st.data.dmem (svP m + BitVec.ofNat 64 o) = sv m o :=
    fun o ho => ro_word hpre hi hB hpre.svC ho
  have hm : Match E SB st.data := by
    have h0 : Match E (init [2144, 24, 8, 8] [(.rsp, .ptr 0 160)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 160).symm, trivial⟩ trivial trivial
        trivial
    refine (((h0.withAlias ?_).withAlias ?_).withAlias ?_).withAlign (r := 0) (k := 5)
      (by rw [Env.base_eq (b := G m) (n := 2144) rfl]; omega)
    · exact alias_ld (r0 := 0) (r := 1) rfl hmG (by decide) rfl (hB.cst (200, svP m) (by simp [cstW]))
    · exact alias_ld (r0 := 1) (r := 2) rfl hmS (by decide) rfl (hsv 0 (by decide))
    · exact alias_ld (r0 := 1) (r := 3) rfl hmS (by decide) rfl (hsv 8 (by decide))
  have hl2 : (Sym.load 2 0 8).eval E = chunkW m := by
    have h0 := ro_word hpre hi hB hpre.chC (o := 0) (by decide)
    simp only [BitVec.add_zero] at h0
    rw [show (Sym.load 2 0 8).eval E = E.load 2 0 8 from rfl, load_eq rfl hmC (by decide), BitVec.add_zero, h0]
    rfl
  have hl3 : (Sym.load 3 0 8).eval E = vecW m := by
    have h0 := ro_word hpre hi hB hpre.vC (o := 0) (by decide)
    simp only [BitVec.add_zero] at h0
    rw [show (Sym.load 3 0 8).eval E = E.load 3 0 8 from rfl, load_eq rfl hmV (by decide), BitVec.add_zero, h0]
    rfl
  have hlt : ∀ b : Bool, cB.eval E = b → (b = true ↔ hiT m i ≤ loT m i) := by
    intro b hb
    simp only [cB, SBool.eval, CmpOp.apply, low_W64, BitVec.ult] at hb
    rw [← hb, show (Sym.reg .rax).eval E = _ from hA.rax, show (Sym.reg .rdx).eval E = _ from hA.rdx]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
    rfl
  refine walk_thenW hp wB hwf (by walk_ret)
    (allWithin_box wB wB_w (r := 0) (lo := 0) (hi := 2144) rfl (by decide) (covF hpre)) hA.pc hm ⟨fun st1 ⟨hm1, hc1,
        hpc1⟩ => .done _ (.inr ?_),
    fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inl ?_), trivial⟩
  · ok_split wB_0 with hsp hbp h328 hww hrg
    have hle := (hlt _ hc1.1).mp rfl
    have hf1 := frL_walk hm1 hwf hww (m := m) rfl rfl
    have hB1 := bs_keep hpre hi hB hf1 (by decide) (by decide) (hm1.regs .rbp _ (beq_iff_eq.mp hbp)) hm1.df
      (hm1.kept hwf)
    refine ⟨hpc1, hA.ge, hA.lt, hB1, (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 160), ?_, ?_⟩
    · rw [word_keepL (by omega) hf1 (by decide) (by decide)]; exact hA.w296
    · rw [show hiT m i - loT m i = 0 by omega]
      exact sums_keep (by omega) hA.sums hf1 (by decide)
  · ok_split wB_1 with hsp hbp hax h328 h320 h312 h304 h208 hww hrg
    have hlo : loT m i < hiT m i := by
      have := hlt _ hc1.1
      simp only [Bool.false_eq_true, false_iff, Nat.not_le] at this
      exact this
    have hf1 := frL_walk hm1 hwf hww (m := m) rfl rfl
    have hB1 := bs_keep hpre hi hB hf1 (by decide) (by decide) (hm1.regs .rbp _ (beq_iff_eq.mp hbp)) hm1.df
      (hm1.kept hwf)
    have hw : ∀ o, o + 8 ≤ 2144 → word st1.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wB.S1.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (sz := 2144) (by rw [hrg]; rfl) rfl ho
    have hrax : st1.data.regs.get64 .rax = BitVec.ofNat 64 (loT m i) := (hm1.regs .rax _ hax).trans (hA.rax.trans
        (toN _))
    refine ⟨hpc1, ⟨hA.ge, hA.lt, hB1, Nat.le_refl _, hlo, fun p hp => ?_, ?_, ?_⟩,
      (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 160), hrax⟩
    · simp only [itW, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · dsimp only
        rw [word_keepL (by omega) hf1 (by decide) (by decide)]; exact hA.w296
      · dsimp only
        rw [hw 328 (by decide), h328]; exact hA.rdx
      · dsimp only
        rw [hw 304 (by decide), h304]; show BinOp.apply .shl .W64 _ (BitVec.ofNat 64 6) = _; rw [hl2, shl6]
      · dsimp only
        rw [hw 312 (by decide), h312]; exact hl3
      · dsimp only
        rw [hw 320 (by decide), h320]; exact hl2
    · rw [hw 208 (by decide), h208]
      show BinOp.apply .shl .W64 (BinOp.apply .mul .W64 (st.data.regs.get64 .rax) _) (BitVec.ofNat 64 6) = _
      rw [hl2, shl6, hA.rax, toN (loW m i)]
      rfl
    · rw [Nat.sub_self]
      exact sums_keep (by omega) hA.sums hf1 (by decide)

/-- **The item's output**: its sums to slot `i`; the next item's head, or past the range. -/
theorem ostepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hO : O467 k m i st) : Eventually (wstep (Wt m)) (fun st' => H22 k m (i + 1) st' ∨ X483 k m st') st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hB := hO.bs
  have h1 := hO.ge
  have h2 := hO.lt
  obtain ⟨hmG, hnG⟩ := mapG hpre hB.cf.kept
  have oK := hpre.oK
  have o0 := hpre.oNw
  unfold Apart at oK
  unfold NoWrap at o0
  have hOn := out_nat hpre h1 h2 (o := 0) (by decide)
  rw [BitVec.add_zero] at hOn
  have hie : 48 * (i - sOf m) + 48 ≤ 48 * (eOf m - sOf m) := by omega
  have hmO : Mapped st.data.dmem (outE m i) 48 :=
    (mapped_sub hpre.oMap hpre.oNw (by omega) (by omega)).of_kept hB.cf.kept
  have hnO : NoWrap (outE m i) 48 := by unfold NoWrap; omega
  have a1 : Apart (G m) 2144 (outE m i) 48 := by unfold Apart; omega
  let E := Env.ofMachine st.data [(G m, 2144), (outE m i, 48)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmO, hnO⟩, trivial⟩ (by simp [E, a1])
  have hld : ∀ o, o + 8 ≤ 2144 → (Sym.load 0 o 8).eval E = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmG ho
  have h64 : (m.regs.get64 .rdx).toNat < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  have hi64 : i < 2 ^ 64 := by unfold eOf at h2; omega
  have hm : Match E SO st.data := by
    have h0 : Match E (init [2144, 48] [(.rsp, .ptr 0 160)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hO.rsp.trans (eval_ptr rfl 160).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlias ?_).withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 2144) rfl]; omega)
    rw [Env.base_eq (b := outE m i) (n := 48) rfl]
    show BinOp.apply .add .W64 ((Sym.load 0 264 8).eval E) (BinOp.apply .shl .W64 (BinOp.apply .add .W64
      ((Sym.load 0 296 8).eval E) (BinOp.apply .mul .W64 ((Sym.load 0 296 8).eval E) (BitVec.ofNat 64 2)))
      (BitVec.ofNat 64 4)) = _
    rw [hld 264 (by decide), hld 296 (by decide), hO.w296, hB.cst (264, outP m) (by simp [cstW]),
      oA_val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64]
    simp [outE]
  have hcond : ∀ b : Bool, cO.eval E = b → (b = true ↔ i + 1 ≠ eOf m) := by
    intro b hb
    simp only [cO, SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64] at hb
    rw [← hb, show E.load 0 296 8 = _ from hld 296 (by decide), show E.load 0 288 8 = _ from hld 288 (by decide),
      hO.w296, hB.cst (288, m.regs.get64 .rdx) (by simp [cstW]), ← BitVec.ofNat_add]
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    constructor
    · intro hne heq
      exact hne (by rw [heq]; exact (toN _).symm)
    · intro hne heq
      exact hne (by rw [(ofN_eq' (by unfold eOf at h2; omega) _).mp heq]; rfl)
  ok_split wO_0 with hcx hsp hbp hst hww hrg
  have after : ∀ st1 : MachineState, Match E wO.S0 st1.data → Bs m (i + 1) st1.data := by
    intro st1 hm1
    have hf1 : SameOutside st.data.dmem st1.data.dmem (fun p => FrL m [(1344, 1392)] p ∨ InRange (outE m i) 48 p) :=
      (hm1.sameOutside_within hwf hww).mono fun q ⟨p, hp, b', sz', hbq, hq1, hq2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · simp only [E, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbq
          obtain ⟨rfl, rfl⟩ := hbq
          exact .inl ⟨(1344, 1392), List.mem_singleton_self _, hq1, hq2⟩
        · simp only [E, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
            Prod.mk.injEq] at hbq
          obtain ⟨rfl, rfl⟩ := hbq
          refine .inr ?_
          rw [inRange_iff (by omega)]
          simp only at hq1 hq2
          omega
    refine bs_out hpre h1 h2 hB hf1 (by decide) (by decide) (fun e he c hc => ?_) (hm1.regs .rbp _ (beq_iff_eq.mp hbp))
      hm1.df (hm1.kept hwf)
    rw [hm1.word hwf (r := 1) (o := 16 * e + 8 * c) (sz := 48) (by rw [hrg]; rfl) rfl (by omega)]
    have := List.all_eq_true.mp hst (2 * e + c) (by simp; omega)
    rw [show 8 * (2 * e + c) = 16 * e + 8 * c by omega] at this
    rw [beq_iff_eq.mp this, show (Sym.load 0 (384 + (16 * e + 8 * c)) 8).eval E = _ from hld _ (by omega),
      show 384 + (16 * e + 8 * c) = 384 + 16 * e + 8 * c by omega]
    exact hO.sums e he c hc
  refine walk_thenW hp wO hwf (by walk_ret)
    (NC15Model.cov2 wO wO_w rfl rfl (covF hpre) (covO hpre h1 h2)) hO.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inl
        ?_),
    fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inr ?_), trivial⟩
  · have hne := (hcond _ hc1.1).mp rfl
    refine ⟨hpc1, by omega, by omega, after st1 hm1, (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 160), ?_⟩
    rw [hm1.regs .rcx _ hcx]
    show BinOp.apply .add .W64 ((Sym.load 0 296 8).eval E) (BitVec.ofNat 64 1) = _
    rw [hld 296 (by decide), hO.w296]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_add]
  · have he : i + 1 = eOf m := by
      have := hcond _ hc1.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    have hB1 := after st1 hm1
    rw [he] at hB1
    exact ⟨hpc1, hB1.cf, hB1.done, hB1.frame, hB1.rbp⟩

end

end

end X86.Pilot.MessageSteps2
