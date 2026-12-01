module

public import X86.Pilot.LeavesTail
import all X86.Pilot.LeavesWalks

/-!
# `leaf::Formula::leaves`: the entry

The pushes (`wE`), then the prologue (`wP`): `ONES` to the result when `z ≥ rows` (to `EX`), `reduce` of zero
accumulators when there is no term (to `AR`), else the first term's head (`LH` at 0).
-/

namespace X86.Pilot.LeavesEntry

open X86.Sym X86.Code.F.Leaves_4f5325c5 X86.Pilot.LeavesWalks X86.Pilot.LeavesModel X86.Pilot.LeavesInv
  X86.Pilot.LeavesGeo X86.Pilot.LeavesCalls X86.Pilot.LeavesLoop X86.Pilot.LeavesTail

@[expose] public section

theorem wE_ok : (wE.S0.reg .rbp == some (.ptr 0 40) && keeps wE.S0 [.rdi, .rsi, .rdx, .rcx, .r8, .rbx, .r12, .r13,
    .r14, .r15] && loadSym wE.S0.mem 0 0 8 == .reg .rbx && loadSym wE.S0.mem 0 8 8 == .reg .r12 &&
    loadSym wE.S0.mem 0 16 8 == .reg .r13 && loadSym wE.S0.mem 0 24 8 == .reg .r14 &&
    loadSym wE.S0.mem 0 32 8 == .reg .r15 && loadSym wE.S0.mem 0 40 8 == .reg .rbp &&
    loadSym wE.S0.mem 0 48 8 == .load 0 48 8 && writesWithin wE.S0 [(0, 0, 48)] && wE.S0.regions == [56] &&
    wE.S0.reg .rsp == some (.bin .sub .W64 (.bin .and .W64 (.ptr 0 0) (.lit 18446744073709551584)) (.lit 896))) =
      true := by decide +kernel

/-- The constants as the prologue writes them. -/
def cS : List (Nat × Sym) :=
  [(144, .reg .r8), (152, .reg .rcx), (160, .bin .add .W64 (.lit 8) (.reg .r8)), (168, .load 1 16 8),
    (176, .bin .sub .W64 (.load 1 40 8) (.reg .r8)), (184, .reg .rdx), (208, .ptr 1 0), (216, .ptr 2 0),
    (232, .load 1 8 8)]

theorem wP_ok : ((wP.S0.reg .rsp == some (.ptr 0 128) && keeps wP.S0 [.rbp] &&
    (List.range 16).all (fun w => loadSym wP.S0.mem 2 (8 * w) 8 == .lit (if w % 2 = 0 then 1 else 0)) &&
    writesWithin wP.S0 [(2, 0, 128), (0, 144, 160), (0, 184, 192)] && wP.S0.regions == [1024, 64, 128, 128]) &&
    (wP.S1.reg .rsp == some (.ptr 0 120) && wP.S1.reg .rdi == some (.ptr 0 544) &&
    wP.S1.reg .rsi == some (.ptr 0 256) && wP.S1.reg .rbx == some (.ptr 0 544) && wP.S1.reg .r14 == some (.ptr 2 0) &&
    wP.S1.reg .r15 == some (.ptr 1 0) && keeps wP.S1 [.rbp] &&
    (cS.take 2 ++ (cS.drop 3).take 3).all (fun p => loadSym wP.S1.mem 0 p.1 8 == p.2) &&
    (List.range 32).all (fun w => loadSym wP.S1.mem 0 (256 + 8 * w) 8 == .lit 0) &&
    writesWithin wP.S1 [(0, 120, 128), (0, 144, 192), (0, 256, 512)] && wP.S1.regions == [1024, 64, 128, 128]) &&
    (wP.S2.reg .rsp == some (.ptr 0 128) && wP.S2.reg .rbx == some (.ptr 0 192) && wP.S2.reg .r13 == some (.lit 0) &&
    wP.S2.reg .r14 == some (.load 1 16 8) && keeps wP.S2 [.rbp] &&
    cS.all (fun p => loadSym wP.S2.mem 0 p.1 8 == p.2) &&
    (List.range 8).all (fun r => wP.S2.vreg (ymms.getD r .mm0) == some (.lanes4 (.lit 0) (.lit 0) (.lit 0) (.lit 0))) &&
    writesWithin wP.S2 [(0, 144, 240)] && wP.S2.regions == [1024, 64, 128, 128])) = true := by decide +kernel

theorem knownOnes : knownOk 3 onesBytes ((List.range 16).map fun j => ⟨3, 8 * j, 8, .lit
    (if j % 2 = 0 then 1 else 0)⟩) =
    true := by decide +kernel

variable [XHostV]

/-- A byte a walk in the prologue's environment writes: in the frame or the result. -/
theorem wP_frame {m d : MachineData} {vars : Nat → BitVec 64} {ret : BitVec 64} {lim : List (Nat × Nat × Nat)}
    (hl : lim.all (fun q => (q.1 == 0 && decide (q.2.2 ≤ 1024)) || (q.1 == 2 && decide (q.2.2 ≤ 128))) = true)
    {a : BitVec 64} (h : ∃ w ∈ lim, ∃ b sz, (Env.ofMachine d [(FB m, 1024), (selfP m, 64), (outP m, 128), (onesT, 128)]
      vars ret).regions[w.1]? = some (b, sz) ∧ b.toNat + w.2.1 ≤ a.toNat ∧ a.toNat < b.toNat + w.2.2) :
    ((FB m).toNat ≤ a.toNat ∧ a.toNat < (FB m).toNat + 1024) ∨
      ((outP m).toNat ≤ a.toNat ∧ a.toNat < (outP m).toNat + 128) := by
  obtain ⟨w, hw, b, sz, hb, h1, h2⟩ := h
  have hq := List.all_eq_true.mp hl w hw
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq
  rcases hq with ⟨h0, hle⟩ | ⟨h0, hle⟩
  · rw [Env.ofMachine_regions, h0] at hb
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    exact .inl ⟨by omega, by omega⟩
  · rw [Env.ofMachine_regions, h0] at hb
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    exact .inr ⟨by omega, by omega⟩

omit [XHostV] in
theorem fb128 (m : MachineData) :
    BinOp.apply .sub .W64 (BinOp.apply .and .W64 (SA m) (BitVec.ofNat 64 18446744073709551584)) (BitVec.ofNat 64 896) =
      FB m + BitVec.ofNat 64 128 := by
  simp only [BinOp.apply, low_W64, ext_W64]
  unfold FB
  generalize SA m &&& BitVec.ofNat 64 18446744073709551584 = X
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
  omega

/-- **The entry**: the first term's head, `reduce`'s return, or the exit. -/
theorem entry {k : Nat} (hp : Placed code k) (hred : Spec (Labels.label redL) AccReduce.Pre AccReduce.Post)
    {m : MachineData} (hpre : Pre m) :
    Eventually (stepX) (fun st => LH k m 0 st ∨ AR k m st ∨ EX k m st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨hmS, hnS⟩ := LeavesExit.sa_part hpre
  have hS := sep hpre
  let E0 := Env.ofMachine m [(SA m, 56)] (fun _ => 0) 0
  have hwf0 : E0.WF := Env.wf_of ⟨⟨hmS, hnS⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match E0 SE m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 48).trans (LeavesExit.sa_add m)).symm, trivial⟩ trivial trivial
      trivial
  ok_split wE_ok with e_bp e_kp e0 e8 e16 e24 e32 e40 e48 e_ww e_rg e_sp
  refine walk_then hp wE hwf0 (by walk_ret) rfl hm0 ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf0
  have hkr : ∀ q ∈ [Reg64.rdi, .rsi, .rdx, .rcx, .r8, .rbx, .r12, .r13, .r14, .r15], st1.data.regs.get64 q =
      m.regs.get64 q := fun q hq => keeps_reg hm1 e_kp hq
  have hsp1 : rspOf st1.data = FB m + BitVec.ofNat 64 128 := by
    rw [show rspOf st1.data = _ from hm1.regs .rsp _ e_sp]
    show BinOp.apply .sub .W64 (BinOp.apply .and .W64 ((Sym.ptr 0 0).eval E0) (BitVec.ofNat 64 18446744073709551584))
      (BitVec.ofNat 64 896) = _
    rw [ptr0 rfl]
    exact fb128 m
  have hbp1 : st1.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40 := (hm1.regs .rbp _ e_bp).trans (eval_ptr rfl 40)
  have hwE : ∀ o, o + 8 ≤ 56 → word st1.data.dmem (SA m + BitVec.ofNat 64 o) = (loadSym wE.S0.mem 0 o 8).eval E0 :=
    fun o ho => hm1.word hwf0 (r := 0) (sz := 56) (by rw [e_rg]; rfl) rfl ho
  have hcf1 : CallFrame m (SA m) (ws m) st1.data := by
    refine ⟨fun p hp => ?_, hm1.df, hk1⟩
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hwE 0 (by decide)).trans (by rw [e0]; rfl)
    · exact (hwE 8 (by decide)).trans (by rw [e8]; rfl)
    · exact (hwE 16 (by decide)).trans (by rw [e16]; rfl)
    · exact (hwE 24 (by decide)).trans (by rw [e24]; rfl)
    · exact (hwE 32 (by decide)).trans (by rw [e32]; rfl)
    · exact (hwE 40 (by decide)).trans (by rw [e40]; rfl)
    · refine (hwE 48 (by decide)).trans ?_
      rw [e48]
      exact (load_eq (r := 0) rfl hmS (by decide)).trans (by rw [LeavesExit.sa_add])
  have hfr1 : SameOutside m.dmem st1.data.dmem (InRange (T m) 1104) :=
    (X86.Match.sameOutside_lim hm1 hwf0 e_ww (r := 0) (b := SA m) (sz := 56) rfl hnS (by decide)).mono
      fun a ⟨p, hp, h⟩ => by
        simp only [List.mem_singleton] at hp
        subst hp
        have h' : InRange (SA m) 48 a := by simpa using h
        rw [inRange_iff (by unfold NoWrap at hnS; omega)] at h'
        rw [inRange_iff (by omega)]
        omega
  -- The prologue.
  obtain ⟨hmF, hnF⟩ := mapFB hpre hk1
  have tOn := hS.tOn
  have onN := hpre.onNw
  unfold Apart at tOn
  unfold NoWrap at onN
  have hon : BytesAt st1.data.dmem onesT onesBytes := hpre.onAt.of_sameOutside hfr1 fun i hi hx => by
    rw [onesBytes_length] at hi
    rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hx
    omega
  have mOn : Mapped st1.data.dmem onesT 128 := by
    have h := Mapped.of_bytesAt hon
    rwa [onesBytes_length] at h
  let EP := Env.ofMachine st1.data [(FB m, 1024), (selfP m, 64), (outP m, 128), (onesT, 128)] (fun _ => 0)
    (Host.addrOf (k + 291)).toBitVec
  have a1 := fbApart hpre hS.tS.symm
  have a2 := fbApart hpre hS.tO.symm
  have a3 := fbApart hpre hS.tOn.symm
  have hwfP : EP.WF := Env.wf_of ⟨⟨hmF, hnF⟩, ⟨hpre.sMap.of_kept hk1, hpre.sNw⟩, ⟨hpre.oMap.of_kept hk1, hpre.oNw⟩,
    ⟨mOn, hpre.onNw⟩, trivial⟩ (by simp [EP, a1, a2, a3, hS.sO, hS.sOn, hS.oOn])
  have hsw : ∀ o, o + 8 ≤ 64 → (Sym.load 1 o 8).eval EP = sw m o :=
    fun o ho => loadIn hpre hfr1 hk1 (r := 1) rfl hpre.sMap hpre.sNw hS.tS.symm ho
  have hmP : Match EP SP st1.data := by
    have h0 : Match EP (init [1024, 64, 128, 128] [(.rsp, .ptr 0 128), (.rsi, .ptr 1 0), (.rdi, .ptr 2 0)]
        [(onesL, 3)]) st1.data :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨hsp1.trans (eval_ptr rfl 128).symm,
        ((hkr .rsi (by simp)).trans (ptr0 (env := EP) rfl).symm), ((hkr .rdi (by simp)).trans (ptr0 (env := EP)
            rfl).symm),
        trivial⟩ ⟨Env.base_eq rfl, trivial⟩ trivial trivial
    have hb3 : BytesAt EP.mem0 (EP.base 3) onesBytes := by
      rw [Env.base_eq (b := onesT) (n := 128) rfl]
      exact hon
    exact (h0.withAlign (alignF hpre rfl)).withKnownTable hb3 knownOnes
  have hB0 : BaseL m [] st1 := ⟨hbp1, hcf1, ⟨fun p hp => (nomatch hp), hm1.df, hk1⟩, hfr1⟩
  ok_split andL (andL wP_ok) with s0_sp s0_kp s0_out s0_ww s0_rg
  ok_split andR (andL wP_ok) with s1_sp s1_di s1_si s1_bx s1_14 s1_15 s1_kp s1_cs s1_acc s1_ww s1_rg
  ok_split andR wP_ok with s2_sp s2_bx s2_13 s2_14 s2_kp s2_cs s2_acc s2_ww s2_rg
  have hr8 : (Sym.reg .r8).eval EP = zW m := hkr .r8 (by simp)
  have hcR : ∀ b : Bool, (SBool.or (.cmp .ult .W64 (.load 1 40 8) (.reg .r8)) (.cmp .eq .W64 (.load 1 40 8)
      (.reg .r8))).eval EP = b → (b = true ↔ rowsN m ≤ zN m) := by
    intro b hb
    rw [← hb]
    show (CmpOp.apply .ult .W64 ((Sym.load 1 40 8).eval EP) ((Sym.reg .r8).eval EP) ||
      CmpOp.apply .eq .W64 ((Sym.load 1 40 8).eval EP) ((Sym.reg .r8).eval EP)) = true ↔ _
    rw [hsw 40 (by decide), hr8]
    simp only [CmpOp.apply, low_W64, BitVec.ult, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, rowsN, zN]
    constructor
    · rintro (h | h)
      · omega
      · rw [h]; exact Nat.le_refl _
    · intro h
      rcases Nat.lt_or_ge (sw m 40).toNat (zW m).toNat with h' | h'
      · exact .inl h'
      · exact .inr (BitVec.eq_of_toNat_eq (by omega))
  have hcT : ∀ b : Bool, (SBool.cmp .eq .W64 (.bin .and .W64 (.load 1 16 8) (.load 1 16 8)) (.lit 0)).eval EP = b →
      (b = true ↔ termsN m = 0) := by
    intro b hb
    rw [← hb]
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.load 1 16 8).eval EP) ((Sym.load 1 16 8).eval EP))
      (BitVec.ofNat 64 0) = true ↔ _
    rw [hsw 16 (by decide)]
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq, termsN]
    constructor
    · intro h; rw [h]; rfl
    · intro h; exact BitVec.eq_of_toNat_eq (by rw [h]; rfl)
  have saN : ∀ (X : BitVec 64 → Prop), (∀ a, X a → ((FB m).toNat ≤ a.toNat ∧ a.toNat < (FB m).toNat + 1024) ∨
      ((outP m).toNat ≤ a.toNat ∧ a.toNat < (outP m).toNat + 128)) →
      ∀ p ∈ ws m, ∀ i < 8, ¬X (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) := by
    intro X hX p hp i hi hx
    have tO := hS.tO
    have oN := hpre.oNw
    unfold Apart at tO
    unfold NoWrap at oN
    have hp1 : p.1 ≤ 48 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have := hX _ hx
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at this
    omega
  have frOut : ∀ a : BitVec 64, (((FB m).toNat ≤ a.toNat ∧ a.toNat < (FB m).toNat + 1024) ∨
      ((outP m).toNat ≤ a.toNat ∧ a.toNat < (outP m).toNat + 128)) → InRange (outP m) 128 a ∨ InRange (T m) 1104 a :=
    fun a h => by
      have oN := hpre.oNw
      unfold NoWrap at oN
      rcases h with h | h
      · exact .inr ((inRange_iff (by omega)).mpr (by omega))
      · exact .inl ((inRange_iff oN).mpr h)
  refine walk_then hp wP hwfP (by walk_ret) hpc1 hmP ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inr ?_)),
    fun st' ⟨hm', hc, hpc'⟩ => Eventually.mono ?_ fun _ h => .inr (.inl h),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · -- `z ≥ rows`: `ONES`.
    have hge := (hcR _ hc.1).mp rfl
    have hf := hm'.sameOutside_within hwfP s0_ww
    refine ⟨hpc', (keeps_reg hm' s0_kp (by simp)).trans hbp1,
      hcf1.keep hf (saN _ fun a h => wP_frame (by decide) h) hm'.df (hm'.kept hwfP),
      (hfr1.trans hf).mono fun a h => h.elim .inr fun h => frOut a (wP_frame (by decide) h), fun e he c hc => ?_⟩
    rw [hm'.word hwfP (r := 2) (o := 16 * e + 8 * c) (sz := 128) (by rw [s0_rg]; rfl) rfl (by omega),
      show 16 * e + 8 * c = 8 * (2 * e + c) by omega,
      beq_iff_eq.mp (List.all_eq_true.mp s0_out (2 * e + c) (List.mem_range.mpr (by omega)))]
    unfold leafW oneW
    simp only [hge, ↓reduceIte, Sym.eval]
    rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;> simp
  · -- No term: `reduce` of zeros.
    have hlt : ¬ rowsN m ≤ zN m := fun h => by have := (hcR _ hc.2.1).mpr h; simp at this
    have h0 := (hcT _ hc.1).mp rfl
    have hBw : BaseL m [] st' := base_walk hpre hB0 hm' hwfP rfl s1_ww (by decide) (by decide)
      (keeps_reg hm' s1_kp (by simp))
    have hW : ∀ o, o + 8 ≤ 1024 → word st'.data.dmem (FB m + BitVec.ofNat 64 o) = (loadSym wP.S1.mem 0 o 8).eval EP :=
      fun o ho => hm'.word hwfP (r := 0) (o := o) (sz := 1024) (by rw [s1_rg]; rfl) rfl ho
    have hcs : ∀ o s, (o, s) ∈ cS.take 2 ++ (cS.drop 3).take 3 → word st'.data.dmem (FB m + BitVec.ofNat 64 o) =
        s.eval EP := fun o s h => by
      have ho : o + 8 ≤ 1024 := by
        simp only [cS, List.take, List.drop, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
          or_false, Prod.mk.injEq] at h
        omega
      rw [hW o ho, beq_iff_eq.mp (List.all_eq_true.mp s1_cs (o, s) h)]
    have hcc : CallFrame m (FB m) (cws0 m) st'.data := by
      refine ⟨fun p hp => ?_, hm'.df.trans hm1.df, hk1.trans (hm'.kept hwfP)⟩
      simp only [cws0, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact (hcs 144 (.reg .r8) (by simp [cS])).trans hr8
      · exact (hcs 152 (.reg .rcx) (by simp [cS])).trans (hkr .rcx (by simp))
      · exact (hcs 168 (.load 1 16 8) (by simp [cS])).trans (hsw 16 (by decide))
      · refine (hcs 176 (.bin .sub .W64 (.load 1 40 8) (.reg .r8)) (by simp [cS])).trans ?_
        show BinOp.apply .sub .W64 ((Sym.load 1 40 8).eval EP) ((Sym.reg .r8).eval EP) = _
        rw [hsw 40 (by decide), hr8]
      · exact (hcs 184 (.reg .rdx) (by simp [cS])).trans (hkr .rdx (by simp))
    refine redCall hred hpre hpc' ⟨by omega, (hm'.regs .rsp _ s1_sp).trans (eval_ptr rfl 120),
      (hm'.regs .rdi _ s1_di).trans (eval_ptr rfl 544), (hm'.regs .rsi _ s1_si).trans (eval_ptr rfl 256),
      (hm'.regs .rbx _ s1_bx).trans (eval_ptr rfl 544), (hm'.regs .r14 _ s1_14).trans (ptr0 rfl),
      (hm'.regs .r15 _ s1_15).trans (ptr0 rfl), fun w hw => ?_, ⟨hBw.rbp, hBw.cf, hcc, hBw.fr⟩⟩
    unfold fwd
    rw [hW _ (by omega), beq_iff_eq.mp (List.all_eq_true.mp s1_acc w (List.mem_range.mpr hw)), h0]
    rfl
  · -- The first term's head.
    have hlt : ¬ rowsN m ≤ zN m := fun h => by have := (hcR _ hc.2.1).mpr h; simp at this
    have h0 : termsN m ≠ 0 := fun h => by have := (hcT _ hc.1).mpr h; simp at this
    have hBw : BaseL m [] st' := base_walk hpre hB0 hm' hwfP rfl s2_ww (by decide) (by decide)
      (keeps_reg hm' s2_kp (by simp))
    have hW : ∀ o, o + 8 ≤ 1024 → word st'.data.dmem (FB m + BitVec.ofNat 64 o) = (loadSym wP.S2.mem 0 o 8).eval EP :=
      fun o ho => hm'.word hwfP (r := 0) (o := o) (sz := 1024) (by rw [s2_rg]; rfl) rfl ho
    have hcs : ∀ o s, (o, s) ∈ cS → word st'.data.dmem (FB m + BitVec.ofNat 64 o) = s.eval EP := fun o s h => by
      have ho : o + 8 ≤ 1024 := by
        simp only [cS, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
        omega
      rw [hW o ho, beq_iff_eq.mp (List.all_eq_true.mp s2_cs (o, s) h)]
    have hcc : CallFrame m (FB m) (cws m) st'.data := by
      refine ⟨fun p hp => ?_, hm'.df.trans hm1.df, hk1.trans (hm'.kept hwfP)⟩
      simp only [cws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hcs 144 (.reg .r8) (by simp [cS])).trans hr8
      · exact (hcs 152 (.reg .rcx) (by simp [cS])).trans (hkr .rcx (by simp))
      · refine (hcs 160 (.bin .add .W64 (.lit 8) (.reg .r8)) (by simp [cS])).trans ?_
        show BinOp.apply .add .W64 (BitVec.ofNat 64 8) ((Sym.reg .r8).eval EP) = _
        rw [hr8]
      · exact (hcs 168 (.load 1 16 8) (by simp [cS])).trans (hsw 16 (by decide))
      · refine (hcs 176 (.bin .sub .W64 (.load 1 40 8) (.reg .r8)) (by simp [cS])).trans ?_
        show BinOp.apply .sub .W64 ((Sym.load 1 40 8).eval EP) ((Sym.reg .r8).eval EP) = _
        rw [hsw 40 (by decide), hr8]
      · exact (hcs 184 (.reg .rdx) (by simp [cS])).trans (hkr .rdx (by simp))
      · exact (hcs 208 (.ptr 1 0) (by simp [cS])).trans (ptr0 rfl)
      · exact (hcs 216 (.ptr 2 0) (by simp [cS])).trans (ptr0 rfl)
      · exact (hcs 232 (.load 1 8 8) (by simp [cS])).trans (hsw 8 (by decide))
    refine ⟨hpc', by omega, by omega, (hm'.regs .rsp _ s2_sp).trans (eval_ptr rfl 128),
      (hm'.regs .rbx _ s2_bx).trans (eval_ptr rfl 192), (hm'.regs .r13 _ s2_13).trans rfl,
      (hm'.regs .r14 _ s2_14).trans ((hsw 16 (by decide)).trans (toN _)), fun r hr => ?_,
      ⟨hBw.rbp, hBw.cf, hcc, hBw.fr⟩⟩
    rw [hm'.vregs _ _ (beq_iff_eq.mp (List.all_eq_true.mp s2_acc r (List.mem_range.mpr hr)))]
    rfl

end

end X86.Pilot.LeavesEntry
