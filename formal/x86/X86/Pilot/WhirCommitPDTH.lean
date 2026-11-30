module

public import X86.Pilot.WhirCommitPDTKit9
public import X86.Pilot.WhirCommitPDTE
public meta import X86.Code.F.Whir_commit_words
public meta import X86.Sym

/-!
# `commit_words`: the next run or the slabs' `free`

`tH`: from `Q718 b sb u`, `z718`: run `u + 1` (`N678 b sb (u + 1)`), or, the runs done, `free` of the slabs' block
(`tq_free`, to `V730 b`); the slabs' capacity zero refuted.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Whir_commit_words X86.Pilot.WhirCommitPDTWalks

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **The next run or the slabs' `free`**: `z718`. -/
theorem tH {SX k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    (hSX : 296 ≤ SX) (hS : stack + 304 ≤ SX) {m : MachineData} (hpre : Pre SX m) {p q : BitVec 64} {b : Nat}
    {sb : BitVec 64} {u : Nat} {st : MachineState} (hQ : Q718 SX k m p q b sb u st) :
    Eventually stepX (fun st' => N678 SX k m p q b sb (u + 1) st' ∨ V730 SX k m p q b st') st := by
  have g := geo hpre (by omega)
  have hn := hQ.ln
  have hl := hn.lb
  have hb := hl.tb
  have hsk := hn.sk
  have hk := hb.fx.cf.kept
  obtain ⟨hBm, hBn⟩ := frame_ok hpre (by omega) hk
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hz0 : (B0 m).toNat % 2 ^ 4 = 0 := by omega_only [g.hB, g.sp, hpre.al]
  have hrsp : rspOf st.data = B0 m + BitVec.ofNat 64 16 := hl.rsp.trans (G_B0 m)
  have tn := tnum hpre hb.sl
  have hg7 := tn.g7
  have hpg : 2 ^ (argsOf m).tg ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) hg7
  have hu := hQ.lt
  have hnrs := tn.nrS
  obtain ⟨hsl57, -, -⟩ := slab_lt hpre hb.sl
  have hlenE := tn.lenE hl.lt
  have hlen1 : (b * (argsOf m).nr + u + 1) * 2 ^ (argsOf m).tg ≤ (argsOf m).rc := by
    refine Nat.le_trans (Nat.mul_le_mul_right _ ?_) hlenE
    rw [Nat.add_mul, Nat.one_mul]; omega
  let E := Env.ofMachine st.data [(B0 m, 1168)] (fun _ => 0) (Host.addrOf (k + 730)).toBitVec
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩] [hBn']
  have hm : Match E U0 st.data := by match_with using [U0] [hrsp] [hz0]
  have l120 : E.load 0 120 8 = BitVec.ofNat 64 u := by
    rw [load_eq rfl hBm (by omega), show (120 : Nat) = 104 + 16 from rfl, ← fwB]; exact hQ.w104
  have l88 : E.load 0 88 8 = BitVec.ofNat 64 (argsOf m).nr := tbl_load rfl hBm hb.tt (by simp [tT, tT0]) (by omega)
  have l80 : E.load 0 80 8 = BitVec.ofNat 64 (2 ^ (argsOf m).tg) := tbl_load rfl hBm hn.tn (by simp [tN]) (by omega)
  have l240 : E.load 0 240 8 = BitVec.ofNat 64 (2 ^ (argsOf m).tg) := tbl_load rfl hBm hn.tn (by simp [tN]) (by omega)
  have hcnd : (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.load 0 120 8) (.lit 1)) (.load 0 88 8))).eval E =
      decide (u + 1 ≠ (argsOf m).nr) := by
    simp only [SBool.eval, Sym.eval, l120, l88, CmpOp.apply, BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_add]
    by_cases h : u + 1 = (argsOf m).nr
    · simp [h]
    · have : BitVec.ofNat 64 (u + 1) ≠ BitVec.ofNat 64 (argsOf m).nr := fun e => by
        have := congrArg BitVec.toNat e
        rw [tnl (by omega), tnl (by omega)] at this
        exact h this
      simp [this, h]
  have hz : (SBool.cmp .eq .W64 (.load 0 240 8) (.lit 0)).eval E = false := by
    simp only [SBool.eval, Sym.eval, l240, CmpOp.apply, low_W64, beq_eq_false_iff_ne, ne_eq]
    intro h
    have := congrArg BitVec.toNat h
    rw [tnl (by omega), tnl (by decide)] at this
    have := Nat.two_pow_pos (argsOf m).tg
    omega
  ok_split z718_ok with cs0 k0 rcx0 rsi0 rsp0 mem0 rg0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 c1 c2 c3 c4 c5
    c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 k3 rbx3 rcx3 rsi3 rdi3 rsp3 ret3 ww3 rg3
  wc_open hp z718 hwf hQ.pc hm [] as st1 hm1 hc1 hpc1
  · -- run `u + 1`
    have h : (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.load 0 120 8) (.lit 1)) (.load 0 88 8))).eval E = true :=
      hc1.1
    rw [hcnd] at h
    have hu1 : u + 1 < (argsOf m).nr := by have := of_decide_eq_true h; omega
    obtain ⟨hn1, hf1⟩ := LN.walk hpre (by omega) hn hm1 hwf z718_ww0 rfl rfl rfl (by decide)
      ((reg_of hm1 rsp0).trans ((eval_ptr (sz := 1168) rfl 16).trans (G_B0 m).symm)) hlen1
    have hcs : ∀ r, calleeSaved r = true → st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr =>
      reg_cs hm1 cs0 hr
    have hkp : ∀ r, r ∈ [Reg64.rax, .rdx, .rdi, .r8, .r9, .r10, .r11] →
        st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr => reg_all hm1 k0 hr
    have hsn := hsk.bk.nw
    refine .done _ (.inl ⟨hpc1, hn1, hu1, hQ.sl.keep (Nat.le_refl _) hsn hf1 fun x ⟨r, hr, _⟩ => absurd hr
      List.not_mem_nil, ?_, ?_, ?_, ?_, ?_, ?_⟩)
    · rw [hkp .rax (by simp)]; exact hQ.rax
    · rw [reg_of hm1 rcx0]; exact l80
    · rw [hcs .rbx rfl]; exact hQ.rbx
    · rw [reg_of hm1 rsi0]
      show BinOp.apply .add .W64 (E.load 0 120 8) (BitVec.ofNat 64 1) = _
      rw [l120]; simp only [BinOp.apply, low_W64, ext_W64]; rw [← BitVec.ofNat_add]
    · rw [hkp .r8 (by simp)]; exact hQ.r8
    · rw [hcs .r14 rfl]; exact hQ.r14
  · exfalso
    have h : (SBool.cmp .eq .W64 (.load 0 240 8) (.lit 0)).eval E = true := hc1.2.1
    rw [hz] at h; exact absurd h (by decide)
  · exfalso
    have h : (SBool.cmp .eq .W64 (.load 0 240 8) (.lit 0)).eval E = true := hc1.2.1
    rw [hz] at h; exact absurd h (by decide)
  · -- the slabs' `free`
    have h : (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.load 0 120 8) (.lit 1)) (.load 0 88 8))).eval E = false :=
      hc1.2.1
    rw [hcnd] at h
    have hu1 : u + 1 = (argsOf m).nr := by have := of_decide_eq_false h; omega
    have hL : (b * (argsOf m).nr + u + 1) * 2 ^ (argsOf m).tg = (b + 1) * (argsOf m).nr * 2 ^ (argsOf m).tg := by
      rw [Nat.add_assoc, hu1, Nat.add_mul b 1, Nat.one_mul]
    obtain ⟨hb1, hf1⟩ := TB.walk hpre (by omega) hb hm1 hwf ww3 rfl rfl rfl (by decide)
    have hk1 := hm1.kept hwf
    have hlv1 : ∀ x, live st1.data.dmem x = live st.data.dmem x := live_lim hpre (by omega) (l := tqW) (by decide) hf1
    have hsn := hsk.bk.nw
    have hsb1 : Blk m.dmem st1.data.dmem sb (24 * 2 ^ (argsOf m).tg) := by
      have hm0 := hsk.bk.map 0 (by have := Nat.two_pow_pos (argsOf m).tg; omega)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hm0
      exact hsk.bk.keep hk1 (hlv1 _)
    have hkp : ∀ r, r ∈ [Reg64.rax, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] →
        st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr => reg_all hm1 k3 hr
    have e0 : ∀ o, o ∈ tq0W → fw m st1.data.dmem o = fw m st.data.dmem o := fun o ho =>
      tq_fw hpre (by omega) (l := tq0W) (by decide) hf1 (fun x hx => (notTQ_lim hpre (by omega) hb.mf (by decide)
        hx).2) (.inl ho)
    refine tq_free hpre hSX hS hfree hb1.toTQ0 hpc1 ((reg_of hm1 rsp3).trans (eval_ptr (sz := 1168) rfl 8)) hsb1
      (by have := Nat.two_pow_pos (argsOf m).tg; omega) (by rw [reg_of hm1 rdi3]; exact hQ.rax)
      fun st' hpc' hsp' hcf' hf' hk' hlv' hcs hrgF => .done _ (.inr ?_)
    have hfc := hf1.trans hf'
    have nIn : ∀ {b' : BitVec 64} {k' : Nat}, Apart sb (24 * 2 ^ (argsOf m).tg) b' k' → NoWrap b' k' →
        ∀ i < k', ¬InRange sb (24 * 2 ^ (argsOf m).tg) (b' + BitVec.ofNat 64 i) := fun {b' k'} hA hnb i hi => by
      have := Apart.notIn hA hsn hnb (o := 0) (w := k') (Nat.le_refl _) (by omega) hi
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    have hX : ∀ l : List Nat, l.all (fun o => decide (o + 8 ≤ 864)) = true →
        limW l [(0, 8, 16)] = true → ∀ x,
        ((∃ r ∈ ([(0, 8, 16)] : List (Nat × Nat × Nat)), (B0 m).toNat + r.2.1 ≤ x.toNat ∧
          x.toNat < (B0 m).toNat + r.2.2) ∨ (InRange sb (24 * 2 ^ (argsOf m).tg) x ∨ LoW SX m st1.data.dmem x)) →
        Xf SX m x ∧ NotW l m st.data.dmem x ∧ ¬InRange q (16 * (argsOf m).rc) x ∧
          ¬InRange p (32768 * (argsOf m).items) x := by
      intro l hl8 hlw x hx
      rcases hx with hx | hx | hx
      · exact notB_lim hpre (by omega) hb hlw hx
      · exact notB_sb hpre (by omega) hb hsk hl8 hx
      · obtain ⟨h1, h2, h3, h4⟩ := notB_lo hpre (by omega) hb1 hl8 hx
        exact ⟨h1, h2.of_fw (e0 176 (by simp [tq0W])) (e0 112 (by simp [tq0W])) (e0 120 (by simp [tq0W])), h3, h4⟩
    have hkc : ∀ x, ¬InRange sb (24 * 2 ^ (argsOf m).tg) x → (st.data.dmem.get? x).isSome →
        (st'.data.dmem.get? x).isSome := fun x hx hm' => hk' x hx (hk1 x hm')
    have hlc : ∀ x, ¬InRange sb (24 * 2 ^ (argsOf m).tg) x → (st.data.dmem.get? x).isSome →
        live st'.data.dmem x = live st.data.dmem x := fun x hx hm' => (hlv' x hx (hk1 x hm')).trans (hlv1 x)
    have hRm : ∀ x, InRange sb (24 * 2 ^ (argsOf m).tg) x → m.dmem.get? x = none := fun x hi => by
      have hnw := hsn
      unfold NoWrap at hnw
      rw [inRange_iff hnw] at hi
      have := hsk.bk.fresh (x.toNat - sb.toNat) (by omega)
      rwa [show sb + BitVec.ofNat 64 (x.toNat - sb.toNat) = x by
        apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega] at this
    have hlb : LB SX m p q b ((b + 1) * (argsOf m).nr * 2 ^ (argsOf m).tg) st'.data := by
      rw [← hL]
      exact hl.keepR hpre (by omega) hcf' hfc hkc hlc hRm (nIn hsk.sp hb.cb.db.nw) (nIn hsk.sq hb.qb.nw)
        (nIn hsk.sL hb.mf.lb.nw) (fun h0 => nIn (hsk.sR h0) (hb.mf.rbk h0).nw) hsp' hlen1
        (hX (tqW ++ lbW) (by decide) (by decide)) (hrgF ∘ rgOf hlv1 hk1)
    refine ⟨hpc', hlb, tbl_keep hpre (by omega) (l := lnW) (by decide) (by rfl) hn.tn hfc
      (fun x hx => (hX lnW (by decide) (by decide) x hx).2.1), ?_, ?_⟩
    · rw [hcs .rbx rfl, reg_of hm1 rbx3]; exact hQ.r8
    · rw [hcs .r14 rfl, hkp .r14 (by simp), ← hL]; exact hQ.r14

/-- **`TopH`**: `tH`. -/
theorem topH {SX k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    (hSX : 296 ≤ SX) (hS : stack + 304 ≤ SX) : TopH SX k :=
  fun _ _ _ _ _ _ hpre _ hQ => tH hp hfree hSX hS hpre hQ

end

end

end X86.Pilot.WhirCommit
