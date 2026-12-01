module

public import X86.Pilot.ClaimListsPhase1

/-!
# `statement::claim_lists`'s first `__rust_alloc`

`__rust_alloc(64 n1, 1)` from `wA`'s call leaf (the nonnull contract), then `wB` to the first loop's head.
-/

namespace X86.Pilot.ClaimLists

open X86.Sym X86.Code.F.Statement_claim_lists_04e726e0 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
  X86.Pilot.ClaimListsOk X86.Cfg

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- **The first block**: `__rust_alloc(64 n1, 1)`, then the first loop's head. -/
theorem rCall1 {k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post)) {m : MachineData} (hpre : Pre m)
    {st1 : MachineState} (hm1 : Match (EA k m) wA.S3 st1.data)
    (hpc1 : st1.pc = Labels.label raL ∧ retOf st1.data = Host.addrOf (k + 23)) (hn : n1 m ≠ 0) :
    Eventually (stepX) (fun st => ∃ p, Head1 k m p 0 st) st1 := by
  have hwf := E3_wf hpre (Kept.refl m.dmem) (ret := (Host.addrOf (k + 23)).toBitVec)
  ok_split wA_ok with a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 hdi3 hsi3 hsp3 hbx3 h123 h143 h153 hks3 hpu3 hww3 hrg3
  have g := hpre.geo
  have gg := g.g
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  have gal := g.al
  have hb := hpre.b1
  have hf1 := fr_entry hpre hm1 hww3
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have hsp1 : rspOf st1.data = R 176 m := (reg_of hm1 hsp3).trans ((eval_ptr rfl 8).trans (g8 m))
  have hL : ∀ o, o + 8 ≤ 48 → (Sym.load 2 o 8).eval (EA k m) = word m.dmem (cl m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 2) rfl hpre.cMap ho
  have hdi : (reg st1.data .rdi).toNat = 64 * n1 m := by
    rw [show reg st1.data .rdi = _ from reg_of hm1 hdi3]
    show (BinOp.apply .shl .W64 ((Sym.load 2 16 8).eval (EA k m)) (BitVec.ofNat 64 6)).toNat = _
    rw [hL 16 (by decide)]
    simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 6) = 6 from rfl,
      BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    unfold n1 l1 at hb ⊢
    omega
  have hsi : (reg st1.data .rsi).toNat = 1 := by rw [show reg st1.data .rsi = _ from reg_of hm1 hsi3]; rfl
  have hpre1 := rustAllocPre hpre.stk hsp1 hk1 hm1.df (by unfold RustAlloc.alignOf; rw [hsi]; rfl)
  refine call_leaf (env := EA k m) (k := k) (i := 23) hpc1 hra hpre1 fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨hp0, hF, -, hadd, hfr, hfr1, hsv⟩ := afterRustAlloc hpre.stk hsp1 hk1 hf1 hq
  rw [hdi] at hF hadd hfr hfr1
  have hk2 : Kept m.dmem st2.data.dmem := hk1.trans hsv.2.1
  have kG := hpre.stk.wG
  have b0 := base_nw (self := ‹AllocModel›)
  have wnw := hpre.stk.wNw
  unfold NoWrap at b0 wnw
  unfold Apart at kG
  have hcf2 : CallFrame m (G m) (ws m) st2.data := (cf_entry hpre hm1 hpu3 hrg3).call hsv hfr1 fun pr hpr j hj hx => by
    have ho : 152 ≤ pr.1 ∧ pr.1 ≤ 184 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl | rfl | rfl | rfl <;> simp
    have ha : (G m + BitVec.ofNat 64 pr.1 + BitVec.ofNat 64 j).toNat = (G m).toNat + pr.1 + j := by
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
    rcases hx with hx | hx | hx
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
      exact RustAlloc.not_fresh hF ((stk hpre (Kept.refl m.dmem) (b := G m) (n := 192) (by omega) (by omega)).1
        (pr.1 + j) (by omega)) hx
    · rw [inRange_iff base_nw, ha] at hx; omega
    · rw [inRange_iff (hpre.stk.wNw.mono (by omega)), ha] at hx; omega
  have hsp2' : rspOf st2.data = G m + BitVec.ofNat 64 16 := by
    rw [hsp2, hsp1, ← g8, BitVec.add_assoc]
    rfl
  have hreg : ∀ q, calleeSaved q = true → reg st2.data q = reg st1.data q := fun q hq => hsv.1 q hq
  have hbx2 : reg st2.data .rbx = outOf m := (hreg .rbx rfl).trans ((reg_of hm1 hbx3).trans (ptr0 rfl))
  have h142 : reg st2.data .r14 = cl m := (hreg .r14 rfl).trans ((reg_of hm1 h143).trans (ptr0 rfl))
  have h122 : reg st2.data .r12 = src1 m := (hreg .r12 rfl).trans ((reg_of hm1 h123).trans (hL 8 (by decide)))
  have h152 : reg st2.data .r15 = l1 m := (hreg .r15 rfl).trans ((reg_of hm1 h153).trans (hL 16 (by decide)))
  have hwfB := E3_wf hpre hk2 (ret := 0)
  have hmB : Match (Env.ofMachine st2.data [(G m, 192), (outOf m, 48), (cl m, 48)] (fun _ => 0) 0) SB st2.data := by
    match_auto using [SB] [hsp2', hbx2, h142]
  ok_split wB_ok with hbx hcx hdx hsi' hdi' hsp h8 h12 h14 h15 hax hks h24 h32 hww hrg
  have hl0 : (l1 m).toNat ≠ 0 := hn
  walk_leaves hp wB hwfB hpc2 hmB []
  · exfalso
    have h := (FromElemUsize.zero_test .r15 true hc.1).mp rfl
    rw [show (Env.ofMachine st2.data [(G m, 192), (outOf m, 48), (cl m, 48)] (fun _ => 0) 0).regs .r15 =
      reg st2.data .r15 from rfl, h152] at h
    exact hl0 (by rw [h]; rfl)
  · refine .done _ ⟨reg st2.data .rax, ?_⟩
    have hk3 := hm'.kept hwfB
    have hfB : SameOutside st2.data.dmem st'.data.dmem (fun q => (G m).toNat + 24 ≤ q.toNat ∧
        q.toNat < (G m).toNat + 48) :=
      (frR hm' hwfB hww (r := 0) rfl rfl).mono fun q ⟨pr, hpr, h1, h2⟩ => by
        simp only [List.mem_singleton] at hpr
        subst hpr
        exact ⟨h1, h2⟩
    have hlv : ∀ q, live st'.data.dmem q = live st2.data.dmem q := live_eq hfB fun j hj hx => by
      rw [toNat_add_ofNat _ _ (by omega)] at hx
      omega
    have hW : ∀ o, o + 8 ≤ 192 → word st'.data.dmem (G m + BitVec.ofNat 64 o) =
        (loadSym wB.S1.mem 0 o 8).eval (Env.ofMachine st2.data [(G m, 192), (outOf m, 48), (cl m, 48)]
          (fun _ => 0) 0) := fun o ho => hm'.word hwfB (r := 0) (sz := 192) (by rw [hrg]; rfl) rfl ho
    refine ⟨hpc', by omega, (reg_of hm' hdi').trans rfl, ?_, by ra [h122], by ra [], by ra [], by ra [], by ra [],
      by ra [], by ra [h152], (reg_of hm' hcx).trans rfl, by reg_auto [],
      fun q hq => (reg_all hm' hks hq).trans ((hreg q (by
        simp only [kept2, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> rfl)).trans (reg_all hm1 hks3 hq)),
      X86.Cfg.CallFrame.walk1 (st := st') (r := 0) (sz := 192) hcf2 hm' hwfB hww rfl rfl rfl,
      by rw [hW 24 (by decide), h24]; exact h152,
      by rw [hW 32 (by decide), h32]; rfl, hp0, ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk3, hF.2.2.2⟩,
      ⟨by rw [hlv]; exact hadd.1, fun q hq => (hlv q).trans (hadd.2 q hq), hadd.3⟩, fun t ht => absurd ht (by omega),
      (hfr.trans hfB).mono fun q hq => ?_⟩
    · show st'.data.regs.get64 .r8 = _
      rw [reg_of hm' h8]
      show reg st2.data .r15 = _
      rw [h152]
      apply BitVec.eq_of_toNat_eq
      simp only [n1, Nat.sub_zero, BitVec.toNat_ofNat]
      exact (Nat.mod_eq_of_lt (l1 m).isLt).symm
    · rcases hq with (hq | hq | hq) | hq
      · exact .inl hq
      · exact .inr (.inl hq)
      · exact .inr (.inr ((show InRange (WR 176 m) (stack + 32 + 176) q from hq).mono (by omega)))
      · exact .inr (.inr ((inRange_iff (hpre.stk.wNw.mono (by omega))).mpr ⟨by omega, by omega⟩))
  · exfalso
    have h0 : (!((SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)).eval
      (Env.ofMachine st2.data [(G m, 192), (outOf m, 48), (cl m, 48)] (fun _ => 0) 0))) = false := hc.1
    exact hp0 ((FromElemUsize.zero_test .rax true (by simpa only [Bool.not_eq_false'] using h0)).mp rfl)

end

end

end X86.Pilot.ClaimLists
