module

public import X86.Pilot.EqTabMalloc

/-!
# `multilinear::eq_table`: from the recursive call's return through `malloc`
-/

namespace X86.Pilot.EqTab

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.EqTabWalks X86.Code.F.Multilinear_eq_table
open X86.Pilot.EqTableSerial (El eqT TblAt outOf rP nOf rV lenOf szOf shlB ofNatTo)

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **`malloc(16 << n)`**: from the recursive call's return, `low`'s header written, the output's fresh block. -/
theorem mallocStep {D k : Nat} (hp : Placed code k)
    (hmal : Spec (Labels.label "malloc") MallocPre (NonNull MallocPost)) {m : MachineData} (hpre : Pre D m)
    (h16 : 15 < nOf m) {q h : BitVec 64} (st : MachineState) (hA : At85 D k m q h st) :
    Eventually (stepX) (fun st' => ∃ o, At102 D k m q h o st') st := by
  obtain ⟨hBN, hBm, hBn, hBG, -⟩ := frame hpre
  have hM := hA.mid
  have hn58 := hpre.n58
  let E := Env.ofMachine st.data [(B m, 120)] (fun _ => 0) (Host.addrOf (k + 102)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hBm.of_kept hM.cf.kept, hBn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SR st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have hrbx : E.regs .rbx = reg m .rdx := hA.rbx
  refine walk_then hp wR hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_, trivial⟩
  · ok_split wR_ok with r1 r2 r3 r4 r5 r6 r7 r8 r9 r10
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B m) 32) := by
      have h := hm1.sameOutside_range hwf r5 (r := 0) (sz := 120) (lo := 0) (hi := 32) rfl (hBn.mono (by omega))
        (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hk1 := hm1.kept hwf
    have hlv1 : ∀ p, live st1.data.dmem p = live st.data.dmem p := live_eq hf1 fun j hj h =>
      not_inRange_of_apart (hBG.symm.mono (Nat.le_refl _) (by decide)) base_nw (hBn.mono (by decide)) hj h
    have kr : ∀ r ∈ [Reg64.rbp, .r12, .r13, .r14, .r15], reg st1.data r = reg st.data r := fun r hr =>
      hm1.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp r10 r hr))
    have hcs1 : ∀ r ∈ [Reg64.rbp, .r13], reg st1.data r = reg st.data r := by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact kr _ (by simp)
      · exact kr _ (by simp)
    have hM1 : Mid D m q h st1.data :=
      hM.keep hpre (hf1.mono fun a ha => .inr (.inl (Nat.lt_of_lt_of_le ha (by decide))))
      hk1 hm1.df (fun p _ => hlv1 p) hcs1
    have hW1 : ∀ o, o + 8 ≤ 120 → word st1.data.dmem (B m + BitVec.ofNat 64 o) =
        (loadSym wR.S0.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 120) (by rw [r6]; rfl) rfl ho
    have hsp1 : rspOf st1.data = B m := (hm1.regs .rsp _ r7).trans (ptr0 rfl)
    have hrb : reg st1.data .rbx = reg m .rdx := by
      refine (hm1.regs .rbx _ r9).trans ?_
      show BinOp.apply .and .W32 (E.regs .rbx) (BitVec.ofNat 64 63) = _
      rw [hrbx]
      exact kR_val _ hn58
    have hrdi : (reg st1.data .rdi).toNat = szOf m := by
      rw [show reg st1.data .rdi = BinOp.apply .shl .W64 (BitVec.ofNat 64 16)
        (BinOp.apply .and .W32 (E.regs .rbx) (BitVec.ofNat 64 63)) from hm1.regs .rdi _ r8, hrbx, kR_val _ hn58,
        ofNatTo (reg m .rdx), shlB _ (by unfold nOf at hn58; omega)]
      have := EqTableSerial.pow_lt hn58
      unfold szOf lenOf
      unfold nOf at this ⊢
      simp only [BitVec.toNat_ofNat]
      omega
    refine call_leaf (env := E) (k := k) (i := 102) hpc1 hmal
      (baseAt hpre h16 hsp1 (hM.cf.kept.trans hk1) (hm1.df.trans hM.cf.df))
      fun st2 hpc2 hsp2 hq => .done _ ⟨reg st2.data .rax, ?_⟩
    obtain ⟨⟨-, hok, hsv⟩, h0⟩ := hq
    obtain ⟨hF, hal, hadd, hfr⟩ := hok h0
    rw [hrdi] at hF hadd hfr
    have hsz0 : 0 < szOf m := by unfold szOf lenOf; have := Nat.two_pow_pos (nOf m); omega
    have hX := allocCx hpre h16 hsp1 hM1 (fun a ha => fresh_none hF ha)
    have hfr2 : SameOutside st1.data.dmem st2.data.dmem (Cx D m q h) := hfr.mono hX
    have hM2 : Mid D m q h st2.data := hM1.keep hpre (hfr2.mono fun a ha => .inl ha) hsv.2.1 hsv.2.2
      (fun p hp => hadd.2 p fun he => by
        have := hF.2.1 0 (by unfold szOf lenOf; have := Nat.two_pow_pos (nOf m); omega)
        rw [BitVec.add_zero, ← he] at this
        rw [this] at hp
        exact absurd hp (by decide))
      fun r hr => hsv.1 r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> rfl)
    refine ⟨hpc2, by rw [hsp2, hsp1], rfl, (hsv.1 .rbx rfl).trans hrb, (hsv.1 .r12 rfl).trans ((kr .r12 (by simp)).trans
      hA.r12), (hsv.1 .r14 rfl).trans ((kr .r14 (by simp)).trans hA.r14),
      (hsv.1 .r15 rfl).trans ((kr .r15 (by simp)).trans hA.r15), hM2, ?_, ?_, ?_, h0,
      ⟨hF.1, fun i hi => none_of_kept (hM.cf.kept.trans hk1) (hF.2.1 i hi), hF.2.2.1, hF.2.2.2⟩, hadd.1,
      AllocZeroed.fresh_apart hF hsz0 hM1.qF.2.2.1 (by decide) hM1.qF.1,
      AllocZeroed.fresh_apart hF hsz0 hM1.hF.2.2.1 (by have := Nat.two_pow_pos (nOf m - 10); omega) hM1.hF.1, hal⟩
    · rw [frameW hpre hfr2 (o := 8) (by decide) (by decide), hW1 8 (by decide), r1]
      rfl
    · rw [frameW hpre hfr2 (o := 16) (by decide) (by decide), hW1 16 (by decide), r2]
      exact (kr .r12 (by simp)).symm.trans ((kr .r12 (by simp)).trans hA.r12)
    · rw [frameW hpre hfr2 (o := 24) (by decide) (by decide), hW1 24 (by decide), r3]
      rfl
  · have h : okR.eval E = false := hc.1
    rw [okR_true (by rw [hrbx]; exact hn58)] at h
    exact absurd h (by decide)

end

end

end X86.Pilot.EqTab
