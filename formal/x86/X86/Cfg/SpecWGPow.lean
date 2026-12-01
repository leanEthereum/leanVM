module

public import X86.Pilot.GPow
public import X86.Cfg.SpecWWalk

/-!
# Validation: `isa::program::g_pow`, every step's writes confined

`GPow.spec`'s proof with `walk_thenW` and `call_leafW`: each walk's `writesWithin` (decided in `wA_ok`, `wB_ok`) or
its empty writes bound its steps, `clmul_low`'s window (its pushes' slots) lies in `g_pow`'s stack below the return
address.
-/

namespace X86.Pilot.GPow

open X86.Sym X86.Pilot.VecLanes X86.Code.F.Program_g_pow_e150fc98

@[expose] public section

section
variable [XHostV]

theorem stepCW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState) (hH : AtC k m st) :
    Eventually (wstep (InRange (F m) 104)) (Ret m) st := by
  have hmK : Mapped st.data.dmem (F m) 112 := hpre.kMap.of_kept hH.kept
  let E := Env.ofMachine st.data [(F m, 112)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmK, hpre.kNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SC st.data := by
    have h0 : Match E (init [112] [(.rsp, .ptr 0 64)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 64).symm, trivial⟩ trivial trivial trivial
    refine h0.withKnownWords ?_
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨rfl, F m, 112, rfl, hmK.shift (by decide), hH.w64⟩
    · exact ⟨rfl, F m, 112, rfl, hmK.shift (by decide), hH.w72⟩
  have hok := wC_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hax, hsp⟩, hbx⟩, h14⟩, h15⟩, hk3⟩, hmem⟩ := hok
  refine walk_thenW hp wC hwf (by walk_ret) ⟨fun a ha => absurd ha (written_nil hmem), trivial⟩ hH.pc hm
    ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem
  have hL : ∀ o, o + 8 ≤ 112 → (Sym.load 0 o 8).eval E = word st.data.dmem (F m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmK ho
  have hpc'' : st'.pc = Int64.ofBitVec ((Sym.load 0 104 8).eval E) := hpc'
  have hred := red_eq (aOf m) (bOf m)
  simp only at hred
  refine ⟨by rw [hpc'', hL 104 (by decide), hH.w104]; rfl, ?_, ?_, hd ▸ hH.frame, fun r hr => ?_, hd ▸ hH.kept,
    hm'.df.trans hH.df⟩
  · rw [show rspOf st'.data = _ from hm'.regs .rsp _ hsp]
    refine (eval_ptr (env := E) (r := 0) (sz := 112) rfl 112).trans ?_
    rw [← fk m, BitVec.add_assoc, ← BitVec.ofNat_add]
  · rw [hm'.regs .rax _ hax, outT_eval, vT_eval, revS_eval E _ (mC_lane E), show (Sym.reg .rax).eval E = _ from hH.rax,
      show (Sym.reg .rbx).eval E = _ from hH.rbx, rev_clmul, hred]
    simp only [gpowM, hH.hi, ↓reduceIte]
  · have hcases : r = .rbx ∨ r = .r14 ∨ r = .r15 ∨ r ∈ kept3 := by cases r <;> simp_all [calleeSaved, kept3]
    rcases hcases with rfl | rfl | rfl | hmem3
    · rw [hm'.regs .rbx _ hbx, hL 80 (by decide), hH.w80]
    · rw [hm'.regs .r14 _ h14, hL 88 (by decide), hH.w88]
    · rw [hm'.regs .r15 _ h15, hL 96 (by decide), hH.w96]
    · exact (hm'.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk3 r hmem3))).trans (hH.cs r hmem3)

/-- **The reversals and the second product**: the operands reversed, the matrix stored, `clmul_low` of them. -/
theorem stepBW {k : Nat} (hp : Placed code k)
    (hcl : SpecW (Labels.label clL) ClmulLow.Pre (fun d => InRange (ClmulLow.F d) 48) ClmulLow.Post)
    {m : MachineData} (hpre : Pre m) (st : MachineState) (hH : AtB k m st) :
    Eventually (wstep (InRange (F m) 104)) (Ret m) st := by
  have hk := f_nat hpre
  have hal := hpre.al
  have k0 := hpre.kNw
  unfold NoWrap at k0
  have hmK : Mapped st.data.dmem (F m) 112 := hpre.kMap.of_kept hH.kept
  have hmM : BytesAt st.data.dmem mT mBytes := hpre.mAt.of_sameOutside hH.frame fun i hi => by
    have h := hpre.mF.symm.notIn hpre.kNw hpre.mNw (n := 104) (o := 0) (w := 8) (by decide) (by decide)
      (show i < 8 from hi)
    rwa [BitVec.add_zero] at h
  let E := Env.ofMachine st.data [(F m, 112), (mT, 8)] (fun _ => 0) (Host.addrOf (k + 27)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmK, hpre.kNw⟩, ⟨Mapped.of_bytesAt hmM, hpre.mNw⟩, trivial⟩
    (by simp [E, hpre.mF.symm])
  have hm : Match E SB st.data := by
    have h0 : Match E (init [112, 8] [(.rsp, .ptr 0 64)] [(mL, 1)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 64).symm, trivial⟩ ⟨rfl, trivial⟩
        trivial trivial
    refine (h0.withAlign (r := 0) (k := 4) ?_).withKnownTable (r := 1) ?_ m_known
    · rw [Env.base_eq (b := F m) (n := 112) rfl]
      show (F m).toNat % 16 = 0
      omega
    · rw [Env.base_eq (b := mT) (n := 8) rfl]
      exact hmM
  have hok := wB_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hdi, hsi⟩, hbx⟩, hsp⟩, hk3⟩, h64⟩, h72⟩, hww⟩, hr⟩ := hok
  refine walk_thenW hp wB hwf (by walk_ret) ⟨fun a ha => (written_range hww (r := 0) (sz := 112) (lo := 56) (hi := 80)
    rfl (hpre.kNw.mono (by decide)) (by decide) ha).widen (by decide) (hpre.kNw.mono (by decide)) (by decide), trivial⟩
    hH.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (F m + BitVec.ofNat 64 56) (80 - 56)) :=
    hm1.sameOutside_range hwf hww (r := 0) (sz := 112) (lo := 56) (hi := 80) rfl (hpre.kNw.mono (by decide))
      (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hw1 : ∀ o, o + 8 ≤ 112 → word st1.data.dmem (F m + BitVec.ofNat 64 o) = (loadSym wB.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 112) (by rw [hr]; rfl) rfl ho
  have hsp1 : rspOf st1.data = F m + BitVec.ofNat 64 56 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 56)
  have hdi1 : st1.data.regs.get64 .rdi = (aOf m).reverse := (hm1.regs .rdi _ hdi).trans
    ((revS_eval E _ (mB_lane E)).trans (by rw [show (Sym.reg .r14).eval E = _ from hH.r14]))
  have hsi1 : st1.data.regs.get64 .rsi = (bOf m).reverse := (hm1.regs .rsi _ hsi).trans
    ((revS_eval E _ (mB_lane E)).trans (by rw [show (Sym.reg .r15).eval E = _ from hH.r15]))
  have hFc : ClmulLow.F st1.data = F m + BitVec.ofNat 64 8 := by
    unfold ClmulLow.F
    rw [hsp1, fc]
  have hpre1 : ClmulLow.Pre st1.data := by
    refine ⟨?_, ?_⟩
    · rw [hFc]; exact ((hpre.kMap.shift (o := 8) (n' := 56) (by decide)).of_kept (hH.kept.trans hk1))
    · rw [hFc]; exact hpre.kNw.shift (by decide) (by decide)
  refine call_leafW hpc1 hcl hpre1 (fun p (hp : InRange (ClmulLow.F st1.data) 48 p) => by
    rw [hFc] at hp; exact hp.widen (by decide) (hpre.kNw.mono (by decide)) (by decide)) fun st2 hpc2 hsp2 hQ => ?_
  obtain ⟨hax2, hf2, hsv2⟩ := hQ
  rw [hFc] at hf2
  have hst : ∀ o, 56 ≤ o → o + 8 ≤ 112 → word st2.data.dmem (F m + BitVec.ofNat 64 o) =
      word st1.data.dmem (F m + BitVec.ofNat 64 o) := fun o h1 h2 => hf2.word fun i hi => by range_omega
  have hst' : ∀ o, 80 ≤ o → o + 8 ≤ 112 → word st1.data.dmem (F m + BitVec.ofNat 64 o) =
      word st.data.dmem (F m + BitVec.ofNat 64 o) := fun o h1 h2 => hf1.word fun i hi => by range_omega
  refine stepCW hp hpre st2 ⟨hpc2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun r hr => ?_, ?_, ?_, ?_, hH.hi⟩
  · rw [hax2, hdi1, hsi1]
  · exact (hsv2.1 .rbx rfl).trans ((hm1.regs .rbx _ hbx).trans hH.rax)
  · rw [hsp2, hsp1, BitVec.add_assoc, ← BitVec.ofNat_add]
  · rw [hst 64 (by decide) (by decide), hw1 64 (by decide), h64, stS_eval0]
  · rw [hst 72 (by decide) (by decide), hw1 72 (by decide), h72, stS_eval1]
  · rw [hst 80 (by decide) (by decide), hst' 80 (by decide) (by decide), hH.w80]
  · rw [hst 88 (by decide) (by decide), hst' 88 (by decide) (by decide), hH.w88]
  · rw [hst 96 (by decide) (by decide), hst' 96 (by decide) (by decide), hH.w96]
  · rw [hst 104 (by decide) (by decide), hst' 104 (by decide) (by decide), hH.w104]
  · exact (hsv2.1 r (kept3_cs r hr)).trans ((hm1.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk3 r hr))).trans
      (hH.cs r hr))
  · exact hsv2.2.2.trans (hm1.df.trans hH.df)
  · refine (hH.frame.trans (hf1.trans hf2)).mono fun p h => ?_
    rcases h with h | h | h
    · exact h
    · exact h.widen (by decide) (hpre.kNw.mono (by decide)) (by decide)
    · exact h.widen (by decide) (hpre.kNw.mono (by decide)) (by decide)
  · exact hH.kept.trans (hk1.trans hsv2.2.1)

/-- **The confined contract**: `g_pow`, every step, `clmul_low`'s included, writing only its stack below the return
address. -/
theorem specW {k : Nat} (hp : Placed code k)
    (hcl : SpecW (Labels.label clL) ClmulLow.Pre (fun d => InRange (ClmulLow.F d) 48) ClmulLow.Post) :
    SpecW (Host.addrOf k) Pre (fun m => InRange (F m) 104) Post := by
  intro m hpre
  have hk := f_nat hpre
  have k0 := hpre.kNw
  unfold NoWrap at k0
  have hl := (m.regs.get64 .rdi).isLt
  simp only [Width.bits] at hl
  let E := Env.ofMachine m [(F m, 112), (loT, 524288), (hiT, 524288)] (fun _ => 0) (Host.addrOf (k + 15)).toBitVec
  have hwf : E.WF := Env.wf_of
    ⟨⟨hpre.kMap, hpre.kNw⟩, ⟨hpre.lMap, hpre.lNw⟩, ⟨hpre.hMap, hpre.hNw⟩, trivial⟩
    (by simp [E, hpre.lk.symm, hpre.hk.symm, hpre.lh])
  have hm : Match E S0 m :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 104).trans (fk m)).symm, trivial⟩
      ⟨rfl, rfl, trivial⟩
      ⟨by show (loS.eval E).toNat < 65536; rw [lo_toNat]; omega,
        by show (hiS.eval E).toNat < 65536; rw [hi_toNat]; omega, trivial⟩ trivial
  have hok := wA_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcs0, hdi0⟩, hsp0⟩, hm0⟩, hdi1⟩, hsi1⟩, h141⟩, h151⟩, hsp1⟩, hk31⟩,
    hbx1⟩, h14w⟩, h15w⟩, hww1⟩, hr1⟩ := hok
  have hlo : (BinOp.apply .mul .W64 (loS.eval E) (BitVec.ofNat 64 8)).toNat = 8 * (eOf m % 65536) := by
    have h := lo_toNat E
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [h]
    unfold eOf
    show (m.regs.get64 .rdi).toNat % 65536 * 8 % 2 ^ 64 = 8 * ((m.regs.get64 .rdi).toNat % 2 ^ 32 % 65536)
    omega
  have hhi : (BinOp.apply .mul .W64 (hiS.eval E) (BitVec.ofNat 64 8)).toNat = 8 * (eOf m / 65536) := by
    have h := hi_toNat E
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [h]
    unfold eOf
    show (m.regs.get64 .rdi).toNat % 2 ^ 32 / 65536 * 8 % 2 ^ 64 = 8 * ((m.regs.get64 .rdi).toNat % 2 ^ 32 / 65536)
    omega
  have hc0 : ∀ a, Written E wA.S0 a → InRange (F m) 104 a := fun a ha => absurd ha (written_nil hm0)
  have hc1 : ∀ a, Written E wA.S1 a → InRange (F m) 104 a := fun a ha =>
    (written_range hww1 (r := 0) (sz := 112) (lo := 56) (hi := 104) rfl (hpre.kNw.mono (by decide)) (by decide)
      ha).widen (by decide) (hpre.kNw.mono (by decide)) (by decide)
  refine walk_thenW hp wA hwf (by walk_ret) ⟨hc0, hc0, hc1, trivial⟩ rfl hm ⟨fun _ ⟨_, hc, _⟩ => ?_,
    fun st ⟨hm1, hc, hpc⟩ => ?_, fun st1 ⟨hm1, hc, hpc1⟩ => ?_, trivial⟩
  · -- `e >= 2^16` with `e >> 16 = 0`: impossible.
    exfalso
    have h1 : ((SBool.cmp .ult .W32 (.reg .rdi) (.lit 65535)).not.and
      (SBool.cmp .eq .W32 (.reg .rdi) (.lit 65535)).not).eval E = true := hc.1
    have h2 : (SBool.cmp .eq .W32 hiS (.lit 0)).eval E = true := hc.2.1
    rw [ja_eval] at h1
    rw [hz_eval] at h2
    have h1' := of_decide_eq_true h1
    have h2' := of_decide_eq_true h2
    omega
  · -- `e < 2^16`: `G_LOW[e]`.
    have h2 : (SBool.cmp .eq .W32 hiS (.lit 0)).eval E = true := hc.2.1
    rw [hz_eval] at h2
    have h2e : eOf m / 65536 = 0 := of_decide_eq_true h2
    have hd : st.data.dmem = m.dmem := Match.dmem_eq hm1 hwf hm0
    have hdi : st.data.regs.get64 .rdi = m.regs.get64 .rdi := hm1.regs .rdi _ hdi0
    have hsp : rspOf st.data = F m + BitVec.ofNat 64 104 := (hm1.regs .rsp _ hsp0).trans (eval_ptr rfl 104)
    let E1 := Env.ofMachine st.data [(F m, 112), (loT, 524288)] (fun _ => 0) 0
    have hK1 : Mapped st.data.dmem (F m) 112 := by rw [hd]; exact hpre.kMap
    have hL1 : Mapped st.data.dmem loT 524288 := by rw [hd]; exact hpre.lMap
    have hwf1 : E1.WF := Env.wf_of ⟨⟨hK1, hpre.kNw⟩, ⟨hL1, hpre.lNw⟩, trivial⟩
      (by simp [E1, hpre.lk.symm])
    have hm2 : Match E1 S1 st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hsp.trans (eval_ptr rfl 104).symm, trivial⟩ ⟨rfl, trivial⟩
        ⟨by show (eS.eval E1).toNat < 65536; rw [e_toNat]; show (st.data.regs.get64 .rdi).toNat % 2 ^ 32 < 65536
            rw [hdi]; unfold eOf at h2e; omega, trivial⟩ trivial
    have hok := wZ_ok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨hax, hspZ⟩, hcsZ⟩, hmZ⟩ := hok
    refine walk_thenW hp wZ hwf1 (by walk_ret) ⟨fun a ha => absurd ha (written_nil hmZ), trivial⟩ hpc hm2
      ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
    have hd' : st'.data.dmem = m.dmem := (Match.dmem_eq hm' hwf1 hmZ).trans hd
    have hpc'' : st'.pc = Int64.ofBitVec ((Sym.load 0 104 8).eval E1) := hpc'
    refine ⟨?_, ?_, ?_, by rw [hd']; exact fun _ _ => rfl, fun r hr => (hm'.calleeSaved hcsZ r hr).trans
      (hm1.calleeSaved hcs0 r hr), hd' ▸ Kept.refl _, hm'.df.trans hm1.df⟩
    · rw [hpc'', show (Sym.load 0 104 8).eval E1 = E1.load 0 104 8 from rfl,
        load_eq (r := 0) rfl hK1 (by decide), hd, fk]
      rfl
    · rw [show rspOf st'.data = _ from hm'.regs .rsp _ hspZ]
      refine (eval_ptr (env := E1) (r := 0) (sz := 112) rfl 112).trans ?_
      rw [← fk m, BitVec.add_assoc, ← BitVec.ofNat_add]
    · rw [hm'.regs .rax _ hax]
      have he : (BinOp.apply .mul .W64 (eS.eval E1) (BitVec.ofNat 64 8)).toNat = 8 * eOf m := by
        have h := e_toNat E1
        simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat]
        rw [h]
        show (st.data.regs.get64 .rdi).toNat % 2 ^ 32 * 8 % 2 ^ 64 = 8 * eOf m
        rw [hdi]
        unfold eOf
        omega
      show E1.load 1 (0 + (BinOp.apply .mul .W64 (eS.eval E1) (BitVec.ofNat 64 8)).toNat) 8 = _
      rw [he, Nat.zero_add, load_eq (r := 1) rfl hL1 (by omega), hd]
      simp only [gpowM, h2e, ↓reduceIte]
      rfl
  · -- `e >= 2^16`: the first product.
    have h2 : (SBool.cmp .eq .W32 hiS (.lit 0)).eval E = false := hc.1
    rw [hz_eval] at h2
    have hhi0 : eOf m / 65536 ≠ 0 := of_decide_eq_false h2
    have hf1 : SameOutside m.dmem st1.data.dmem (InRange (F m + BitVec.ofNat 64 56) (104 - 56)) :=
      hm1.sameOutside_range hwf hww1 (r := 0) (sz := 112) (lo := 56) (hi := 104) rfl (hpre.kNw.mono (by decide))
        (by decide)
    have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
    have hw1 : ∀ o, o + 8 ≤ 112 →
        word st1.data.dmem (F m + BitVec.ofNat 64 o) = (loadSym wA.S1.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (sz := 112) (by rw [hr1]; rfl) rfl ho
    have hsp1' : rspOf st1.data = F m + BitVec.ofNat 64 56 := (hm1.regs .rsp _ hsp1).trans (eval_ptr rfl 56)
    have hloX : loX.eval E = aOf m := by
      show E.load 1 (0 + (BinOp.apply .mul .W64 (loS.eval E) (BitVec.ofNat 64 8)).toNat) 8 = _
      rw [hlo, Nat.zero_add, load_eq (r := 1) rfl hpre.lMap (by omega)]
      rfl
    have hhiX : hiX.eval E = bOf m := by
      show E.load 2 (0 + (BinOp.apply .mul .W64 (hiS.eval E) (BitVec.ofNat 64 8)).toNat) 8 = _
      rw [hhi, Nat.zero_add, load_eq (r := 2) rfl hpre.hMap (by unfold eOf; omega)]
      rfl
    have hFc : ClmulLow.F st1.data = F m + BitVec.ofNat 64 8 := by
      unfold ClmulLow.F
      rw [hsp1', fc]
    have hpre1 : ClmulLow.Pre st1.data := by
      refine ⟨?_, ?_⟩
      · rw [hFc]; exact (hpre.kMap.shift (o := 8) (n' := 56) (by decide)).of_kept hk1
      · rw [hFc]; exact hpre.kNw.shift (by decide) (by decide)
    refine call_leafW hpc1 hcl hpre1 (fun p (hp : InRange (ClmulLow.F st1.data) 48 p) => by
      rw [hFc] at hp; exact hp.widen (by decide) (hpre.kNw.mono (by decide)) (by decide)) fun st2 hpc2 hsp2 hQ => ?_
    obtain ⟨hax2, hf2, hsv2⟩ := hQ
    rw [hFc] at hf2
    have hst : ∀ o, 56 ≤ o → o + 8 ≤ 112 → word st2.data.dmem (F m + BitVec.ofNat 64 o) =
        word st1.data.dmem (F m + BitVec.ofNat 64 o) := fun o h1 h2 => hf2.word fun i hi => by range_omega
    refine stepBW hp hcl hpre st2 ⟨hpc2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun r hr => ?_, ?_, ?_, ?_, hhi0⟩
    · rw [hax2, hm1.regs .rdi _ hdi1, hm1.regs .rsi _ hsi1, hloX, hhiX]
    · exact (hsv2.1 .r14 rfl).trans ((hm1.regs .r14 _ h141).trans hloX)
    · exact (hsv2.1 .r15 rfl).trans ((hm1.regs .r15 _ h151).trans hhiX)
    · rw [hsp2, hsp1', BitVec.add_assoc, ← BitVec.ofNat_add]
    · rw [hst 80 (by decide) (by decide), hw1 80 (by decide), hbx1]
      rfl
    · rw [hst 88 (by decide) (by decide), hw1 88 (by decide), h14w]
      rfl
    · rw [hst 96 (by decide) (by decide), hw1 96 (by decide), h15w]
      rfl
    · rw [hst 104 (by decide) (by decide), hf1.word fun i hi => by range_omega, fk]
    · exact (hsv2.1 r (kept3_cs r hr)).trans (hm1.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk31 r hr)))
    · exact hsv2.2.2.trans hm1.df
    · refine (hf1.trans hf2).mono fun p h => ?_
      rcases h with h | h
      · exact h.widen (by decide) (hpre.kNw.mono (by decide)) (by decide)
      · exact h.widen (by decide) (hpre.kNw.mono (by decide)) (by decide)
    · exact hk1.trans hsv2.2.1

end

end

end X86.Pilot.GPow
