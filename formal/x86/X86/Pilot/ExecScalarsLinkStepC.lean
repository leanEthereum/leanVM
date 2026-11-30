module

public import X86.Pilot.ExecScalarsLinkStepB

/-!
# `cpu::execute::execute_scalars`: a new chain or an old one

`lc`: `wC` from `LC` (950): an old chain (963, `LE`), a new one with room (958, `LD`) or full, `grow_one` on the
chains (`GrowPSpec`), back at 958 (`LD`).
-/

namespace X86.Pilot.ExecScalarsLink

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsDerefM X86.Pilot.ExecScalarsHeadStep
open X86.Code.F.Execute_execute_scalars

@[expose] public section

variable [AllocModel] [XHost] {S : Sem} (GR : GRep S)

omit [XHost] in
/-- A vector's length and capacity words at frame offset `o`. -/
theorem vec_words {m : MachineData} {st : MachineState} (bd : Body GR m st) {o : Nat} (ho : o + 24 ≤ 1744)
    {vars : Nat → BitVec 64} {ret : BitVec 64} :
    (Env.ofMachine st.data [(F8 m, 1752)] vars ret).load 0 (8 + o + 16) 8 =
      BitVec.ofNat 64 (lenAt st.data.dmem (at' (Fr m) o)) ∧
    (Env.ofMachine st.data [(F8 m, 1752)] vars ret).load 0 (8 + o) 8 =
      BitVec.ofNat 64 (capAt st.data.dmem (at' (Fr m) o)) := by
  have hs := bd.stk
  have hF8 := f8_map hs bd
  refine ⟨?_, ?_⟩
  · rw [load_eq (r := 0) rfl hF8.1 (by omega), show 8 + o + 16 = 8 + (o + 16) by omega, f8_at hs (o + 16)]
    unfold lenAt
    rw [← at_add]
    exact (BitVec.ofNat_toNat _ _).trans (BitVec.setWidth_eq _) |>.symm
  · rw [load_eq (r := 0) rfl hF8.1 (by omega), f8_at hs o]
    unfold capAt
    exact (BitVec.ofNat_toNat _ _).trans (BitVec.setWidth_eq _) |>.symm

omit [AllocModel] [XHost] in
theorem eq64 {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a = b) := by
  simp only [CmpOp.apply, low_W64]
  by_cases h : a = b
  · simp [h]
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro he
    have := congrArg BitVec.toNat he
    simp only [BitVec.toNat_ofNat] at this
    omega

theorem lc {k : Nat} (hp : Placed code k) (hgrow : GrowPSpec) {m : MachineData} {s : StW S.G} {st : MachineState}
    {a1 a2 a3 : Nat} {mw0 : MemW} {g : S.G} {j : Nat} (hX : LC GR k m s a1 a2 a3 mw0 g j st) {Q : MachineState → Prop}
    (hD : ∀ st', LD GR k m s a1 a2 a3 mw0 g j st' → Eventually stepX Q st')
    (hE : ∀ st', LE GR k m s a1 a2 a3 mw0 g j st' → Eventually stepX Q st') :
    Eventually stepX Q st := by
  have kk := hX.lk
  have bd := kk.bd
  have hs := bd.stk
  have hF8 := f8_map hs bd
  have hok := hX.tg.ok
  have hn1 := ok_nch hok
  have hi := ok_i hok
  have hiA : tI mw0 a2 a3 j = lkI (tm mw0 a2 a3 j) (tx a2 a3 j) := lkI_A _ _
  have hBn : (tB mw0 a2 a3 j).nch = (tm mw0 a2 a3 j).nch := lkA_nch _ _
  let E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (k + 958)).toBitVec
  have hwf : E.WF := by env_with [hF8] []
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hm : Match E ExecScalarsXor.SF st.data := by
    match_with using [ExecScalarsXor.SF] [hrsp8] []
  have hrax : st.data.regs.get64 .rax = BitVec.ofNat 64 (tI mw0 a2 a3 j) := by
    apply BitVec.eq_of_toNat_eq
    rw [show (st.data.regs.get64 .rax).toNat = tI mw0 a2 a3 j from hX.rax]
    show _ = _ % 2 ^ 64
    exact (Nat.mod_eq_of_lt (by omega)).symm
  have h13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (tm mw0 a2 a3 j).nch := hX.r13
  have ec1 : (SBool.not (.cmp .eq .W32 (.reg .rax) (.reg .r13))).eval E =
      !decide (tI mw0 a2 a3 j = (tm mw0 a2 a3 j).nch) := by
    show (!CmpOp.apply .eq .W32 (st.data.regs.get64 .rax) (st.data.regs.get64 .r13)) = _
    rw [hrax, h13, eq32 (by omega) (by omega)]
  have hdec : memOf st.data.dmem (at' (Fr m) 272) = tB mw0 a2 a3 j := kk.dec.1
  have hlen : lenAt st.data.dmem (at' (Fr m) 328) = (tm mw0 a2 a3 j).nch := by
    rw [← hBn, ← hdec, show at' (Fr m) 328 = at' (at' (Fr m) 272) 56 from (at_add (Fr m) 272 56).symm]; rfl
  have hvc := hX.lk.bd.rep.chains
  have hle : lenAt st.data.dmem (at' (Fr m) 328) ≤ capAt st.data.dmem (at' (Fr m) 328) := hvc.le
  have hcap := hvc.capOk
  obtain ⟨wl, wc⟩ := vec_words GR bd (o := 328) (by decide) (vars := fun _ => 0)
    (ret := (Host.addrOf (k + 958)).toBitVec)
  have ec2 : (SBool.not (.cmp .eq .W64 (.load 0 352 8) (.load 0 336 8))).eval E =
      !decide (lenAt st.data.dmem (at' (Fr m) 328) = capAt st.data.dmem (at' (Fr m) 328)) := by
    show (!CmpOp.apply .eq .W64 (E.load 0 (8 + 328 + 16) 8) (E.load 0 (8 + 328) 8)) = _
    rw [wl, wc, eq64 (by omega) (by omega)]
  have hrbp : UnOp.apply .trunc .W32 (st.data.regs.get64 .rax) = BitVec.ofNat 64 (tI mw0 a2 a3 j) := by
    rw [hrax, trunc_ofNat (by omega)]
  have hB : tC mw0 a2 a3 j = tB mw0 a2 a3 j ∨ tI mw0 a2 a3 j = (tm mw0 a2 a3 j).nch := by
    by_cases h : tI mw0 a2 a3 j = (tm mw0 a2 a3 j).nch
    · exact .inr h
    · refine .inl ?_
      show lkC _ _ = _
      unfold lkC
      rw [hBn]
      simp only [h, ↓reduceIte]
  have h12 : ∀ {d : MachineData}, d.regs.get64 .r12 = E.load 0 352 8 →
      d.regs.get64 .r12 = BitVec.ofNat 64 (tm mw0 a2 a3 j).nch := fun h => by
    rw [h, show (352 : Nat) = 8 + 328 + 16 from rfl, wl, hlen]
  ok_split wC_f with g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17 g18
  walk_open hp wC hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- an old chain
    have h : (SBool.not (.cmp .eq .W32 (.reg .rax) (.reg .r13))).eval E = true := hc1.1
    rw [ec1] at h
    have hne : tI mw0 a2 a3 j ≠ (tm mw0 a2 a3 j).nch := by simpa using h
    have hf1 := frR hm1 hwf (lim := []) (by rw [writesWithin, g3]; rfl) (r := 0) rfl (by decide)
    have hall : ∀ q, st1.data.dmem.get? q = st.data.dmem.get? q := fun q => hf1 q fun ⟨_, hp', _⟩ => by
      simp at hp'
    have hrsp1 : rspOf st1.data = rspOf st.data :=
      ((reg_of hm1 g1).trans ((eval_ptr rfl 8).trans (f8_add hs))).trans bd.rsp.symm
    have hkp : ∀ q ∈ [Reg64.rbx, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => keeps_reg hm1 g5 hq
    have hC : tC mw0 a2 a3 j = tB mw0 a2 a3 j := hB.resolve_right hne
    refine hE st1 ⟨hpc1, ?_, ?_, ?_, ?_, hX.tg⟩
    · rw [hC]
      exact lk_idle kk hall (hm1.kept hwf) hm1.df hrsp1 (by rw [reg, reg, hkp .r14 (by simp)])
    · rw [reg, hkp .rbx (by simp)]; exact hX.rbx
    · rw [reg, hkp .r15 (by simp)]; exact hX.r15
    · rw [reg, reg_of hm1 g4]; exact hrbp
  · -- a new chain with room
    have h1 : (SBool.not (.cmp .eq .W32 (.reg .rax) (.reg .r13))).eval E = false := hc1.2.1
    rw [ec1] at h1
    have heq : tI mw0 a2 a3 j = (tm mw0 a2 a3 j).nch := by simpa using h1
    have h2 : (SBool.not (.cmp .eq .W64 (.load 0 352 8) (.load 0 336 8))).eval E = true := hc1.1
    rw [ec2] at h2
    have hne : lenAt st.data.dmem (at' (Fr m) 328) ≠ capAt st.data.dmem (at' (Fr m) 328) := by simpa using h2
    have hf1 := frR hm1 hwf (lim := []) (by rw [writesWithin, g8]; rfl) (r := 0) rfl (by decide)
    have hall : ∀ q, st1.data.dmem.get? q = st.data.dmem.get? q := fun q => hf1 q fun ⟨_, hp', _⟩ => by
      simp at hp'
    have hrsp1 : rspOf st1.data = rspOf st.data :=
      ((reg_of hm1 g6).trans ((eval_ptr rfl 8).trans (f8_add hs))).trans bd.rsp.symm
    have hkp : ∀ q ∈ [Reg64.rbx, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => keeps_reg hm1 g11 hq
    refine hD st1 ⟨hpc1, lk_idle kk hall (hm1.kept hwf) hm1.df hrsp1 (by rw [reg, reg, hkp .r14 (by simp)]), ?_,
      ?_, ?_, h12 (reg_of hm1 g10), heq, ?_, hX.tg⟩
    · rw [reg, hkp .rbx (by simp)]; exact hX.rbx
    · rw [reg, hkp .r15 (by simp)]; exact hX.r15
    · rw [reg, reg_of hm1 g9]; exact hrbp
    · unfold lenAt capAt
      rw [word_congr fun i _ => hall _, word_congr fun i _ => hall _]
      exact Nat.lt_of_le_of_ne hle hne
  · -- a new chain, full: `grow_one`
    have h1 : (SBool.not (.cmp .eq .W32 (.reg .rax) (.reg .r13))).eval E = false := hc1.2.1
    rw [ec1] at h1
    have heq : tI mw0 a2 a3 j = (tm mw0 a2 a3 j).nch := by simpa using h1
    have h2 : (SBool.not (.cmp .eq .W64 (.load 0 352 8) (.load 0 336 8))).eval E = false := hc1.1
    rw [ec2] at h2
    have hfull : lenAt st.data.dmem (at' (Fr m) 328) = capAt st.data.dmem (at' (Fr m) 328) := by simpa using h2
    have hf1 := frR hm1 hwf g14 (r := 0) rfl (by decide)
    have hrsp1 : rspOf st1.data = F8 m := (reg_of hm1 g12).trans (ptr0 rfl)
    have hkp : ∀ q ∈ [Reg64.rbx, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => keeps_reg hm1 g18 hq
    have e56 : at' (Fr m) 328 = at' (at' (Fr m) 272) 56 := (at_add (Fr m) 272 56).symm
    have hdi : st1.data.regs.get64 .rdi = at' (at' (Fr m) 272) 56 :=
      (reg_of hm1 g15).trans ((eval_ptr rfl 336).trans ((f8_at hs 328).trans e56))
    have hA : Agree st.data.dmem st1.data.dmem (at' (Fr m) 328) 24 := walk_agree hs hf1 (by decide) (by decide)
    have hl1 : lenAt st1.data.dmem (at' (Fr m) 328) = lenAt st.data.dmem (at' (Fr m) 328) := by
      have := len_eq hA (o := 0) (by decide)
      rwa [at0] at this
    have hc1' : capAt st1.data.dmem (at' (Fr m) 328) = capAt st.data.dmem (at' (Fr m) 328) := by
      unfold capAt; rw [hA.wd (by decide)]
    refine lk_call kk hgrow hf1 (hm1.kept hwf) hm1.df hrsp1 hpc1 (hkp .r14 (by simp))
      (fun hMC _ => ⟨_, 56, .inl rfl, hdi, hMC, by rw [← e56, hl1, hc1', hfull], by
        rw [← e56, hc1', ← hfull, hlen]; omega⟩)
      (R := fun mw' m' => mw' = tB mw0 a2 a3 j ∧ lenAt m'.dmem (at' (Fr m) 328) < capAt m'.dmem (at' (Fr m) 328))
      (fun m' hd hq => ?_) fun st2 mw' hpc2 kk2 hR hcs => ?_
    · obtain ⟨he, hroom, hrg⟩ := hq _ 56 (.inl rfl) hdi (memCallAt_of hs (keep_scr (st' := frSt st st1.data) bd
        kk.dec (hf1.mono fun q hq => scr_of8 hs (by decide) hq) (hm1.kept hwf) hm1.df rfl).1 rfl rfl hrsp1)
      rw [← e56] at hroom
      exact ⟨_, he, hrg, hd, hroom⟩
    obtain ⟨rfl, hroom⟩ := hR
    refine hD st2 ⟨hpc2, kk2, ?_, ?_, ?_, h12 (by rw [hcs .r12 rfl]; exact reg_of hm1 g17), heq, hroom, hX.tg⟩
    · rw [reg, hcs .rbx rfl, hkp .rbx (by simp)]; exact hX.rbx
    · rw [reg, hcs .r15 rfl, hkp .r15 (by simp)]; exact hX.r15
    · rw [reg, hcs .rbp rfl, reg_of hm1 g16]; exact hrbp

end

end X86.Pilot.ExecScalarsLink
