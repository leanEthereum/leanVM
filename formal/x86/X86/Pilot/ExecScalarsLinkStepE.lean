module

public import X86.Pilot.ExecScalarsLinkStepD

/-!
# `cpu::execute::execute_scalars`: room for the edge

`le`: `wE` from `LE` (963): the edges with room (969, `LF`) or full, `grow_one` on them (`GrowPSpec`), back at 969.
-/

namespace X86.Pilot.ExecScalarsLink

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsDerefM X86.Pilot.ExecScalarsHeadStep
open X86.Code.F.Execute_execute_scalars

@[expose] public section

variable [AllocModel] [XHost] {S : Sem} (GR : GRep S)

theorem le {k : Nat} (hp : Placed code k) (hgrow : GrowPSpec) {m : MachineData} {s : StW S.G} {st : MachineState}
    {a1 a2 a3 : Nat} {mw0 : MemW} {g : S.G} {j : Nat} (hX : LE GR k m s a1 a2 a3 mw0 g j st) :
    Eventually stepX (LF GR k m s a1 a2 a3 mw0 g j) st := by
  have kk := hX.lk
  have bd := kk.bd
  have hs := bd.stk
  have hF8 := f8_map hs bd
  have hok := hX.tg.ok
  have hdec : memOf st.data.dmem (at' (Fr m) 272) = tC mw0 a2 a3 j := kk.dec.1
  have e80 : at' (at' (Fr m) 272) 80 = at' (Fr m) 352 := at_add (Fr m) 272 80
  have hlen : lenAt st.data.dmem (at' (Fr m) 352) = (tC mw0 a2 a3 j).ned := by
    rw [← hdec, ← e80]; rfl
  have hCn : (tC mw0 a2 a3 j).ned = (tm mw0 a2 a3 j).ned := by
    rw [lkC_ned]; show (lkA _ _).ned = _; exact lkA_ned _ _
  have hn1 := ok_ned hok
  rw [← hCn] at hn1
  let E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (k + 969)).toBitVec
  have hwf : E.WF := by env_with [hF8] []
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hm : Match E ExecScalarsXor.SF st.data := by
    match_with using [ExecScalarsXor.SF] [hrsp8] []
  have hvc := bd.rep.edges
  have hle : lenAt st.data.dmem (at' (Fr m) 352) ≤ capAt st.data.dmem (at' (Fr m) 352) := hvc.le
  have hcap := hvc.capOk
  obtain ⟨wl, wc⟩ := vec_words GR bd (o := 352) (by decide) (vars := fun _ => 0)
    (ret := (Host.addrOf (k + 969)).toBitVec)
  have ec : (SBool.not (.cmp .eq .W64 (.load 0 376 8) (.load 0 360 8))).eval E =
      !decide (lenAt st.data.dmem (at' (Fr m) 352) = capAt st.data.dmem (at' (Fr m) 352)) := by
    show (!CmpOp.apply .eq .W64 (E.load 0 (8 + 352 + 16) 8) (E.load 0 (8 + 352) 8)) = _
    rw [wl, wc, eq64 (by omega) (by omega)]
  have h12 : ∀ {d : MachineData}, d.regs.get64 .r12 = E.load 0 376 8 →
      d.regs.get64 .r12 = BitVec.ofNat 64 (tC mw0 a2 a3 j).ned := fun h => by
    rw [h, show (376 : Nat) = 8 + 352 + 16 from rfl, wl, hlen]
  ok_split wE_f with g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11
  walk_open hp wE hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- room
    have h2 : (SBool.not (.cmp .eq .W64 (.load 0 376 8) (.load 0 360 8))).eval E = true := hc1.1
    rw [ec] at h2
    have hne : lenAt st.data.dmem (at' (Fr m) 352) ≠ capAt st.data.dmem (at' (Fr m) 352) := by simpa using h2
    have hf1 := frR hm1 hwf (lim := []) (by rw [writesWithin, g3]; rfl) (r := 0) rfl (by decide)
    have hall : ∀ q, st1.data.dmem.get? q = st.data.dmem.get? q := fun q => hf1 q fun ⟨_, hp', _⟩ => by
      simp at hp'
    have hrsp1 : rspOf st1.data = rspOf st.data :=
      ((reg_of hm1 g1).trans ((eval_ptr rfl 8).trans (f8_add hs))).trans bd.rsp.symm
    have hkp : ∀ q ∈ [Reg64.rbx, .rbp, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => keeps_reg hm1 g5 hq
    refine .done _ ⟨hpc1, lk_idle kk hall (hm1.kept hwf) hm1.df hrsp1 (by rw [reg, reg, hkp .r14 (by simp)]),
      ?_, ?_, ?_, h12 (reg_of hm1 g4), ?_, hX.tg⟩
    · rw [reg, hkp .rbx (by simp)]; exact hX.rbx
    · rw [reg, hkp .r15 (by simp)]; exact hX.r15
    · rw [reg, hkp .rbp (by simp)]; exact hX.rbp
    · unfold lenAt capAt
      rw [word_congr fun i _ => hall _, word_congr fun i _ => hall _]
      exact Nat.lt_of_le_of_ne hle hne
  -- full: `grow_one`
  have h2 : (SBool.not (.cmp .eq .W64 (.load 0 376 8) (.load 0 360 8))).eval E = false := hc1.1
  rw [ec] at h2
  have hfull : lenAt st.data.dmem (at' (Fr m) 352) = capAt st.data.dmem (at' (Fr m) 352) := by simpa using h2
  have hf1 := frR hm1 hwf g8 (r := 0) rfl (by decide)
  have hrsp1 : rspOf st1.data = F8 m := (reg_of hm1 g6).trans (ptr0 rfl)
  have hkp : ∀ q ∈ [Reg64.rbx, .rbp, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => keeps_reg hm1 g11 hq
  have hdi : st1.data.regs.get64 .rdi = at' (at' (Fr m) 272) 80 :=
    (reg_of hm1 g9).trans ((eval_ptr rfl 360).trans ((f8_at hs 352).trans e80.symm))
  have hA : Agree st.data.dmem st1.data.dmem (at' (Fr m) 352) 24 := walk_agree hs hf1 (by decide) (by decide)
  have hl1 : lenAt st1.data.dmem (at' (Fr m) 352) = lenAt st.data.dmem (at' (Fr m) 352) := by
    have := len_eq hA (o := 0) (by decide)
    rwa [at0] at this
  have hc1' : capAt st1.data.dmem (at' (Fr m) 352) = capAt st.data.dmem (at' (Fr m) 352) := by
    unfold capAt; rw [hA.wd (by decide)]
  refine lk_call kk hgrow hf1 (hm1.kept hwf) hm1.df hrsp1 hpc1 (hkp .r14 (by simp))
    (fun hMC _ => ⟨_, 80, .inr rfl, hdi, hMC, by rw [e80, hl1, hc1', hfull], by
      rw [e80, hc1', ← hfull, hlen]; omega⟩)
    (R := fun mw' m' => mw' = tC mw0 a2 a3 j ∧ lenAt m'.dmem (at' (Fr m) 352) < capAt m'.dmem (at' (Fr m) 352))
    (fun m' hd hq => ?_) fun st2 mw' hpc2 kk2 hR hcs => ?_
  · obtain ⟨he, hroom, hrg⟩ := hq _ 80 (.inr rfl) hdi (memCallAt_of hs (keep_scr (st' := frSt st st1.data) bd
      kk.dec (hf1.mono fun q hq => scr_of8 hs (by decide) hq) (hm1.kept hwf) hm1.df rfl).1 rfl rfl hrsp1)
    rw [e80] at hroom
    exact ⟨_, he, hrg, hd, hroom⟩
  obtain ⟨rfl, hroom⟩ := hR
  refine .done _ ⟨hpc2, kk2, ?_, ?_, ?_, h12 (by rw [hcs .r12 rfl]; exact reg_of hm1 g10), hroom, hX.tg⟩
  · rw [reg, hcs .rbx rfl, hkp .rbx (by simp)]; exact hX.rbx
  · rw [reg, hcs .r15 rfl, hkp .r15 (by simp)]; exact hX.r15
  · rw [reg, hcs .rbp rfl, hkp .rbp (by simp)]; exact hX.rbp

end

end X86.Pilot.ExecScalarsLink
