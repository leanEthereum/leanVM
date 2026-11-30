module

public import X86.Pilot.ToBytesFree
public import X86.Pilot.ToBytesWalksE
public meta import X86.Code.F.To_bytes
public meta import X86.Sym

/-!
# `write_phase`: the phase's end

`s501`: from `A501`, `w501` frees `distinct` when its capacity is nonzero (`afterFree`), `w507`, then the next phase
(`A102 (p + 1)`) or the exit (`A513`), the vector holding the phases so far (`donePh_succ`).
-/

namespace X86.Pilot.ToBytes

open X86.Sym X86.Code.F.To_bytes X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Cfg
open X86.Pilot.ToBytesWalksA

@[expose] public section

theorem ws102_off (m : MachineData) : ∀ x ∈ ws102 m, 16 ≤ x.1 ∧ x.1 + 8 ≤ 288 := by
  intro x hx
  simp only [ws102, wsB, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with (hx | hx | hx | hx | hx | hx | hx | hx) | hx <;> subst hx <;> simp

theorem ws102_sub (m : MachineData) (p : Nat) (c q : BitVec 64) : ∀ x ∈ ws102 m, x ∈ ws501 m p c q := by
  intro x hx
  simp only [ws501, wsQ, List.mem_append] at hx ⊢
  exact .inl (.inl hx)

theorem phA_eq {m : MachineData} {p : Nat} (hp : p < phasesN m) (hN : phasesN m ≤ 8) :
    phA m (p + 1) = phA m (phasesN m) ↔ p + 1 = phasesN m := by
  unfold phA
  rw [ptr_step_eq (by omega) (by omega) (by omega)]
  omega

theorem bytes_next {m : MachineData} {p : Nat} (hp : p < phasesN m) :
    bs0 m p ++ phaseBytes (phaseOf m p) = preBytes m ++ donePh m (p + 1) := by
  rw [bs0, donePh_succ hp, List.append_assoc]

section
variable [AllocModel] [XHost]

/-- The next phase, from the phase's slots and bytes at 102. -/
theorem next102 {k : Nat} {m : MachineData} (hpre : Pre m) {p : Nat} (hp : p < phasesN m) {st : MachineState}
    (hM : Mid G (ws102 m) m (bs0 m p ++ phaseBytes (phaseOf m p)) st.data) (hsp : rspOf st.data = fa m 16)
    (hsi : st.data.regs.get64 .rsi = phA m (p + 1)) (h14 : st.data.regs.get64 .r14 = fa m 36)
    (hax : st.data.regs.get64 .rax = 0) (h : st.pc = Host.addrOf (k + 102))
    (hne : phA m (p + 1) ≠ phA m (phasesN m)) : A102 k m (p + 1) st ∨ A513 k m st := by
  rw [bytes_next hp] at hM
  rw [Ne, phA_eq hp hpre.pLe] at hne
  exact .inl ⟨h, by omega, hsp, hsi, h14, hax, hM⟩

/-- The exit, from the phase's slots and bytes at 513, past the last phase. -/
theorem next513 {k : Nat} {m : MachineData} (hpre : Pre m) {p : Nat} (hp : p < phasesN m) {st : MachineState}
    (hM : Mid G (ws102 m) m (bs0 m p ++ phaseBytes (phaseOf m p)) st.data) (hsp : rspOf st.data = fa m 16)
    (h : st.pc = Host.addrOf (k + 513)) (he : phA m (p + 1) = phA m (phasesN m)) :
    A102 k m (p + 1) st ∨ A513 k m st := by
  rw [bytes_next hp] at hM
  have he' := (phA_eq hp hpre.pLe).mp he
  refine .inr ⟨h, hsp, ?_⟩
  rw [enc_eq, ← donePh_all, ← he']
  exact Mid.sub hM fun x hx => by simp only [ws102, List.mem_append]; exact .inl hx

/-- **The phase's end.** -/
theorem s501 {k : Nat} (hp : Placed code k) (hlibc : Alloc.Libc) {m : MachineData} (hpre : Pre m) (p : Nat)
    (c q : BitVec 64) (st : MachineState) (hA : A501 k m p c q st) :
    Eventually (stepX) (fun st' => A102 k m (p + 1) st' ∨ A513 k m st') st := by
  have hwin := hpre.win
  obtain ⟨hB, -, hE, hal, hV⟩ := gT hwin
  have hM := hA.mid
  have hk := hM.cf.kept
  obtain ⟨fM, fN, fG⟩ := frameT hwin hk
  have hlt := hA.lt
  have w184 : word st.data.dmem (fa m 184) = phA m (p + 1) := hM.cf.word_at (by simp [ws501, wsQ])
  have w168 : word st.data.dmem (fa m 168) = phA m (phasesN m) := hM.cf.word_at (by simp [ws501, wsQ, ws102])
  have w144 : word st.data.dmem (fa m 144) = c := hM.cf.word_at (by simp [ws501, wsQ])
  have w80 : word st.data.dmem (fa m 80) = q := hM.cf.word_at (by simp [ws501])
  let E := Env.ofMachine st.data [(B G m, 288)] (fun _ => 0) (Host.addrOf (k + 507)).toBitVec
  have hwf : E.WF := by env_with [⟨fM, fN⟩] []
  have hm : Match E S501 st.data := by match_with using [S501] [hA.rsp] [hal]
  have l184 : E.load 0 184 8 = phA m (p + 1) := by rw [load_eq (r := 0) rfl fM (by decide)]; exact w184
  have l168 : E.load 0 168 8 = phA m (phasesN m) := by rw [load_eq (r := 0) rfl fM (by decide)]; exact w168
  have l144 : E.load 0 144 8 = c := by rw [load_eq (r := 0) rfl fM (by decide)]; exact w144
  have l80 : E.load 0 80 8 = q := by rw [load_eq (r := 0) rfl fM (by decide)]; exact w80
  ok_split w501_ok with a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5
  walk_open hp w501 hwf hA.ip hm [] [] as st1 hm1 hc1 hpc1
  · have hc : (!CmpOp.apply .eq .W64 (E.load 0 184 8) (E.load 0 168 8)) = true := hc1.1
    rw [l184, l168, Bool.not_eq_true'] at hc
    have hww : writesWithin w501.S0 [] = true := by simp only [writesWithin, a5, List.all_nil]
    refine .done _ (next102 hpre hlt (Mid.sub (Mid.walk0 hwin hM hm1 hwf hww rfl rfl rfl) (ws102_sub m p c q))
      ((reg_of hm1 a3).trans (eval_ptr rfl 16)) ((reg_of hm1 a2).trans l184) ((reg_of hm1 a4).trans (eval_ptr rfl 36))
      (reg_of hm1 a1) hpc1 fun he => by rw [he, (ceq _ _).mpr rfl] at hc; exact absurd hc (by decide))
  · have hc : (!CmpOp.apply .eq .W64 (E.load 0 184 8) (E.load 0 168 8)) = false := hc1.1
    rw [l184, l168, Bool.not_eq_false', ceq] at hc
    have hww : writesWithin w501.S0 [] = true := by simp only [writesWithin, a5, List.all_nil]
    refine .done _ (next513 hpre hlt (Mid.sub (Mid.walk0 hwin hM hm1 hwf hww rfl rfl rfl) (ws102_sub m p c q))
      ((reg_of hm1 a3).trans (eval_ptr rfl 16)) hpc1 hc)
  · -- `free(distinct)`
    have hc : CmpOp.apply .eq .W64 (E.load 0 144 8) (BitVec.ofNat 64 0) = false := hc1.1
    rw [l144] at hc
    have hc0 : c.toNat ≠ 0 := fun e => by
      rw [show c = BitVec.ofNat 64 0 from by rw [wN c, e], (ceq _ _).mpr rfl] at hc
      exact absurd hc (by decide)
    have hM1 := Mid.walk0 hwin hM hm1 hwf b4 rfl rfl rfl
    have hdv1 := DV.walk0 hwin hA.dv hm1 hwf b4 rfl rfl
    have hk1 := hM1.cf.kept
    have hb := hdv1.buf hc0
    have hsp1 : rspOf st1.data = fa m 8 := (reg_of hm1 b2).trans (eval_ptr rfl 8)
    have hdi1 : reg st1.data .rdi = q := (reg_of hm1 b1).trans l80
    obtain ⟨eW, -⟩ := freeWin hwin hsp1
    have wM := hwin.wMap
    have gc : G.c = 264 := rfl
    rw [gc] at wM
    have aW := hb.apart (o := 0) (l := c.toNat * 8) (by omega) (by omega)
      (show Mapped m.dmem (win st1.data) (stack + 8) by rw [eW]; exact wM.shift (by omega_only [])) (by omega)
    rw [BitVec.add_zero] at aW
    have hown : Owned st1.data (reg st1.data .rdi) (c.toNat * 8) := by
      rw [hdi1]
      exact ⟨hb.lv, hb.map, hb.nw, hb.reg, aW⟩
    refine call_leaf hpc1 hlibc.free ⟨freeBase hwin hk1 hM1.cf.df hsp1, .inr ⟨c.toNat * 8, hown⟩⟩
      fun st2 hpc2 hsp2 hq => ?_
    have hM2' := afterFree hwin (ws := ws102 m ++ [(184, phA m (p + 1))]) (Mid.sub hM1 fun x hx => by
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | hx
      · exact ws102_sub m p c q x hx
      · subst hx; simp [ws501, wsQ]) hb (by omega) hsp1 hdi1 (fun x hx => by
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | hx
      · exact ws102_off m x hx
      · subst hx; simp) hq
    have hM2 : Mid G (ws102 m) m _ st2.data := Mid.sub hM2' fun x hx => List.mem_append_left _ hx
    have hk2 := hM2.cf.kept
    obtain ⟨fM2, -, -⟩ := frameT hwin hk2
    let E2 := Env.ofMachine st2.data [(B G m, 288)] (fun _ => 0) 0
    have hwf2 : E2.WF := by env_with [⟨fM2, fN⟩] []
    have hsp2' : rspOf st2.data = fa m 16 := by rw [hsp2, hsp1, ← add_ofNat_add]
    have hm2 : Match E2 S507 st2.data := by match_with using [S507] [hsp2'] [hal]
    have w184' : word st2.data.dmem (fa m 184) = phA m (p + 1) := hM2'.cf.word_at (by simp)
    have l184' : E2.load 0 184 8 = phA m (p + 1) := by rw [load_eq (r := 0) rfl fM2 (by decide)]; exact w184'
    have w168' : word st2.data.dmem (fa m 168) = phA m (phasesN m) := hM2.cf.word_at (by simp [ws102, wsB])
    have l168' : E2.load 0 168 8 = phA m (phasesN m) := by rw [load_eq (r := 0) rfl fM2 (by decide)]; exact w168'
    ok_split w507_ok with c1 c2 c3 c4 c5 c6
    walk_open hp w507 hwf2 hpc2 hm2 [] [] as st3 hm3 hc3 hpc3
    · have hc : (!CmpOp.apply .eq .W64 (E2.load 0 184 8) (E2.load 0 168 8)) = true := hc3.1
      rw [l184', l168', Bool.not_eq_true'] at hc
      have hww : writesWithin w507.S0 [] = true := by simp only [writesWithin, c5, List.all_nil]
      refine .done _ (next102 hpre hlt (Mid.walk0 hwin hM2 hm3 hwf2 hww rfl rfl rfl)
        ((reg_of hm3 c3).trans (eval_ptr rfl 16)) ((reg_of hm3 c2).trans l184')
        ((reg_of hm3 c4).trans (eval_ptr rfl 36)) (reg_of hm3 c1) hpc3
        fun he => by rw [he, (ceq _ _).mpr rfl] at hc; exact absurd hc (by decide))
    · have hc : (!CmpOp.apply .eq .W64 (E2.load 0 184 8) (E2.load 0 168 8)) = false := hc3.1
      rw [l184', l168', Bool.not_eq_false', ceq] at hc
      have hww : writesWithin w507.S0 [] = true := by simp only [writesWithin, c5, List.all_nil]
      exact .done _ (next513 hpre hlt (Mid.walk0 hwin hM2 hm3 hwf2 hww rfl rfl rfl)
        ((reg_of hm3 c3).trans (eval_ptr rfl 16)) hpc3 hc)

end

end

end X86.Pilot.ToBytes
