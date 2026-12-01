module

public import X86.Pilot.GkrMsgCall

/-!
# `gkr::add_message`: a walk to `Acc8::reduce` and its contract

From a walk's start whose frame holds `L`, the walk to `reduce(out, acc)` with `acc` holding `va.mul_unreduced(vb)`
and the callee's contract give the next point: the chunks outside the output as the walk leaves them, the output
`va * vb`.
-/

namespace X86.Pilot.GkrMsgRed

open X86.Sym X86.Code.F.Gkr_add_message_d8ca4e3e X86.Pilot.GkrMsgVal X86.Pilot.GkrMsgModel X86.Pilot.GkrMsgStep
open X86.Pilot.GkrMsgCall
open X86.Pilot.LayerMulAdd (mulE)
open X86.Pilot.MulUnreduced (kar)
open X86.Pilot.ReduceMap (red64)

@[expose] public section

section
variable [XHostV]

/-- `reduce`'s output chunk `k`, word `w`: the reduced product. -/
theorem redWord {kk : Nat} {m : MachineData} (hpre : Pre m) {a : Nat} {L : List Chunk} {st : MachineState}
    (hs : Start kk m a L st) {b : Nat} {S : SState} {st1 st2 : MachineState} (hm1 : Match (E kk m st b) S st1.data)
    (hreg : S.regions = [4800, 128, 1024, 1024, 56]) {oA oO : Nat} {va vb : Val} (hoA : oA + 32 * 8 ≤ 4800)
    (hv : opOk L S 0 oA 8 (.mulU va vb) = true)
    (e1 : AccReduce.accOf st1.data = G m + BitVec.ofNat 64 oA)
    (e3 : AccReduce.outOf st1.data = G m + BitVec.ofNat 64 oO)
    (hwd : ∀ e < 8, ∀ c < 2, word st2.data.dmem (AccReduce.outOf st1.data + BitVec.ofNat 64 (16 * e + 8 * c)) =
      red64 (AccReduce.accW st1.data e c 0) (AccReduce.accW st1.data e c 1))
    {k w : Nat} (hk : k < 4) (hw : w < 4) :
    word st2.data.dmem (G m + BitVec.ofNat 64 (oO + 32 * k + 8 * w)) = (Val.mul va vb).ev m k w := by
  have h := hwd (2 * k + w / 2) (by omega) (w % 2) (by omega)
  rw [e3, BitVec.add_assoc, ← BitVec.ofNat_add, show oO + (16 * (2 * k + w / 2) + 8 * (w % 2)) =
    oO + 32 * k + 8 * w by omega] at h
  rw [h]
  have hA : ∀ hh < 2, AccReduce.accW st1.data (2 * k + w / 2) (w % 2) hh =
      (kar (w % 2) (va.ev m k (2 * (w / 2))) (va.ev m k (2 * (w / 2) + 1)) (vb.ev m k (2 * (w / 2)))
        (vb.ev m k (2 * (w / 2) + 1))).extractLsb' (64 * hh) 64 := by
    intro hh hhl
    unfold AccReduce.accW
    rw [e1, BitVec.add_assoc, ← BitVec.ofNat_add, show oA + (64 * ((2 * k + w / 2) / 2) + 32 * (w % 2) +
      16 * ((2 * k + w / 2) % 2) + 8 * hh) = oA + 32 * (2 * k + w % 2) + 8 * (2 * (w / 2) + hh) by omega,
      ← baseR0, opWord hpre hs hm1 hreg (.inl ⟨rfl, hoA⟩) hv (2 * k + w % 2) (by omega) _ (by omega)]
    simp only [Val.ev]
    rw [show (2 * k + w % 2) % 2 = w % 2 by omega, show (2 * k + w % 2) / 2 = k by omega,
      show (2 * (w / 2) + hh) / 2 = w / 2 by omega, show (2 * (w / 2) + hh) % 2 = hh by omega]
  rw [hA 0 (by decide), hA 1 (by decide)]
  rfl

/-- **A walk to `reduce` and its contract.** -/
theorem stepRed {kk : Nat} (hp : Placed code kk)
    (hred : Spec (Labels.label redL) AccReduce.Pre AccReduce.Post) {m : MachineData} (hpre : Pre m)
    {a b : Nat} {S0 S : SState} {cs : List (SBool × Bool)}
    (hw : run code jumps [] a S0 = some [⟨cs, S, .call redL b⟩])
    {L L' : List Chunk} {oO oA : Nat} {va vb : Val} {rg : List (Reg64 × Nat × Nat)}
    (hok : redOk L S oO oA va vb L' rg = true) (st : MachineState) (hs : Start kk m a L st)
    (hm : Match (E kk m st b) S0 st.data) : Eventually (stepX) (At kk m b L' rg) st := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := gp hpre
  have tK := hpre.tK
  have tN := hpre.tNw
  unfold Apart at tK
  unfold NoWrap at tN
  have hwf := env_ok hpre hs.cf.kept (Host.addrOf (kk + b)).toBitVec
  refine walk_cases hp hw hwf ?_ hs.pc hm fun lf hlf st1 hh => ?_
  · intro lf hlf
    simp only [List.mem_singleton] at hlf
    subst hlf
    rfl
  simp only [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm1, -, hpc1⟩ := hh
  unfold redOk leafBase at hok
  ok_split hok with hsp hbx hbp hww hreg hdi hsi hal haA hlo hhi hlA hhA hsep hv hL' hrg
  have hlo' := of_decide_eq_true hlo
  have hhi' := of_decide_eq_true hhi
  have hlA' := of_decide_eq_true hlA
  have hhA' := of_decide_eq_true hhA
  have hsep' : oO + 128 ≤ oA ∨ oA + 256 ≤ oO := by
    simpa only [Bool.or_eq_true, decide_eq_true_eq] using hsep
  have hO : rspOf st1.data = G m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 24)
  obtain ⟨hcf1, hfr1, -⟩ := walkFrame hpre hs hm1 hww
  have e1 : AccReduce.accOf st1.data = G m + BitVec.ofNat 64 oA := leafReg hm1 (r := 0) (by decide) hsi
  have e3 : AccReduce.outOf st1.data = G m + BitVec.ofNat 64 oO := leafReg hm1 (r := 0) (by decide) hdi
  have eA := g_add g5 (o := oA) (by omega)
  have eO := g_add g5 (o := oO) (by omega)
  have e24 := g_add g5 (o := 24) (by omega)
  have hP : AccReduce.Pre st1.data := by
    have haP := part_ok hpre.kMap hpre.kNw hcf1.kept (b := G m + BitVec.ofNat 64 oA) (n := 256) (by omega)
      (by omega)
    have hoP := part_ok hpre.kMap hpre.kNw hcf1.kept (b := G m + BitVec.ofNat 64 oO) (n := 128) (by omega)
      (by omega)
    have hkP := part_ok hpre.kMap hpre.kNw hcf1.kept (b := G m + BitVec.ofNat 64 24) (n := 8) (by omega)
      (by omega)
    have ht0 : word st1.data.dmem AccReduce.T = BitVec.ofNat 64 X86.Pilot.VecLanes.G0 := by
      have h := hfr1.word (notFr hpre hpre.tK hpre.tNw (o := 0) (by decide))
      rw [BitVec.add_zero] at h
      exact h.trans hpre.t0
    have ht1 : word st1.data.dmem (AccReduce.T + BitVec.ofNat 64 8) = BitVec.ofNat 64 X86.Pilot.VecLanes.G1 :=
      (hfr1.word (notFr hpre hpre.tK hpre.tNw (o := 8) (by decide))).trans hpre.t1
    refine ⟨e1 ▸ haP.1, e1 ▸ haP.2, e3 ▸ hoP.1, e3 ▸ hoP.2, hO ▸ hkP.1, hO ▸ hkP.2,
      hpre.tMap.of_kept hcf1.kept, hpre.tNw, ht0, ht1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e1, eA]; omega
    · rw [e3, eO]; omega
    · rw [e1, e3]; unfold Apart; rw [eA, eO]; omega
    · rw [e1, hO]; unfold Apart; rw [eA, e24]; omega
    · rw [e1]; unfold Apart; rw [eA]; exact Or.symm (by unfold GkrMsgModel.T at tK; omega)
    · rw [e3, hO]; unfold Apart; rw [eO, e24]; omega
    · rw [e3]; unfold Apart; rw [eO]; exact Or.symm (by unfold GkrMsgModel.T at tK; omega)
    · rw [hO]; unfold Apart; rw [e24]; exact Or.symm (by unfold GkrMsgModel.T at tK; omega)
  refine CallFrame.step hcf1 hpc1 hred hP (X := InRange (G m + BitVec.ofNat 64 oO) 128)
    (fun d' hq => ⟨e3 ▸ hq.2.1, hq.2.2⟩) (wsOut hpre (by omega))
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hwd, hf2, -⟩ := hq
  rw [e3] at hf2
  refine ⟨⟨hpc2, hcf2, frCall hpre hfr1 (by omega) hf2, ?_⟩, ?_, ?_, ?_, regsNext hm1 hrg hcs2⟩
  · intro c hc w hw
    have hcb := List.all_eq_true.mp hL' c hc
    simp only [Bool.and_eq_true] at hcb
    obtain ⟨hin, hif⟩ := hcb
    simp only [chunkIn, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hin
    obtain ⟨⟨⟨h32, h48⟩, h8⟩, hk8⟩ := hin
    split at hif
    · rename_i hmiss
      simp only [missC, Bool.or_eq_true, decide_eq_true_eq] at hmiss
      have hv := List.all_eq_true.mp hif w (List.mem_range.mpr hw)
      rw [hf2.word (notWin g5 (by omega) (by omega) (by omega)), ← baseR0]
      exact wordAt hpre hs hm1 hreg (r := 0) rfl (by omega) hv
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hif
      obtain ⟨⟨hv', ho⟩, hk4⟩ := hif
      rcases c with ⟨o, v, k⟩
      simp only at hv' ho hk4 ⊢
      subst hv' ho
      exact redWord hpre hs hm1 hreg (by omega) hv e1 e3 hwd hk4 hw
  · rw [rsp_back hO hsp2]
  · rw [hcs2 .rbx rfl, leafReg hm1 (r := 2) (o := 0) (by decide) hbx, baseR2, BitVec.add_zero]
  · rw [hcs2 .rbp rfl, leafReg hm1 (r := 4) (o := 40) (by decide) hbp, baseR4]

end

end

end X86.Pilot.GkrMsgRed
