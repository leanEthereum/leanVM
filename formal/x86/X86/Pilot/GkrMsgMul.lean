module

public import X86.Pilot.GkrMsgCall

/-!
# `gkr::add_message`: a walk to `mul_unreduced` and its contract

From a walk's start whose frame holds `L`, the walk to `mul_unreduced(out, self, rhs)` and the callee's contract give
the next point: the chunks outside the output as the walk leaves them, the output `self.mul_unreduced(rhs)`.
-/

namespace X86.Pilot.GkrMsgMul

open X86.Sym X86.Code.F.Gkr_add_message_d8ca4e3e X86.Pilot.GkrMsgVal X86.Pilot.GkrMsgModel X86.Pilot.GkrMsgStep
open X86.Pilot.GkrMsgCall
open X86.Pilot.MulUnreduced (kar)

@[expose] public section

section
variable [XHostV]

/-- `mul_unreduced`'s output chunk `k`, word `w`: the Karatsuba product of the operands' words. -/
theorem prodWord {kk : Nat} {m : MachineData} (hpre : Pre m) {a : Nat} {L : List Chunk} {st : MachineState}
    (hs : Start kk m a L st) {b : Nat} {S : SState} {st1 st2 : MachineState} (hm1 : Match (E kk m st b) S st1.data)
    (hreg : S.regions = [4800, 128, 1024, 1024, 56]) {rs os oR oO : Nat} {va vb : Val}
    (hrS : rs = 0 ∧ os + 32 * 4 ≤ 4800 ∨ rs = 1 ∧ os = 0 ∧ 4 ≤ 4) (hrR : oR + 32 * 4 ≤ 4800)
    (hvS : opOk L S rs os 4 va = true) (hvR : opOk L S 0 oR 4 vb = true)
    (e1 : MulUnreduced.selfOf st1.data = baseR m rs + BitVec.ofNat 64 os)
    (e2 : MulUnreduced.rhsOf st1.data = G m + BitVec.ofNat 64 oR)
    (e3 : MulUnreduced.outOf st1.data = G m + BitVec.ofNat 64 oO)
    (hwd : ∀ e < 8, ∀ c < 2, ∀ q < 2, word st2.data.dmem (MulUnreduced.outOf st1.data +
      BitVec.ofNat 64 (64 * (e / 2) + 32 * c + 16 * (e % 2) + 8 * q)) =
      (kar c (MulUnreduced.aW st1.data e 0) (MulUnreduced.aW st1.data e 1) (MulUnreduced.bW st1.data e 0)
        (MulUnreduced.bW st1.data e 1)).extractLsb' (64 * q) 64)
    {k w : Nat} (hk : k < 8) (hw : w < 4) :
    word st2.data.dmem (G m + BitVec.ofNat 64 (oO + 32 * k + 8 * w)) = (Val.mulU va vb).ev m k w := by
  have h := hwd (2 * (k / 2) + w / 2) (by omega) (k % 2) (by omega) (w % 2) (by omega)
  rw [e3, BitVec.add_assoc, ← BitVec.ofNat_add, show oO + (64 * ((2 * (k / 2) + w / 2) / 2) + 32 * (k % 2) +
    16 * ((2 * (k / 2) + w / 2) % 2) + 8 * (w % 2)) = oO + 32 * k + 8 * w by omega] at h
  rw [h]
  have hA : ∀ hh < 2, MulUnreduced.aW st1.data (2 * (k / 2) + w / 2) hh = va.ev m (k / 2) (2 * (w / 2) + hh) := by
    intro hh hhl
    unfold MulUnreduced.aW
    rw [e1, BitVec.add_assoc, ← BitVec.ofNat_add, show os + (16 * (2 * (k / 2) + w / 2) + 8 * hh) =
      os + 32 * (k / 2) + 8 * (2 * (w / 2) + hh) by omega]
    exact opWord hpre hs hm1 hreg hrS hvS (k / 2) (by omega) _ (by omega)
  have hB : ∀ hh < 2, MulUnreduced.bW st1.data (2 * (k / 2) + w / 2) hh = vb.ev m (k / 2) (2 * (w / 2) + hh) := by
    intro hh hhl
    unfold MulUnreduced.bW
    rw [e2, BitVec.add_assoc, ← BitVec.ofNat_add, show oR + (16 * (2 * (k / 2) + w / 2) + 8 * hh) =
      oR + 32 * (k / 2) + 8 * (2 * (w / 2) + hh) by omega, ← baseR0]
    exact opWord hpre hs hm1 hreg (.inl ⟨rfl, hrR⟩) hvR (k / 2) (by omega) _ (by omega)
  rw [hA 0 (by decide), hA 1 (by decide), hB 0 (by decide), hB 1 (by decide), Nat.add_zero]
  rfl

/-- **A walk to `mul_unreduced` and its contract.** -/
theorem stepMul {kk : Nat} (hp : Placed code kk)
    (hmul : Spec (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Post) {m : MachineData} (hpre : Pre m)
    {a b : Nat} {S0 S : SState} {cs : List (SBool × Bool)}
    (hw : run code jumps [] a S0 = some [⟨cs, S, .call mulL b⟩])
    {L L' : List Chunk} {oO rs os oR : Nat} {va vb : Val} {rg : List (Reg64 × Nat × Nat)}
    (hok : mulOk L S oO rs os oR va vb L' rg = true) (st : MachineState) (hs : Start kk m a L st)
    (hm : Match (E kk m st b) S0 st.data) : Eventually (stepX) (At kk m b L' rg) st := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := gp hpre
  obtain ⟨n1, -, -, n4, -⟩ := nums hpre
  have hwf := env_ok hpre hs.cf.kept (Host.addrOf (kk + b)).toBitVec
  refine walk_cases hp hw hwf ?_ hs.pc hm fun lf hlf st1 hh => ?_
  · intro lf hlf
    simp only [List.mem_singleton] at hlf
    subst hlf
    rfl
  simp only [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm1, -, hpc1⟩ := hh
  unfold mulOk leafBase at hok
  ok_split hok with hsp hbx hbp hww hreg hdi hsi hdx hal hlo hhi hopS hopR hsr hvS hvR hL' hrg
  have hlo' := of_decide_eq_true hlo
  have hhi' := of_decide_eq_true hhi
  have hO : rspOf st1.data = G m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 24)
  obtain ⟨hcf1, hfr1, -⟩ := walkFrame hpre hs hm1 hww
  obtain ⟨sM, sN, sA, sO, sK, sC⟩ := opReg hpre hcf1.kept hopS (by omega)
  obtain ⟨rM, rN, rA, rO, rK, rC⟩ := opReg hpre hcf1.kept hopR (by omega)
  rw [baseR0] at rM rN rA rO rK rC
  have hrs5 : rs < 5 := by rcases sC with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  have e1 : MulUnreduced.selfOf st1.data = baseR m rs + BitVec.ofNat 64 os := leafReg hm1 hrs5 hsi
  have e2 : MulUnreduced.rhsOf st1.data = G m + BitVec.ofNat 64 oR := leafReg hm1 (r := 0) (by decide) hdx
  have e3 : MulUnreduced.outOf st1.data = G m + BitVec.ofNat 64 oO := leafReg hm1 (r := 0) (by decide) hdi
  have rT : (G m + BitVec.ofNat 64 oR).toNat = (G m).toNat + oR ∧ oR + 128 ≤ 4800 := by
    rcases rC with ⟨-, h1, h2⟩ | ⟨h, -⟩
    · exact ⟨h1, h2⟩
    · cases h
  have eO := g_add g5 (o := oO) (by omega)
  have e24 := g_add g5 (o := 24) (by omega)
  have hsR : Apart (baseR m rs + BitVec.ofNat 64 os) 128 (G m + BitVec.ofNat 64 oR) 128 := by
    unfold Apart
    rcases sC with ⟨rfl, h1, -⟩ | ⟨rfl, rfl, h1⟩
    · simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hsr
      omega
    · rw [h1]; omega
  have hP : MulUnreduced.Pre st1.data := by
    have hoP := part_ok hpre.kMap hpre.kNw hcf1.kept (b := G m + BitVec.ofNat 64 oO) (n := 256) (by omega)
      (by omega)
    have hkP := part_ok hpre.kMap hpre.kNw hcf1.kept (b := G m + BitVec.ofNat 64 24) (n := 8) (by omega)
      (by omega)
    refine ⟨e1 ▸ sM, e1 ▸ sN, e2 ▸ rM, e2 ▸ rN, e3 ▸ hoP.1, e3 ▸ hoP.2, hO ▸ hkP.1, hO ▸ hkP.2,
      e1 ▸ sA, e2 ▸ rA, ?_, e1 ▸ e2 ▸ hsR, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e3, eO]; omega
    · rw [e1, e3]; unfold Apart; rw [eO]; omega
    · rw [e1, hO]; unfold Apart; rw [e24]; omega
    · rw [e2, e3]; unfold Apart; rw [eO]; omega
    · rw [e2, hO]; unfold Apart; rw [e24]; omega
    · rw [e3, hO]; unfold Apart; rw [eO, e24]; omega
  refine CallFrame.step hcf1 hpc1 hmul hP (X := InRange (G m + BitVec.ofNat 64 oO) 256)
    (fun d' hq => ⟨e3 ▸ hq.2.1, hq.2.2⟩) (wsOut hpre (by omega))
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hwd, hf2, -⟩ := hq
  rw [e3] at hf2
  have hrS : rs = 0 ∧ os + 32 * 4 ≤ 4800 ∨ rs = 1 ∧ os = 0 ∧ 4 ≤ 4 := by
    rcases sC with ⟨h, -, h2⟩ | ⟨h, h2, -⟩
    · exact .inl ⟨h, by omega⟩
    · exact .inr ⟨h, h2, by decide⟩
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
    · simp only [Bool.and_eq_true, beq_iff_eq] at hif
      obtain ⟨hv, ho⟩ := hif
      rcases c with ⟨o, v, k⟩
      simp only at hv ho hk8 ⊢
      subst hv ho
      exact prodWord hpre hs hm1 hreg hrS (by omega) hvS hvR e1 e2 e3 hwd hk8 hw
  · rw [rsp_back hO hsp2]
  · rw [hcs2 .rbx rfl, leafReg hm1 (r := 2) (o := 0) (by decide) hbx, baseR2, BitVec.add_zero]
  · rw [hcs2 .rbp rfl, leafReg hm1 (r := 4) (o := 40) (by decide) hbp, baseR4]

end

end

end X86.Pilot.GkrMsgMul
