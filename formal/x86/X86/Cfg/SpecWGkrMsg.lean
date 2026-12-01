module

public import X86.Cfg.SpecWGkrMsgKit

/-!
# `gkr::add_message`, every step's writes confined

The pilot's `entry`, `exit`, `stepMul` (`mul_unreduced` into the frame), `stepRed` (`reduce` into the frame),
`spec` over `wstep (Wt m)`: `SpecW` with `Wt` the `Post`'s frame.
-/

namespace X86.Pilot.GkrMsgEnds

open X86.Sym X86.Code.F.Gkr_add_message_d8ca4e3e X86.Pilot.GkrMsgVal X86.Pilot.GkrMsgModel X86.Pilot.GkrMsgStep
open X86.Pilot.GkrMsgCall X86.Pilot.GkrMsgWalks X86.Pilot.GkrMsgWalks2 X86.Pilot.GkrMsgFin

@[expose] public section

section
variable [XHostV]

/-- **The entry**: the pushes, the alignment, to the prologue with the frame known. -/
theorem entryW {kk : Nat} (hp : Placed code kk) {m : MachineData} (hpre : Pre m) :
    Eventually (wstep (Wt m)) (fun st => Start kk m 10 [] st ∧ Match (E kk m st 86) SP st.data)
      ⟨m, Host.addrOf kk⟩ := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := gp hpre
  obtain ⟨hmS, hnS⟩ := mapS hpre (Kept.refl m.dmem)
  let E0 := Env.ofMachine m [(SA m, 56)] (fun _ => 0) 0
  have hwf0 : E0.WF := Env.wf_of ⟨⟨hmS, hnS⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match E0 SE m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 48).trans (sa48 m)).symm, trivial⟩ trivial trivial trivial
  ok_split wE_ok with hsp1 hbp1 hkr1 b1 b2 b3 b4 b5 b6 hww1 hrg1
  refine walk_thenW hp wE hwf0 (by walk_ret)
    (allWithin_box wE wE_w (r := 0) (lo := 0) (hi := 48) rfl (by decide) (covSA hpre)) rfl hm0
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => .done _ ?_, trivial⟩
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf0
  have hkq : ∀ q ∈ [Reg64.rdi, .rsi, .rdx, .r12, .r13, .r14, .r15, .rbx],
      st1.data.regs.get64 q = m.regs.get64 q := fun q hq =>
    hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkr1 q hq))
  have hrsp : rspOf st1.data = G m + BitVec.ofNat 64 736 := by
    rw [show rspOf st1.data = _ from hm1.regs .rsp _ hsp1]
    show BinOp.apply .sub .W64 (BinOp.apply .and .W64 ((Sym.ptr 0 0).eval E0) (BitVec.ofNat 64 18446744073709551584))
      (BitVec.ofNat 64 4064) = _
    rw [show (Sym.ptr 0 0).eval E0 = SA m from (eval_ptr rfl 0).trans (BitVec.add_zero _)]
    exact rsp_entry
  have hrbp : st1.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40 := (hm1.regs .rbp _ hbp1).trans (eval_ptr rfl 40)
  have hfS : SameOutside m.dmem st1.data.dmem (InRange (SA m) 48) := by
    have h := hm1.sameOutside_range hwf0 hww1 (r := 0) (sz := 56) (lo := 0) (hi := 48) rfl (hnS.mono (by decide))
      (by decide)
    simpa only [BitVec.add_zero, Nat.sub_zero, E0, Env.ofMachine_mem0] using h
  have hW : ∀ o, o + 8 ≤ 56 → word st1.data.dmem (SA m + BitVec.ofNat 64 o) = (loadSym wE.S0.mem 0 o 8).eval E0 :=
    fun o ho => hm1.word hwf0 (r := 0) (sz := 56) (by rw [hrg1]; rfl) rfl ho
  have hcf : CallFrame m (SA m) (ws m) st1.data := by
    refine ⟨fun p hp => ?_, hm1.df, hk1⟩
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hW 0 (by decide)).trans (by rw [b1]; rfl)
    · exact (hW 8 (by decide)).trans (by rw [b2]; rfl)
    · exact (hW 16 (by decide)).trans (by rw [b3]; rfl)
    · exact (hW 24 (by decide)).trans (by rw [b4]; rfl)
    · exact (hW 32 (by decide)).trans (by rw [b5]; rfl)
    · exact (hW 40 (by decide)).trans (by rw [b6]; rfl)
    · refine (hfS.word fun i hi h => ?_).trans (by rw [sa48])
      rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
        toNat_add_ofNat _ _ (by omega)] at h
      omega
  refine ⟨⟨hpc1, hcf, hfS.mono fun p h => .inr h, fun c hc => nomatch hc⟩, ?_⟩
  have h0 : Match (E kk m st1 86) (init [4800, 128, 1024, 1024, 56] [(.rsp, .ptr 0 736), (.rsi, .ptr 1 0),
      (.rdx, .ptr 2 0), (.rdi, .ptr 3 0), (.rbp, .ptr 4 40)]) st1.data :=
    match_ofMachine ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨hrsp.trans (eval_ptr rfl 736).symm,
      (hkq .rsi (by simp)).trans (ptr0 rfl).symm, (hkq .rdx (by simp)).trans (ptr0 rfl).symm,
      (hkq .rdi (by simp)).trans (ptr0 rfl).symm, hrbp.trans (eval_ptr rfl 40).symm, trivial⟩ trivial trivial trivial
  refine ((h0.withAlign ?_).withAlign ?_).withAlign ?_
  · rw [Env.base_eq (b := G m) (n := 4800) rfl]; omega
  · rw [Env.base_eq (b := eqP m) (n := 128) rfl]; exact hpre.eAl
  · rw [Env.base_eq (b := accP m) (n := 1024) rfl]; exact hpre.aAl

/-- **The exit**: the accumulators, the pops, the return. -/
theorem exitW {kk : Nat} (hp : Placed code kk) {m : MachineData} (hpre : Pre m) (st : MachineState)
    (hA : At kk m 424 (LP 22) (RP 22) st) : Eventually (wstep (Wt m)) (Ret m) st := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := gp hpre
  have hwf := env_ok hpre hA.start.cf.kept (Host.addrOf (kk + 0)).toBitVec
  have hm := matchSW hpre hA (by decide) 0
  have hok := w424_ok
  unfold finOk at hok
  ok_split hok with hacc hsp hpops hww hreg
  refine walk_thenW hp w424 hwf (by walk_ret)
    (NC15Model.cov2 w424 w424_w rfl rfl (covG hpre) (covAcc hpre)) hA.start.pc hm
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => .done _ ?_, trivial⟩
  have hcf := hA.start.cf
  have hS := mapS hpre hcf.kept
  refine ⟨exit_ret (r := 4) rfl hS.1 (o := 48) (by decide) (hcf.word_at (by simp [ws])) hpc1,
    exit_rsp hm1 (r := 4) rfl hsp (k := 56) (by rw [← sa48 m, BitVec.add_assoc]; rfl), ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi e he c hc q hq
    have hv := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hacc i (List.mem_range.mpr hi))
      (2 * (e / 2) + c) (List.mem_range.mpr (by omega))) (2 * (e % 2) + q) (List.mem_range.mpr (by omega))
    rw [show 256 * i + 32 * (2 * (e / 2) + c) + 8 * (2 * (e % 2) + q) = 256 * i + accOff e c q by
      unfold accOff; omega] at hv
    have h := wordAt hpre hA.start hm1 hreg (r := 2) rfl (by unfold accOff; omega) hv
    rw [baseR2] at h
    rw [h]
    exact fin_eq m hi hc hq
  · refine (hA.start.fr.trans (hm1.sameOutside_within hwf hww)).mono fun p h => ?_
    rcases h with h | ⟨q, hq, b, sz, hb, h1, h2⟩
    · exact .inr h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      have a0 := hpre.aNw
      unfold NoWrap at a0
      rcases hq with rfl | rfl
      · simp only [Env.ofMachine_regions, R] at hb
        cases hb
        exact .inr (.inl ((inRange_iff (by omega)).mpr (by simp only at h1 h2; omega)))
      · simp only [Env.ofMachine_regions, R] at hb
        cases hb
        exact .inl ((inRange_iff a0).mpr (by simp only at h1 h2; omega))
  · refine exit_saved hm1 (r := 4) rfl hS.1 hpops (fun p hp => ?_) fun q hq hn => ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, hcf.word_at (by simp [ws])⟩
    · have := calleeSaved_mem hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd (by simp) hn
  · exact hcf.kept.trans (hm1.kept hwf)
  · exact hm1.df.trans hcf.df

end

end

end X86.Pilot.GkrMsgEnds

namespace X86.Pilot.GkrMsgMul

open X86.Sym X86.Code.F.Gkr_add_message_d8ca4e3e X86.Pilot.GkrMsgVal X86.Pilot.GkrMsgModel X86.Pilot.GkrMsgStep
open X86.Pilot.GkrMsgCall
open X86.Pilot.MulUnreduced (kar)

@[expose] public section

section
variable [XHostV]

/-- **A walk to `mul_unreduced` and its contract.** -/
theorem stepMulW {kk : Nat} (hp : Placed code kk)
    (hmul : SpecW (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Wt MulUnreduced.Post) {m : MachineData}
      (hpre : Pre m)
    {a b : Nat} {S0 S : SState} {cs : List (SBool × Bool)}
    (hw : run code jumps [] a S0 = some [⟨cs, S, .call mulL b⟩])
    {L L' : List Chunk} {oO rs os oR : Nat} {va vb : Val} {rg : List (Reg64 × Nat × Nat)}
    (hok : mulOk L S oO rs os oR va vb L' rg = true) (st : MachineState) (hs : Start kk m a L st)
    (hm : Match (E kk m st b) S0 st.data) : Eventually (wstep (Wt m)) (At kk m b L' rg) st := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := gp hpre
  obtain ⟨n1, -, -, n4, -⟩ := nums hpre
  have hwf := env_ok hpre hs.cf.kept (Host.addrOf (kk + b)).toBitVec
  refine walk_casesW hp hw hwf ?_ (fun lf hlf => by
      simp only [List.mem_singleton] at hlf
      subst hlf
      exact written_box (leafBase_ww (mulOk_base hok)) (r := 0) rfl (by decide) (covG hpre))
    hs.pc hm fun lf hlf st1 hh => ?_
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
  refine CallFrame.stepW hcf1 hpc1 hmul hP
    (fun p h => gWin hpre (o := oO) (n := 256) (by omega) p (by simp only [MulUnreduced.Wt, e3] at h; exact h))
      (X := InRange (G m + BitVec.ofNat 64 oO) 256)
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

namespace X86.Pilot.GkrMsgRed

open X86.Sym X86.Code.F.Gkr_add_message_d8ca4e3e X86.Pilot.GkrMsgVal X86.Pilot.GkrMsgModel X86.Pilot.GkrMsgStep
open X86.Pilot.GkrMsgCall
open X86.Pilot.LayerMulAdd (mulE)
open X86.Pilot.MulUnreduced (kar)
open X86.Pilot.ReduceMap (red64)

@[expose] public section

section
variable [XHostV]

/-- **A walk to `reduce` and its contract.** -/
theorem stepRedW {kk : Nat} (hp : Placed code kk)
    (hred : SpecW (Labels.label redL) AccReduce.Pre AccReduce.Wt AccReduce.Post) {m : MachineData} (hpre : Pre m)
    {a b : Nat} {S0 S : SState} {cs : List (SBool × Bool)}
    (hw : run code jumps [] a S0 = some [⟨cs, S, .call redL b⟩])
    {L L' : List Chunk} {oO oA : Nat} {va vb : Val} {rg : List (Reg64 × Nat × Nat)}
    (hok : redOk L S oO oA va vb L' rg = true) (st : MachineState) (hs : Start kk m a L st)
    (hm : Match (E kk m st b) S0 st.data) : Eventually (wstep (Wt m)) (At kk m b L' rg) st := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := gp hpre
  have tK := hpre.tK
  have tN := hpre.tNw
  unfold Apart at tK
  unfold NoWrap at tN
  have hwf := env_ok hpre hs.cf.kept (Host.addrOf (kk + b)).toBitVec
  refine walk_casesW hp hw hwf ?_ (fun lf hlf => by
      simp only [List.mem_singleton] at hlf
      subst hlf
      exact written_box (leafBase_ww (redOk_base hok)) (r := 0) rfl (by decide) (covG hpre))
    hs.pc hm fun lf hlf st1 hh => ?_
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
  refine CallFrame.stepW hcf1 hpc1 hred hP
    (fun p h => gWin hpre (o := oO) (n := 128) (by omega) p (by simp only [AccReduce.Wt, e3] at h; exact h))
      (X := InRange (G m + BitVec.ofNat 64 oO) 128)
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

namespace X86.Pilot.GkrMsgSpec

open X86.Sym X86.Code.F.Gkr_add_message_d8ca4e3e X86.Pilot.GkrMsgVal X86.Pilot.GkrMsgModel X86.Pilot.GkrMsgCall
open X86.Pilot.GkrMsgWalks X86.Pilot.GkrMsgWalks2 X86.Pilot.GkrMsgMul X86.Pilot.GkrMsgRed X86.Pilot.GkrMsgEnds

@[expose] public section

section
variable [XHostV]

/-- **`gkr::add_message`'s contract**, `mul_unreduced`'s and `reduce`'s as hypotheses. -/
theorem specW {kk : Nat} (hp : Placed code kk)
    (hmul : SpecW (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Wt MulUnreduced.Post)
    (hred : SpecW (Labels.label redL) AccReduce.Pre AccReduce.Wt AccReduce.Post) :
    SpecW (Host.addrOf kk) Pre Wt Post := by
  intro m hpre
  refine Eventually.bindW (entryW hp hpre) fun s0 ⟨h0, hm0⟩ => ?_
  refine Eventually.bindW (stepMulW hp hmul hpre wP wP_ok s0 h0 hm0) fun s1 h1 => ?_
  refine Eventually.bindW (stepRedW hp hred hpre w86 w86_ok s1 h1.start (matchSW hpre h1 (by decide) _))
    fun s2 h2 => ?_
  refine Eventually.bindW (stepMulW hp hmul hpre w89 w89_ok s2 h2.start (matchSW hpre h2 (by decide) _))
    fun s3 h3 => ?_
  refine Eventually.bindW (stepRedW hp hred hpre w104 w104_ok s3 h3.start (matchSW hpre h3 (by decide) _))
    fun s4 h4 => ?_
  refine Eventually.bindW (stepMulW hp hmul hpre w108 w108_ok s4 h4.start (matchSW hpre h4 (by decide) _))
    fun s5 h5 => ?_
  refine Eventually.bindW (stepRedW hp hred hpre w123 w123_ok s5 h5.start (matchSW hpre h5 (by decide) _))
    fun s6 h6 => ?_
  refine Eventually.bindW (stepMulW hp hmul hpre w126 w126_ok s6 h6.start (matchSW hpre h6 (by decide) _))
    fun s7 h7 => ?_
  refine Eventually.bindW (stepRedW hp hred hpre w145 w145_ok s7 h7.start (matchSW hpre h7 (by decide) _))
    fun s8 h8 => ?_
  refine Eventually.bindW (stepMulW hp hmul hpre w148 w148_ok s8 h8.start (matchSW hpre h8 (by decide) _))
    fun s9 h9 => ?_
  refine Eventually.bindW (stepRedW hp hred hpre w168 w168_ok s9 h9.start (matchSW hpre h9 (by decide) _))
    fun s10 h10 => ?_
  refine Eventually.bindW (stepMulW hp hmul hpre w172 w172_ok s10 h10.start (matchSW hpre h10 (by decide) _))
    fun s11 h11 => ?_
  refine Eventually.bindW (stepRedW hp hred hpre w226 w226_ok s11 h11.start (matchSW hpre h11 (by decide) _))
    fun s12 h12 => ?_
  refine Eventually.bindW (stepMulW hp hmul hpre w229 w229_ok s12 h12.start (matchSW hpre h12 (by decide) _))
    fun s13 h13 => ?_
  refine Eventually.bindW (stepRedW hp hred hpre w261 w261_ok s13 h13.start (matchSW hpre h13 (by decide) _))
    fun s14 h14 => ?_
  refine Eventually.bindW (stepMulW hp hmul hpre w265 w265_ok s14 h14.start (matchSW hpre h14 (by decide) _))
    fun s15 h15 => ?_
  refine Eventually.bindW (stepRedW hp hred hpre w270 w270_ok s15 h15.start (matchSW hpre h15 (by decide) _))
    fun s16 h16 => ?_
  refine Eventually.bindW (stepMulW hp hmul hpre w274 w274_ok s16 h16.start (matchSW hpre h16 (by decide) _))
    fun s17 h17 => ?_
  refine Eventually.bindW (stepMulW hp hmul hpre w320 w320_ok s17 h17.start (matchSW hpre h17 (by decide) _))
    fun s18 h18 => ?_
  refine Eventually.bindW (stepMulW hp hmul hpre w324 w324_ok s18 h18.start (matchSW hpre h18 (by decide) _))
    fun s19 h19 => ?_
  refine Eventually.bindW (stepMulW hp hmul hpre w347 w347_ok s19 h19.start (matchSW hpre h19 (by decide) _))
    fun s20 h20 => ?_
  refine Eventually.bindW (stepMulW hp hmul hpre w370 w370_ok s20 h20.start (matchSW hpre h20 (by decide) _))
    fun s21 h21 => ?_
  refine Eventually.bindW (stepMulW hp hmul hpre w397 w397_ok s21 h21.start (matchSW hpre h21 (by decide) _))
    fun s22 h22 => ?_
  exact exitW hp hpre s22 h22

end

end

end X86.Pilot.GkrMsgSpec
