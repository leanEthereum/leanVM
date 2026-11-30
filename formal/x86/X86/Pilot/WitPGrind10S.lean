module

public import X86.Pilot.WitPGrind10
public meta import X86.Code.F.Prove
public meta import X86.Sym

/-!
# `Witness::prove`'s challenges: walk `w10` (cut 10 to the grind's call)

The environment (region 0 the frame, 1 the saved RBP, the return address and the stack argument, 2 the witness's
first 48 bytes); the four `ud2` leaves refuted per segment count; the call leaf's facts (`At73`).
-/

namespace X86.Pilot.WitPChal

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts X86.Pilot.WitPWalks X86.Pilot.WitPWalksKit
  X86.Code.F.Prove
open X86.Pilot.StackOpenDefs (at')

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **The probe and the assertions.** -/
theorem g10 {C : Callees} {R : Rep C} {K k : Nat} (hp : Placed code k) (hK : 400 ≤ K) {m : MachineData}
    (hpre : Pre C R K m) {st : MachineState} (a : At10 k m st) : Eventually stepX (At73 k m) st := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have a1 := gm.al1
  have a2 := gm.al2
  have h0 := gm.h0
  have h8 := gm.h8
  have hga := gm.ga
  have pb := gm.pb
  have hs1 := gm.s1
  have hs2 := gm.s2
  obtain ⟨gM, gN, -⟩ := stackPart hpre (b := G m) (n := 87936) (by omega) (by omega)
  have e40 : (PB m + BitVec.ofNat 64 40).toNat = (PB m).toNat + 40 := toNat_add_ofNat _ _ (by omega)
  have hpa := hpre.argN
  have ea : (at' (rspOf m) 8).toNat = (rspOf m).toNat + 8 := toNat_add_ofNat _ _ (by omega)
  obtain ⟨qM, -, -⟩ := stackPart hpre (b := PB m + BitVec.ofNat 64 40) (n := 16) (by omega) (by omega)
  have aM := hpre.arg.1
  have aN := hpre.arg.2.1
  rw [NoWrap, ea] at aN
  have pM : Mapped m.dmem (PB m + BitVec.ofNat 64 40) 24 := fun i hi => by
    rcases Nat.lt_or_ge i 16 with h | h
    · exact qM i h
    · have e : PB m + BitVec.ofNat 64 40 + BitVec.ofNat 64 i = at' (rspOf m) 8 + BitVec.ofNat 64 (i - 16) := by
        apply BitVec.eq_of_toNat_eq
        rw [toNat_add_ofNat (PB m + BitVec.ofNat 64 40) i (by rw [e40]; omega), e40,
          toNat_add_ofNat (at' (rspOf m) 8) (i - 16) (by rw [ea]; omega), ea]
        omega
      rw [e]
      exact aM (i - 16) (by omega)
  have pN : NoWrap (PB m + BitVec.ofNat 64 40) 24 := by unfold NoWrap; rw [e40]; omega
  have sM := hpre.self.1
  have sN := hpre.self.2.1
  have sS := hpre.self.2.2.1
  have hsa := hpre.sa
  have sN' := sN
  rw [Apart] at hsa sS
  rw [NoWrap] at sN'
  rw [hs1, hs2] at sS
  rw [ea] at hsa
  have hk := a.cf.kept
  let E := Env.ofMachine st.data [(G m, 87936), (PB m + BitVec.ofNat 64 40, 24), (selfP m, 48)] (fun _ => 0)
    (Host.addrOf (k + 74)).toBitVec
  have hwf : E.WF := by
    env_with [⟨gM.of_kept hk, gN⟩, ⟨pM.of_kept hk, pN⟩, ⟨(sM.mono (by decide)).of_kept hk, sN.mono (by decide)⟩]
      [hg, h0, h8, a1, a2, pb, e40, hsa, sS, aN, hK]
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 87904 := a.rsp
  have hrbp : st.data.regs.get64 .rbp = PB m + BitVec.ofNat 64 40 := a.rbp
  have hrsi : st.data.regs.get64 .rsi = selfP m := a.kr .rsi (by simp)
  have hm : Match E S10 st.data := by
    match_with using [S10] [hrsp, hrbp, hrsi] [hg, h0, h8, a1, a2, hga, pb, e40]
  -- the witness's words and the stack argument, as at the entry
  have hself : ∀ o, o + 8 ≤ 56 →
      word st.data.dmem (selfP m + BitVec.ofNat 64 o) = word m.dmem (selfP m + BitVec.ofNat 64 o) := fun o ho =>
    a.fr.word fun j hj hx => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (by omega), pb, toNat_add_ofNat _ _ (by omega)] at hx
      omega
  have harg : word st.data.dmem (at' (rspOf m) 8) = word m.dmem (at' (rspOf m) 8) :=
    a.fr.word fun j hj hx => by
      unfold at' at hx
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (by omega), pb, toNat_add_ofNat _ _ (by omega)] at hx
      omega
  have hld : ∀ o, o + 8 ≤ 48 → E.load 2 o 8 = word m.dmem (selfP m + BitVec.ofNat 64 o) := fun o ho => by
    rw [load_eq (r := 2) rfl ((sM.mono (by decide)).of_kept hk) ho, hself o (by omega)]
  have hl16 : E.load 1 16 8 = word m.dmem (at' (rspOf m) 8) := by
    rw [load_eq (r := 1) rfl (pM.of_kept hk) (by decide), ← harg]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega), e40, ea]
    omega
  have hok := run_ok hpre
  have hsh := hpre.sh
  have hst := hsh.stack
  unfold Shape.stackLog Shape.slotLog at hst
  have hs8 := seg8 hsh
  have ofw : ∀ x : BitVec 64, x = BitVec.ofNat 64 x.toNat := fun x => by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hl40 : E.load 2 40 8 = BitVec.ofNat 64 (shapeOf m).segments := (hld 40 (by decide)).trans (ofw _)
  have hl24 : E.load 2 24 8 = BitVec.ofNat 64 (shapeOf m).nLog := (hld 24 (by decide)).trans (ofw _)
  have hn16 : E.load 1 16 8 = BitVec.ofNat 64 (shapeOf m).nLog := by
    rw [hl16, ofw (word m.dmem _)]
    exact congrArg (BitVec.ofNat 64) hok.1
  have hr8 : E.regs .r8 = BitVec.ofNat 64 (2 ^ ((shapeOf m).nLog + clog2 (25 * (shapeOf m).segments))) := by
    show reg st.data .r8 = _
    rw [a.kr .r8 (by simp), ofw (reg m .r8)]
    exact congrArg (BitVec.ofNat 64) hok.2
  walk_keep hp w10 hwf a.pc hm as st1 hm1 hc1 hpc1
  all_goals simp -failIfUnchanged only [CondsOk, AllOf, SBool.eval, Sym.eval, and_true, hl40, hl24, hn16, hr8] at hc1
  · exfalso
    simp [CmpOp.apply] at hc1
  · exfalso
    rcases hs8 with h | h | h | h | h | h | h | h <;> (rw [h] at hc1; exact absurd hc1.1 (by decide +kernel))
  · exfalso
    have hn : (shapeOf m).nLog < 64 := by omega
    rcases hs8 with h | h | h | h | h | h | h | h <;>
    · rw [h] at hc1 hst
      generalize (shapeOf m).nLog = n at hc1 hst hn
      revert hc1 hst
      revert hn
      revert n
      decide +kernel
  · exfalso
    rcases hs8 with h | h | h | h | h | h | h | h <;> (rw [h] at hc1; exact absurd hc1.1 (by decide +kernel))
  · ok_split w10_ok10 with kp bx di sp q13 q14 q15 si m24 m216 m368 m224 m168 m240 m192 m584 ww rg
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 24) 87888) :=
      hm1.sameOutside_range hwf ww (r := 0) (sz := 87936) (lo := 24) (hi := 87912) rfl (gN.mono (by decide))
        (by decide)
    have fwG : ∀ o, fw m st1.data.dmem o = word st1.data.dmem (G m + BitVec.ofNat 64 (32 + o)) := fun o => by
      unfold fw; rw [aG]
    have hW : ∀ o, o + 8 ≤ 87936 →
        word st1.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym w10.S4.mem 0 o 8).eval E := fun o ho =>
      hm1.word hwf (r := 0) (o := o) (sz := 87936) (by rw [rg]; rfl) rfl ho
    refine .done _ ⟨hpc1.1, hpc1.2, (reg_of hm1 sp).trans (eval_ptr rfl 24), ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ?_, (reg_of hm1 di).trans (a.kr .rdx (by simp)), (reg_of hm1 q14).trans (a.kr .rdx (by simp)), ?_,
      (reg_of hm1 bx).trans (a.kr .rdi (by simp)), (reg_of hm1 q13).trans hl16,
      (reg_all hm1 kp (by simp)).trans a.rbp⟩
    · refine a.cf.keep hf1 (fun p hp j hj hx => ?_) hm1.df hk1
      simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
      have hp48 : p.1 ≤ 48 := by rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
        toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at hx
      omega
    · exact (a.fr.trans hf1).mono fun q hq => hq.elim .inr .inl
    · rw [fwG]; show word _ (G m + BitVec.ofNat 64 368) = _; rw [hW 368 (by decide), m368]; exact hrsi
    · rw [fwG]; show word _ (G m + BitVec.ofNat 64 216) = _; rw [hW 216 (by decide), m216]
      exact hld 32 (by decide)
    · rw [fwG]; show word _ (G m + BitVec.ofNat 64 168) = _; rw [hW 168 (by decide), m168]
      exact hld 40 (by decide)
    · rw [fwG]; show word _ (G m + BitVec.ofNat 64 192) = _; rw [hW 192 (by decide), m192]
      exact a.kr .r9 (by simp)
    · rw [fwG]; show word _ (G m + BitVec.ofNat 64 240) = _; rw [hW 240 (by decide), m240]
      exact a.kr .rcx (by simp)
    · rw [fwG]; show word _ (G m + BitVec.ofNat 64 224) = _; rw [hW 224 (by decide), m224]
      exact a.kr .r8 (by simp)
    · rw [fwG]; show word _ (G m + BitVec.ofNat 64 584) = _; rw [hW 584 (by decide), m584]
      simp only [s10Dec, s10X25, s10Seg, Sym.eval, SBool.eval, hl40, Shape.slotLog]
      rcases hs8 with h | h | h | h | h | h | h | h <;> (rw [h]; decide +kernel)
    · show (st1.data.regs.get64 .rsi).toNat % 2 ^ 32 = _
      rw [reg_of hm1 si]
      simp only [s10Bits, s10Lz, s10Hi, s10Lo, s10A, s10Dec, s10Seg, Sym.eval, SBool.eval, hl40, Shape.segLog,
        laneBits]
      rcases hs8 with h | h | h | h | h | h | h | h <;> (rw [h]; decide +kernel)
    · show st1.data.regs.get64 .r15 = _
      rw [reg_of hm1 q15]
      simp only [s10Dec, s10Seg, Sym.eval, SBool.eval, hl40, Shape.segLog]
      rcases hs8 with h | h | h | h | h | h | h | h <;> (rw [h]; decide +kernel)

/-- **`GrindOk` from the grind's step.** -/
theorem grindOk_of {C : Callees} {R : Rep C} {K k : Nat} (hp : Placed code k) (hK : 400 ≤ K)
    (h73 : G73Ok C R K k) : GrindOk C R K k :=
  fun m hpre _ a => Eventually.bind (g10 hp hK hpre a) fun st' h => h73 m hpre st' h

end

end

end X86.Pilot.WitPChal
