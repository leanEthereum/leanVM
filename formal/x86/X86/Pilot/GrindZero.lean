module

public import X86.Code.F.Grind_from_2ec41040
public import X86.Pilot.GrindFrom0
public import X86.Cfg.Tac2
public import X86.Code.F.Grind_ce796b59
public meta import X86.Code.F.Grind_ce796b59
public meta import X86.Sym

/-!
# `ProverState::grind` at zero bits

`grind(bits)` (`crates/fiat_shamir_prover/src/transcript.rs`): `grind_from(&mut self.fs, bits, 0)`, then a push of the
nonce if it returned one. At zero bits `grind_from` returns `None` (`GrindFrom0`), so nothing is pushed: three pushes,
the call, the pops. The contract at zero bits: every byte outside the stack as it was, the callee-saved registers kept.
-/

namespace X86.Pilot.GrindZero

open X86 X86.Sym X86.Cfg X86.Code.F.Grind_ce796b59
open X86.Pilot.GrindFrom0 (keeps)

@[expose] public section

def S1 : SState := init [40] [(.rsp, .ptr 0 32)]
def S2 : SState := init [40] [(.rsp, .ptr 0 8)]

sym_walk w1 := run code jumps [] 0 S1
sym_walk w2 := run code jumps [] 7 S2

def pops : List (Reg64 × Nat) := [(.rbx, 8), (.r14, 16), (.r15, 24)]

theorem w1_ok : (w1.S0.reg .rsp == some (.ptr 0 0) && keeps w1.S0 [.rbp, .r12, .r13, .rsi] &&
    loadSym w1.S0.mem 0 8 8 == .reg .rbx && loadSym w1.S0.mem 0 16 8 == .reg .r14 &&
    loadSym w1.S0.mem 0 24 8 == .reg .r15 && writesWithin w1.S0 [(0, 0, 32)] && w1.S0.regions == [40]) = true := by
  decide +kernel

theorem w2_ok : (popsOk w2.S0 0 pops && w2.S0.reg .rsp == some (.ptr 0 40) && writesWithin w2.S0 [] &&
    w2.S0.regions == [40]) = true := by
  decide +kernel

section
variable [XHostV]

/-- The stack: `grind_from`'s frame below the call's return slot, then the pushes and the return address. -/
def St (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 648

/-- The precondition: ESI zero; the stack data memory, not wrapping. -/
structure Pre (m : MachineData) : Prop where
  bits : (reg m .rsi).toNat % 2 ^ 32 = 0
  sMap : Mapped m.dmem (St m) 656
  sNw : NoWrap (St m) 656

/-- The postcondition: every byte outside the stack as it was; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop := SameOutside m.dmem m'.dmem (InRange (St m) 648) ∧ Saved m m'

/-- The call's return slot. -/
def R32 (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 32

/-- The caller's words from the call's return slot. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(8, reg m .rbx), (16, reg m .r14), (24, reg m .r15), (32, word m.dmem (rspOf m))]

/-- `grind_from`'s label. -/
def gfL : Label := X86.Code.F.Grind_from_2ec41040.sym

/-- **The contract** at zero bits, `grind_from`'s at its label. -/
theorem spec {k : Nat} (hp : Placed code k) (hgf : Spec (Labels.label gfL) GrindFrom0.Pre GrindFrom0.Post) :
    Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have hn := hpre.sNw
  unfold NoWrap at hn
  have e : (St m + BitVec.ofNat 64 648).toNat = (rspOf m).toNat := congrArg BitVec.toNat (below_add _ _)
  rw [toNat_add_ofNat _ _ (by omega_only [hn])] at e
  have hS : (St m).toNat = (rspOf m).toNat - 648 := by omega_only [e]
  have h648 : 648 ≤ (rspOf m).toNat := by omega_only [e]
  have hR : (R32 m).toNat = (rspOf m).toNat - 32 := toNat_below (by omega_only [h648])
  obtain ⟨hRm, hRn⟩ := part_ok hpre.sMap hpre.sNw (Kept.refl _) (b := R32 m) (n := 40) (by omega_only [hS, hR])
    (by omega_only [hS, hR, h648])
  have hrsp : rspOf m = R32 m + BitVec.ofNat 64 32 := (below_add _ _).symm
  let E := Env.ofMachine m [(R32 m, 40)] (fun _ => 0) (Host.addrOf (k + 7)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hRm, hRn⟩, trivial⟩ (.cons (fun _ h => by cases h) .nil)
  have hm : Match E S1 m := by match_auto using [S1] [hrsp]
  ok_split w1_ok with hsp1 hk1 hw8 hw16 hw24 hww1 hrg1
  walk_leaves hp w1 hwf rfl hm [] as st1 hm1 hc1 hpc1
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (R32 m) 32) := by
    have h := hm1.sameOutside_range hwf hww1 (r := 0) (sz := 40) (lo := 0) (hi := 32) rfl (hRn.mono (by decide))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hkp1 := hm1.kept hwf
  have hsp1' : rspOf st1.data = R32 m := (reg_of hm1 hsp1).trans (ptr0 rfl)
  have hW8 : ∀ o, o + 8 ≤ 40 → word st1.data.dmem (R32 m + BitVec.ofNat 64 o) = (loadSym w1.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 40) (by rw [hrg1]; rfl) rfl ho
  have hcf1 : CallFrame m (R32 m) (ws m) st1.data := by
    refine ⟨fun p hp => ?_, hm1.df, hkp1⟩
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact (hW8 8 (by decide)).trans (by rw [hw8]; rfl)
    · exact (hW8 16 (by decide)).trans (by rw [hw16]; rfl)
    · exact (hW8 24 (by decide)).trans (by rw [hw24]; rfl)
    · refine (hf1.word fun j hj h => ?_).trans (by rw [hrsp])
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (hRn.mono (by decide)),
        toNat_add_ofNat _ _ (by omega_only [hR, hn, hS, hj, h648])] at h
      omega_only [h]
  have hF1 : GrindFrom0.F st1.data = St m := by
    apply BitVec.eq_of_toNat_eq
    unfold GrindFrom0.F
    rw [hsp1', toNat_below (by omega_only [hR, h648]), hR, hS]
    omega_only [h648]
  have hpre1 : GrindFrom0.Pre st1.data :=
    ⟨by rw [show reg st1.data .rsi = reg m .rsi from reg_all hm1 hk1 (by simp)]; exact hpre.bits,
      by rw [hF1]; exact (hpre.sMap.mono (by decide)).of_kept hkp1, by rw [hF1]; exact hpre.sNw.mono (by decide)⟩
  refine CallFrame.step (env := E) hcf1 hpc1 hgf hpre1 (X := InRange (St m) 616)
    (fun d' hq => ⟨by rw [← hF1]; exact hq.2.1,
    hq.2.2⟩) (fun p hp j hj h => ?_) fun st2 hpc2 hsp2 hq hcf2 hcs2 => ?_
  · have ho : 8 ≤ p.1 ∧ p.1 ≤ 32 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (hpre.sNw.mono (by decide)),
      toNat_add_ofNat _ _ (by omega_only [hR, hn, hS, hj, h648, ho]), hS, hR] at h
    omega_only [h, h648, ho]
  have hsp2' : rspOf st2.data = R32 m + BitVec.ofNat 64 8 := by rw [hsp2, hsp1']
  have hax : reg st2.data .rax = 0 := hq.1
  have hkp2 := hq.2.2.2.1
  let E2 := Env.ofMachine st2.data [(R32 m, 40)] (fun _ => 0) 0
  have hwf2 : E2.WF := Env.wf_of ⟨⟨(hRm.of_kept hkp1).of_kept hkp2, hRn⟩, trivial⟩
    (.cons (fun _ h => by cases h) .nil)
  have hm2 : Match E2 S2 st2.data := by match_auto using [S2] [hsp2']
  ok_split w2_ok with hpops hspR hww2 hrg2
  walk_leaves hp w2 hwf2 hpc2 hm2 [] as st3 hm3 hc3 hpc3
  · have hf3 : SameOutside st2.data.dmem st3.data.dmem (InRange (R32 m) 0) :=
      (hm3.sameOutside_within hwf2 (lim := []) hww2).mono fun q ⟨_, h, _⟩ => by cases h
    have hRm2 : Mapped st2.data.dmem (R32 m) 40 := (hRm.of_kept hkp1).of_kept hkp2
    refine .done _ ⟨exit_ret (r := 0) rfl hRm2 (o := 32) (by decide) (hcf2.word_at (by simp [ws])) hpc3,
      exit_rsp hm3 (k := 40) rfl hspR (by rw [hrsp, BitVec.add_assoc]; rfl), ?_, ?_, hkp1.trans (hkp2.trans
        (hm3.kept hwf2)), hm3.df.trans (hcf2.df)⟩
    · refine ((hf1.trans hq.2.1).trans hf3).mono fun q h => ?_
      rw [inRange_iff (hpre.sNw.mono (by decide))]
      rcases h with (h | h) | h
      · rw [inRange_iff (hRn.mono (by decide)), hR] at h
        omega_only [h, hS, h648]
      · rw [hF1, inRange_iff (hpre.sNw.mono (by decide))] at h
        omega_only [h]
      · unfold InRange at h
        omega_only [h]
    · refine exit_saved hm3 (r := 0) rfl hRm2 hpops (fun p hp => ?_) (fun q hq hn' => ?_)
      · simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl
        · exact ⟨by decide, hcf2.word_at (by simp [ws])⟩
        · exact ⟨by decide, hcf2.word_at (by simp [ws])⟩
        · exact ⟨by decide, hcf2.word_at (by simp [ws])⟩
      · have := calleeSaved_mem hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd (by simp [pops]) hn'
        · exact (hcs2 _ rfl).trans (reg_all hm1 hk1 (by simp))
        · exact (hcs2 _ rfl).trans (reg_all hm1 hk1 (by simp))
        · exact (hcs2 _ rfl).trans (reg_all hm1 hk1 (by simp))
        · exact absurd (by simp [pops]) hn'
        · exact absurd (by simp [pops]) hn'
  · exfalso
    have h := (hc3.1)
    simp only [SBool.eval, CmpOp.apply, low, Sym.eval, Width.bits] at h
    rw [show E2.regs .rax = reg st2.data .rax from rfl, hax] at h
    exact absurd h (by decide)

end

end

end X86.Pilot.GrindZero
