module

public import NativeRustcVmArm.Whir.GlueLevel.Basic
public meta import NativeRustcVmArm.Whir.GlueLevel.Basic

set_option linter.concreteInstances false

namespace NativeRustcVmArm.Whir.GlueLevel

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Whir
open NativeRustcVmArm.Vm.GlueLevel
open NativeRustcVm (EWAt WordAt ewOf)
open NativeRustcVm.Transcript (off off_off Agree)

public section

/-- The state and count registers on entry to the arithmetic. -/
structure Header (s : WhirStateW) (m0 m : MachineData) : Prop where
  frame : GF m0 m
  agree : Agree m0.dmem m.dmem (ptr m0) stateBytes (HeaderBytes s)
  len : WordAt m.dmem (off (ptr m0) gluedOff) (s.glued.size + 1).toUInt64
  lambda : EWAt m.dmem (slot m0 s) (ewOf m0.dmem m0.regs.X1.toBitVec)
  foldStart : WordAt m.dmem (off (slot m0 s) 24) s.alphas.size.toUInt64
  x0 : m.regs.X0.toBitVec = atFrame m0 24
  x1 : m.regs.X1 = m0.regs.X1
  x2 : m.regs.X2 = m0.regs.X2
  x19 : m.regs.X19 = m0.regs.X3
  x20 : m.regs.X20 = m0.regs.X1
  x21 : m.regs.X21 = s.glued.size.toUInt64
  x22 : m.regs.X22 = s.claim.c0
  x23 : m.regs.X23 = s.claim.c1
  x24 : m.regs.X24 = s.claim.c2
  x25 : m.regs.X25 = m0.regs.X0

private theorem pairwise4 {α : Type} {R : α → α → Prop} {a b c d : α}
    (hab : R a b) (hac : R a c) (had : R a d) (hbc : R b c) (hbd : R b d) (hcd : R c d) :
    [a, b, c, d].Pairwise R := by simp [List.pairwise_cons, hab, hac, had, hbc, hbd, hcd]

variable [Host] {k : Nat} {s : WhirStateW} {p : Array EW} {qs : Array UInt64}
  {m0 : MachineData}

/-- The prologue's bounds check succeeds, then the new slot is counted and its scalar and suffix
index written. The point and queries are outside these stores. -/
theorem head_step (hp : Placed code k) (hpre : GlueLevelPre s p qs m0) {R : MachineState → Prop}
    (cont : ∀ st : MachineState, st.pc = Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel →
      retOf st.data = Host.addrOf (k + b2Offset) → Header s m0 st.data →
      Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  obtain ⟨hS, hstate, hcap, -, -, hw, hinput⟩ := hpre
  have hF : 112 ≤ glueLevelStack := by native_decide
  obtain ⟨hfmap, hfnw, _⟩ := frame_ok hS hF
  have hwh := WhirIn.sub (o := 0) (n := 760) hw (by native_decide)
  rw [NativeRustcVm.addr_add_zero] at hwh
  have hwhF := NativeRustcVm.Apart.symm (apart_frame hwh.2 hF hS.2.1)
  have hgs := slot_end hcap
  have hsz : 760 + 2576 * s.glued.size + 2576 ≤ 13640 := hgs
  have ho : slotOff s + 32 ≤ stateBytes := by change 760 + 2576 * s.glued.size + 32 ≤ 13640; omega
  have hsl := WhirIn.sub hw ho
  have hslF := NativeRustcVm.Apart.symm (apart_frame hsl.2 hF hS.2.1)
  have hslotnat : (slot m0 s).toNat = (ptr m0).toNat + slotOff s :=
    NativeRustcVm.Transcript.toNat_off (by
      have h := hw.1.2
      change (ptr m0).toNat + stateBytes ≤ 2 ^ 64 at h
      omega)
  have hla := hinput m0.regs.X1 (by simp)
  have hlaF := NativeRustcVm.Apart.symm (apart_frame hla.1.2 hF hS.2.1)
  have hala : Apart (ptr m0) 760 m0.regs.X1.toBitVec 24 := by
    have h := hla.2
    change (ptr m0).toNat + 13640 ≤ m0.regs.X1.toBitVec.toNat ∨
      m0.regs.X1.toBitVec.toNat + 24 ≤ (ptr m0).toNat at h
    change (ptr m0).toNat + 760 ≤ m0.regs.X1.toBitVec.toNat ∨
      m0.regs.X1.toBitVec.toNat + 24 ≤ (ptr m0).toNat
    omega
  have hsla : Apart (slot m0 s) 32 m0.regs.X1.toBitVec 24 := by
    have h := hla.2
    change (ptr m0).toNat + stateBytes ≤ _ ∨ _ ≤ (ptr m0).toNat at h
    unfold Apart; rw [hslotnat]; omega
  have hhs : Apart (ptr m0) 760 (slot m0 s) 32 := by
    unfold Apart; rw [hslotnat]; left; change _ + 760 ≤ _ + (760 + 2576 * _); omega
  let env0 := Env.ofMachine m0 [(fb m0, 112), (ptr m0, 760)]
  have hwf0 : env0.WF := Env.wf_of ⟨⟨hfmap, hfnw⟩, hwh.1, trivial⟩
    (List.pairwise_pair.mpr hwhF)
  have hm0 : Match env0 entryS m0 :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hS hF rfl, rfl,
        fun h ↦ absurd h (by native_decide), trivial⟩
      (by simp [Sym.eval, fb]) ⟨by simp [Sym.eval]; rfl, trivial⟩ trivial trivial trivial
  have hl0 : env0.load 1 752 8 = s.glued.size.toUInt64.toBitVec := load_word hstate.glued_len
  have hnat : s.glued.size.toUInt64.toBitVec.toNat = s.glued.size := by
    rw [UInt64.toNat_toBitVec, natCast_toUInt64_toNat]
    change s.glued.size < 5 at hcap
    omega
  have hbr : (SBool.and (.not (.cmp .ult .W64 (.load 1 752 8) (.lit 4)))
      (.not (.cmp .eq .W64 (.load 1 752 8) (.lit 4)))).eval env0 = false := by
    sym_simp
    rw [hl0, bv_ult_toNat, bv_beq_toNat, hnat]
    change s.glued.size < 5 at hcap
    change (!decide (s.glued.size < 4) && !decide (s.glued.size = 4)) = false
    rcases Nat.lt_or_eq_of_le (show s.glued.size ≤ 4 by omega) with hlt | heq
    · simp [hlt]
    · simp [heq]
  have hk0 := b0_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_then hk0 run_b0 hwf0 hm0 fun st1 hm1 hpc1 ↦ ?_
  simp only [PcOk, hbr, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b0_next] at hpc1
  have hf1 : GF m0 st1.data := Frame.of_entry hS hF hwf0 hm1 rfl (by native_decide) (by native_decide) (by native_decide)
  have hx0 : st1.data.regs.X0 = m0.regs.X0 :=
    (rv hm1 (r := .X0) rfl).trans (by simp [Sym.eval]; rfl)
  have hx1 : st1.data.regs.X1 = m0.regs.X1 := rv hm1 (r := .X1) rfl
  have hx2 : st1.data.regs.X2 = m0.regs.X2 := rv hm1 (r := .X2) rfl
  have hx3 : st1.data.regs.X3 = m0.regs.X3 := rv hm1 (r := .X3) rfl
  have hx21 : st1.data.regs.X21 = s.glued.size.toUInt64 :=
    (rv hm1 (r := .X21) rfl).trans (by simp only [Sym.eval, hl0])
  have hkeep0 : Agree m0.dmem st1.data.dmem (ptr m0) stateBytes (fun _ ↦ False) := by
    have hsame := same_region hm1 hwf0 (r := 0) rfl (by native_decide)
    exact agree_of_sameOutside hsame fun j hj _ ↦
      not_inRange_apart hw.1.2 hfnw (apart_frame hw.2 hF hS.2.1) hj
  have hstate1 := hstate.agree hkeep0
  let env1 := Env.ofMachine st1.data [(fb m0, 112), (ptr m0, 760), (slot m0 s, 32),
    (m0.regs.X1.toBitVec, 24)]
  have hwf1 : env1.WF := Env.wf_of ⟨⟨fun i hi ↦ hf1.kept _ (hfmap i hi), hfnw⟩,
    hf1.readable hwh.1, hf1.readable hsl.1, hf1.readable hla.1.1, trivial⟩
    (pairwise4 hwhF hslF hlaF hhs hala hsla)
  have hm1' : Match env1 headerS st1.data :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hS hF rfl, rfl, fun h ↦ absurd h (by native_decide),
        rfl, fun h ↦ absurd h (by native_decide), rfl, fun h ↦ absurd h (by native_decide), trivial⟩
      (by rw [hf1.sp]; simp [Sym.eval])
      ⟨by simp [Sym.eval]; exact congrArg UInt64.toBitVec hx0,
       by simp [Sym.eval]; exact congrArg UInt64.toBitVec hx1, trivial⟩ trivial trivial
      ⟨by
        have hc : s.glued.size.toUInt64.toBitVec = BitVec.ofNat 64 s.glued.size := rfl
        unfold slotBaseS
        sym_simp
        rw [show (BitVec.ofInt 64 (0 : Int)) = 0#64 by native_decide, BitVec.add_zero]
        change st1.data.regs.X21.toBitVec * 2576#64 + ptr m0 = slot m0 s + BitVec.ofInt 64 (-760)
        rw [hx21, hc]
        unfold slot slotOff off
        change _ = ptr m0 + BitVec.ofNat 64 (760 + 2576 * s.glued.size) + (-760#64)
        rw [BitVec.ofNat_add, BitVec.ofNat_mul]
        bv_omega, trivial⟩
  have hk1 := b1_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_at hk1 run_b1 hwf1 hpc1 hm1' fun st2 hm2 hpc2 ↦ ?_
  have hfoot : Foot env1 (after b1 headerS) (ptr m0) stateBytes (HeaderBytes s) :=
    foot_two (r₀ := 1) (r₁ := 2) (o₀ := 0) (o₁ := slotOff s) (lo₀ := 752) (hi₀ := 760)
      (lo₁ := 0) (hi₁ := 32) rfl rfl (Nat.add_zero _).symm hslotnat
      (by rw [after_eq run_b1]; native_decide) (by native_decide) ho
      (fun j hj ↦ by unfold HeaderBytes; omega)
  rw [after_eq run_b1] at hfoot
  obtain ⟨hf2, hA⟩ := state_block hf1 hS hw hm1' hm2 hwf1 rfl (by native_decide) hfoot
  have hA' : Agree m0.dmem st2.data.dmem (ptr m0) stateBytes (HeaderBytes s) :=
    agree_mono (agree_trans hkeep0 hA) fun _ hh ↦ hh.elim False.elim id
  have hlaat := keep_input hf1 hS hla.1 hw.1.2 hla.2
  obtain ⟨hla0, hla1, hla2⟩ := NativeRustcVm.ewAt_iff.mp hlaat
  obtain ⟨hc0, hc1, hc2⟩ := NativeRustcVm.ewAt_iff.mp hstate1.claim
  have rlen : WordAt st2.data.dmem (off (ptr m0) gluedOff) (s.glued.size + 1).toUInt64 := by
    have hh := Match.wordAt_write hm2 (r := 1) (o := 752) rfl (by native_decide)
      (v := .bin .add .W64 (.reg .X21) (.lit 1)) (by native_decide)
    sym_simp at hh
    rw [show env1.regs .X21 = s.glued.size.toUInt64.toBitVec from congrArg UInt64.toBitVec hx21] at hh
    have he : UInt64.ofBitVec (s.glued.size.toUInt64.toBitVec + 1#64) = (s.glued.size + 1).toUInt64 := by
      change UInt64.ofBitVec (BitVec.ofNat 64 s.glued.size + BitVec.ofNat 64 1) = _
      rw [← BitVec.ofNat_add]
      rfl
    exact he ▸ hh
  have rla : EWAt st2.data.dmem (slot m0 s) (ewOf m0.dmem m0.regs.X1.toBitVec) := by
    apply NativeRustcVm.ewAt_iff.mpr
    refine ⟨?_, ?_, ?_⟩
    · have h := Match.wordAt_write hm2 (r := 2) (o := 0) rfl (by native_decide) (v := .load 3 0 8) (by native_decide)
      rw [Sym.eval, load_word (env := env1) (r := 3) (off := 0) (by rwa [BitVec.add_zero])] at h
      simpa using h
    · have h := Match.wordAt_write hm2 (r := 2) (o := 8) rfl (by native_decide) (v := .load 3 8 8) (by native_decide)
      rw [Sym.eval, load_word (env := env1) (r := 3) (off := 8) hla1] at h
      exact h
    · have h := Match.wordAt_write hm2 (r := 2) (o := 16) rfl (by native_decide) (v := .load 3 16 8) (by native_decide)
      rw [Sym.eval, load_word (env := env1) (r := 3) (off := 16) hla2] at h
      exact h
  have rfold : WordAt st2.data.dmem (off (slot m0 s) 24) s.alphas.size.toUInt64 := by
    have h := Match.wordAt_write hm2 (r := 2) (o := 24) rfl (by native_decide) (v := .load 1 24 8) (by native_decide)
    rw [Sym.eval, load_word (env := env1) (r := 1) (off := 24) hstate1.alphas.2.1] at h
    simpa only [Array.length_toList] using h
  have r22 := rv hm2 (r := .X22) (v := .load 1 0 8) rfl
  have r23 := rv hm2 (r := .X23) (v := .load 1 8 8) rfl
  have r24 := rv hm2 (r := .X24) (v := .load 1 16 8) rfl
  rw [Sym.eval, load_word (env := env1) (r := 1) (off := 0) (by rwa [BitVec.add_zero])] at r22
  rw [Sym.eval, load_word (env := env1) (r := 1) (off := 8) hc1] at r23
  rw [Sym.eval, load_word (env := env1) (r := 1) (off := 16) hc2] at r24
  simp only [PcOk, Nat.add_assoc, b1_next] at hpc2
  refine cont st2 hpc2.1 hpc2.2 ⟨hf2, hA', rlen, rla, rfold, hm2.regs .X0 _ rfl,
    (rv hm2 (r := .X1) rfl).trans (by simp [Sym.eval]; rfl), (rv hm2 (r := .X2) rfl).trans hx2,
    (rv hm2 (r := .X19) rfl).trans hx3, (rv hm2 (r := .X20) rfl).trans (by simp [Sym.eval]; rfl),
    (rv hm2 (r := .X21) rfl).trans hx21, r22, r23, r24,
    (rv hm2 (r := .X25) rfl).trans (by simp [Sym.eval]; rfl)⟩

end

end NativeRustcVmArm.Whir.GlueLevel
