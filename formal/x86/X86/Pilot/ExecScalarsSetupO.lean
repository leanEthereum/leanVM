module

public import X86.Pilot.ExecScalarsSetupDefs
public import X86.Pilot.ExecScalarsSetupWalks
public import X86.Pilot.ExecScalarsKeep
public import X86.Cfg.Tac2
public import X86.Pilot.ExecScalarsMemAt
public meta import X86.Code.F.Execute_execute_scalars
public meta import X86.Sym

/-!
# `cpu::execute::execute_scalars`: the check's loop walks keep the prologue; entry `i`'s name (`OOk`)

`okS`: a loop leaf writes nothing and keeps RSP, R12, R15, RBX, R14, so `Pro` carries over (`pro_post`). `entOk`:
an entry's bytes 0 to 24 are data memory as at the entry. `oOk`: 22 to 31.
-/

namespace X86.Pilot.ExecScalarsSetup

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemAt X86.Code.F.Execute_execute_scalars

@[expose] public section

variable [AllocModel] [XHost]

omit [AllocModel] in
/-- **`Pro` through a leaf that writes nothing.** -/
theorem pro_post {m : MachineData} {st st1 : MachineState} (hP : Pro m st) {R : List (BitVec 64 × Nat)}
    (hwf : (Env.ofMachine st.data R (fun _ => 0) 0).WF) {S : SState}
    (hm1 : Match (Env.ofMachine st.data R (fun _ => 0) 0) S st1.data) (hok : okS S = true) : Pro m st1 := by
  simp only [okS, keepS, Bool.and_eq_true, beq_iff_eq, List.all_cons, List.all_nil, Bool.and_true] at hok
  obtain ⟨hw, g1, g2, g3, g4, g5⟩ := hok
  have hf : SameOutside st.data.dmem st1.data.dmem fun _ => False :=
    (hm1.sameOutside_within hwf hw).mono fun _ ⟨_, hp, _⟩ => absurd hp List.not_mem_nil
  have hw8 : ∀ a, word st1.data.dmem a = word st.data.dmem a := fun _ => hf.word fun _ _ h => h
  exact ⟨(reg_of hm1 g1).trans hP.rsp, hP.cf.keep hf (fun _ _ _ _ h => h) hm1.df (hm1.kept hwf),
    (hP.same.trans hf).mono fun _ h => h.elim id False.elim, (hw8 _).trans hP.w24, (hw8 _).trans hP.w32,
    (hw8 _).trans hP.w40, (reg_of hm1 g2).trans hP.r12, (reg_of hm1 g3).trans hP.r15, (reg_of hm1 g4).trans hP.rbx,
    (reg_of hm1 g5).trans hP.r14⟩

omit [XHost] in
/-- Bytes apart from the window are not the frame's. -/
theorem out_fr {m : MachineData} (hs : Stk (1736 + cStk) m) {a : BitVec 64} {n : Nat} (hA : Apart a n (Wn m) nWn)
    (hnw : NoWrap a n) {i : Nat} (hi : i < n) : ¬InRange (Fr m) 1736 (a + BitVec.ofNat 64 i) := fun h => by
  obtain ⟨hk, he⟩ := inRange_eq h
  have := fr_win hs (o := 0) (n := 1736) (by decide) hk
  rw [at0, he] at this
  exact not_inRange_of_apart hA hnw (win_facts hs).1 hi this

omit [XHost] in
/-- **Entry `i`'s first 24 bytes**: mapped, not wrapping, as at the entry. -/
theorem entOk {m : MachineData} {st : MachineState} (he : EP m) (hP : Pro m st) {i : Nat} (hi : i < nStreams m) :
    (entA m i).toNat = (wit m).toNat + 48 * i ∧ Mapped st.data.dmem (entA m i) 24 ∧ NoWrap (entA m i) 24 ∧
      Agree m.dmem st.data.dmem (entA m i) 24 := by
  have hnw := he.wit.nw
  obtain ⟨hmE, hAE⟩ := he.wit.ent i hi
  have eE : (entA m i).toNat = (wit m).toNat + 48 * i := X86.Sym.toNat_add_ofNat _ _ (by omega)
  have hnwE : NoWrap (entA m i) 24 := by unfold NoWrap; omega
  exact ⟨eE, hmE.of_kept hP.cf.kept, hnwE, fun j hj => hP.same _ (out_fr he.stk hAE hnwE hj)⟩

/-- **Entry `i`'s name** (`OOk`). -/
theorem oOk {k : Nat} (hp : Placed code k) : OOk k := by
  intro m i st he hA
  have hP := hA.pro
  have hl := hA.lt
  have hnw := he.wit.nw
  have hn : nStreams m + 1 < 2 ^ 64 := by omega
  obtain ⟨eE, hmS, hnwE, hag⟩ := entOk he hP hl.2
  let E := Env.ofMachine st.data [(entA m i, 24)] (fun _ => 0) 0
  have hwf : E.WF := by
    refine Env.wf_of ?_ ?_
    · exact ⟨⟨hmS, hnwE⟩, trivial⟩
    · exact List.pairwise_singleton _ _
  have hrcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 i := hA.rcx
  have hrax : st.data.regs.get64 .rax = BitVec.ofNat 64 (nStreams m + 1) := hA.rax
  have hr14 : st.data.regs.get64 .r14 = wit m := hP.r14
  have hT : entT.eval E = entA m i := by
    have h1 : E.regs .rcx = BitVec.ofNat 64 i := hrcx
    have h2 : E.regs .r14 = wit m := hr14
    simp only [entT, Sym.eval, BinOp.apply, low_W64, ext_W64, h1, h2]
    have e3 : BitVec.ofNat 64 i + BitVec.ofNat 64 i * BitVec.ofNat 64 2 = BitVec.ofNat 64 (3 * i) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (a := i) (by omega), Nat.mod_eq_of_lt (a := 2) (by decide),
        Nat.mod_eq_of_lt (a := i * 2) (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [e3]
    unfold entA at'
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [shiftCount, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    have hs4 : (BitVec.toNat (low Width.W8 4#64) &&& shiftMask Width.W64) = 4 := by decide
    have hW : Width.W64.bits = 64 := rfl
    rw [hs4, hW, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (a := 3 * i) (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hm : Match E SO st.data := by
    match_with using [SO] [] []
  walk_open hp wO hwf hA.pc hm [hrcx, hrax] [hl, hn] as st1 hm1 hc1 hpc1
  have f := wO_f
  simp only [Bool.and_eq_true, beq_iff_eq, keepS, List.all_cons, List.all_nil, Bool.and_true] at f
  obtain ⟨⟨⟨⟨⟨g0, g1⟩, g2⟩, g3⟩, g4⟩, g5⟩ := f
  refine .done _ ⟨hpc1, pro_post hP hwf hm1 g0, ⟨by omega, hl.2⟩, ?_, (reg_of hm1 g5).trans hrax,
    (reg_of hm1 g2).trans hT, ?_, ?_⟩
  · rw [reg, reg_of hm1 g1]
    show BinOp.apply .add .W64 (st.data.regs.get64 .rcx) (BitVec.ofNat 64 1) = _
    rw [hrcx]
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat]
    exact (Nat.add_mod i 1 _).symm
  · rw [reg, reg_of hm1 g3]
    exact hr14.trans (by simp [entA, at'])
  · rw [reg, reg_of hm1 g4]
    show (Env.ofMachine st.data [(entA m i, 24)] (fun _ => 0) 0).load 0 16 8 = _
    rw [load_eq (r := 0) rfl hmS (by decide)]
    refine (hag.atR (o := 16) (by decide)).trans ?_
    unfold nameL
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl

end

end X86.Pilot.ExecScalarsSetup
