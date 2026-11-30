module

public import X86.Pilot.BSNzWalkKit

/-!
# `deferred::bytecode_sums`: to the result loop

The walk `w200` (its leaf of a zero width, to 229, refuted): the result's pointer spilled at 56, the
accumulator's capacity at 64, `rbx` at element 0's second word: to `L217` at element 0 (`nz200`).
-/

namespace X86.Pilot.BS

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Deferred_bytecode_sums
open X86.Pilot.BSWalks

@[expose] public section

variable [XHost] [AllocModel]

omit [XHost] [AllocModel] in
theorem ws_av56 (m : MachineData) : wordsAvoid (ws m) 0 240 [(0, 56, 72)] = true := rfl

/-- **To the result loop**: `L217` at element 0. -/
theorem nz200 {k D : Nat} : Nz200 k D := fun ⟨hp, _⟩ m hpre w a r st h => by
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  obtain ⟨hBm, hBn, hBg⟩ := B_ok hpre
  have hal := B_al hpre
  have hk := h.rf.nf.cf.kept
  have hk0 : 232 ≤ Kw D + 224 := by unfold Kw; omega
  let E := Env.ofMachine st.data [(B m, 240)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hBm.of_kept hk, hBn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = B m + BitVec.ofNat 64 16 := h.rf.nf.rsp
  have hl : ∀ o, o + 8 ≤ 240 → E.load 0 o 8 = word st.data.dmem (B m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq rfl (hBm.of_kept hk) ho
  have hl24 : E.load 0 24 8 = r := (hl 24 (by decide)).trans h.hd.2.1
  have hl32 : E.load 0 32 8 = BitVec.ofNat 64 0 := (hl 32 (by decide)).trans h.hd.2.2
  have hm : Match E S200 st.data := by match_with using [S200] [hrsp, h.r13] [hal]
  have hcR : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .r12) (.reg .r12)) (.lit 0)).eval E = true → False :=
    fun hc => by
      have hc' : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (st.data.regs.get64 .r12) (st.data.regs.get64 .r12))
        (BitVec.ofNat 64 0) = true := hc
      rw [andZ, h.r12, eqN] at hc'
      exact absurd hc' (by decide)
  ok_split w200_ok with a0kp a0bp a0sp a0r13 a0r14 a0mem a0rg c3kp c3ax c3bx c3si c3bp c3sp c3r12 c3r13 c3r14 c3l56
    c3l64 c3ww c3rg
  walk_open hp w200 hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  · exact (hcR hc1.1).elim
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hBn' := hBn
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B m + BitVec.ofNat 64 56) 16) :=
    hm1.sameOutside_range hwf c3ww (r := 0) (sz := 240) (lo := 56) (hi := 72) rfl (hBn'.mono (by decide)) (by decide)
  have hf1B : SameOutside st.data.dmem st1.data.dmem (InRange (B m) 232) := hf1.mono fun q hq => by
    rw [inRange_iff (by rw [fa0 hpre (by decide)]; omega_only [h0, h1, hk0]), fa0 hpre (by decide)] at hq
    rw [inRange_iff (by omega_only [hB, h0, h1, hk0]), hB]
    omega_only [hq]
  have hcf1 : CallFrame m (B m) (ws m) st1.data :=
    X86.Cfg.CallFrame.walk1 h.rf.nf.cf hm1 hwf c3ww (r := 0) (sz := 240) rfl (ws_av56 m) rfl
  have hsp1 : rspOf st1.data = B m + BitVec.ofNat 64 16 := (reg_of hm1 c3sp).trans (eval_ptr rfl 16)
  have hfo : ∀ o, (16 ≤ o ∧ o + 8 ≤ 56 ∨ 72 ≤ o) → o + 8 ≤ 240 →
      word st1.data.dmem (B m + BitVec.ofNat 64 o) = word st.data.dmem (B m + BitVec.ofNat 64 o) := fun o ho1 ho2 => by
    have e1 := fa0 hpre (o := o) (by omega_only [ho2])
    refine keepW hf1 (by omega_only [e1, h0, h1, ho2, hk0]) fun q hq => ?_
    rw [inRange_iff (by rw [fa0 hpre (by decide)]; omega_only [h0, h1, hk0]), fa0 hpre (by decide)] at hq
    rw [e1]
    omega_only [hq, ho1, h0, hk0]
  have hw : ∀ o, o + 8 ≤ 240 → word st1.data.dmem (B m + BitVec.ofNat 64 o) = (loadSym w200.S1.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 240) (by rw [c3rg]; rfl) rfl ho
  have hf1W : SameOutside st.data.dmem st1.data.dmem (InRange (W D m) (Kw D + 224)) :=
    hf1B.mono fun _ hq => frame_in hpre hq
  refine .done _ ⟨hpc1, ⟨h.rf.walk hpre hf1W hk1 hsp1 hcf1 fun o ho => hfo o (.inr (by omega_only [ho]))
      (by omega_only [ho]),
    h.rb.walk hpre hf1W hk1, ⟨(hfo 16 (by decide) (by decide)).trans h.hd.1,
      (hfo 24 (by decide) (by decide)).trans h.hd.2.1, (hfo 32 (by decide) (by decide)).trans h.hd.2.2⟩,
    by rw [hw 56 (by decide), c3l56]; exact hl24, by rw [hw 64 (by decide), c3l64]; exact h.rbx, ?_,
    (reg_of hm1 c3r13).trans (eval_ptr rfl 112), (reg_all hm1 c3kp (by simp)).trans h.r15⟩, by decide,
    fun t' ht' => absurd ht' (Nat.not_lt_zero _), (reg_of hm1 c3si).trans (h.r15.trans (BitVec.add_zero a).symm),
    ?_, ?_⟩
  · rw [reg_of hm1 c3bp]
    show BinOp.apply .add .W64 (BinOp.apply .add .W64 (BinOp.apply .shr .W64 (BinOp.apply .add .W64
      (BinOp.apply .shl .W64 (st.data.regs.get64 .r12) (BitVec.ofNat 64 5)) (BitVec.ofNat 64 18446744073709551584))
      (BitVec.ofNat 64 5)) (E.load 0 32 8)) (BitVec.ofNat 64 1) = _
    rw [h.r12, hl32]
    decide +kernel
  · rw [reg_of hm1 c3bx]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (BinOp.apply .add .W64 (BinOp.apply .shl .W64 (E.load 0 32 8)
      (BitVec.ofNat 64 4)) (E.load 0 24 8)) = _
    have e0 : BinOp.apply .shl .W64 (BitVec.ofNat 64 0) (BitVec.ofNat 64 4) = BitVec.ofNat 64 0 := by decide +kernel
    rw [hl32, hl24, e0]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.zero_add, BitVec.add_comm]
    try rfl
  · rw [reg_of hm1 c3r12]
    show BinOp.apply .shl .W64 (st.data.regs.get64 .r12) (BitVec.ofNat 64 5) = _
    rw [h.r12]
    decide +kernel

end

end X86.Pilot.BS
