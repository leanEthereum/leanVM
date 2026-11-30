module

public import X86.Pilot.ToBytesLModel
public import X86.Pilot.ToBytesWalksL1
public meta import X86.Code.F.To_bytes
public meta import X86.Sym

/-!
# `write_phase`: a turn of the nodes' binary search

`bs2`: from `A442 b s`, `w442` probes node `b + s / 2`'s key (`bsLoop_step`): the search's head again with the
smaller size, or its last probe.
-/

namespace X86.Pilot.ToBytes

open X86.Sym X86.Code.F.To_bytes X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Cfg
open X86.Pilot.ToBytesWalksA X86.Pilot.ToBytesSort X86.Pilot.ToBytesSearch

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **A turn of the nodes' search.** -/
theorem bs2 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (p : Nat) (c q : BitVec 64) (l : Nat)
    (nb : BitVec 64) (t b s : Nat) (st : MachineState) (hA : A442 k m p c q l nb t b s st) : Eventually (stepX)
    (fun st' => (∃ b' s', s' < s ∧ A442 k m p c q l nb t b' s' st') ∨ A453 k m p c q l nb t st') st := by
  have hwin := hpre.win
  obtain ⟨hB, -, hE, hal, hV⟩ := gT hwin
  have hM := hA.mid
  have hk := hM.cf.kept
  obtain ⟨fM, fN, fG⟩ := frameT hwin hk
  obtain ⟨fM0, -, -⟩ := frameT hwin (Kept.refl m.dmem)
  have hnb := hA.nbuf
  have hbf := hnb.buf
  have hle := hnb.le
  have hnw := hbf.nw
  unfold NoWrap at hnw
  have hs2 := hA.s2
  have hbs := hA.bs
  have hmid : b + s / 2 < (nodesOf m p l).length := by omega
  obtain ⟨jM, jN, -⟩ := hbf.slot (o := 40 * (b + s / 2)) (l := 8) (by omega) (by decide)
  have a1 := hbf.apart (o := 40 * (b + s / 2)) (l := 8) (by omega) (by decide) fM0 (by decide)
  unfold Apart at a1
  let E := Env.ofMachine st.data [(B G m, 288), (nb + BitVec.ofNat 64 (40 * (b + s / 2)), 8)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨fM, fN⟩, ⟨jM, jN⟩] [a1]
  have hsl : s < 2 ^ 64 := by omega
  have hm : Match E S442 st.data := by
    match_with using [S442] [hA.rsp, hA.regs.r13, hA.regs.r14] [hal]
    · show BinOp.apply .add .W64 (st.data.regs.get64 .r12) (BinOp.apply .mul .W64 (BinOp.apply .add .W64
        (BinOp.apply .add .W64 (BinOp.apply .shr .W64 (st.data.regs.get64 .rcx) (BitVec.ofNat 64 1))
        (st.data.regs.get64 .rdx)) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (BinOp.apply .shr .W64
        (st.data.regs.get64 .rcx) (BitVec.ofNat 64 1)) (st.data.regs.get64 .rdx)) (BitVec.ofNat 64 4)))
        (BitVec.ofNat 64 8)) = _
      rw [hA.tr.r12, hA.rcx, hA.rdx, shr1 hsl, addN, mulN, addN, mulN,
        Env.base_eq (b := nb + BitVec.ofNat 64 (40 * (b + s / 2))) (n := 8) rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
      simp only [BinOp.apply, low_W64, ext_W64]
      congr 2
      omega
  have q0 : E.load 1 0 8 = BitVec.ofNat 64 (nAt m p l (b + s / 2)) := by
    rw [load_eq (r := 1) rfl jM (by decide), BitVec.add_zero]
    exact (hnb.el _ hmid).key
  have hx : nAt m p l t ^^^ 1 < 2 ^ 32 := Nat.xor_lt_two_pow (lkey_lt hpre hA.lt l t) (by decide)
  have hy := lkey_lt hpre hA.lt l (b + s / 2)
  have hrcx := hA.rcx
  have hsub : BinOp.apply .sub .W64 (BitVec.ofNat 64 s) (BitVec.ofNat 64 (s / 2)) = BitVec.ofNat 64 (s - s / 2) :=
    subN (by omega)
  -- the probe: the key searched below the probed one
  have hcmp : ∀ st1 : MachineState, Match E w442.S0 st1.data → (w442.S0.reg .rdx = some (.ite (.and (.not (.cmp .ult
      .W64 (.load 1 0 8) (.reg .rax))) (.not (.cmp .eq .W64 (.load 1 0 8) (.reg .rax)))) (.reg .rdx) (.bin .add .W64
      (.bin .shr .W64 (.reg .rcx) (.lit 1)) (.reg .rdx)))) →
      st1.data.regs.get64 .rdx = BitVec.ofNat 64 (if nAt m p l t ^^^ 1 < nAt m p l (b + s / 2) then b
        else b + s / 2) := by
    intro st1 hm1 h15
    rw [reg_of hm1 h15]
    show (if (!CmpOp.apply .ult .W64 (E.load 1 0 8) (st.data.regs.get64 .rax) &&
      !CmpOp.apply .eq .W64 (E.load 1 0 8) (st.data.regs.get64 .rax)) = true then st.data.regs.get64 .rdx
      else BinOp.apply .add .W64 (BinOp.apply .shr .W64 (st.data.regs.get64 .rcx) (BitVec.ofNat 64 1))
        (st.data.regs.get64 .rdx)) = _
    rw [ugt, q0, hA.rax, hA.rdx, hrcx, shr1 hsl, addN, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    by_cases hlt : nAt m p l t ^^^ 1 < nAt m p l (b + s / 2)
    · simp only [hlt, decide_true, ↓reduceIte]
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      congr 1
      omega
  ok_split w442_ok with a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  walk_open hp w442 hwf hA.ip hm [hrcx, shr1 hsl, hsub] [hsl, hbs] as st1 hm1 hc1 hpc1
  · -- the search goes on
    have hgt : 2 ≤ s - s / 2 := by leaf_only hc1 [hrcx, shr1 hsl, hsub] [hsl, hbs]
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf a9
    have hww : writesWithin w442.S0 [] = true := by simp only [writesWithin, a9, List.all_nil]
    have hrun := hA.run
    rw [bsLoop_step (by omega)] at hrun
    refine .done _ (.inl ⟨_, s - s / 2, by omega, hpc1, hA.lt, hA.hl, hA.ht, hgt, ?_, hrun,
      (reg_of hm1 a6).trans (eval_ptr rfl 16), (keepR hm1 a1 (by simp)).trans hA.rax, hcmp st1 hm1 a3, ?_,
      by rw [hd]; exact hA.sib,
      ⟨(keepR hm1 a1 (by simp)).trans hA.tr.rbp, (keepR hm1 a1 (by simp)).trans hA.tr.r15,
        (keepR hm1 a1 (by simp)).trans hA.tr.rbx, (keepR hm1 a1 (by simp)).trans hA.tr.r12⟩,
      ⟨(reg_of hm1 a7).trans (eval_ptr rfl 64), (reg_of hm1 a8).trans (eval_ptr rfl 120)⟩,
      Mid.walk0 hwin hM hm1 hwf hww rfl rfl rfl, hd ▸ hA.dv, hd ▸ hnb, hA.apQ⟩)
    · split <;> omega
    · rw [reg_of hm1 a2]
      show BinOp.apply .sub .W64 (st.data.regs.get64 .rcx) (BinOp.apply .shr .W64 (st.data.regs.get64 .rcx)
        (BitVec.ofNat 64 1)) = _
      rw [hrcx, shr1 hsl, hsub]
  · -- the last probe
    have hle1 : s - s / 2 ≤ 1 := by
      have h0 : (!CmpOp.apply .ult .W64 (BinOp.apply .sub .W64 (st.data.regs.get64 .rcx) (BinOp.apply .shr .W64
        (st.data.regs.get64 .rcx) (BitVec.ofNat 64 1))) (BitVec.ofNat 64 1) && !CmpOp.apply .eq .W64
        (BinOp.apply .sub .W64 (st.data.regs.get64 .rcx) (BinOp.apply .shr .W64 (st.data.regs.get64 .rcx)
        (BitVec.ofNat 64 1))) (BitVec.ofNat 64 1)) = false := hc1.1
      rw [ugt, hrcx, shr1 hsl, hsub, decide_eq_false_iff_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)] at h0
      omega
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf a9
    have hww : writesWithin w442.S0 [] = true := by simp only [writesWithin, a9, List.all_nil]
    have hrun := hA.run
    rw [bsLoop_step (by omega), bsLoop_one hle1] at hrun
    refine .done _ (.inr ⟨hpc1, hA.lt, hA.hl, hA.ht, (reg_of hm1 a6).trans (eval_ptr rfl 16),
      (keepR hm1 a1 (by simp)).trans hA.rax, (hcmp st1 hm1 a3).trans (by rw [hrun]), by rw [hd]; exact hA.sib,
      ⟨(keepR hm1 a1 (by simp)).trans hA.tr.rbp, (keepR hm1 a1 (by simp)).trans hA.tr.r15,
        (keepR hm1 a1 (by simp)).trans hA.tr.rbx, (keepR hm1 a1 (by simp)).trans hA.tr.r12⟩,
      ⟨(reg_of hm1 a7).trans (eval_ptr rfl 64), (reg_of hm1 a8).trans (eval_ptr rfl 120)⟩,
      Mid.walk0 hwin hM hm1 hwf hww rfl rfl rfl, hd ▸ hA.dv, hd ▸ hnb, hA.apQ⟩)

end

end

end X86.Pilot.ToBytes
