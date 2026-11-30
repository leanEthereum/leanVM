module

public import X86.Pilot.FvPGOpGrow

/-!
# `leanvm_fv_prove`'s guest: the vector not full, and `grow_one`'s precondition

`noGrow`: `w92`'s leaf at 119 (the length below the capacity). `growPre_at`: `grow_one`'s precondition at `w92`'s call
leaf (the vector full: its block fresh since the entry, apart from the callee's window).
-/

namespace X86.Pilot.FvPG

open X86 X86.Sym X86.Code X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn X86.Pilot.FvPOut X86.Pilot.FvPGOpWalks
open X86.Code.F.Leanvm_fv_prove (code jumps)

@[expose] public section

theorem RegsOp.of_eq {d d' : MachineData} {w : List Nat} (h : RegsOp d w)
    (he : ∀ r ∈ recRs, reg d' r = reg d r) : RegsOp d' w :=
  h.congr (by rw [he .rcx (by simp [recRs])]) (by rw [he .rdx (by simp [recRs])]) (he .rsi (by simp [recRs]))
    (by rw [he .rdi (by simp [recRs])]) (by rw [he .r8 (by simp [recRs])]) (by rw [he .r15 (by simp [recRs])])
    (by rw [he .r11 (by simp [recRs])]) (by rw [he .r14 (by simp [recRs])]) (by rw [he .rbx (by simp [recRs])])
    (by rw [he .r10 (by simp [recRs])]) (by rw [he .r9 (by simp [recRs])])

section
variable [XHost] [AllocModel] {k K Kn Kc : Nat} {M : Ms} {m : MachineData}

omit [AllocModel] in
/-- `fullS`: R13 against the capacity's word. -/
theorem fullS_eval (env : Sym.Env) : fullS.eval env = !(env.regs .r13 == env.load 0 496 8) := by
  simp [fullS, SBool.eval, CmpOp.apply, Sym.eval]

omit [XHost] in
/-- The length is `i`, below `2 ^ 32`. -/
theorem len_i {i : Nat} {hd : List Nat} {ops : List (List Nat)} {rest : List UInt8} {d : MachineData}
    (h : LS m i hd ops rest d) : lenAt d.dmem (fa m 480) = i ∧ i < 2 ^ 32 :=
  ⟨h.ops.len.trans (ops_len h.run), Nat.lt_trans h.lt (hd_lt32 h.run 1)⟩

omit [XHost] [AllocModel] in
/-- R13 against the capacity: `i` against the capacity. -/
theorem r13_cap {i : Nat} (hi : i < 2 ^ 32) {d : MachineData} :
    BitVec.ofNat 64 i = word d.dmem (fa m 480) ↔ i = capAt d.dmem (fa m 480) := by
  unfold capAt
  constructor
  · intro e; rw [← e, BitVec.toNat_ofNat]; omega
  · intro e; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, ← e]; omega

/-- **The vector not full**: `w92`'s leaf at 119. -/
theorem noGrow (hpre : Pre K Kn M m) {i : Nat} {hd : List Nat} {ops : List (List Nat)} {rest : List UInt8}
    {st : MachineState} (hA : A92 k K m i hd ops rest st) {ret : BitVec 64} {st1 : MachineState}
    (hm1 : Match (E m st.data ret) w92.S0 st1.data) (hpc1 : st1.pc = Host.addrOf (k + 119))
    (hc : fullS.eval (E m st.data ret) = true) : A119 k K m i hd ops rest st1 := by
  have hB := hA.bd
  have hk := hB.kept
  have hwf := E_wf hpre hk ret
  ok_split f92 with s0sp s0m s0rg s0k s1sp s1rg s1di s1k s1bx s1bp s1r14 s1r15 s1ww l40 l32 l56 l96 l112 l80 l72
  have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf s0m
  have kr : ∀ r ∈ (Reg64.rbp :: .r12 :: .r13 :: recRs), reg st1.data r = reg st.data r := fun r hr =>
    keepR_reg hm1 s0k hr
  have hsp1 : rspOf st1.data = G m :=
    (hm1.regs .rsp _ s0sp).trans ((E_base _ _ _ 16).trans (by bv_omega))
  obtain ⟨hli, hi⟩ := len_i hA.ls
  have hne : i ≠ capAt st.data.dmem (fa m 480) := fun e => by
    rw [fullS_eval] at hc
    have h13 : (E m st.data ret).regs .r13 = BitVec.ofNat 64 i := hA.r13
    rw [h13, show (E m st.data ret).load 0 496 8 = word st.data.dmem (fa m 480) from
      E_load hpre hk ret (o := 480) (by decide), (r13_cap hi).mpr e] at hc
    simp at hc
  have hle := hA.ls.ops.vec.le
  refine ⟨hpc1, body_same hB st1.pc hd1 hsp1 hm1.df, hA.ls.dmem hd1, by rw [hd1]; omega, ?_, ?_, ?_, hA.len, hA.ok,
    by rw [hd1]; exact hA.rd, hA.regs.of_eq fun r hr => kr r (by simp [hr])⟩
  · rw [kr .rbp (by simp), hA.rbp, hd1]; unfold ptrAt; rw [FvPNode.fa_add]
  · rw [kr .r12 (by simp)]; exact hA.r12
  · rw [kr .r13 (by simp)]; exact hA.r13

end

end

end X86.Pilot.FvPG
