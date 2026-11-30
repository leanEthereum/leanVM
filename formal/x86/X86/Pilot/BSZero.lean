module

public import X86.Pilot.BSZero6

/-!
# `deferred::bytecode_sums`: the zero point's branch

`z177`: a turn of the copy (walk `w177`), by `turn` or `exit`; `zeroLoop`: the copy to the return; `zeroOk`: the
branch (`ZeroOk`), `malloc`, `reserve`, the copy.
-/

namespace X86.Pilot.BS

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Deferred_bytecode_sums
open X86.Pilot.BSWalks

@[expose] public section

variable [AllocModel] [XHost]

/-- **A turn of the copy.** -/
theorem z177 {k D : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre D m) {p : BitVec 64} {t : Nat}
    (st : MachineState) (h : A177 k D m p t st) :
    Eventually stepX (fun st' => A177 k D m p (t + 1) st' ∨ Done D m st') st := by
  have hal := B_al hpre
  have hwf := wf177 hpre h (fun _ => 0) 0
  have hrsp : st.data.regs.get64 .rsp = B m + BitVec.ofNat 64 16 := h.zf.rsp
  have hr14 := h.r14
  have hr15 : st.data.regs.get64 .r15 = tP m := h.zf.r15
  have hr13 : st.data.regs.get64 .r13 = outOf m := h.zf.r13
  have hrdx := h.rdx
  have hrcx := h.rcx
  have hlt := h.lt
  have hmul : BitVec.ofNat 64 (16 * t) = BitVec.ofNat 64 (8 * t) * BitVec.ofNat 64 2 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have hm : Match (EX m p t st) S177 st.data := by
    match_with using [S177, R177] [hrsp, hr14, hr15, hr13, hrdx, hrcx] [hal]
    · rw [hr14]; exact (eval_ptr rfl 16).symm
    · rw [hrsp]; exact (eval_ptr rfl 16).symm
    · show BinOp.apply .add .W64 (st.data.regs.get64 .r15) (st.data.regs.get64 .rdx) = _
      rw [hr15, hrdx, Env.base_eq (b := tP m + BitVec.ofNat 64 (8 * t)) (n := 8) rfl,
        show BitVec.ofInt 64 0 = 0 from rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact (BitVec.add_zero _).symm
    · show BinOp.apply .add .W64 (st.data.regs.get64 .rcx)
        (BinOp.apply .mul .W64 (st.data.regs.get64 .rdx) (BitVec.ofNat 64 2)) = _
      rw [hrcx, hrdx, Env.base_eq (b := p + BitVec.ofNat 64 (16 * t)) (n := 16) rfl,
        show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, hmul]
      simp only [BinOp.apply, low_W64, ext_W64]
      ac_rfl
    · show st.data.regs.get64 .r13 = _
      rw [hr13, Env.base_eq (b := outOf m) (n := 24) rfl, show BitVec.ofInt 64 0 = 0 from rfl]
      exact (BitVec.add_zero _).symm
  have hbig := hpre.big
  have l1 : (EX m p t st).load 1 0 8 = tw m t := by
    rw [load_eq (r := 1) (off := 0) rfl (hwf.mapped 1 _ _ rfl) (by decide), BitVec.add_zero]
    exact tw_eq hpre h.zf (by omega)
  have hT : T177 k D m p t st := ⟨h, hm, l1⟩
  walk_open hp w177 hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  · have hc : (!(CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 8) (st.data.regs.get64 .rdx))
        (BitVec.ofNat 64 8192))) = true := hc1.1
    rw [hrdx, c8192 hlt] at hc
    exact .done _ (.inl (turn hpre hT hm1 hpc1 (by simp at hc; omega)))
  · have hc : (!(CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 8) (st.data.regs.get64 .rdx))
        (BitVec.ofNat 64 8192))) = false := hc1.1
    rw [hrdx, c8192 hlt] at hc
    exact .done _ (.inr (exit hpre hT hm1 hpc1 (by simp at hc; omega)))

/-- **The copy**: from its head, to the return. -/
theorem zeroLoop {k D : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre D m) {p : BitVec 64} {t : Nat}
    {st : MachineState} (h : A177 k D m p t st) : Eventually stepX (Done D m) st :=
  Sym.loop (Q := Done D m) (fun r st => ∃ t, r = 1024 - t ∧ A177 k D m p t st)
    (fun _ st ⟨t, hr, ht⟩ => Eventually.mono (z177 hp hpre st ht) fun _ h' =>
      h'.elim (fun h' => .inr ⟨_, by have := ht.lt; have := h'.lt; omega, t + 1, rfl, h'⟩) .inl) ⟨t, rfl, h⟩

/-- **The zero point's branch.** -/
theorem zeroOk {k D : Nat} : ZeroOk k D := fun hp hc _ hpre st h =>
  Eventually.bind (z154 hp hc hpre st h) fun st1 ⟨_, h1⟩ =>
    Eventually.bind (z159 hp hc hpre st1 h1) fun st2 h2 =>
      Eventually.bind (z169 hp hpre st2 h2) fun _ h3 => zeroLoop hp hpre h3

end

end X86.Pilot.BS
