module

public import X86.Pilot.ProjDiv9
public import X86.Pilot.ProjS92
public meta import X86.Code.F.Project
public meta import X86.Sym

/-!
# `Terms::project`: the loop's head

`w99`: `n_ranges` (nonzero: its trap never runs) to R9, the task to RAX, to the division (`step99`, `A106`: the task's
sequence and range). The loop's arithmetic: the next part (`nxt24`, `eq24`), a subtraction without borrow (`subN`).
-/

namespace X86.Pilot.Proj

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Project X86.Pilot.ProjWalks

@[expose] public section

theorem nxt24 (q : BitVec 64) (j : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 24) (q + BitVec.ofNat 64 (24 * j)) = q + BitVec.ofNat 64 (24 * (j + 1)) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * j + 24 = 24 * (j + 1) by omega]

theorem ne24 {p : BitVec 64} {a b : Nat} (h : a < b) (h0 : 0 < a) (hp : p.toNat + b ≤ 2 ^ 64) :
    p + BitVec.ofNat 64 a ≠ p + BitVec.ofNat 64 b := fun he => by
  have e := congrArg BitVec.toNat he
  rw [toNat_add_ofNat _ _ (by omega), BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega)] at e
  by_cases hb : p.toNat + b < 2 ^ 64
  · rw [Nat.mod_eq_of_lt hb] at e
    omega
  · rw [show p.toNat + b = 2 ^ 64 by omega, Nat.mod_self] at e
    omega

/-- The loop's test: another part unless the next is the end. -/
theorem eq24 {p : BitVec 64} {t T : Nat} (hp : p.toNat + 24 * T ≤ 2 ^ 64) (ht : t < T) :
    CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 24) (p + BitVec.ofNat 64 (24 * t)))
      (p + BitVec.ofNat 64 (24 * T)) = decide (t + 1 = T) := by
  rw [nxt24]
  by_cases hj : t + 1 = T
  · rw [hj]
    simp only [CmpOp.apply, low_W64, beq_self_eq_true, decide_true]
  · have hne := ne24 (p := p) (a := 24 * (t + 1)) (b := 24 * T) (by omega) (by omega) (by omega)
    simp only [CmpOp.apply, low_W64, hj, decide_false]
    exact beq_false_of_ne hne

theorem subN {a b : Nat} (h : b ≤ a) (ha : a < 2 ^ 64) :
    BinOp.apply .sub .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a - b) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show a - b < 2 ^ 64 by omega),
    show 2 ^ 64 - b + a = 2 ^ 64 + (a - b) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (show a - b < 2 ^ 64 by omega)]

theorem mem24 {m : MachineData} {c q : BitVec 64} : (24, BitVec.ofNat 64 (nR m)) ∈ ws5 m c q := by
  simp [ws5, ws4, ws3]

section
variable [AllocModel] [XHost]

/-- **After the division** (106): task `t`'s sequence in RAX, its range in RDX. -/
structure A106 (k : Nat) (X : PIx) (m : MachineData) (p c q : BitVec 64) (d0 : DataMem) (t : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 106)
  lm : LM m c q d0 st.data
  lr : LR m p q t st.data
  rows : RowsAt X m q t 0 st.data.dmem
  lt : t < tot m
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (t / nR m)
  rdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 (t % nR m)

/-- **The loop's head to after the division.** -/
theorem step99 {D k : Nat} {X : PIx} (hp : Placed code k) {m : MachineData} (h : Pre D X m) {p c q : BitVec 64}
    {d0 : DataMem} {t : Nat} {st : MachineState} (hH : H99 k X m p c q d0 t st) :
    Eventually stepX (A106 k X m p c q d0 t) st := by
  obtain ⟨b0m, b0n, -, -, -⟩ := reg0 h
  have b0m' := b0m.of_kept hH.lm.cf.kept
  let E := Env.ofMachine st.data [(B m, 168)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨b0m', b0n⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = B m + BitVec.ofNat 64 8 := hH.lm.rsp
  have hm : Match E S99 st.data := by match_with using [S99] [hrsp] []
  have h24 : E.load 0 24 8 = BitVec.ofNat 64 (nR m) :=
    (load_eq (r := 0) rfl b0m' (by decide)).trans (hH.lm.cf.words _ mem24)
  have hn0 := nR_pos m
  have hn64 : nR m < 2 ^ 64 := Nat.lt_of_le_of_lt (nR_le m) (nB_lt m)
  have tC := h.totC
  have t64 : t < 2 ^ 64 := by have := hH.lt; omega_only [this, tC]
  ok_split w99_ok with a_cs a_k a_sp a_9 a_mem a_rg b_cs b_k b_ax b_dx b_sp b_9 b_mem b_rg
  walk_open hp w99 hwf hH.pc hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    have c1 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (E.load 0 24 8) (E.load 0 24 8)) (BitVec.ofNat 64 0) =
      true := hc1.1
    rw [andZ, h24] at c1
    exact trapRef (E := E) (s := .lit (nR m)) rfl hn0 hn64 c1
  · have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf b_mem
    have hcx : st1.data.regs.get64 .rcx = BitVec.ofNat 64 t := (reg_all hm1 b_k (by simp)).trans hH.lr.rcx
    refine Eventually.mono (div105 hp (Bf := B m) (by rw [hd]; exact b0m') b0n hpc1
      ((reg_of hm1 b_sp).trans (eval_ptr rfl 8)) ((reg_of hm1 b_ax).trans hH.lr.rcx) (reg_of hm1 b_dx)
      ((reg_of hm1 b_9).trans ((evLoad _ _ _ _).trans h24)) t64 hn0 hn64) fun st2 ⟨hpc2, hax2, hdx2, hk2, hsp2, hd2,
        hdf2⟩ => ?_
    have kc : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st.data.regs.get64 r := fun r hr => by
      rw [hk2 r (by revert hr; cases r <;> simp [calleeSaved, kd9])]
      exact reg_cs hm1 b_cs hr
    have hd' : st2.data.dmem = st.data.dmem := hd2.trans hd
    refine ⟨hpc2, ⟨hsp2, ⟨by rw [hd']; exact hH.lm.cf.words, hdf2.trans (hm1.df.trans hH.lm.cf.df),
      by rw [hd']; exact hH.lm.cf.kept⟩, by rw [hd']; exact hH.lm.same, by rw [hd']; exact hH.lm.kept⟩,
      ⟨(hk2 .rcx (by simp [kd9])).trans hcx,
        (hk2 .r8 (by simp [kd9])).trans ((reg_all hm1 b_k (by simp)).trans hH.lr.r8),
        (kc .r12 rfl).trans hH.lr.r12, (hk2 .rsi (by simp [kd9])).trans ((reg_all hm1 b_k (by simp)).trans hH.lr.rsi),
        (hk2 .rdi (by simp [kd9])).trans ((reg_all hm1 b_k (by simp)).trans hH.lr.rdi), (kc .rbp rfl).trans hH.lr.rbp,
        (kc .r14 rfl).trans hH.lr.r14, (kc .r15 rfl).trans hH.lr.r15⟩, by rw [hd']; exact hH.rows, hH.lt, hax2,
      hdx2⟩

end

end

end X86.Pilot.Proj
