module

public import X86.Cfg.PoolSegW12

/-!
# The workers' segments: the counter

`seg_wCtr` (after a load of `counter`, to the claim or `fin`).
-/

namespace X86.Conc.Rel

open Std X86.Sym X86.End X86.Conc.Pool X86.Code.F.Stable_parallel_worker_main_b52f9916

@[expose] public section

theorem wW56_ok0 : (keepsR wW56.S0 [.rsp, .rbx, .r15] && wW56.S0.mem == []) = true := by decide +kernel

theorem wW56_ok1 : (keepsR wW56.S1 [.rsp, .rbx, .r15, .r12, .r13, .r14, .rbp] && wW56.S1.mem == [] &&
    wW56.S1.reg .rcx == some (.bin .sub .W64 (.reg .r13) (.reg .rax)) &&
    wW56.S1.reg .rax == some (.un .trunc .W32 (.bin .sub .W64 (.reg .r13) (.reg .rax))) &&
    wW56.S1.reg .rdx == some (.lit 0)) = true := by decide +kernel

theorem wW56_ok2 : (keepsR wW56.S2 [.rsp, .rbx, .r15, .r12, .r13, .r14, .rbp] && wW56.S2.mem == [] &&
    wW56.S2.reg .rcx == some (.bin .sub .W64 (.reg .r13) (.reg .rax)) &&
    wW56.S2.reg .rax == some (.bin .sub .W64 (.reg .r13) (.reg .rax)) &&
    wW56.S2.reg .rdx == some (.lit 0)) = true := by decide +kernel

theorem or_lt (x y : Nat) (h : (x ||| y) / 2 ^ 32 = 0) : x < 2 ^ 32 ∧ y < 2 ^ 32 := by
  have h1 : x ||| y < 2 ^ 32 := by omega
  exact ⟨lt_of_le_of_lt (Nat.left_le_or) h1, lt_of_le_of_lt (Nat.right_le_or) h1⟩

theorem ap_or64 (x y : BitVec 64) : BinOp.apply .or .W64 x y = x ||| y := by simp [BinOp.apply, low, ext]

theorem ap_shr32 (x : BitVec 64) : (BinOp.apply .shr .W64 x (BitVec.ofNat 64 32)).toNat = x.toNat / 2 ^ 32 := by
  have h : (32 &&& shiftMask Width.W64) = 32 := by decide +kernel
  simp [BinOp.apply, low, ext, shiftCount, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, h]

theorem sub_ofNat {n k : Nat} (hk : k < n) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n - BitVec.ofNat 64 k = BitVec.ofNat 64 (n - k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

variable [XHost]

theorem wCtr55 {c : Ctx} (hc : CtxOk c) (hp : Placed code c.kw) (hT0 : 0 < c.T) {d : WkD} {seen ctr : Nat}
    (hctr : ctr < 2 ^ 64) {s : MachineState} (hpc : s.pc = wA c.toEnv 56) (hB : WBase d seen 0 s)
    (hD : wDrain c true s) (hax : rq s .rax = BitVec.ofNat 64 ctr) :
    Eventually (lstepP c.toEnv (wW c.toEnv d) (wFr c.toEnv d)) (wGoal c d seen
      (if c.F.n ≤ ctr then .fin else .claim (batch (c.F.n - ctr) (4 * c.T)))
      (if c.F.n ≤ ctr then 94 else 76)) s := by
  have hs : 80 ≤ c.stk := by have := hc.stk; omega
  have hn64 := hc.nT
  have hT32 := hc.T32
  have hr13 : rq s .r13 = BitVec.ofNat 64 c.F.n := hD.2.2.1
  ok_split wW56_ok0 with hk0 hm0
  ok_split wW56_ok1 with hk1 hm1 hcx1 hax1 hdx1
  ok_split wW56_ok2 with hk2 hm2 hcx2 hax2 hdx2
  refine wsegP (reg := false) hs hp hpc nofun nofun hB.rsp hB.fs (L := []) (by simp) 0 wW56
    ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hcs, hpc'⟩ hfs ↦ .done _ ?_, fun st' ⟨hm, hcs, hpc'⟩ hfs ↦ ?_,
      fun st' ⟨hm, hcs, hpc'⟩ hfs ↦ ?_, trivial⟩
  · simp only [CondsOk, AllOf, and_true, SBool.eval, Sym.eval, wEnv, Env.ofMachine, X86.Auto.cmp_ult] at hcs
    have hnle : c.F.n ≤ ctr := by
      simp only [rq] at hax hr13
      rw [hax, hr13] at hcs
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hctr, Nat.mod_eq_of_lt (by omega : c.F.n < 2 ^ 64),
        Bool.not_eq_true', decide_eq_false_iff_not] at hcs
      omega
    simp only [hnle, ite_true]
    exact ⟨hpc', WBase.leaf0 hB hm hfs (by simp [keepsR] at hk0 ⊢; simp_all) hm0⟩
  · simp only [CondsOk, AllOf, and_true, SBool.eval, Sym.eval, wEnv, Env.ofMachine, X86.Auto.cmp_ult,
      X86.Auto.cmp_eq, beq_iff_eq] at hcs
    obtain ⟨hc3, hc1⟩ := hcs
    simp only [rq] at hax hr13
    have hlt : ctr < c.F.n := by
      rw [hax, hr13] at hc1
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hctr, Nat.mod_eq_of_lt (by omega : c.F.n < 2 ^ 64),
        Bool.not_eq_false', decide_eq_true_eq] at hc1
      exact hc1
    have hnle : ¬ c.F.n ≤ ctr := by omega
    simp only [hnle, ite_false]
    have hbp : s.data.regs.get64 .rbp = BitVec.ofNat 64 (4 * c.T) := hD.2.2.2
    have hn32 : c.F.n - ctr < 2 ^ 32 ∧ 4 * c.T < 2 ^ 32 := by
      rw [hax, hr13, hbp] at hc3
      simp only [X86.Auto.ap_sub, ap_or64, sub_ofNat hlt (by omega)] at hc3
      have h3 := congrArg BitVec.toNat hc3
      rw [ap_shr32, BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at h3
      exact or_lt _ _ (by simpa using h3)
    have hB1 := WBase.leaf0 hB hm hfs (by simp [keepsR] at hk1 ⊢; simp_all) hm1
    have hcx := hm.regs .rcx _ hcx1
    have hax2 := hm.regs .rax _ hax1
    simp only [Sym.eval, wEnv, Env.ofMachine, X86.Auto.ap_sub, trunc32, hax, hr13, sub_ofNat hlt (by omega)] at hcx hax2
    refine wDiv32 hc hp hpc' hB1 ⟨(rqw_keep hm hk1 (by simp)).trans hD.1, (rqw_keep hm hk1 (by simp)).trans hD.2.1,
      (rqw_keep hm hk1 (by simp)).trans hD.2.2.1, (rqw_keep hm hk1 (by simp)).trans hD.2.2.2⟩ (by omega) hn32.1
      hn32.2 hcx ?_ (rqw_lit hm hdx1)
    show st'.data.regs.get64 .rax = _
    have : (c.F.n - ctr) % 2 ^ 64 % 2 ^ 32 = c.F.n - ctr := by omega
    rw [hax2, BitVec.toNat_ofNat, this]
  · simp only [CondsOk, AllOf, and_true, SBool.eval, Sym.eval, wEnv, Env.ofMachine, X86.Auto.cmp_ult,
      X86.Auto.cmp_eq] at hcs
    obtain ⟨-, hc1⟩ := hcs
    simp only [rq] at hax hr13
    have hlt : ctr < c.F.n := by
      rw [hax, hr13] at hc1
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hctr, Nat.mod_eq_of_lt (by omega : c.F.n < 2 ^ 64),
        Bool.not_eq_false', decide_eq_true_eq] at hc1
      exact hc1
    have hnle : ¬ c.F.n ≤ ctr := by omega
    simp only [hnle, ite_false]
    have hB1 := WBase.leaf0 hB hm hfs (by simp [keepsR] at hk2 ⊢; simp_all) hm2
    have hcx := hm.regs .rcx _ hcx2
    have hax2 := hm.regs .rax _ hax2
    simp only [Sym.eval, wEnv, Env.ofMachine, X86.Auto.ap_sub, hax, hr13, sub_ofNat hlt (by omega)] at hcx hax2
    exact wDiv64 hc hp hpc' hB1 ⟨(rqw_keep hm hk2 (by simp)).trans hD.1, (rqw_keep hm hk2 (by simp)).trans hD.2.1,
      (rqw_keep hm hk2 (by simp)).trans hD.2.2.1, (rqw_keep hm hk2 (by simp)).trans hD.2.2.2⟩ (by omega)
      (by omega) hcx hax2 (rqw_lit hm hdx2)

end

end X86.Conc.Rel
