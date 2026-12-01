module

public import X86.Pilot.WdcEntryKit

/-!
# `derive_config`'s entry: the shape checks and their error, then the table's read
-/

namespace X86.Pilot.WdcEntry

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Cfg X86.Code.F.Whir_derive_config_72b21fcd
open X86.Pilot.WdcWalks X86.Pilot.WdcModel X86.Pilot.WdcKit X86.Pilot.WdcEntryKit

@[expose] public section

/-- `log_n - 16 < 15`, as the entry's check reads it. -/
theorem c_n30 (x : BitVec 64) (h : 16 ≤ x.toNat) : CmpOp.apply .ult .W64 (BinOp.apply .add .W64 x
    (BitVec.ofNat 64 18446744073709551600)) (BitVec.ofNat 64 15) = decide (x.toNat - 16 < 15) := by
  have := x.isLt
  rw [sub16 x h, ultN, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

section
variable [AllocModel] [XHostV]

/-- **The entry**: `Err(WhirShape)` outside the table's shapes, else the table's read. -/
theorem entry {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (stepX) (fun st => Ret m st ∨ AtT k m st) ⟨m, Host.addrOf k⟩ := by
  have tN := hpre.tNw
  have t0 : T.toNat ≠ 0 := fun h => hpre.t0 (BitVec.eq_of_toNat_eq h)
  unfold NoWrap at tN
  have hwf := EE_wf hpre
  have hm := EE_match hpre
  ok_split wE_ok with e0 e1 e3 sbx scx sax ssp s13 s14 skp ssv sww srg
  walk_keep hp wE hwf rfl hm as st1 hm1 hc1 hpc1
  · refine .done _ (.inl (errLeaf hpre hm1 hwf e0 hpc1 fun ⟨s1, s2, s3, s4⟩ => ?_))
    simp only [rOf, nOf, reg] at s1 s2 s3 s4
    cnd hc1
    omega_only [hc1, s1]
  · refine .done _ (.inl (errLeaf hpre hm1 hwf e0 hpc1 fun ⟨s1, s2, s3, s4⟩ => ?_))
    simp only [rOf, nOf, reg] at s1 s2 s3 s4
    cnd hc1
    omega_only [hc1, s3]
  · refine .done _ (.inl (errLeaf hpre hm1 hwf e0 hpc1 fun ⟨s1, s2, s3, s4⟩ => ?_))
    simp only [rOf, nOf, reg] at s1 s2 s3 s4
    cnd hc1
    omega_only [hc1, s2]
  · refine .done _ (.inl (errLeaf hpre hm1 hwf e1 hpc1 fun ⟨s1, s2, s3, s4⟩ => ?_))
    simp only [rOf, nOf, reg] at s1 s2 s3 s4
    have h := hc1.1
    simp only [SBool.eval, Sym.eval, Env.ofMachine_regs, lblT, andZ, row_eval _ _ s1 s2, eqN,
      decide_eq_true_eq] at h
    rw [toNat_add_ofNat _ _ (by omega), BitVec.toNat_ofNat, Nat.zero_mod] at h
    omega_only [h, t0]
  · have r0 := hc1.2.2.2.2.1
    have r4 := hc1.2.2.1
    have n16 := hc1.2.2.2.1
    have n30 := hc1.1
    cnd r0
    cnd r4
    cnd n16
    have s3 : 16 ≤ (m.regs.get64 .rsi).toNat := by omega_only [n16]
    simp only [SBool.eval, Sym.eval, Env.ofMachine_regs, c_n30 _ s3, decide_eq_true_eq] at n30
    refine .done _ (.inr (leafT hpre hwf hm1 hpc1 ⟨?_, ?_, ?_, ?_⟩))
    all_goals simp only [rOf, nOf, reg]
    · omega_only [r0]
    · omega_only [r4]
    · exact s3
    · omega_only [n30]
  · refine .done _ (.inl (errLeaf hpre hm1 hwf e3 hpc1 fun ⟨s1, s2, s3, s4⟩ => ?_))
    simp only [rOf, nOf, reg] at s1 s2 s3 s4
    have h := hc1.1
    simp only [SBool.eval, Sym.eval, Env.ofMachine_regs, c_n30 _ s3, decide_eq_false_iff_not] at h
    omega_only [h, s4]

end

end

end X86.Pilot.WdcEntry
