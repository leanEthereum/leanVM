module

public import X86.Pilot.WdcLvKit

/-!
# `derive_config` with the configuration's blocks apart: the entry

`ApX m m'`: on `Ok`, the rates' block (pointer at `out + 8`, capacity at `out`) and the folds' block (pointer at
`out + 32`, capacity at `out + 24`) are apart. `RetAp` is `RetLv` with it. The entry returns only off the table's
shapes, where it holds vacuously.
-/

namespace X86.Pilot.WdcAp

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Cfg X86.Code.F.Whir_derive_config_72b21fcd
open X86.Pilot.WdcWalks X86.Pilot.WdcModel X86.Pilot.WdcKit X86.Pilot.WdcEntryKit X86.Pilot.WdcKit2
open X86.Pilot.WdcAlloc X86.Pilot.WdcEntry X86.Pilot.WdcExit2 X86.Pilot.WdcLv
open X86.Pilot.WdcLoopKit (walkFr)

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- On `Ok`, the rates' block and the folds' block are apart. -/
def ApX (m m' : MachineData) : Prop :=
  Shape m → (ql m).toNat = rounds (nOf m) + 1 →
    Apart (word m'.dmem (outOf m + BitVec.ofNat 64 8)) ((word m'.dmem (outOf m)).toNat * 8)
      (word m'.dmem (outOf m + BitVec.ofNat 64 32)) ((word m'.dmem (outOf m + BitVec.ofNat 64 24)).toNat * 8)

def RetAp (m : MachineData) (st : MachineState) : Prop := RetLv m st ∧ ApX m st.data

/-- **The entry**, the registry kept, returning only off the table's shapes. -/
theorem entryAp {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (stepX) (fun st => RetAp m st ∨ (AtT k m st ∧ LvI m st.data.dmem)) ⟨m, Host.addrOf k⟩ := by
  have tN := hpre.tNw
  have t0 : T.toNat ≠ 0 := fun h => hpre.t0 (BitVec.eq_of_toNat_eq h)
  unfold NoWrap at tN
  have hwf := EE_wf hpre
  have hm := EE_match hpre
  obtain ⟨fm, fn, fg⟩ := frame_ok hpre
  ok_split wE_ok with e0 e1 e3 sbx scx sax ssp s13 s14 skp ssv sww srg
  walk_keep hp wE hwf rfl hm as st1 hm1 hc1 hpc1
  · refine .done _ (.inl ((fun hns : ¬Shape m =>
      ⟨retLv (errLeaf hpre hm1 hwf e0 hpc1 hns) (errLv hpre hm1 hwf e0), fun hs => absurd hs hns⟩) ?_))
    rintro ⟨s1, s2, s3, s4⟩
    simp only [rOf, nOf, reg] at s1 s2 s3 s4
    cnd hc1
    omega_only [hc1, s1]
  · refine .done _ (.inl ((fun hns : ¬Shape m =>
      ⟨retLv (errLeaf hpre hm1 hwf e0 hpc1 hns) (errLv hpre hm1 hwf e0), fun hs => absurd hs hns⟩) ?_))
    rintro ⟨s1, s2, s3, s4⟩
    simp only [rOf, nOf, reg] at s1 s2 s3 s4
    cnd hc1
    omega_only [hc1, s3]
  · refine .done _ (.inl ((fun hns : ¬Shape m =>
      ⟨retLv (errLeaf hpre hm1 hwf e0 hpc1 hns) (errLv hpre hm1 hwf e0), fun hs => absurd hs hns⟩) ?_))
    rintro ⟨s1, s2, s3, s4⟩
    simp only [rOf, nOf, reg] at s1 s2 s3 s4
    cnd hc1
    omega_only [hc1, s2]
  · refine .done _ (.inl ((fun hns : ¬Shape m =>
      ⟨retLv (errLeaf hpre hm1 hwf e1 hpc1 hns) (errLv hpre hm1 hwf e1), fun hs => absurd hs hns⟩) ?_))
    rintro ⟨s1, s2, s3, s4⟩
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
    refine .done _ (.inr ⟨leafT hpre hwf hm1 hpc1 ⟨?_, ?_, ?_, ?_⟩,
      (LvI.start m).same (live_walk hm1 hwf sww (allOf1 (fg.mono (by decide) (Nat.le_refl _))))⟩)
    all_goals simp only [rOf, nOf, reg]
    · omega_only [r0]
    · omega_only [r4]
    · exact s3
    · omega_only [n30]
  · refine .done _ (.inl ((fun hns : ¬Shape m =>
      ⟨retLv (errLeaf hpre hm1 hwf e3 hpc1 hns) (errLv hpre hm1 hwf e3), fun hs => absurd hs hns⟩) ?_))
    rintro ⟨s1, s2, s3, s4⟩
    simp only [rOf, nOf, reg] at s1 s2 s3 s4
    have h := hc1.1
    simp only [SBool.eval, Sym.eval, Env.ofMachine_regs, c_n30 _ s3, decide_eq_false_iff_not] at h
    omega_only [h, s4]

end

end

end X86.Pilot.WdcAp
