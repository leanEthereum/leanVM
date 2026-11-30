module

public import X86.Pilot.LeafBalancePassPre2

/-!
# `prove_balance`: the pass's tasks' precondition, the separations

At a task's entry `m1`: a byte it writes off its stack is an output, so no input (`pp_wAp`); distinct groups are
apart (by tree, the spare buffers' blocks, or by offset in one), and apart from the partials (`pp_gAp`, `pp_goAp`);
the stack holds no output and no input (`pp_zOut`, `pp_zGrp`, `pp_zRd`).
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer
open X86.Pilot.NC13Model
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)

@[expose] public section

section
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K : Nat} {m : MachineData}
  {al : List V} {be : V} {point : List V} {ls : List (List (List V × Ones))} {lam : V} {j : Nat} {r : Option V}
  {L : LSt} {chi : List V} {p : BitVec 64} {st0 : MachineState} {d1 m1 : MachineData} {s e : Nat}
  (hpre : Pre C I K m) (hK : 32 ≤ K) (h : P1095 C I k K m al be point ls lam j r L chi p st0)
  (hcl : Call1095 m st0.data d1) (hse : s < e) (he : e ≤ DispatchKit.nOf d1)
  (hin : DispatchKit.TaskIn famP d1 s e m1)
include hpre hK h hcl hse he hin

theorem pp_wAp : ∀ q, Wr m1 q → ¬ InRange (Z m1) 8200 q → (∀ x ∈ env0 m1, ¬ InRange x.1 x.2 q) ∧
    (∀ t < 3, ¬ InRange (rowsP m1 t) (16 * (rowsN m1 t).toNat) q ∧ ¬ InRange (onesP m1 t) (16 * onesN m1 t) q) ∧
    ¬ InRange AccReduce.T 16 q ∧ (eqS m1 ≠ 0 → ¬ InRange (eqS m1) 56 q) := by
  intro q hw hz
  have hv := dvOf hK hpre h hcl
  have cg := cgOf hin
  have he' : e ≤ blkN L := hv.n ▸ he
  have no : roP d1 q → False := fun hro => ro_out hpre h hv he' hro (wr_out hse he hin hw hz)
  refine ⟨fun x hx hq => no (ro_env (by rw [← env0_cg cg]; exact hx) hq), fun t ht => ?_, fun hq => no (ro_T hq),
    fun hne hq => no (ro_e56 (by rw [← cg.es]; exact hne) (by rw [← cg.es]; exact hq))⟩
  obtain ⟨r1, r2, r3, r4⟩ := rows_cg cg ht
  rw [r1, r2, r3, r4]
  exact ⟨fun hq => no (ro_rows ht hq), fun hq => no (ro_ones ht hq)⟩

theorem pp_gAp : ∀ b task t j1 b' task' t' j2, Grp m1 b task t j1 → Grp m1 b' task' t' j2 →
    (task, t, j1) ≠ (task', t', j2) → Apart (grA m1 t task j1) 1024 (grA m1 t' task' j2) 1024 := by
  intro b task t j1 b' task' t' j2 hg1 hg2 hne
  have hv := dvOf hK hpre h hcl
  obtain ⟨g1, -, -, a1⟩ := grp_dv hse he hin hg1
  obtain ⟨g2, -, -, a2⟩ := grp_dv hse he hin hg2
  rw [a1, a2]
  refine DispatchKit.apart_of_notIn (by decide) (by decide) fun q hq1 hq2 => ?_
  obtain ⟨ht1, -, -, hw1, hin1, ho1⟩ := grpIn h hv g1 hq1
  obtain ⟨ht2, -, -, hw2, hin2, ho2⟩ := grpIn h hv g2 hq2
  have l1 : (q - grA (dv d1) t task j1).toNat < 1024 := hq1
  have l2 : (q - grA (dv d1) t' task' j2).toNat < 1024 := hq2
  by_cases htt : t = t'
  · subst htt
    rcases Nat.lt_trichotomy task task' with hlt | heq | hgt
    · have hmw : widN L * (task + 1) ≤ widN L * task' := Nat.mul_le_mul_left _ hlt
      rw [Nat.mul_succ] at hmw
      omega
    · subst heq
      have hj : j1 ≠ j2 := fun hj => hne (by rw [hj])
      omega
    · have hmw : widN L * (task' + 1) ≤ widN L * task := Nat.mul_le_mul_left _ hgt
      rw [Nat.mul_succ] at hmw
      omega
  · have hown := h.own
    exact sep_no ((sepOut hown).1 t ht1 t' ht2 htt)
      (own_nw hown (mem_sp (.inl (List.mem_map.mpr ⟨t, List.mem_range.mpr ht1, rfl⟩))) hin1)
      (own_nw hown (mem_sp (.inl (List.mem_map.mpr ⟨t', List.mem_range.mpr ht2, rfl⟩))) hin2) hin1 hin2

theorem pp_goAp : ∀ b task t j', Grp m1 b task t j' →
    Apart (grA m1 t task j') 1024 (outB m1 + BitVec.ofNat 64 (192 * sOf m1)) (192 * (eOf m1 - sOf m1)) := by
  intro b task t j1 hg
  have hv := dvOf hK hpre h hcl
  have cg := cgOf hin
  obtain ⟨es, ee⟩ := se_tin he hin (Nat.le_of_lt hse)
  have he' : e ≤ blkN L := hv.n ▸ he
  obtain ⟨g1, -, -, a1⟩ := grp_dv hse he hin hg
  rw [a1, cg.ob, es, ee]
  refine DispatchKit.apart_of_notIn (by decide) (by omega) fun q hq1 hq2 => ?_
  have hown := h.own
  obtain ⟨hm, hin', -⟩ := parIn hv hse he' hq2
  obtain ⟨ht, -, -, -, hin1, -⟩ := grpIn h hv g1 hq1
  exact sep_no ((sepOut hown).2 t ht _ hm)
    (own_nw hown (mem_sp (.inl (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩))) hin1)
    (own_nw hown (mem_sp (.inr hm)) hin') hin1 hin'

omit [AllocModel] hpre hK h hcl in
theorem pp_zOut : Apart (Z m1) 8200 (outB m1 + BitVec.ofNat 64 (192 * sOf m1)) (192 * (eOf m1 - sOf m1)) := by
  have cg := cgOf hin
  obtain ⟨es, ee⟩ := se_tin he hin (Nat.le_of_lt hse)
  rw [cg.ob, es, ee]
  exact DispatchKit.apart_of_notIn (by decide) (by omega) fun q hz hq => z_not hin hz (.inr (.inl hq))

omit [AllocModel] hpre hK h hcl in
theorem pp_zGrp : ∀ b task t j', Grp m1 b task t j' → Apart (grA m1 t task j') 1024 (Z m1) 8200 := by
  intro b task t j1 hg
  obtain ⟨g1, hb, hb', a1⟩ := grp_dv hse he hin hg
  rw [a1]
  exact DispatchKit.apart_of_notIn (by decide) (by decide) fun q hq hz =>
    z_not hin hz (.inr (.inr ⟨b, task, t, j1, hb, hb', g1, hq⟩))

omit [AllocModel] hpre hK h hcl hse he in
theorem pp_zRd : ∀ q, InRange (Z m1) 8200 q →
    (∀ t < 3, ¬ InRange (rowsP m1 t) (16 * (rowsN m1 t).toNat) q ∧ ¬ InRange (onesP m1 t) (16 * onesN m1 t) q) ∧
    ¬ InRange AccReduce.T 16 q ∧ (eqS m1 ≠ 0 → ¬ InRange (eqS m1) 56 q) := by
  intro q hz
  have cg := cgOf hin
  have no : roP d1 q → False := fun hro => z_not hin hz (.inl hro)
  refine ⟨fun t ht => ?_, fun hq => no (ro_T hq),
    fun hne hq => no (ro_e56 (by rw [← cg.es]; exact hne) (by rw [← cg.es]; exact hq))⟩
  obtain ⟨r1, r2, r3, r4⟩ := rows_cg cg ht
  rw [r1, r2, r3, r4]
  exact ⟨fun hq => no (ro_rows ht hq), fun hq => no (ro_ones ht hq)⟩

end

end

end X86.Pilot.LeafBalanceRound
