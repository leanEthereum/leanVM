/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.TailFree

  **`table_sumcheck`'s frees before the epilogue on the error paths** (labels 1480 to 1520): the rows' buffer freed
  when its capacity (the frame's `0x1c0`) is not zero, the weights' block when the table count (`0x40`) is not zero,
  the point's block when its length (`0x18`) is not zero.

  ## Main results

  * `rw_free`, `wt_free`, `pt_free2`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.OkExit

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bytecode.Evaluate (At)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.ProofF.Auto (AllocAtS allocFacts free_hi)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame}

/-- The rows' buffer: its pointer `a`, `48` times its capacity (the frame's `0x1c0`) bytes. -/
def rwBlk (top : Word) (M : MachineState) (a : Word) : Hole :=
  ⟨a.toNat, alignSize (M.getMem (top + 18446744073709551488#64) <<< 5 +
    M.getMem (top + 18446744073709551488#64) <<< 4).toNat⟩

set_option linter.unusedVariables false in -- context facts the executor's closers read by scanning
set_option rv_sym.heap true in
/-- **Labels 1480 to 1494**: the rows' buffer `rwBlk` (its pointer in `s1`) freed when its capacity is not zero; to
label 1495 with `Mx` without it and every word from the frame's bottom up kept. -/
theorem rw_free (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hDA : L.d_ALLOCATOR_12.addr = 0xa0002008#64) {nD : Nat}
    (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hroom : env.stackLimit.toNat + 0x240 + nD ≤ top.toNat)
    (h16 : top.toNat % 16 = 0)
    {Out : Word → Prop} {live lv : List Hole} {τ' : Nat} {regs : Reg → Word} {m M : MachineState}
    (hM : Mx env Out live lv τ' top ret regs m M) (hx2 : regs .x2 = top) (hl : ∀ b ∈ live, b ∈ lv)
    (hOs : ∀ y, Out y → ¬ (top.toNat - 104 ≤ y.toNat ∧ y.toNat < top.toNat))
    {r : Reg → Word} (h2 : r .x2 = top + 18446744073709551040#64)
    (hb : M.getMem (top + 18446744073709551488#64) ≠ 0#64 → rwBlk top M (r .x9) ∈ lv ∧ rwBlk top M (r .x9) ∉ live)
    (hk : ∀ r' M' lv', r' .x2 = top + 18446744073709551040#64 → r' .x21 = r .x21 →
      (M.getMem (top + 18446744073709551488#64) = 0#64 → lv' = lv) →
      (M.getMem (top + 18446744073709551488#64) ≠ 0#64 → lv' = lv.erase (rwBlk top M (r .x9))) →
      Mx env Out live lv' τ' top ret regs m M' →
      (∀ y : Word, top.toNat - 576 ≤ y.toNat ∨ (∃ b ∈ live, b.Mem y.toNat) → M'.getMem y = M.getMem y) →
      At p i Q ret top rest 2990 r' M') :
    At p i Q ret top rest 2960 r M := by
  obtain ⟨-, -, -, hstc, hWn, -⟩ := id hM
  obtain ⟨i1, -⟩ := imgFacts hae
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hWn
  have hlay := env.layout
  have hsl' := hWn.stackLimit_ge
  have hlim : env.stackLimit.toNat + 104 ≤ top.toNat := by omega
  have e8 : (L.d_ALLOCATOR_12.hi + L.d_ALLOCATOR_12.lo).toNat = env.alloc.heap := by
    rw [hL.d_ALLOCATOR_12.trans hDA, i1]; rfl
  have t040 : (top + 18446744073709551040#64).toNat = top.toNat - 576 := toNat_neg rfl (by omega)
  have hR := h2
  unfold At
  rv_introT hR
  by_cases hn0 : M.getMem (top + 18446744073709551488#64) = 0#64
  · rv_symTH hp stop [2990] with [hL] using []
    all_goals try (exfalso; exact hc hn0)
    exact hk _ _ lv rfl (by rw [Tactic.rf_get_x21]) (fun _ => rfl) (fun h => absurd hn0 h) hM fun _ _ => rfl
  · obtain ⟨hbm, hbn⟩ := hb hn0
    obtain ⟨g, hA, hτ⟩ := hM.1
    have hA' := AllocAtS.intro hA
    obtain ⟨l', hd, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hbm
    have ha := hDe.site hae hbm rfl hd e8
    have hl' : ∀ b ∈ live, b ∈ lv.erase (rwBlk top M (r .x9)) := fun b hb =>
      (List.mem_erase_of_ne fun e => hbn (by rw [← e]; exact hb)).2 (hl b hb)
    rv_symTH hp stop [2990] with [hL] using [ha]
    all_goals try (exfalso; exact hn0 hc)
    · rw [Tactic.rf_set_x1, Tactic.rf_get_x11]; rfl
    · rw [Tactic.rf_set_x1, Tactic.rf_get_x13]; rfl
    have hnS : ∀ y : Word, top.toNat - 576 ≤ y.toNat →
        ¬ StepW env (lv.erase (rwBlk top M (r .x9))) (top + 18446744073709551040#64) y := by
      intro y hy
      rintro (⟨h1, h2⟩ | h | ⟨h1, h2⟩ | ⟨h1, h2, -⟩) <;> first | exact h | omega
    have hAy : ∀ y : Word, top.toNat - 576 ≤ y.toNat → y ≠ L.d_ALLOCATOR_12.hi + L.d_ALLOCATOR_12.lo :=
      fun y hy e => by rw [e, e8] at hy; omega
    refine hk _ _ _ rfl ?_ (fun h => absurd h hn0) (fun _ => rfl)
      (hM.free hx2 hlim hl' (by omega) hOs hret1_14 e8 hret1_18.get ((free_hi hA.1 hbm hd).trans hτ) hret1_15
        hret1_19) fun y hy => ?_
    · rw [Tactic.rf_get_x21]
    rcases hy with hy | hy
    · rw [MachineState.getMem_setMem_ne (hAy _ hy), hret1_14 _ (hnS _ hy)]
    · have hs := hM.safe hl hl' (sp := top + 18446744073709551040#64) (by omega) (by omega) e8 (.inr hy)
      rw [MachineState.getMem_setMem_ne hs.1, hret1_14 _ hs.2]

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.rw_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rw_free

set_option linter.unusedVariables false in -- context facts the executor's closers read by scanning
set_option rv_sym.heap true in
/-- **Labels 1495 to 1507**: the weights' block `wtBlk` (`s5` bytes) freed when the table count is not zero; to
label 1508 with `Mx` without it and every word from the frame's bottom up kept. -/
theorem wt_free (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hDA : L.d_ALLOCATOR_13.addr = 0xa0002008#64) {nD : Nat}
    (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hroom : env.stackLimit.toNat + 0x240 + nD ≤ top.toNat)
    (h16 : top.toNat % 16 = 0)
    {Out : Word → Prop} {live lv : List Hole} {τ' : Nat} {regs : Reg → Word} {m M : MachineState}
    (hM : Mx env Out live lv τ' top ret regs m M) (hx2 : regs .x2 = top) (hl : ∀ b ∈ live, b ∈ lv)
    (hOs : ∀ y, Out y → ¬ (top.toNat - 104 ≤ y.toNat ∧ y.toNat < top.toNat))
    {r : Reg → Word} (h2 : r .x2 = top + 18446744073709551040#64)
    (hb : M.getMem (top + 18446744073709551104#64) ≠ 0#64 → wtBlk top M (r .x21) ∈ lv ∧ wtBlk top M (r .x21) ∉ live)
    (hk : ∀ r' M' lv', r' .x2 = top + 18446744073709551040#64 →
      (M.getMem (top + 18446744073709551104#64) = 0#64 → lv' = lv) →
      (M.getMem (top + 18446744073709551104#64) ≠ 0#64 → lv' = lv.erase (wtBlk top M (r .x21))) →
      Mx env Out live lv' τ' top ret regs m M' →
      (∀ y : Word, top.toNat - 576 ≤ y.toNat ∨ (∃ b ∈ live, b.Mem y.toNat) → M'.getMem y = M.getMem y) →
      At p i Q ret top rest 3016 r' M') :
    At p i Q ret top rest 2990 r M := by
  obtain ⟨-, -, -, hstc, hWn, -⟩ := id hM
  obtain ⟨i1, -⟩ := imgFacts hae
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hWn
  have hlay := env.layout
  have hsl' := hWn.stackLimit_ge
  have hlim : env.stackLimit.toNat + 104 ≤ top.toNat := by omega
  have e8 : (L.d_ALLOCATOR_13.hi + L.d_ALLOCATOR_13.lo).toNat = env.alloc.heap := by
    rw [hL.d_ALLOCATOR_13.trans hDA, i1]; rfl
  have t040 : (top + 18446744073709551040#64).toNat = top.toNat - 576 := toNat_neg rfl (by omega)
  have hR := h2
  unfold At
  rv_introT hR
  by_cases hn0 : M.getMem (top + 18446744073709551104#64) = 0#64
  · rv_symTH hp stop [3016] with [hL] using []
    all_goals try (exfalso; exact hc hn0)
    exact hk _ _ lv rfl (fun _ => rfl) (fun h => absurd hn0 h) hM fun _ _ => rfl
  · obtain ⟨hbm, hbn⟩ := hb hn0
    obtain ⟨g, hA, hτ⟩ := hM.1
    have hA' := AllocAtS.intro hA
    obtain ⟨l', hd, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hbm
    have ha := hDe.site hae hbm rfl hd e8
    have hl' : ∀ b ∈ live, b ∈ lv.erase (wtBlk top M (r .x21)) := fun b hb =>
      (List.mem_erase_of_ne fun e => hbn (by rw [← e]; exact hb)).2 (hl b hb)
    rv_symTH hp stop [3016] with [hL] using [ha]
    all_goals try (exfalso; exact hn0 hc)
    · rw [Tactic.rf_set_x1, Tactic.rf_get_x11]; rfl
    · rw [Tactic.rf_set_x1, Tactic.rf_get_x13]; rfl
    have hnS : ∀ y : Word, top.toNat - 576 ≤ y.toNat →
        ¬ StepW env (lv.erase (wtBlk top M (r .x21))) (top + 18446744073709551040#64) y := by
      intro y hy
      rintro (⟨h1, h2⟩ | h | ⟨h1, h2⟩ | ⟨h1, h2, -⟩) <;> first | exact h | omega
    have hAy : ∀ y : Word, top.toNat - 576 ≤ y.toNat → y ≠ L.d_ALLOCATOR_13.hi + L.d_ALLOCATOR_13.lo :=
      fun y hy e => by rw [e, e8] at hy; omega
    refine hk _ _ _ rfl (fun h => absurd h hn0) (fun _ => rfl)
      (hM.free hx2 hlim hl' (by omega) hOs hret1_14 e8 hret1_18.get ((free_hi hA.1 hbm hd).trans hτ) hret1_15
        hret1_19) fun y hy => ?_
    rcases hy with hy | hy
    · rw [MachineState.getMem_setMem_ne (hAy _ hy), hret1_14 _ (hnS _ hy)]
    · have hs := hM.safe hl hl' (sp := top + 18446744073709551040#64) (by omega) (by omega) e8 (.inr hy)
      rw [MachineState.getMem_setMem_ne hs.1, hret1_14 _ hs.2]

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.wt_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wt_free

set_option linter.unusedVariables false in -- context facts the executor's closers read by scanning
set_option rv_sym.heap true in
/-- **Labels 1508 to 1520**: the point's block `ptBlk` freed when its length is not zero; to label 1521 with `Mx`
without it and every word from the frame's bottom up kept. -/
theorem pt_free2 (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hDA : L.d_ALLOCATOR_14.addr = 0xa0002008#64) (hDA8 : L.d_c48_17b0761f_at8_2.addr = 0xa0002010#64) {nD : Nat}
    (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hroom : env.stackLimit.toNat + 0x240 + nD ≤ top.toNat)
    (h16 : top.toNat % 16 = 0)
    {Out : Word → Prop} {live lv : List Hole} {τ' : Nat} {regs : Reg → Word} {m M : MachineState}
    (hM : Mx env Out live lv τ' top ret regs m M) (hx2 : regs .x2 = top) (hl : ∀ b ∈ live, b ∈ lv)
    (hOs : ∀ y, Out y → ¬ (top.toNat - 104 ≤ y.toNat ∧ y.toNat < top.toNat))
    {r : Reg → Word} (h2 : r .x2 = top + 18446744073709551040#64)
    (hb : M.getMem (top + 18446744073709551064#64) ≠ 0#64 → ptBlk top M ∈ lv ∧ ptBlk top M ∉ live)
    (hk : ∀ r' M' lv', r' .x2 = top + 18446744073709551040#64 →
      (M.getMem (top + 18446744073709551064#64) = 0#64 → lv' = lv) →
      (M.getMem (top + 18446744073709551064#64) ≠ 0#64 → lv' = lv.erase (ptBlk top M)) →
      Mx env Out live lv' τ' top ret regs m M' →
      (∀ y : Word, top.toNat - 576 ≤ y.toNat ∨ (∃ b ∈ live, b.Mem y.toNat) → M'.getMem y = M.getMem y) →
      At p i Q ret top rest 3042 r' M') :
    At p i Q ret top rest 3016 r M := by
  obtain ⟨-, -, -, hstc, hWn, -⟩ := id hM
  obtain ⟨i1, -⟩ := imgFacts hae
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hWn
  have hlay := env.layout
  have hsl' := hWn.stackLimit_ge
  have hlim : env.stackLimit.toNat + 104 ≤ top.toNat := by omega
  have e8 : (L.d_ALLOCATOR_14.hi + L.d_ALLOCATOR_14.lo).toNat = env.alloc.heap := by
    rw [hL.d_ALLOCATOR_14.trans hDA, i1]; rfl
  have e16 : (L.d_c48_17b0761f_at8_2.hi + L.d_c48_17b0761f_at8_2.lo).toNat = env.alloc.heap + 8 := by
    rw [hL.d_c48_17b0761f_at8_2.trans hDA8, i1]; rfl
  have t040 : (top + 18446744073709551040#64).toNat = top.toNat - 576 := toNat_neg rfl (by omega)
  have hR := h2
  unfold At
  rv_introT hR
  by_cases hn0 : M.getMem (top + 18446744073709551064#64) = 0#64
  · rv_symTH hp stop [3042] with [hL] using []
    all_goals try (exfalso; exact hc hn0)
    exact hk _ _ lv rfl (fun _ => rfl) (fun h => absurd hn0 h) hM fun _ _ => rfl
  · obtain ⟨hbm, hbn⟩ := hb hn0
    obtain ⟨g, hA, hτ⟩ := hM.1
    have hA' := AllocAtS.intro hA
    obtain ⟨l', hd, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hbm
    have ha := hDe.site hae hbm rfl hd e8
    have hl' : ∀ b ∈ live, b ∈ lv.erase (ptBlk top M) := fun b hb =>
      (List.mem_erase_of_ne fun e => hbn (by rw [← e]; exact hb)).2 (hl b hb)
    rv_symTH hp stop [3042] with [hL] using [ha]
    all_goals try (exfalso; exact hn0 hc)
    · rw [Tactic.rf_set_x1, Tactic.rf_get_x11]; rfl
    · rw [Tactic.rf_set_x1, Tactic.rf_get_x13]; rfl
    have hnS : ∀ y : Word, top.toNat - 576 ≤ y.toNat →
        ¬ StepW env (lv.erase (ptBlk top M)) (top + 18446744073709551040#64) y := by
      intro y hy
      rintro (⟨h1, h2⟩ | h | ⟨h1, h2⟩ | ⟨h1, h2, -⟩) <;> first | exact h | omega
    have hAy : ∀ y : Word, top.toNat - 576 ≤ y.toNat → y ≠ L.d_ALLOCATOR_14.hi + L.d_ALLOCATOR_14.lo :=
      fun y hy e => by rw [e, e8] at hy; omega
    refine hk _ _ _ rfl (fun h => absurd h hn0) (fun _ => rfl)
      (hM.free hx2 hlim hl' (by omega) hOs hret1_14 e8 hret1_18.get ((free_hi hA.1 hbm hd).trans hτ) hret1_15
        hret1_19) fun y hy => ?_
    rcases hy with hy | hy
    · rw [MachineState.getMem_setMem_ne (hAy _ hy), hret1_14 _ (hnS _ hy)]
    · have hs := hM.safe hl hl' (sp := top + 18446744073709551040#64) (by omega) (by omega) e8 (.inr hy)
      rw [MachineState.getMem_setMem_ne hs.1, hret1_14 _ hs.2]

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.pt_free2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pt_free2

end Rv64mc.ProofF.Bus.TableSumcheck
