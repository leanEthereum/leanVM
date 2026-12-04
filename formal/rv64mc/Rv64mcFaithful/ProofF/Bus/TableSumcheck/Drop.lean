/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.Drop

  **`table_sumcheck`'s drop of the rows on the error paths** (labels 1446 to 1479): for each row `[f0 | f1]` (two
  `Vec`s, 48 bytes) with `a` the address of its `f1`'s pointer, `f0`'s buffer and then `f1`'s freed when their
  capacities are not zero.

  ## Main definitions

  * `dB0`, `dB1`

  ## Main results

  * `dh0`, `dh1`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.ErrOut

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bytecode.Evaluate (At)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.ProofF.Auto (AllocAtS allocFacts free_hi)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame}

/-- A row's `f0` buffer, `a` the address of its `f1`'s pointer: the pointer at `a - 24`, `16` times the capacity at
`a - 32` bytes. -/
def dB0 (M : MachineState) (a : Word) : Hole :=
  ⟨(M.getMem (a + 18446744073709551592#64)).toNat, alignSize (M.getMem (a + 18446744073709551584#64) <<< 4).toNat⟩

/-- A row's `f1` buffer: the pointer at `a`, `16` times the capacity at `a - 8` bytes. -/
def dB1 (M : MachineState) (a : Word) : Hole :=
  ⟨(M.getMem a).toNat, alignSize (M.getMem (a + 18446744073709551608#64) <<< 4).toNat⟩

set_option linter.unusedVariables false in -- context facts the executor's closers read by scanning
set_option rv_sym.heap true in
/-- **Labels 1457 to 1467**: the row's `f0` buffer `dB0 M s0` freed when its capacity is not zero (the allocator
at `s3`, its `self` at `s2`); to label 1468 with `s0`, `s2` to `s4` kept, `Mx` without it, and every word outside
the free's write set and `s3` kept. -/
theorem dh0 (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image) {nD : Nat}
    (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hroom : env.stackLimit.toNat + 0x240 + nD ≤ top.toNat)
    (h16 : top.toNat % 16 = 0)
    {Out : Word → Prop} {live lv : List Hole} {τ' : Nat} {regs : Reg → Word} {m M : MachineState}
    (hM : Mx env Out live lv τ' top ret regs m M) (hx2 : regs .x2 = top) (hl : ∀ b ∈ live, b ∈ lv)
    (hOs : ∀ y, Out y → ¬ (top.toNat - 104 ≤ y.toNat ∧ y.toNat < top.toNat))
    {r : Reg → Word} (h2 : r .x2 = top + 18446744073709551040#64) (h19 : (r .x19).toNat = env.alloc.heap)
    (h18 : (r .x18).toNat = env.alloc.heap + 8) (ha8 : (r .x8).toNat % 8 = 0) (ha32 : 32 ≤ (r .x8).toNat)
    (w0 : inWindow (r .x8 + 18446744073709551584#64) 8 = true)
    (w1 : inWindow (r .x8 + 18446744073709551592#64) 8 = true)
    (hb : M.getMem (r .x8 + 18446744073709551584#64) ≠ 0#64 → dB0 M (r .x8) ∈ lv ∧ dB0 M (r .x8) ∉ live)
    (hk : ∀ r' M' lv', r' .x2 = top + 18446744073709551040#64 → r' .x8 = r .x8 → r' .x9 = r .x9 →
      r' .x18 = r .x18 → r' .x19 = r .x19 → r' .x20 = r .x20 → r' .x21 = r .x21 →
      (M.getMem (r .x8 + 18446744073709551584#64) = 0#64 → lv' = lv) →
      (M.getMem (r .x8 + 18446744073709551584#64) ≠ 0#64 → lv' = lv.erase (dB0 M (r .x8))) →
      Mx env Out live lv' τ' top ret regs m M' →
      (∀ y : Word, y ≠ r .x19 → ¬ StepW env lv' (top + 18446744073709551040#64) y → M'.getMem y = M.getMem y) →
      At p i Q ret top rest 2936 r' M') :
    At p i Q ret top rest 2914 r M := by
  obtain ⟨-, -, -, hstc, hWn, -⟩ := id hM
  obtain ⟨i1, -⟩ := imgFacts hae
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hWn
  have hlay := env.layout
  have hsl' := hWn.stackLimit_ge
  have hlim : env.stackLimit.toNat + 104 ≤ top.toNat := by omega
  have t040 : (top + 18446744073709551040#64).toNat = top.toNat - 576 := toNat_neg rfl (by omega)
  have a0 : (r .x8 + 18446744073709551584#64).toNat = (r .x8).toNat - 32 := toNat_neg rfl (by omega)
  have a1 : (r .x8 + 18446744073709551592#64).toNat = (r .x8).toNat - 24 := toNat_neg rfl (by omega)
  have a2 : (r .x8 + 18446744073709551608#64).toNat = (r .x8).toNat - 8 := toNat_neg rfl (by omega)
  have hR := And.intro h2 (And.intro h18 h19)
  unfold At
  rv_introT hR
  by_cases hn0 : M.getMem (r .x8 + 18446744073709551584#64) = 0#64
  · rv_symTH hp stop [2936] with [hL] using []
    all_goals try first
      | with_reducible exact w0
      | with_reducible exact w1
    all_goals try (exfalso; exact hc hn0)
    refine hk _ _ lv rfl ?_ ?_ ?_ ?_ ?_ ?_ (fun _ => rfl) (fun h => absurd hn0 h) hM fun _ _ _ => rfl
    all_goals first
      | rw [Tactic.rf_get_x8]
      | rw [Tactic.rf_get_x9]
      | rw [Tactic.rf_get_x18]
      | rw [Tactic.rf_get_x19]
      | rw [Tactic.rf_get_x20]
      | rw [Tactic.rf_get_x21]
  · obtain ⟨hbm, hbn⟩ := hb hn0
    obtain ⟨g, hA, hτ⟩ := hM.1
    have hA' := AllocAtS.intro hA
    obtain ⟨l', hd, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hbm
    have ha := hDe.site hae hbm rfl hd h19
    have hl' : ∀ b ∈ live, b ∈ lv.erase (dB0 M (r .x8)) := fun b hb =>
      (List.mem_erase_of_ne fun e => hbn (by rw [← e]; exact hb)).2 (hl b hb)
    rv_symTH hp stop [2936] with [hL] using [ha]
    all_goals try first
      | with_reducible exact w0
      | with_reducible exact w1
    all_goals try (exfalso; exact hn0 hc)
    · rw [Tactic.rf_set_x1, Tactic.rf_get_x11]; rfl
    · rw [Tactic.rf_set_x1, Tactic.rf_get_x13]; rfl
    refine hk _ _ _ rfl ?_ ?_ ?_ ?_ ?_ ?_ (fun h => absurd h hn0) (fun _ => rfl)
      (hM.free hx2 hlim hl' (by omega) hOs hret1_14 h19 hret1_18.get ((free_hi hA.1 hbm hd).trans hτ) hret1_15
        hret1_19) fun y hy hs => ?_
    all_goals try (first
        | (rw [Tactic.rf_get_x8])
        | (rw [Tactic.rf_get_x9])
        | (rw [Tactic.rf_get_x21])
        | (rw [Tactic.rf_get_x18])
        | (rw [Tactic.rf_get_x19])
        | (rw [Tactic.rf_get_x20]))
    rw [MachineState.getMem_setMem_ne hy, hret1_14 _ hs]

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.dh0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dh0

set_option linter.unusedVariables false in -- context facts the executor's closers read by scanning
set_option rv_sym.heap true in
/-- **Labels 1468 to 1479**: the row's `f1` buffer `dB1 M s0` freed when its capacity is not zero (the allocator
at `s3`, its `self` at `s2`); to label 1455 with `s0`, `s2` to `s4` kept, `Mx` without it, and every word outside
the free's write set and `s3` kept. -/
theorem dh1 (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image) {nD : Nat}
    (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hroom : env.stackLimit.toNat + 0x240 + nD ≤ top.toNat)
    (h16 : top.toNat % 16 = 0)
    {Out : Word → Prop} {live lv : List Hole} {τ' : Nat} {regs : Reg → Word} {m M : MachineState}
    (hM : Mx env Out live lv τ' top ret regs m M) (hx2 : regs .x2 = top) (hl : ∀ b ∈ live, b ∈ lv)
    (hOs : ∀ y, Out y → ¬ (top.toNat - 104 ≤ y.toNat ∧ y.toNat < top.toNat))
    {r : Reg → Word} (h2 : r .x2 = top + 18446744073709551040#64) (h19 : (r .x19).toNat = env.alloc.heap)
    (h18 : (r .x18).toNat = env.alloc.heap + 8) (ha8 : (r .x8).toNat % 8 = 0) (ha32 : 32 ≤ (r .x8).toNat)
    (w2 : inWindow (r .x8 + 18446744073709551608#64) 8 = true) (w3 : inWindow (r .x8) 8 = true)
    (hb : M.getMem (r .x8 + 18446744073709551608#64) ≠ 0#64 → dB1 M (r .x8) ∈ lv ∧ dB1 M (r .x8) ∉ live)
    (hk : ∀ r' M' lv', r' .x2 = top + 18446744073709551040#64 → r' .x8 = r .x8 → r' .x9 = r .x9 →
      r' .x18 = r .x18 → r' .x19 = r .x19 → r' .x20 = r .x20 → r' .x21 = r .x21 →
      (M.getMem (r .x8 + 18446744073709551608#64) = 0#64 → lv' = lv) →
      (M.getMem (r .x8 + 18446744073709551608#64) ≠ 0#64 → lv' = lv.erase (dB1 M (r .x8))) →
      Mx env Out live lv' τ' top ret regs m M' →
      (∀ y : Word, y ≠ r .x19 → ¬ StepW env lv' (top + 18446744073709551040#64) y → M'.getMem y = M.getMem y) →
      At p i Q ret top rest 2910 r' M') :
    At p i Q ret top rest 2936 r M := by
  obtain ⟨-, -, -, hstc, hWn, -⟩ := id hM
  obtain ⟨i1, -⟩ := imgFacts hae
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hWn
  have hlay := env.layout
  have hsl' := hWn.stackLimit_ge
  have hlim : env.stackLimit.toNat + 104 ≤ top.toNat := by omega
  have t040 : (top + 18446744073709551040#64).toNat = top.toNat - 576 := toNat_neg rfl (by omega)
  have a0 : (r .x8 + 18446744073709551584#64).toNat = (r .x8).toNat - 32 := toNat_neg rfl (by omega)
  have a1 : (r .x8 + 18446744073709551592#64).toNat = (r .x8).toNat - 24 := toNat_neg rfl (by omega)
  have a2 : (r .x8 + 18446744073709551608#64).toNat = (r .x8).toNat - 8 := toNat_neg rfl (by omega)
  have hR := And.intro h2 (And.intro h18 h19)
  unfold At
  rv_introT hR
  by_cases hn0 : M.getMem (r .x8 + 18446744073709551608#64) = 0#64
  · rv_symTH hp stop [2910] with [hL] using []
    all_goals try first
      | with_reducible exact w2
      | with_reducible exact w3
    all_goals try (exfalso; exact hc hn0)
    refine hk _ _ lv rfl ?_ ?_ ?_ ?_ ?_ ?_ (fun _ => rfl) (fun h => absurd hn0 h) hM fun _ _ _ => rfl
    all_goals first
      | rw [Tactic.rf_get_x8]
      | rw [Tactic.rf_get_x9]
      | rw [Tactic.rf_get_x18]
      | rw [Tactic.rf_get_x19]
      | rw [Tactic.rf_get_x20]
      | rw [Tactic.rf_get_x21]
  · obtain ⟨hbm, hbn⟩ := hb hn0
    obtain ⟨g, hA, hτ⟩ := hM.1
    have hA' := AllocAtS.intro hA
    obtain ⟨l', hd, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hbm
    have ha := hDe.site hae hbm rfl hd h19
    have hl' : ∀ b ∈ live, b ∈ lv.erase (dB1 M (r .x8)) := fun b hb =>
      (List.mem_erase_of_ne fun e => hbn (by rw [← e]; exact hb)).2 (hl b hb)
    rv_symTH hp stop [2910] with [hL] using [ha]
    all_goals try first
      | with_reducible exact w2
      | with_reducible exact w3
    all_goals try (exfalso; exact hn0 hc)
    · rw [Tactic.rf_set_x1, Tactic.rf_get_x11]; rfl
    · rw [Tactic.rf_set_x1, Tactic.rf_get_x13]; rfl
    refine hk _ _ _ rfl ?_ ?_ ?_ ?_ ?_ ?_ (fun h => absurd h hn0) (fun _ => rfl)
      (hM.free hx2 hlim hl' (by omega) hOs hret1_14 h19 hret1_18.get ((free_hi hA.1 hbm hd).trans hτ) hret1_15
        hret1_19) fun y hy hs => ?_
    all_goals try (first
        | (rw [Tactic.rf_get_x8])
        | (rw [Tactic.rf_get_x9])
        | (rw [Tactic.rf_get_x21])
        | (rw [Tactic.rf_get_x18])
        | (rw [Tactic.rf_get_x19])
        | (rw [Tactic.rf_get_x20]))
    rw [MachineState.getMem_setMem_ne hy, hret1_14 _ hs]

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.dh1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dh1

end Rv64mc.ProofF.Bus.TableSumcheck
