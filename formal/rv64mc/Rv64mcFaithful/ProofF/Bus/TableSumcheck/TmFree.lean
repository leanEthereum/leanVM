/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.TmFree

  **`table_sumcheck`'s free of a term's buffer** (labels 1358 to 1369): after the term's product (`TermMul`, when
  `s1` is not zero), the buffer `⟨s4, alignSize s3⟩` freed, back to the terms' loop (label 1191). Also the
  constraints' buffer freed after their `dot` (labels 1280 to 1291), and the rows' empty `Vec` (labels 1370 to
  1377), when there are no tables.

  ## Main results

  * `tm_free`, `cv_free`, `rows_empty`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.DropLoop

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bytecode.Evaluate (At)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.ProofF.Auto (AllocAtS allocFacts free_hi)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame}

set_option linter.unusedVariables false in -- context facts the executor's closers read by scanning
set_option rv_sym.heap true in
/-- **Labels 1358 to 1369**: the block `⟨s4, alignSize s3⟩` freed; to label 1191 with `s0` the allocator, `s1` and
`s2` to `s11` kept, `Mx` without the block, and every word outside the free's write set and the allocator's `used`
kept. -/
theorem tm_free (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hDA : L.d_ALLOCATOR_9.addr = 0xa0002008#64) {nD : Nat}
    (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hroom : env.stackLimit.toNat + 0x240 + nD ≤ top.toNat)
    (h16 : top.toNat % 16 = 0)
    {Out : Word → Prop} {live lv : List Hole} {τ' : Nat} {regs : Reg → Word} {m M : MachineState}
    (hM : Mx env Out live lv τ' top ret regs m M) (hx2 : regs .x2 = top) (hl : ∀ b ∈ live, b ∈ lv)
    (hOs : ∀ y, Out y → ¬ (top.toNat - 104 ≤ y.toNat ∧ y.toNat < top.toNat))
    {r : Reg → Word} (h2 : r .x2 = top + 18446744073709551040#64)
    (hb : (⟨(r .x20).toNat, alignSize (r .x19).toNat⟩ : Hole) ∈ lv)
    (hbn : (⟨(r .x20).toNat, alignSize (r .x19).toNat⟩ : Hole) ∉ live)
    (hk : ∀ r' M', r' .x2 = top + 18446744073709551040#64 →
      r' .x8 = L.d_ALLOCATOR_9.hi + L.d_ALLOCATOR_9.lo → r' .x9 = r .x9 → r' .x18 = r .x18 → r' .x19 = r .x19 →
      r' .x20 = r .x20 → r' .x21 = r .x21 → r' .x22 = r .x22 → r' .x23 = r .x23 → r' .x24 = r .x24 →
      r' .x25 = r .x25 → r' .x26 = r .x26 → r' .x27 = r .x27 →
      Mx env Out live (lv.erase ⟨(r .x20).toNat, alignSize (r .x19).toNat⟩) τ' top ret regs m M' →
      (∀ y : Word, y ≠ L.d_ALLOCATOR_9.hi + L.d_ALLOCATOR_9.lo →
        ¬ StepW env (lv.erase ⟨(r .x20).toNat, alignSize (r .x19).toNat⟩) (top + 18446744073709551040#64) y →
        M'.getMem y = M.getMem y) →
      At p i Q ret top rest 2382 r' M') :
    At p i Q ret top rest 2716 r M := by
  obtain ⟨-, -, -, hstc, hWn, -⟩ := id hM
  obtain ⟨i1, -⟩ := imgFacts hae
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hWn
  have hlay := env.layout
  have hsl' := hWn.stackLimit_ge
  have hlim : env.stackLimit.toNat + 104 ≤ top.toNat := by omega
  have e8 : (L.d_ALLOCATOR_9.hi + L.d_ALLOCATOR_9.lo).toNat = env.alloc.heap := by
    rw [hL.d_ALLOCATOR_9.trans hDA, i1]; rfl
  have t040 : (top + 18446744073709551040#64).toNat = top.toNat - 576 := toNat_neg rfl (by omega)
  obtain ⟨g, hA, hτ⟩ := hM.1
  have hA' := AllocAtS.intro hA
  obtain ⟨l', hd, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hb
  have ha := hDe.site hae hb rfl hd e8
  have hl' : ∀ b ∈ live, b ∈ lv.erase ⟨(r .x20).toNat, alignSize (r .x19).toNat⟩ := fun b hb' =>
    (List.mem_erase_of_ne fun e => hbn (by rw [← e]; exact hb')).2 (hl b hb')
  have hR := h2
  unfold At
  rv_introT hR
  rv_symTH hp stop [2382] with [hL] using [ha]
  refine hk _ _ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (hM.free hx2 hlim hl' (by omega) hOs hret1_14 e8 hret1_18.get ((free_hi hA.1 hb hd).trans hτ) hret1_15
      hret1_19) fun y hy hs => ?_
  all_goals try first
    | (rw [Tactic.rf_get_x8])
    | (rw [Tactic.rf_get_x9])
    | (rw [Tactic.rf_get_x18])
    | (rw [Tactic.rf_get_x19])
    | (rw [Tactic.rf_get_x20])
    | (rw [Tactic.rf_get_x21])
    | (rw [Tactic.rf_get_x22])
    | (rw [Tactic.rf_get_x23])
    | (rw [Tactic.rf_get_x24])
    | (rw [Tactic.rf_get_x25])
    | (rw [Tactic.rf_get_x26])
    | (rw [Tactic.rf_get_x27])
  rw [MachineState.getMem_setMem_ne hy, hret1_14 _ hs]

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.tm_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tm_free

/-- The constraints' buffer: its pointer `a`, `16 c` bytes. -/
def cvBlk (a c : Word) : Hole := ⟨a.toNat, alignSize (c <<< 4).toNat⟩

set_option linter.unusedVariables false in -- context facts the executor's closers read by scanning
set_option rv_sym.heap true in
/-- **Labels 1280 to 1291**: the constraints' buffer `cvBlk s3 a3` freed when `a3` (its capacity) is not zero; to
label 1292 with `s0`, `s2` to `s11` kept, `Mx` without it, and every word outside the free's write set and the
allocator's `used` kept. -/
theorem cv_free (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hDA : L.d_ALLOCATOR_7.addr = 0xa0002008#64) {nD : Nat}
    (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hroom : env.stackLimit.toNat + 0x240 + nD ≤ top.toNat)
    (h16 : top.toNat % 16 = 0)
    {Out : Word → Prop} {live lv : List Hole} {τ' : Nat} {regs : Reg → Word} {m M : MachineState}
    (hM : Mx env Out live lv τ' top ret regs m M) (hx2 : regs .x2 = top) (hl : ∀ b ∈ live, b ∈ lv)
    (hOs : ∀ y, Out y → ¬ (top.toNat - 104 ≤ y.toNat ∧ y.toNat < top.toNat))
    {r : Reg → Word} (h2 : r .x2 = top + 18446744073709551040#64)
    (hb : r .x13 ≠ 0#64 → cvBlk (r .x19) (r .x13) ∈ lv ∧ cvBlk (r .x19) (r .x13) ∉ live)
    (hk : ∀ r' M' lv', r' .x2 = top + 18446744073709551040#64 →
      r' .x8 = r .x8 → r' .x18 = r .x18 → r' .x19 = r .x19 →
      r' .x20 = r .x20 → r' .x21 = r .x21 → r' .x22 = r .x22 → r' .x23 = r .x23 → r' .x24 = r .x24 →
      r' .x25 = r .x25 → r' .x26 = r .x26 → r' .x27 = r .x27 →
      (r .x13 = 0#64 → lv' = lv) → (r .x13 ≠ 0#64 → lv' = lv.erase (cvBlk (r .x19) (r .x13))) →
      Mx env Out live lv' τ' top ret regs m M' →
      (∀ y : Word, y ≠ L.d_ALLOCATOR_7.hi + L.d_ALLOCATOR_7.lo →
        ¬ StepW env lv' (top + 18446744073709551040#64) y → M'.getMem y = M.getMem y) →
      At p i Q ret top rest 2584 r' M') :
    At p i Q ret top rest 2560 r M := by
  obtain ⟨-, -, -, hstc, hWn, -⟩ := id hM
  obtain ⟨i1, -⟩ := imgFacts hae
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hWn
  have hlay := env.layout
  have hsl' := hWn.stackLimit_ge
  have hlim : env.stackLimit.toNat + 104 ≤ top.toNat := by omega
  have e8 : (L.d_ALLOCATOR_7.hi + L.d_ALLOCATOR_7.lo).toNat = env.alloc.heap := by
    rw [hL.d_ALLOCATOR_7.trans hDA, i1]; rfl
  have t040 : (top + 18446744073709551040#64).toNat = top.toNat - 576 := toNat_neg rfl (by omega)
  have hR := h2
  unfold At
  rv_introT hR
  by_cases hn0 : r .x13 = 0#64
  · rv_symTH hp stop [2584] with [hL] using []
    all_goals try (exfalso; exact hc hn0)
    refine hk _ _ lv rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun _ => rfl) (fun h => absurd hn0 h) hM fun _ _ _ => rfl
    all_goals first
      | rw [Tactic.rf_get_x8]
      | rw [Tactic.rf_get_x18]
      | rw [Tactic.rf_get_x19]
      | rw [Tactic.rf_get_x20]
      | rw [Tactic.rf_get_x21]
      | rw [Tactic.rf_get_x22]
      | rw [Tactic.rf_get_x23]
      | rw [Tactic.rf_get_x24]
      | rw [Tactic.rf_get_x25]
      | rw [Tactic.rf_get_x26]
      | rw [Tactic.rf_get_x27]
  · obtain ⟨hb, hbn⟩ := hb hn0
    obtain ⟨g, hA, hτ⟩ := hM.1
    have hA' := AllocAtS.intro hA
    obtain ⟨l', hd, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hb
    have ha := hDe.site hae hb rfl hd e8
    have hl' : ∀ b ∈ live, b ∈ lv.erase (cvBlk (r .x19) (r .x13)) := fun b hb' =>
      (List.mem_erase_of_ne fun e => hbn (by rw [← e]; exact hb')).2 (hl b hb')
    rv_symTH hp stop [2584] with [hL] using [ha]
    all_goals try (exfalso; exact hn0 hc)
    · rw [Tactic.rf_set_x1, Tactic.rf_get_x11]; rfl
    · rw [Tactic.rf_set_x1, Tactic.rf_get_x13]; rfl
    refine hk _ _ _ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun h => absurd h hn0) (fun _ => rfl)
      (hM.free hx2 hlim hl' (by omega) hOs hret1_14 e8 hret1_18.get ((free_hi hA.1 hb hd).trans hτ) hret1_15
        hret1_19) fun y hy hs => ?_
    all_goals try first
      | (rw [Tactic.rf_get_x8])
      | (rw [Tactic.rf_get_x18])
      | (rw [Tactic.rf_get_x19])
      | (rw [Tactic.rf_get_x20])
      | (rw [Tactic.rf_get_x21])
      | (rw [Tactic.rf_get_x22])
      | (rw [Tactic.rf_get_x23])
      | (rw [Tactic.rf_get_x24])
      | (rw [Tactic.rf_get_x25])
      | (rw [Tactic.rf_get_x26])
      | (rw [Tactic.rf_get_x27])
    rw [MachineState.getMem_setMem_ne hy, hret1_14 _ hs]

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.cv_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cv_free

set_option linter.unusedVariables false in -- `hL`, read by the executor's `with`
/-- **Labels 1370 to 1377**, no tables: the rows' `Vec` `(a3, 8, 0)` at the frame's `0x1c0` to `0x1d0`, `s10 = 8`,
`s5` the frame's `0x98`, `a1 = a3`; to label 1089 when `a3 ≥ s6`, else to label 1090. -/
theorem rows_empty (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat)
    (h16 : top.toNat % 16 = 0)
    {Out : Word → Prop} {live lv : List Hole} {τ' : Nat} {regs : Reg → Word} {m M : MachineState}
    (hM : Mx env Out live lv τ' top ret regs m M) (hx2 : regs .x2 = top)
    {r : Reg → Word} (h2 : r .x2 = top + 18446744073709551040#64)
    (hk : ∀ pc r', (r .x22 ≤ r .x13 → pc = 2178) → (r .x13 < r .x22 → pc = 2180) →
      r' .x2 = top + 18446744073709551040#64 → r' .x26 = 8#64 →
      r' .x21 = M.getMem (top + 18446744073709551192#64) → r' .x11 = r .x13 → r' .x22 = r .x22 →
      Mx env Out live lv τ' top ret regs m
        (((M.setMem (top + 18446744073709551488#64) (r .x13)).setMem (top + 18446744073709551496#64) 8#64).setMem
          (top + 18446744073709551504#64) 0#64) →
      At p i Q ret top rest pc r'
        (((M.setMem (top + 18446744073709551488#64) (r .x13)).setMem (top + 18446744073709551496#64) 8#64).setMem
          (top + 18446744073709551504#64) 0#64)) :
    At p i Q ret top rest 2740 r M := by
  obtain ⟨-, -, -, hstc, hWn, -⟩ := id hM
  have hlay := env.layout
  have hsl' := hWn.stackLimit_ge
  have hlim : env.stackLimit.toNat + 104 ≤ top.toNat := by omega
  have t192 : (top + 18446744073709551192#64).toNat = top.toNat - 424 := toNat_neg rfl (by omega)
  have t488 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := toNat_neg rfl (by omega)
  have t496 : (top + 18446744073709551496#64).toNat = top.toNat - 120 := toNat_neg rfl (by omega)
  have t504 : (top + 18446744073709551504#64).toNat = top.toNat - 112 := toNat_neg rfl (by omega)
  have hM3 := ((hM.stk (v := r .x13) hx2 hlim (a := top + 18446744073709551488#64) (by omega) (by omega)).stk
    (v := 8#64) hx2 hlim (a := top + 18446744073709551496#64) (by omega) (by omega)).stk (v := 0#64) hx2 hlim
    (a := top + 18446744073709551504#64) (by omega) (by omega)
  have hR := h2
  unfold At
  rv_introT hR
  rv_symTH hp stop [2178, 2180] with [hL] using []
  · refine hk _ _ (fun _ => rfl) (fun h => absurd hc (by bv_omega)) rfl ?_ ?_ ?_ ?_ hM3
    all_goals first
      | rw [Tactic.rf_get_x26]
      | rw [Tactic.rf_get_x21]
      | rw [Tactic.rf_get_x11]
      | rw [Tactic.rf_get_x22]
  · refine hk _ _ (fun h => absurd hc (by bv_omega)) (fun _ => rfl) rfl ?_ ?_ ?_ ?_ hM3
    all_goals first
      | rw [Tactic.rf_get_x26]
      | rw [Tactic.rf_get_x21]
      | rw [Tactic.rf_get_x11]
      | rw [Tactic.rf_get_x22]

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.rows_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rows_empty

end Rv64mc.ProofF.Bus.TableSumcheck
