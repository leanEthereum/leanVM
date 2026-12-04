/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.ScOk

  **`table_sumcheck` after `sumcheck`'s `Ok`** (labels 93 to 123): the point's length and the claim spilled to the
  frame's `0x18`, `0x10`, `0x08`, the options' buffer freed (`DeallocSpecTC.site`, `used` lowered; none for `n = 0`),
  the reversal's capacity check (its panic excluded: `n ≤ 0x0555…`), to the reversal's allocation (label 138).

  ## Main results

  * `sc_ok`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.SumcheckCall

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bytecode.Evaluate (At)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.ProofF.Auto (AllocAtS allocFacts free_hi)
open Rv64mc.ProofF.Bus.FromElemForms (mul24)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame}

/-- The frame after the three spills of labels 98 to 102: the point's length at `0x18`, the claim's limbs at `0x10`,
`0x08`, read from the slot. -/
def spill3 (top : Word) (M : MachineState) : MachineState :=
  ((M.setMem (top + 18446744073709551064#64) (M.getMem (top + 18446744073709551464#64))).setMem
    (top + 18446744073709551056#64) (M.getMem (top + 18446744073709551472#64))).setMem (top + 18446744073709551048#64)
    (M.getMem (top + 18446744073709551480#64))

set_option maxHeartbeats 220000 in -- one executor run per case of `n`, over the free and the checks
set_option linter.unusedVariables false in -- context facts the executor's closers read by scanning
set_option rv_sym.heap true in
/-- **Labels 93 to 123**, `sumcheck`'s `Ok`: the slot's capacity word `cap`, its length `n` (the options'), the
options' block `⟨q, alignSize (24 n)⟩` freed when `n > 0`; to label 138 with the point's pointer in `s1`, `n` in
`a1`, `16 n` in `s2`, `cap` in `s3`, the spills, and `Mx` without the options' block. -/
theorem sc_ok (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hDA : L.d_ALLOCATOR_1.addr = 0xa0002008#64) {nD : Nat} (hDe : DeallocSpecTC env p L.deallocate.idx nD)
    (hroom : env.stackLimit.toNat + 0x240 + nD ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    {Out : Word → Prop} {live lv : List Hole} {τ' : Nat} {regs : Reg → Word} {m M : MachineState}
    (hM : Mx env Out live lv τ' top ret regs m M) (hx2 : regs .x2 = top) (hl : ∀ b ∈ live, b ∈ lv)
    (hOs : ∀ y, Out y → ¬ (top.toNat - 104 ≤ y.toNat ∧ y.toNat < top.toNat))
    {n cap : Nat} {q : Word} (hn : n ≤ 0x0555555555555555)
    (hbO : 0 < n → (⟨q.toNat, alignSize (24 * n)⟩ : Hole) ∈ lv ∧
      (⟨q.toNat, alignSize (24 * n)⟩ : Hole) ∉ live)
    {r : Reg → Word} (h2 : r .x2 = top + 18446744073709551040#64) (h18 : r .x18 = BitVec.ofNat 64 n)
    (h26 : r .x26 = q) (hcap : M.getMem (top + 18446744073709551448#64) = BitVec.ofNat 64 cap)
    (hcl : cap < 2 ^ 60) (hlen : M.getMem (top + 18446744073709551464#64) = BitVec.ofNat 64 n)
    (hk : ∀ r' M' lv', r' .x2 = top + 18446744073709551040#64 → r' .x8 = r .x8 →
      r' .x9 = M.getMem (top + 18446744073709551456#64) → r' .x11 = BitVec.ofNat 64 n →
      r' .x18 = BitVec.ofNat 64 n <<< 4 → r' .x19 = BitVec.ofNat 64 cap → r' .x20 = r .x20 → r' .x21 = r .x21 →
      r' .x22 = r .x22 → r' .x23 = r .x23 → r' .x24 = r .x24 → r' .x25 = r .x25 → r' .x26 = q →
      r' .x27 = r .x27 → (n = 0 → lv' = lv) → (0 < n → lv' = lv.erase ⟨q.toNat, alignSize (24 * n)⟩) →
      Mx env Out live lv' τ' top ret regs m M' →
      (∀ y, ¬ StepW env lv' (top + 18446744073709551040#64) y → M'.getMem y = (spill3 top M).getMem y) →
      At p i Q ret top rest 276 r' M') :
    At p i Q ret top rest 186 r M := by
  obtain ⟨-, -, -, hst, hWn, -⟩ := id hM
  obtain ⟨i1, -⟩ := imgFacts hae
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hWn
  have hlay := env.layout
  have hsl := hWn.stackLimit_ge
  have hA8 : L.d_ALLOCATOR_1.hi + L.d_ALLOCATOR_1.lo = 0xa0002008#64 := hL.d_ALLOCATOR_1.trans hDA
  have eA : (L.d_ALLOCATOR_1.hi + L.d_ALLOCATOR_1.lo).toNat = env.alloc.heap := by rw [hA8, i1]; rfl
  have hlim : env.stackLimit.toNat + 104 ≤ top.toNat := by omega
  have t064 : (top + 18446744073709551064#64).toNat = top.toNat - 552 := toNat_neg rfl (by omega)
  have t056 : (top + 18446744073709551056#64).toNat = top.toNat - 560 := toNat_neg rfl (by omega)
  have t048 : (top + 18446744073709551048#64).toNat = top.toNat - 568 := toNat_neg rfl (by omega)
  have t040 : (top + 18446744073709551040#64).toNat = top.toNat - 576 := toNat_neg rfl (by omega)
  have hM3 : Mx env Out live lv τ' top ret regs m (spill3 top M) :=
    ((hM.stk hx2 hlim (by omega) (by omega)).stk hx2 hlim (by omega) (by omega)).stk hx2 hlim (by omega)
      (by omega)
  obtain ⟨g, hA, hτ⟩ := hM3.1
  have hA' := AllocAtS.intro hA
  unfold spill3 at hA'
  have hn64 : n < 2 ^ 64 := by omega
  have hs0 : 0 < env.alloc.statSize := by
    have := (env.alloc_fields.2.2.1 env.alloc.firstSizeOff (List.mem_cons_self ..)).2; omega
  have n64a : top + 18446744073709551064#64 ≠ top + 18446744073709551056#64 := Tactic.ne_of_toNat (by omega)
  have n64b : top + 18446744073709551064#64 ≠ top + 18446744073709551048#64 := Tactic.ne_of_toNat (by omega)
  have hs064 : (spill3 top M).getMem (top + 18446744073709551064#64) = BitVec.ofNat 64 n := by
    unfold spill3
    rw [MachineState.getMem_setMem_ne n64b, MachineState.getMem_setMem_ne n64a, MachineState.getMem_setMem_eq, hlen]
  by_cases hn0 : n = 0
  · subst hn0
    have hR := And.intro h2 (And.intro h18 h26)
    unfold At
    rv_introT hR
    rv_symTH hp stop [276, 248, 246] with [hL] using []
    all_goals try (exfalso; rw [hcap] at hc; bv_omega)
    all_goals try (exfalso; rw [hlen] at hc; bv_omega)
    refine hk _ _ lv rfl rfl rfl ?_ ?_ ?_ rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) (fun h => absurd h (by omega))
      hM3 fun _ _ => rfl
    · rw [Tactic.rf_get_x11]; exact hlen
    · rw [Tactic.rf_get_x18, hlen]
    · rw [Tactic.rf_get_x19, hcap]
  · have hnp : 0 < n := by omega
    obtain ⟨hbm, hbn⟩ := hbO hnp
    obtain ⟨l', hd, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hbm
    have ha := hDe.site hae hbm rfl hd eA
    have hR := And.intro h2 (And.intro h18 h26)
    unfold At
    rv_introT hR
    have h24 : (BitVec.ofNat 64 n <<< 4 + BitVec.ofNat 64 n <<< 3).toNat = 24 * n := by
      rw [mul24 (by rw [BitVec.toNat_ofNat]; omega)]; simp only [BitVec.toNat_ofNat]; omega
    have hl' : ∀ b ∈ live, b ∈ lv.erase ⟨q.toNat, alignSize (24 * n)⟩ := fun b hb =>
      (List.mem_erase_of_ne fun e => hbn (by rw [← e]; exact hb)).2 (hl b hb)
    rv_symTH hp stop [276, 248, 246] with [hL] using [ha]
    all_goals try (exfalso; rw [hcap] at hc; bv_omega)
    all_goals try (exfalso; bv_omega)
    all_goals try (change alignSize (BitVec.ofNat 64 n <<< 4 + BitVec.ofNat 64 n <<< 3).toNat = _; rw [h24])
    all_goals
      have hm064 : m1.getMem (top + 18446744073709551064#64) = BitVec.ofNat 64 n := by
        have hn : ¬ StepW env (lv.erase ⟨q.toNat, alignSize (24 * n)⟩) (top + 18446744073709551040#64)
            (top + 18446744073709551064#64) := by
          rintro (⟨h1, h2⟩ | h | ⟨h1, h2⟩ | ⟨h1, h2, -⟩) <;> first | exact h | omega
        rw [hret1_14 _ hn]; exact hs064
    all_goals try (exfalso; rw [hm064] at hc; bv_omega)
    refine hk _ _ _ rfl rfl rfl ?_ ?_ ?_ rfl rfl rfl rfl rfl rfl rfl rfl (fun h => absurd h hn0) (fun _ => rfl)
      (hM3.free hx2 hlim hl' (by omega) hOs hret1_14 eA hret1_18.get ((free_hi hA.1 hbm hd).trans hτ) hret1_15
        hret1_19) fun y hy => ?_
    · rw [Tactic.rf_get_x11]; exact hm064
    · rw [Tactic.rf_get_x18, hm064]
    · rw [Tactic.rf_get_x19, hcap]
    · rw [MachineState.getMem_setMem_ne fun e => hy (by subst e; exact .inr (.inr (.inl ⟨by omega, by omega⟩)))]
      exact hret1_14 y hy

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.sc_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sc_ok

end Rv64mc.ProofF.Bus.TableSumcheck
