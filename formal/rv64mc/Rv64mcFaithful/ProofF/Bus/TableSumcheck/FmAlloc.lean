/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.FmAlloc

  **`table_sumcheck`'s buffer for a table's bus forms' values** (labels 1292 to 1318): the table's forms `Vec` at
  `fa` (its pointer at `fa + 8`, its length `c` at `fa + 16`); `c = 0` to label 1330; else `allocate_first_fit` of
  `16 c` bytes into the frame's `0x198` (`AffSpecT.site`, `halt` on `Err`, a stop only without `Room`), `used`
  raised, the forms' cursors (label 1319).

  ## Main results

  * `fm_alloc`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.PtAlloc
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.TmFree

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bytecode.Evaluate (At)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Auto (AllocAtS AllocNew AffNew AffErr allocFacts)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame}

set_option maxHeartbeats 170000 in -- one executor run over the allocation, its branches and their closing
set_option linter.unusedVariables false in -- context facts the executor's closers read by scanning
set_option rv_sym.heap true in
/-- **Labels 1292 to 1318**: `fa` the table's forms `Vec` (the frame's `0x60` plus `s4 + 8 s8`), `c` its length;
to label 1330 (`c = 0`), to label 1319 (`c > 0`) with the block `⟨fp, alignSize (16 c)⟩` new, `s4 = fp`,
`s6 = fp + 8`, `s5` the forms' pointer and `s7` past them, or `halt` without `Room`. -/
theorem fm_alloc (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hDA : L.d_ALLOCATOR_8.addr = 0xa0002008#64) (hF : AffSpecT env p L.allocateFirstFit.idx)
    (hH : HaltH env p L.halt.idx) (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    {Out : Word → Prop} {live lv : List Hole} {τ' : Nat} {regs : Reg → Word} {m M : MachineState}
    (hM : Mx env Out live lv τ' top ret regs m M) (hx2 : regs .x2 = top) (hl : ∀ b ∈ live, b ∈ lv)
    {r : Reg → Word} (h2 : r .x2 = top + 18446744073709551040#64)
    {fa : Word} (hfa : M.getMem (top + 18446744073709551136#64) + (r .x20 + r .x24 <<< 3) = fa)
    (hfal : fa.toNat % 8 = 0) (wf8 : inWindow (fa + 8#64) 8 = true) (wf16 : inWindow (fa + 16#64) 8 = true)
    {c : Nat} (hcv : M.getMem (fa + 16#64) = BitVec.ofNat 64 c) (hcn : c ≤ 0x0555555555555555)
    (hstop : ∀ fr st r' m', r' .x10 = 2 ∧ 0 < c ∧ ¬ Room env.alloc τ' (alignSize (16 * c)) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (h0 : c = 0 → ∀ r', r' .x2 = top + 18446744073709551040#64 → r' .x8 = r .x8 → r' .x9 = 0#64 →
      r' .x18 = r .x18 → r' .x19 = 0#64 → r' .x24 = r .x24 → r' .x25 = r .x25 → r' .x26 = r .x26 → r' .x27 = r .x27 →
      At p i Q ret top rest 2660 r' M)
    (hk : ∀ (fp : Word) r' M', 0 < c → r' .x2 = top + 18446744073709551040#64 → r' .x8 = r .x8 →
      r' .x9 = BitVec.ofNat 64 c → r' .x18 = r .x18 → r' .x19 = BitVec.ofNat 64 c <<< 4 → r' .x20 = fp →
      r' .x21 = M.getMem (fa + 8#64) →
      r' .x22 = fp + 8#64 →
      r' .x23 = M.getMem (fa + 8#64) + (BitVec.ofNat 64 c <<< 4 + BitVec.ofNat 64 c <<< 3) →
      r' .x24 = r .x24 → r' .x25 = r .x25 → r' .x26 = r .x26 → r' .x27 = r .x27 →
      fp.toNat % 8 = 0 → env.alloc.bottom ≤ fp.toNat → fp.toNat + alignSize (16 * c) ≤ env.alloc.top →
      Mx env Out live (⟨fp.toNat, alignSize (16 * c)⟩ :: lv) (τ' + alignSize (16 * c)) top ret regs m M' →
      (∀ y, ¬ (StepW env lv (top + 18446744073709551040#64) y ∨ (top.toNat - 168 ≤ y.toNat ∧
        y.toNat < top.toNat - 144)) → M'.getMem y = M.getMem y) →
      At p i Q ret top rest 2638 r' M') :
    At p i Q ret top rest 2584 r M := by
  obtain ⟨⟨g, hA, hτ⟩, -⟩ := id hM
  obtain ⟨i1, -⟩ := imgFacts hae
  have hw := hM.2.2.2.2.1
  have hsl := hw.stackLimit_ge
  have hlay := env.layout
  have hA8 : L.d_ALLOCATOR_8.hi + L.d_ALLOCATOR_8.lo = 0xa0002008#64 := hL.d_ALLOCATOR_8.trans hDA
  have eA : (L.d_ALLOCATOR_8.hi + L.d_ALLOCATOR_8.lo).toNat = env.alloc.heap := by rw [hA8, i1]; rfl
  have ha := hF.site hae (g := g) (lv := lv) hτ eA
  have hA' := AllocAtS.intro hA
  have hst := hM.2.2.2.1
  have hc64 : c < 2 ^ 64 := by omega
  have h16c : (BitVec.ofNat 64 c <<< 4).toNat = 16 * c := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  have e136 : (top + 18446744073709551136#64).toNat = top.toNat - 480 := toNat_neg rfl (by omega)
  have e448 : (top + 18446744073709551448#64).toNat = top.toNat - 168 := toNat_neg rfl (by omega)
  have f456 : (top + 18446744073709551456#64).toNat = top.toNat - 160 := toNat_neg rfl (by omega)
  have f464 : (top + 18446744073709551464#64).toNat = top.toNat - 152 := toNat_neg rfl (by omega)
  have e456 : (top + 18446744073709551456#64).toNat = (top + 18446744073709551448#64).toNat + 8 := by omega
  have e464 : (top + 18446744073709551464#64).toNat = (top + 18446744073709551448#64).toNat + 16 := by omega
  have s8 : (top + 18446744073709551448#64 + 8).toNat = top.toNat - 160 := by
    rw [BitVec.toNat_add, e448, show (8 : Word).toNat = 8 from rfl]; omega
  have s16 : (top + 18446744073709551448#64 + 16).toNat = top.toNat - 152 := by
    rw [BitVec.toNat_add, e448, show (16 : Word).toNat = 16 from rfl]; omega
  have hsw : ∀ a : Word, (a = top + 18446744073709551448#64 ∨ a = top + 18446744073709551448#64 + 8 ∨
      a = top + 18446744073709551448#64 + 16) → top.toNat - 576 ≤ a.toNat ∧ a.toNat < top.toNat - 104 := by
    rintro a (rfl | rfl | rfl) <;> omega
  have hsw' : ∀ a : Word, (a = top + 18446744073709551448#64 ∨ a = top + 18446744073709551448#64 + 8 ∨
      a = top + 18446744073709551448#64 + 16) → top.toNat - 168 ≤ a.toNat ∧ a.toNat < top.toNat - 144 := by
    rintro a (rfl | rfl | rfl) <;> omega
  have hs0 : 0 < env.alloc.statSize := by
    have := (env.alloc_fields.2.2.1 env.alloc.firstSizeOff (List.mem_cons_self ..)).2; omega
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hw
  subst hfa
  have hR := h2
  unfold At
  rv_introT hR
  rv_symTH hp stop [2638, 2660] with [hL] using [ha, hH]
  all_goals try first
    | with_reducible exact wf8
    | with_reducible exact wf16
  all_goals try (show 0 < c; rw [hcv] at hc_1; bv_omega)
  -- `c = 0`: to label 1330
  · have hc0 : c = 0 := by rw [hcv] at hc; bv_omega
    refine h0 hc0 _ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals first
      | (rw [Tactic.rf_get_x9]; exact hc)
      | rw [Tactic.rf_get_x18]
      | (rw [Tactic.rf_get_x19, hc]; rfl)
      | rw [Tactic.rf_get_x8]
      | rw [Tactic.rf_get_x24]
      | rw [Tactic.rf_get_x25]
      | rw [Tactic.rf_get_x26]
      | rw [Tactic.rf_get_x27]
  -- the size's bound
  · rw [hcv, h16c]; simp only [BitVec.toNat_ofNat]; omega
  -- `Err`: no room
  · have := galloc_none_not_room hA.1 hτ ⟨1, rfl⟩
      (AffErr.of_eq hret1_16 (w := top + 18446744073709551456#64) e456 hc)
    rwa [hcv, h16c] at this
  -- `Ok`: the block
  · have hc0 : 0 < c := by rw [hcv] at hc_1; bv_omega
    obtain ⟨q, g', hNw⟩ := AffNew.of_ne hret1_16 (w := top + 18446744073709551456#64) e456 hc
    have hN := hNw.done (top + 18446744073709551464#64) e464
    have hq := hNw.ptr (top + 18446744073709551448#64) rfl
    rw [hcv, h16c] at hN
    have hMa := Mx.allocS hM hx2 (by omega) hl hsw hret1_14 hret1_15 hret1_17 eA hN
    refine hk (m1.getMem (top + 18446744073709551448#64)) _ _ hc0 rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ fun y hy => ?_
    all_goals try first
      | (rw [Tactic.rf_get_x9, hcv])
      | rw [Tactic.rf_get_x18]
      | (rw [Tactic.rf_get_x19, hcv])
      | (rw [Tactic.rf_get_x23, hcv])
      | rw [Tactic.rf_get_x8]
      | rw [Tactic.rf_get_x20]
      | rw [Tactic.rf_get_x21]
      | rw [Tactic.rf_get_x22]
      | rw [Tactic.rf_get_x24]
      | rw [Tactic.rf_get_x25]
      | rw [Tactic.rf_get_x26]
      | rw [Tactic.rf_get_x27]
      | (rw [hq]; exact hN.al8)
      | (rw [hq]; exact hN.lo)
      | (rw [hq]; exact hN.hi)
      | (rw [hq]; exact hMa)
    rw [MachineState.getMem_setMem_ne fun e =>
      hy (.inl (by subst e; exact .inr (.inr (.inl ⟨by omega, by omega⟩))))]
    exact hret1_14 y fun h => hy (by
      rcases h with h | h
      · exact .inl h
      · exact .inr (hsw' y h))

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.fm_alloc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fm_alloc

end Rv64mc.ProofF.Bus.TableSumcheck
