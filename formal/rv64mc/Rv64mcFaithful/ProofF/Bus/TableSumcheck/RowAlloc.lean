/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.RowAlloc

  **`table_sumcheck`'s row's prefix buffer** (labels 1101 to 1121): the height `h` at `s5`, at most the point's
  length (the frame's `0x48`; the panic excluded); `h = 0` to label 1128; else `allocate_first_fit` of `16 h` bytes into
  the frame's `0x198` (`AffSpecT.site`, `halt` on `Err`, a stop only without `Room`), `used` raised, and `memcpy`'s
  arguments (the new block, the point, `16 h`) before its call (label 1122).

  ## Main results

  * `rw_alloc`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.FmAlloc

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bytecode.Evaluate (At)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Auto (AllocAtS AllocNew AffNew AffErr allocFacts)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame}

set_option linter.unusedVariables false in -- context facts the executor's closers read by scanning
set_option rv_sym.heap true in
/-- **Labels 1101 to 1121**: `hh` the height at `s5` (at most the point's length `n`); to label 1128 (`hh = 0`), or to
`memcpy`'s call (label 1122) with the block `⟨fp, alignSize (16 hh)⟩` new and `memcpy(fp, point, 16 hh)`'s
arguments, or `halt` without `Room`. -/
theorem rw_alloc (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hDA : L.d_ALLOCATOR_6.addr = 0xa0002008#64) (hF : AffSpecT env p L.allocateFirstFit.idx)
    (hH : HaltH env p L.halt.idx) (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    {Out : Word → Prop} {live lv : List Hole} {τ' : Nat} {regs : Reg → Word} {m M : MachineState}
    (hM : Mx env Out live lv τ' top ret regs m M) (hx2 : regs .x2 = top) (hl : ∀ b ∈ live, b ∈ lv)
    {r : Reg → Word} (h2 : r .x2 = top + 18446744073709551040#64)
    (h22 : r .x22 = L.d_ALLOCATOR_6.hi + L.d_ALLOCATOR_6.lo)
    {hh n : Nat} (mh : M.getMem (r .x21) = BitVec.ofNat 64 hh)
    (mn : M.getMem (top + 18446744073709551112#64) = BitVec.ofNat 64 n) (hhn : hh ≤ n)
    (hnb : n ≤ 0x0555555555555555) (wh : inWindow (r .x21) 8 = true) (ah : (r .x21).toNat % 8 = 0)
    (hstop : ∀ fr st r' m', r' .x10 = 2 ∧ 0 < hh ∧ ¬ Room env.alloc τ' (alignSize (16 * hh)) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (h0 : hh = 0 → ∀ r', r' .x2 = top + 18446744073709551040#64 → r' .x8 = r .x8 → r' .x9 = r .x9 → r' .x18 = 0#64 →
      r' .x19 = 0#64 → r' .x20 = r .x20 → r' .x21 = r .x21 → r' .x22 = r .x22 → r' .x23 = r .x23 →
      r' .x24 = r .x24 → r' .x25 = r .x25 → r' .x26 = r .x26 → r' .x27 = r .x27 → At p i Q ret top rest 2256 r' M)
    (hk : ∀ (fp : Word) r' M', 0 < hh → r' .x2 = top + 18446744073709551040#64 → r' .x8 = r .x8 → r' .x9 = r .x9 →
      r' .x18 = BitVec.ofNat 64 hh → r' .x19 = BitVec.ofNat 64 hh <<< 4 → r' .x20 = fp → r' .x10 = fp →
      r' .x11 = M.getMem (top + 18446744073709551072#64) → r' .x12 = BitVec.ofNat 64 hh <<< 4 →
      r' .x21 = r .x21 → r' .x22 = r .x22 → r' .x23 = r .x23 → r' .x24 = r .x24 → r' .x25 = r .x25 →
      r' .x26 = r .x26 → r' .x27 = r .x27 →
      fp.toNat % 8 = 0 → env.alloc.bottom ≤ fp.toNat → fp.toNat + alignSize (16 * hh) ≤ env.alloc.top →
      Mx env Out live (⟨fp.toNat, alignSize (16 * hh)⟩ :: lv) (τ' + alignSize (16 * hh)) top ret regs m M' →
      (∀ y, ¬ (StepW env lv (top + 18446744073709551040#64) y ∨ (top.toNat - 168 ≤ y.toNat ∧
        y.toNat < top.toNat - 144)) → M'.getMem y = M.getMem y) →
      At p i Q ret top rest 2244 r' M') :
    At p i Q ret top rest 2202 r M := by
  obtain ⟨⟨g, hA, hτ⟩, -⟩ := id hM
  obtain ⟨i1, -⟩ := imgFacts hae
  have hw := hM.2.2.2.2.1
  have hsl := hw.stackLimit_ge
  have hlay := env.layout
  have hA8 : L.d_ALLOCATOR_6.hi + L.d_ALLOCATOR_6.lo = 0xa0002008#64 := hL.d_ALLOCATOR_6.trans hDA
  have eA : (L.d_ALLOCATOR_6.hi + L.d_ALLOCATOR_6.lo).toNat = env.alloc.heap := by rw [hA8, i1]; rfl
  have ha := hF.site hae (g := g) (lv := lv) hτ eA
  have hA' := AllocAtS.intro hA
  have hst := hM.2.2.2.1
  have hc64 : hh < 2 ^ 64 := by omega
  have h16c : (BitVec.ofNat 64 hh <<< 4).toNat = 16 * hh := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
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
  have hR := And.intro h2 h22
  unfold At
  rv_introT hR
  rv_symTH hp stop [2244, 2256] with [hL] using [ha, hH]
  all_goals try with_reducible exact wh
  all_goals try (exfalso; rw [mh, mn] at hc; bv_omega)
  all_goals try (show 0 < hh; rw [mh] at hc_1; bv_omega)
  -- `h = 0`: to label 1128
  · have hc0 : hh = 0 := by rw [mh] at hc; bv_omega
    refine h0 hc0 _ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals first
      | (rw [Tactic.rf_get_x18]; exact hc)
      | (rw [Tactic.rf_get_x19, hc]; rfl)
      | rw [Tactic.rf_get_x8]
      | rw [Tactic.rf_get_x9]
      | rw [Tactic.rf_get_x20]
      | rw [Tactic.rf_get_x21]
      | (rw [Tactic.rf_get_x22]; exact h22.symm)
      | rw [Tactic.rf_get_x23]
      | rw [Tactic.rf_get_x24]
      | rw [Tactic.rf_get_x25]
      | rw [Tactic.rf_get_x26]
      | rw [Tactic.rf_get_x27]
  -- the size's bound
  · rw [mh, h16c]; simp only [BitVec.toNat_ofNat]; omega
  -- `Err`: no room
  · have := galloc_none_not_room hA.1 hτ ⟨1, rfl⟩
      (AffErr.of_eq hret2_16 (w := top + 18446744073709551456#64) e456 hc)
    rwa [mh, h16c] at this

  -- `Ok`: the block
  · have hc0 : 0 < hh := by rw [mh] at hc_2; bv_omega
    obtain ⟨q, g', hNw⟩ := AffNew.of_ne hret2_16 (w := top + 18446744073709551456#64) e456 hc
    have hN := hNw.done (top + 18446744073709551464#64) e464
    have hq := hNw.ptr (top + 18446744073709551448#64) rfl
    rw [mh, h16c] at hN
    have hMa := Mx.allocS hM hx2 (by omega) hl hsw hret2_14 hret2_15 hret2_17 eA hN
    have t072 : (top + 18446744073709551072#64).toNat = top.toNat - 544 := toNat_neg rfl (by omega)
    have t040 : (top + 18446744073709551040#64).toNat = top.toNat - 576 := toNat_neg rfl (by omega)
    have hk72 : m2.getMem (top + 18446744073709551072#64) = M.getMem (top + 18446744073709551072#64) :=
      hret2_14 _ fun h => by
        rcases h with h | h
        · rcases h with ⟨h1, h2⟩ | h | ⟨h1, h2⟩ | ⟨h1, h2, -⟩ <;> first | exact h | omega
        · rcases h with h | h | h <;>
            (have := congrArg BitVec.toNat h; simp only [t072, e448, s8, s16] at this; omega)
    refine hk (m2.getMem (top + 18446744073709551448#64)) _ _ hc0 rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ (by rw [hq]; exact hMa) fun y hy => by
        rw [MachineState.getMem_setMem_ne fun e =>
          hy (.inl (by subst e; exact .inr (.inr (.inl ⟨by omega, by omega⟩))))]
        exact hret2_14 y fun h => hy (by
          rcases h with h | h
          · exact .inl h
          · exact .inr (hsw' y h))
    all_goals first
      | (rw [Tactic.rf_get_x18, mh])
      | (rw [Tactic.rf_get_x19, mh])
      | (rw [Tactic.rf_get_x12, mh])
      | (rw [Tactic.rf_get_x11]; exact hk72)
      | rw [Tactic.rf_get_x10]
      | rw [Tactic.rf_get_x8]
      | rw [Tactic.rf_get_x9]
      | rw [Tactic.rf_get_x20]
      | rw [Tactic.rf_get_x21]
      | (rw [Tactic.rf_get_x22]; exact h22.symm)
      | rw [Tactic.rf_get_x23]
      | rw [Tactic.rf_get_x24]
      | rw [Tactic.rf_get_x25]
      | rw [Tactic.rf_get_x26]
      | rw [Tactic.rf_get_x27]
      | (rw [hq]; exact hN.al8)
      | (rw [hq]; exact hN.lo)
      | (rw [hq]; exact hN.hi)

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.rw_alloc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rw_alloc

end Rv64mc.ProofF.Bus.TableSumcheck
