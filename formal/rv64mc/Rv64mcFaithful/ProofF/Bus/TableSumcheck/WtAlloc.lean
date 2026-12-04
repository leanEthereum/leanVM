/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.WtAlloc

  **`table_sumcheck`'s weights' allocation** (labels 183 to 206, 227 to 230): `T = tables.len` from the frame's
  `0x40`, `16 T` spilled to `0x30` and `a7` to `0x00`; `T = 0` to the empty vector (dangling `8` at `0x38`) and the
  point's length tested (to label 231 or 1063); else `allocate_first_fit` of `16 T` bytes into the frame's `0x198`
  (`AffSpecT.site`, `halt` on `Err`, a stop only without `Room`), `used` raised, the buffer's address at `0x38`, to
  the fill (label 207).

  ## Main results

  * `wt_alloc`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.PtAlloc

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bytecode.Evaluate (At)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Auto (AllocAtS AllocNew AffNew AffErr allocFacts)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame}

/-- The frame after labels 183 to 186: `16 T` at `0x30`, `a7` at `0x00`. -/
def spill2 (top a : Word) (M : MachineState) : MachineState :=
  (M.setMem (top + 18446744073709551088#64) (M.getMem (top + 18446744073709551104#64) <<< 4)).setMem
    (top + 18446744073709551040#64) a

set_option maxHeartbeats 440000 in -- one executor run over the allocation, its branches and their closing
set_option linter.unusedVariables false in -- context facts the executor's closers read by scanning
set_option rv_sym.heap true in
/-- **Labels 183 to 206, 227 to 230**: `T` at `0x40`, `n` at `0x48`; for `T = 0` to label 231 (`n ≠ 0`) or 1063
(`n = 0`); else to the fill (label 207) with the weights' block `⟨wp, alignSize (16 T)⟩` new, or `halt` without
`Room`. -/
theorem wt_alloc (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hDA : L.d_ALLOCATOR_4.addr = 0xa0002008#64) (hF : AffSpecT env p L.allocateFirstFit.idx)
    (hH : HaltH env p L.halt.idx) (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    {Out : Word → Prop} {live lv : List Hole} {τ' : Nat} {regs : Reg → Word} {m M : MachineState}
    (hM : Mx env Out live lv τ' top ret regs m M) (hx2 : regs .x2 = top) (hl : ∀ b ∈ live, b ∈ lv) {T n : Nat}
    (hT : T < 2 ^ 58) (m40 : M.getMem (top + 18446744073709551104#64) = BitVec.ofNat 64 T)
    (hn : n < 2 ^ 64) (m48 : M.getMem (top + 18446744073709551112#64) = BitVec.ofNat 64 n) {r : Reg → Word}
    (h2 : r .x2 = top + 18446744073709551040#64)
    (hstop : ∀ fr st r' m', r' .x10 = 2 ∧ 0 < T ∧ ¬ Room env.alloc τ' (alignSize (16 * T)) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (h0 : T = 0 → ∀ r' M', r' .x2 = top + 18446744073709551040#64 → r' .x8 = r .x8 → r' .x22 = r .x22 →
      M'.getMem (top + 18446744073709551096#64) = 8#64 →
      M'.getMem (top + 18446744073709551088#64) = BitVec.ofNat 64 (16 * T) →
      M'.getMem (top + 18446744073709551040#64) = r .x21 → Mx env Out live lv τ' top ret regs m M' →
      (∀ y, y.toNat ≠ top.toNat - 528 → y.toNat ≠ top.toNat - 576 → y.toNat ≠ top.toNat - 520 →
        M'.getMem y = M.getMem y) →
      (n ≠ 0 → At p i Q ret top rest 462 r' M') ∧ (n = 0 → At p i Q ret top rest 2126 r' M'))
    (hk : ∀ (wp : Word) r' M', 0 < T → r' .x2 = top + 18446744073709551040#64 → r' .x8 = r .x8 →
      r' .x22 = r .x22 → r' .x10 = 1#64 → r' .x11 = wp → r' .x18 = BitVec.ofNat 64 (16 * T) →
      wp.toNat % 8 = 0 → env.alloc.bottom ≤ wp.toNat → wp.toNat + alignSize (16 * T) ≤ env.alloc.top →
      M'.getMem (top + 18446744073709551096#64) = wp →
      M'.getMem (top + 18446744073709551088#64) = BitVec.ofNat 64 (16 * T) →
      M'.getMem (top + 18446744073709551040#64) = r .x21 →
      Mx env Out live (⟨wp.toNat, alignSize (16 * T)⟩ :: lv) (τ' + alignSize (16 * T)) top ret regs m M' →
      (∀ y, ¬ StepW env lv (top + 18446744073709551040#64) y → y.toNat ≠ top.toNat - 168 →
        y.toNat ≠ top.toNat - 160 → y.toNat ≠ top.toNat - 152 → y.toNat ≠ top.toNat - 528 →
        y.toNat ≠ top.toNat - 576 → y.toNat ≠ top.toNat - 520 → M'.getMem y = M.getMem y) →
      At p i Q ret top rest 414 r' M') :
    At p i Q ret top rest 366 r M := by
  have hw := hM.2.2.2.2.1
  have hsl := hw.stackLimit_ge
  have hlay := env.layout
  have e088 : (top + 18446744073709551088#64).toNat = top.toNat - 528 := toNat_neg rfl (by omega)
  have e040 : (top + 18446744073709551040#64).toNat = top.toNat - 576 := toNat_neg rfl (by omega)
  have e096 : (top + 18446744073709551096#64).toNat = top.toNat - 520 := toNat_neg rfl (by omega)
  have hlim : env.stackLimit.toNat + 104 ≤ top.toNat := by omega
  have hM2 : Mx env Out live lv τ' top ret regs m (spill2 top (r .x21) M) :=
    (hM.stk hx2 hlim (by omega) (by omega)).stk hx2 hlim (by omega) (by omega)
  obtain ⟨⟨g, hA, hτ⟩, -⟩ := id hM2
  have hA' := AllocAtS.intro hA
  unfold spill2 at hA'
  have hM2u := hM2
  unfold spill2 at hM2u
  obtain ⟨i1, -⟩ := imgFacts hae
  have hA8 : L.d_ALLOCATOR_4.hi + L.d_ALLOCATOR_4.lo = 0xa0002008#64 := hL.d_ALLOCATOR_4.trans hDA
  have eA : (L.d_ALLOCATOR_4.hi + L.d_ALLOCATOR_4.lo).toNat = env.alloc.heap := by rw [hA8, i1]; rfl
  have ha := hF.site hae (g := g) (lv := lv) hτ eA
  have hst := hM.2.2.2.1
  have h16n : (BitVec.ofNat 64 T <<< 4).toNat = 16 * T := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  have hsh : BitVec.ofNat 64 T <<< 4 = BitVec.ofNat 64 (16 * T) := by
    apply BitVec.eq_of_toNat_eq; rw [h16n, BitVec.toNat_ofNat]; omega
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
  have hs0 : 0 < env.alloc.statSize := by
    have := (env.alloc_fields.2.2.1 env.alloc.firstSizeOff (List.mem_cons_self ..)).2; omega
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hw
  have hR := h2
  unfold At
  rv_introT hR
  rv_symTH hp stop [414, 462, 2126] with [hL] using [ha, hH]
  all_goals try (show 0 < T; bv_omega)
  -- `T = 0`: the empty vector, the point's length tested
  · have hT0 : T = 0 := by rw [m40] at hc_1; bv_omega
    have hn0 : n = 0 := by rw [m48] at hc; bv_omega
    refine (h0 hT0 _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ fun y n1 n2 n3 => ?_).2 hn0
    · rfl
    · rw [Tactic.rf_get_x8]
    · rw [Tactic.rf_get_x22]
    · exact MachineState.getMem_setMem_eq
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq, m40, hsh]
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
    · exact hM2u.stk hx2 hlim (by omega) (by omega)
    rw [MachineState.getMem_setMem_ne fun e => n3 (by subst e; omega),
      MachineState.getMem_setMem_ne fun e => n2 (by subst e; omega),
      MachineState.getMem_setMem_ne fun e => n1 (by subst e; omega)]
  · have hT0 : T = 0 := by rw [m40] at hc_1; bv_omega
    have hn0 : n ≠ 0 := fun e => hc (by rw [m48, e])
    refine (h0 hT0 _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ fun y n1 n2 n3 => ?_).1 hn0
    · rfl
    · rw [Tactic.rf_get_x8]
    · rw [Tactic.rf_get_x22]
    · exact MachineState.getMem_setMem_eq
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq, m40, hsh]
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
    · exact hM2u.stk hx2 hlim (by omega) (by omega)
    rw [MachineState.getMem_setMem_ne fun e => n3 (by subst e; omega),
      MachineState.getMem_setMem_ne fun e => n2 (by subst e; omega),
      MachineState.getMem_setMem_ne fun e => n1 (by subst e; omega)]
  -- the size's bound
  · rw [m40, h16n]; simp only [BitVec.toNat_ofNat]; omega
  -- `Ok`: the block
  · have hTp : 0 < T := by rw [m40] at hc_1; bv_omega
    obtain ⟨q, g', hNw⟩ := AffNew.of_ne hret1_16 (w := top + 18446744073709551456#64) e456 hc
    have hN := hNw.done (top + 18446744073709551464#64) e464
    have hq := hNw.ptr (top + 18446744073709551448#64) rfl
    rw [m40, h16n] at hN
    have hMa := Mx.allocS hM2 hx2 (by omega) hl hsw hret1_14 hret1_15 hret1_17 eA hN
    have hMb := hMa.stk hx2 (by omega) (a := top + 18446744073709551096#64)
      (v := m1.getMem (top + 18446744073709551448#64)) (by omega) (by omega)
    have nS : ∀ y : Word, top.toNat - 576 ≤ y.toNat → y.toNat < top.toNat - 104 →
        ¬ StepW env lv (top + 18446744073709551040#64) y := fun y y1 y2 h => by
      rcases h with ⟨-, h⟩ | h | ⟨-, h⟩ | ⟨-, h, -⟩
      · rw [e040] at h; omega
      · exact h
      · omega
      · omega
    have nr : ∀ y : Word, top.toNat - 576 ≤ y.toNat → y.toNat < top.toNat - 168 →
        ¬ (StepW env lv (top + 18446744073709551040#64) y ∨ y = top + 18446744073709551448#64 ∨
          y = top + 18446744073709551448#64 + 8 ∨ y = top + 18446744073709551448#64 + 16) := fun y y1 y2 h => by
      rcases h with h | h | h | h
      · exact nS y y1 (by omega) h
      · subst h; omega
      · subst h; omega
      · subst h; omega
    have na : ∀ y : Word, top.toNat - 576 ≤ y.toNat → y.toNat < top.toNat - 168 →
        L.d_ALLOCATOR_4.hi + L.d_ALLOCATOR_4.lo ≠ y := fun y y1 y2 e =>
      nS y y1 (by omega) (by subst e; exact .inr (.inr (.inl ⟨by omega, by omega⟩)))
    refine hk (m1.getMem (top + 18446744073709551448#64)) _ _ hTp rfl rfl rfl rfl rfl ?_ ?_ ?_ ?_
      MachineState.getMem_setMem_eq ?_ ?_ ?_ fun y hy n1 n2 n3 n4 n5 n6 => ?_
    · rw [Tactic.rf_get_x18, m40, hsh]
    · rw [hq]; exact hN.al8
    · rw [hq]; exact hN.lo
    · rw [hq]; exact hN.hi
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Ne.symm (na _ (by omega) (by omega))), hret1_14 _ (nr _ (by omega) (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq, m40, hsh]
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Ne.symm (na _ (by omega) (by omega))), hret1_14 _ (nr _ (by omega) (by omega)),
        MachineState.getMem_setMem_eq]
    · rw [hq]; exact hMb
    · rw [MachineState.getMem_setMem_ne fun e => n6 (by subst e; omega),
        MachineState.getMem_setMem_ne fun e => hy (by subst e; exact .inr (.inr (.inl ⟨by omega, by omega⟩))),
        hret1_14 y fun h => by
          rcases h with h | h | h | h
          · exact hy h
          · exact n1 (by subst h; omega)
          · exact n2 (by subst h; omega)
          · exact n3 (by subst h; omega),
        MachineState.getMem_setMem_ne fun e => n5 (by subst e; omega),
        MachineState.getMem_setMem_ne fun e => n4 (by subst e; omega)]
  -- `Err`: no room
  · have := galloc_none_not_room hA.1 hτ ⟨1, rfl⟩
      (AffErr.of_eq hret1_16 (w := top + 18446744073709551456#64) e456 hc)
    rwa [m40, h16n] at this

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.wt_alloc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wt_alloc

end Rv64mc.ProofF.Bus.TableSumcheck
