/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.RowHead

  **`table_sumcheck`'s rows' head** (labels 1063 to 1100, and 65 to 68): `T = tables.len` from the frame's `0x40`;
  `T = 0` to label 1370; else `allocate_first_fit` of `48 T` bytes (the rows' `Vec`'s buffer) into the frame's
  `0x198` (`AffSpecT.site`, `halt` on `Err`, a stop only without `Room`), `used` raised, the rows' `Vec` at `0x1c0`
  (capacity `T`, the buffer, length `0`), `k = min T h` at `0x178`; `k = 0` to the zip (label 1167), else the loop's
  cursors and to its head (label 1101). With no height (labels 65 to 68), to the `sumcheck` call with `n = 0`.

  ## Main results

  * `no_height`, `rw_head`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.WtAlloc

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bytecode.Evaluate (At)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Auto (AllocAtS AllocNew AffNew AffErr allocFacts)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame}

theorem ofNat_eq0 {a : Nat} (ha : a < 2 ^ 64) : BitVec.ofNat 64 a = 0#64 ↔ a = 0 := by
  constructor <;> intro h <;> bv_omega

theorem ofNat_lt {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a < BitVec.ofNat 64 b ↔ a < b := by
  constructor <;> intro h <;> bv_omega

theorem ofNat_le {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a ≤ BitVec.ofNat 64 b ↔ a ≤ b := by
  constructor <;> intro h <;> bv_omega

set_option maxHeartbeats 6000 in -- one short executor stretch
/-- **Labels 65 to 68**, no height: `n = 0`, the options' empty vector (dangling `8`); to the `sumcheck` call. -/
theorem no_height (hp : p[i]? = some (tmpl L)) {M : MachineState} {r : Reg → Word}
    (hk : ∀ r', r' .x2 = r .x2 → r' .x8 = r .x8 → r' .x21 = r .x21 → r' .x22 = r .x22 → r' .x16 = 0#64 →
      r' .x18 = 0#64 → r' .x26 = 8#64 → At p i Q ret top rest 170 r' M) :
    At p i Q ret top rest 130 r M := by
  have hR : r .x0 = r .x0 := rfl
  unfold At
  rv_introT hR
  rv_symTH hp stop [170]
  exact hk _ rfl rfl rfl rfl rfl rfl rfl

/-- The rows' `Vec` at `0x1c0` (capacity `T`, pointer `rp`, length `0`) and `k` at `0x178`. -/
def rows4 (top : Word) (T rp k : Word) (m : MachineState) : MachineState :=
  (((m.setMem (top + 18446744073709551488#64) T).setMem (top + 18446744073709551496#64) rp).setMem
    (top + 18446744073709551504#64) 0#64).setMem (top + 18446744073709551416#64) k

/-- **`rows4`'s words**, and with `TABLE_WIDTHS`' address `w` at `0x190`: each read back, the rest kept. -/
theorem rows4_read {top : Word} (h : 576 ≤ top.toNat) (T rp k w : Word) (m : MachineState) :
    ∀ m' ∈ [rows4 top T rp k m, (rows4 top T rp k m).setMem (top + 18446744073709551440#64) w],
      m'.getMem (top + 18446744073709551488#64) = T ∧ m'.getMem (top + 18446744073709551496#64) = rp ∧
      m'.getMem (top + 18446744073709551504#64) = 0#64 ∧ m'.getMem (top + 18446744073709551416#64) = k ∧
      ∀ y : Word, ¬ (top.toNat - 200 ≤ y.toNat ∧ y.toNat < top.toNat - 104) → m'.getMem y = m.getMem y := by
  have e488 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := toNat_neg rfl (by omega)
  have e496 : (top + 18446744073709551496#64).toNat = top.toNat - 120 := toNat_neg rfl (by omega)
  have e504 : (top + 18446744073709551504#64).toNat = top.toNat - 112 := toNat_neg rfl (by omega)
  have e416 : (top + 18446744073709551416#64).toNat = top.toNat - 200 := toNat_neg rfl (by omega)
  have e440 : (top + 18446744073709551440#64).toNat = top.toNat - 176 := toNat_neg rfl (by omega)
  have a1 : top + 18446744073709551488#64 ≠ top + 18446744073709551496#64 := Tactic.ne_of_toNat (by omega)
  have a2 : top + 18446744073709551488#64 ≠ top + 18446744073709551504#64 := Tactic.ne_of_toNat (by omega)
  have a3 : top + 18446744073709551488#64 ≠ top + 18446744073709551416#64 := Tactic.ne_of_toNat (by omega)
  have a4 : top + 18446744073709551488#64 ≠ top + 18446744073709551440#64 := Tactic.ne_of_toNat (by omega)
  have b2 : top + 18446744073709551496#64 ≠ top + 18446744073709551504#64 := Tactic.ne_of_toNat (by omega)
  have b3 : top + 18446744073709551496#64 ≠ top + 18446744073709551416#64 := Tactic.ne_of_toNat (by omega)
  have b4 : top + 18446744073709551496#64 ≠ top + 18446744073709551440#64 := Tactic.ne_of_toNat (by omega)
  have c3 : top + 18446744073709551504#64 ≠ top + 18446744073709551416#64 := Tactic.ne_of_toNat (by omega)
  have c4 : top + 18446744073709551504#64 ≠ top + 18446744073709551440#64 := Tactic.ne_of_toNat (by omega)
  have d4 : top + 18446744073709551416#64 ≠ top + 18446744073709551440#64 := Tactic.ne_of_toNat (by omega)
  have hy : ∀ y : Word, ¬ (top.toNat - 200 ≤ y.toNat ∧ y.toNat < top.toNat - 104) →
      (rows4 top T rp k m).getMem y = m.getMem y := fun y hy => by
    unfold rows4
    rw [MachineState.getMem_setMem_ne fun e => hy (by subst e; omega),
      MachineState.getMem_setMem_ne fun e => hy (by subst e; omega),
      MachineState.getMem_setMem_ne fun e => hy (by subst e; omega),
      MachineState.getMem_setMem_ne fun e => hy (by subst e; omega)]
  have h4 : (rows4 top T rp k m).getMem (top + 18446744073709551488#64) = T ∧
      (rows4 top T rp k m).getMem (top + 18446744073709551496#64) = rp ∧
      (rows4 top T rp k m).getMem (top + 18446744073709551504#64) = 0#64 ∧
      (rows4 top T rp k m).getMem (top + 18446744073709551416#64) = k := by
    unfold rows4
    refine ⟨?_, ?_, ?_, MachineState.getMem_setMem_eq⟩
    · rw [MachineState.getMem_setMem_ne a3, MachineState.getMem_setMem_ne a2, MachineState.getMem_setMem_ne a1,
        MachineState.getMem_setMem_eq]
    · rw [MachineState.getMem_setMem_ne b3, MachineState.getMem_setMem_ne b2, MachineState.getMem_setMem_eq]
    · rw [MachineState.getMem_setMem_ne c3, MachineState.getMem_setMem_eq]
  intro m' hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact ⟨h4.1, h4.2.1, h4.2.2.1, h4.2.2.2, hy⟩
  · refine ⟨?_, ?_, ?_, ?_, fun y hn => ?_⟩
    · rw [MachineState.getMem_setMem_ne a4]; exact h4.1
    · rw [MachineState.getMem_setMem_ne b4]; exact h4.2.1
    · rw [MachineState.getMem_setMem_ne c4]; exact h4.2.2.1
    · rw [MachineState.getMem_setMem_ne d4]; exact h4.2.2.2
    · rw [MachineState.getMem_setMem_ne fun e => hn (by subst e; omega)]; exact hy y hn

set_option maxHeartbeats 870000 in -- three executor runs (the allocation, the join at 1090) and four exits' closing
set_option linter.unusedVariables false in -- context facts the executor's closers read by scanning
set_option rv_sym.heap true in
/-- **Labels 1063 to 1100**: `T` at `0x40`, `16 T` at `0x30`, `h` in `s6`; to label 1370 (`T = 0`), to the zip
(label 1167, `min T h = 0`) or to the rows' loop (label 1101) with the rows' block `⟨rp, alignSize (48 T)⟩` new, or
`halt` without `Room`. -/
theorem rw_head (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hDA : L.d_ALLOCATOR_5.addr = 0xa0002008#64) (hF : AffSpecT env p L.allocateFirstFit.idx)
    (hH : HaltH env p L.halt.idx) (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    {Out : Word → Prop} {live lv : List Hole} {τ' : Nat} {regs : Reg → Word} {m M : MachineState}
    (hM : Mx env Out live lv τ' top ret regs m M) (hx2 : regs .x2 = top) (hl : ∀ b ∈ live, b ∈ lv) {T h : Nat}
    (hT : T < 2 ^ 56) (hh : h < 2 ^ 64) (m40 : M.getMem (top + 18446744073709551104#64) = BitVec.ofNat 64 T)
    (m30 : M.getMem (top + 18446744073709551088#64) = BitVec.ofNat 64 T <<< 4) {r : Reg → Word}
    (h2 : r .x2 = top + 18446744073709551040#64) (h22 : r .x22 = BitVec.ofNat 64 h)
    (hstop : ∀ fr st r' m', r' .x10 = 2 ∧ 0 < T ∧ ¬ Room env.alloc τ' (alignSize (48 * T)) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (h0 : T = 0 → ∀ r', r' .x2 = top + 18446744073709551040#64 → r' .x22 = r .x22 → r' .x13 = 0#64 →
      At p i Q ret top rest 2740 r' M)
    (hk : ∀ (rp : Word) r' M', 0 < T → r' .x2 = top + 18446744073709551040#64 →
      rp.toNat % 8 = 0 → env.alloc.bottom ≤ rp.toNat → rp.toNat + alignSize (48 * T) ≤ env.alloc.top →
      r' .x26 = rp → r' .x21 = M.getMem (top + 18446744073709551192#64) →
      M'.getMem (top + 18446744073709551488#64) = BitVec.ofNat 64 T →
      M'.getMem (top + 18446744073709551496#64) = rp → M'.getMem (top + 18446744073709551504#64) = 0#64 →
      M'.getMem (top + 18446744073709551416#64) = BitVec.ofNat 64 (min T h) →
      Mx env Out live (⟨rp.toNat, alignSize (48 * T)⟩ :: lv) (τ' + alignSize (48 * T)) top ret regs m M' →
      (∀ y, ¬ (StepW env lv (top + 18446744073709551040#64) y ∨ (top.toNat - 200 ≤ y.toNat ∧
        y.toNat < top.toNat - 104)) → M'.getMem y = M.getMem y) →
      (min T h = 0 → r' .x11 = 0#64 → At p i Q ret top rest 2334 r' M') ∧
      (0 < min T h → r' .x8 = 0#64 → r' .x23 = 0#64 →
        r' .x24 = M.getMem (top + 18446744073709551176#64) + 72#64 →
        r' .x22 = L.d_ALLOCATOR_6.hi + L.d_ALLOCATOR_6.lo →
        M'.getMem (top + 18446744073709551440#64) = L.d_c48_a47cc263.hi + L.d_c48_a47cc263.lo →
        At p i Q ret top rest 2202 r' M')) :
    At p i Q ret top rest 2126 r M := by
  have hw := hM.2.2.2.2.1
  have hsl := hw.stackLimit_ge
  have hlay := env.layout
  obtain ⟨⟨g, hA, hτ⟩, -⟩ := id hM
  have hA' := AllocAtS.intro hA
  obtain ⟨i1, -⟩ := imgFacts hae
  have hA8 : L.d_ALLOCATOR_5.hi + L.d_ALLOCATOR_5.lo = 0xa0002008#64 := hL.d_ALLOCATOR_5.trans hDA
  have eA : (L.d_ALLOCATOR_5.hi + L.d_ALLOCATOR_5.lo).toNat = env.alloc.heap := by rw [hA8, i1]; rfl
  have ha := hF.site hae (g := g) (lv := lv) hτ eA
  have hst := hM.2.2.2.1
  have hlim : env.stackLimit.toNat + 104 ≤ top.toNat := by omega
  have h48 : (BitVec.ofNat 64 T <<< 5 + BitVec.ofNat 64 T <<< 4).toNat = 48 * T := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
      BitVec.toNat_ofNat]
    omega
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
      a = top + 18446744073709551448#64 + 16) → top.toNat - 200 ≤ a.toNat ∧ a.toNat < top.toNat - 104 := by
    rintro a (rfl | rfl | rfl) <;> omega
  have hs0 : 0 < env.alloc.statSize := by
    have := (env.alloc_fields.2.2.1 env.alloc.firstSizeOff (List.mem_cons_self ..)).2; omega
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hw
  have e488 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := toNat_neg rfl (by omega)
  have e496 : (top + 18446744073709551496#64).toNat = top.toNat - 120 := toNat_neg rfl (by omega)
  have e504 : (top + 18446744073709551504#64).toNat = top.toNat - 112 := toNat_neg rfl (by omega)
  have e416 : (top + 18446744073709551416#64).toNat = top.toNat - 200 := toNat_neg rfl (by omega)
  have e440 : (top + 18446744073709551440#64).toNat = top.toNat - 176 := toNat_neg rfl (by omega)
  have e192 : (top + 18446744073709551192#64).toNat = top.toNat - 424 := toNat_neg rfl (by omega)
  have e176 : (top + 18446744073709551176#64).toNat = top.toNat - 440 := toNat_neg rfl (by omega)
  have e104 : (top + 18446744073709551104#64).toNat = top.toNat - 512 := toNat_neg rfl (by omega)
  have e040 : (top + 18446744073709551040#64).toNat = top.toNat - 576 := toNat_neg rfl (by omega)
  -- a frame word outside the call's write set and the slot is kept by the call
  have hkeep : ∀ {m1 : MachineState} (y : Word), top.toNat - 576 ≤ y.toNat → y.toNat < top.toNat - 168 →
      (∀ a, ¬ (StepW env lv (top + 18446744073709551040#64) a ∨ a = top + 18446744073709551448#64 ∨
        a = top + 18446744073709551448#64 + 8 ∨ a = top + 18446744073709551448#64 + 16) →
        m1.getMem a = M.getMem a) → m1.getMem y = M.getMem y := by
    intro m1 y h1 h2 hf
    refine hf y ?_
    rintro ((⟨-, h⟩ | h | ⟨-, h⟩ | ⟨-, h, -⟩) | h | h | h)
    · omega
    · exact h
    · omega
    · omega
    · rw [h] at h2; omega
    · rw [h] at h2; omega
    · rw [h] at h2; omega
  have hR := And.intro h2 h22
  unfold At
  rv_introT hR
  rv_symTH hp stop [2740, 2334, 2202, 2180] with [hL] using [ha, hH]
  all_goals try (show 0 < T; bv_omega)
  -- `T = 0`
  · exact h0 (by rw [m40] at hc; exact (ofNat_eq0 (by omega)).1 hc) _ rfl h22.symm hc
  -- the size's bound
  · rw [m40, m30, h48]; simp only [BitVec.toNat_ofNat]; omega
  -- `Err`: no room
  · have := galloc_none_not_room hA.1 hτ ⟨1, rfl⟩
      (AffErr.of_eq hret1_16 (w := top + 18446744073709551456#64) e456 hc)
    rwa [m40, m30, h48] at this
  all_goals rv_symTH hp stop [2334, 2202] with [hL] using []
  on_goal 3 => rv_symTH hp stop [2334, 2202] with [hL] using []
  all_goals
    have hT0 : 0 < T := by
      rw [m40] at hc_1; exact Nat.pos_of_ne_zero fun e => hc_1 ((ofNat_eq0 (by omega)).2 e)
    obtain ⟨q, g', hNw⟩ := AffNew.of_ne hret1_16 (w := top + 18446744073709551456#64) e456 hc_2
    have hN := hNw.done (top + 18446744073709551464#64) e464
    have hq := hNw.ptr (top + 18446744073709551448#64) rfl
    rw [m40, m30, h48] at hN
    have hMa := Mx.allocS hM hx2 (by omega) hl hsw hret1_14 hret1_15 hret1_17 eA hN
    have mT : m1.getMem (top + 18446744073709551104#64) = BitVec.ofNat 64 T := by
      rw [hkeep _ (by omega) (by omega) hret1_14]; exact m40
    simp only [mT] at hc_3 hc ⊢
    have m192 := hkeep (top + 18446744073709551192#64) (by omega) (by omega) hret1_14
    have m176 := hkeep (top + 18446744073709551176#64) (by omega) (by omega) hret1_14
    simp only [m192, m176]
  -- `T < h`, `T = 0`: excluded
  · exact absurd ((ofNat_eq0 (by omega)).1 hc) (by omega)
  -- `T < h`: `k = T`, to the loop
  · have hk' : min T h = T := Nat.min_eq_left ((ofNat_lt (by omega) hh).1 hc_3).le
    obtain ⟨r488, r496, r504, r416, rkeep⟩ := rows4_read (top := top) (by omega)
      (BitVec.ofNat 64 T) (m1.getMem (top + 18446744073709551448#64)) (BitVec.ofNat 64 T)
      (L.d_c48_a47cc263.hi + L.d_c48_a47cc263.lo)
      (m1.setMem (L.d_ALLOCATOR_5.hi + L.d_ALLOCATOR_5.lo)
        (m1.getMem (L.d_ALLOCATOR_5.hi + L.d_ALLOCATOR_5.lo) + m1.getMem (top + 18446744073709551464#64))) _
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    refine (hk (m1.getMem (top + 18446744073709551448#64)) _ _ hT0 rfl ?_ ?_ ?_ rfl rfl ?_ ?_ ?_ ?_ ?_ ?_).2
      (by omega) rfl rfl rfl rfl ?_
    · rw [hq]; exact hN.al8
    · rw [hq]; exact hN.lo
    · rw [hq]; exact hN.hi
    · exact r488
    · exact r496
    · exact r504
    · rw [hk']; exact r416
    · rw [hq]
      iterate 5 refine Mx.stk ?_ hx2 hlim (by omega) (by omega)
      exact hMa
    · intro y hy
      refine (rkeep y fun h => hy (.inr h)).trans ?_
      rw [MachineState.getMem_setMem_ne fun e =>
        hy (.inl (by subst e; exact .inr (.inr (.inl ⟨by omega, by omega⟩))))]
      exact hret1_14 y fun h => hy (by
        rcases h with h | h
        · exact .inl h
        · exact .inr (hsw' y h))
    · exact MachineState.getMem_setMem_eq
  -- `h ≤ T`, `h = 0`: to the zip
  · have hk' : min T h = h := Nat.min_eq_right ((ofNat_le hh (by omega)).1 hc_3)
    obtain ⟨r488, r496, r504, r416, rkeep⟩ := rows4_read (top := top) (by omega)
      (BitVec.ofNat 64 T) (m1.getMem (top + 18446744073709551448#64)) (BitVec.ofNat 64 h)
      (L.d_c48_a47cc263.hi + L.d_c48_a47cc263.lo)
      (m1.setMem (L.d_ALLOCATOR_5.hi + L.d_ALLOCATOR_5.lo)
        (m1.getMem (L.d_ALLOCATOR_5.hi + L.d_ALLOCATOR_5.lo) + m1.getMem (top + 18446744073709551464#64))) _
      (List.mem_cons_self ..)
    refine (hk (m1.getMem (top + 18446744073709551448#64)) _ _ hT0 rfl ?_ ?_ ?_ rfl rfl ?_ ?_ ?_ ?_ ?_ ?_).1
      (by rw [hk']; exact (ofNat_eq0 hh).1 hc) hc
    · rw [hq]; exact hN.al8
    · rw [hq]; exact hN.lo
    · rw [hq]; exact hN.hi
    · exact r488
    · exact r496
    · exact r504
    · rw [hk']; exact r416
    · rw [hq]
      iterate 5 (try refine Mx.stk ?_ hx2 hlim (by omega) (by omega))
      exact hMa
    · intro y hy
      refine (rkeep y fun h => hy (.inr h)).trans ?_
      rw [MachineState.getMem_setMem_ne fun e =>
        hy (.inl (by subst e; exact .inr (.inr (.inl ⟨by omega, by omega⟩))))]
      exact hret1_14 y fun h => hy (by
        rcases h with h | h
        · exact .inl h
        · exact .inr (hsw' y h))
  -- `h ≤ T`: `k = h`, to the loop
  · have hk' : min T h = h := Nat.min_eq_right ((ofNat_le hh (by omega)).1 hc_3)
    obtain ⟨r488, r496, r504, r416, rkeep⟩ := rows4_read (top := top) (by omega)
      (BitVec.ofNat 64 T) (m1.getMem (top + 18446744073709551448#64)) (BitVec.ofNat 64 h)
      (L.d_c48_a47cc263.hi + L.d_c48_a47cc263.lo)
      (m1.setMem (L.d_ALLOCATOR_5.hi + L.d_ALLOCATOR_5.lo)
        (m1.getMem (L.d_ALLOCATOR_5.hi + L.d_ALLOCATOR_5.lo) + m1.getMem (top + 18446744073709551464#64))) _
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    refine (hk (m1.getMem (top + 18446744073709551448#64)) _ _ hT0 rfl ?_ ?_ ?_ rfl rfl ?_ ?_ ?_ ?_ ?_ ?_).2
      (by rw [hk']; exact Nat.pos_of_ne_zero fun e => hc ((ofNat_eq0 hh).2 e)) rfl rfl rfl rfl ?_
    · rw [hq]; exact hN.al8
    · rw [hq]; exact hN.lo
    · rw [hq]; exact hN.hi
    · exact r488
    · exact r496
    · exact r504
    · rw [hk']; exact r416
    · rw [hq]
      iterate 5 refine Mx.stk ?_ hx2 hlim (by omega) (by omega)
      exact hMa
    · intro y hy
      refine (rkeep y fun h => hy (.inr h)).trans ?_
      rw [MachineState.getMem_setMem_ne fun e =>
        hy (.inl (by subst e; exact .inr (.inr (.inl ⟨by omega, by omega⟩))))]
      exact hret1_14 y fun h => hy (by
        rcases h with h | h
        · exact .inl h
        · exact .inr (hsw' y h))
    · exact MachineState.getMem_setMem_eq

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.rw_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rw_head

end Rv64mc.ProofF.Bus.TableSumcheck
