/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.Alloc

  **`table_sumcheck`'s `vec![None; n]`'s allocation** (labels 31 to 54, 78 to 85): `n` past `0x0555…` to the
  capacity panic (label 122, excluded); `24 n = 0` to the empty vector (dangling `8`, to label 85); else the inlined
  `allocate_first_fit` of `24 n` bytes into the frame's `0x1c0` (`AffSpecT.site`, `halt` on `Err`, a stop only
  without `Room`), `used` raised, to the tags (label 55).

  ## Main results

  * `alloc_opts`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.Entry
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.WCut

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bus.Pending
open Rv64mc.ProofF.Bytecode.Evaluate (At)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Auto (AllocAtS AllocNew AffNew AffErr allocFacts)
open Rv64mc.ProofF.Bus.FromElemForms (mul24)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame}

/-- **The frame from `0x0` to `0x1c0` kept by the allocation**: the callee writes below its stack pointer, the
vector's header at `0x1c0` and the allocator's `used`. -/
theorem fr_alloc (hae : env.alloc = AllocEnv.image) {M0 m1 : MachineState} {A v : Word} {lv : List Hole}
    (hW : WindowsH env top M0)
    (hlim : env.stackLimit.toNat + 576 ≤ top.toNat) (hA : A.toNat = env.alloc.heap)
    (hf : ∀ a, ¬ (StepW env lv (top + 18446744073709551040#64) a ∨ a = top + 18446744073709551488#64 ∨
      a = top + 18446744073709551488#64 + 8 ∨ a = top + 18446744073709551488#64 + 16) →
      m1.getMem a = M0.getMem a) :
    ∀ y : Word, top.toNat - 576 ≤ y.toNat → y.toNat < top.toNat - 128 → (m1.setMem A v).getMem y = M0.getMem y := by
  intro y h1 h2
  obtain ⟨f1, -, f3, f4⟩ := allocFacts env hW
  obtain ⟨-, i2, -⟩ := imgFacts hae
  have t040 : (top + 18446744073709551040#64).toNat = top.toNat - 576 := toNat_neg rfl (by omega)
  have t488 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := toNat_neg rfl (by omega)
  have t8 : (top + 18446744073709551488#64 + 8).toNat = top.toNat - 120 := by bv_omega
  have t16 : (top + 18446744073709551488#64 + 16).toNat = top.toNat - 112 := by bv_omega
  rw [MachineState.getMem_setMem_ne fun e => by rw [e] at h1; omega]
  refine hf y fun h => ?_
  rcases h with h | h | h | h
  · rcases h with h | h | h | h
    · omega
    · exact h
    · omega
    · omega
  · rw [h] at h2; omega
  · rw [h] at h2; omega
  · rw [h] at h2; omega

set_option maxHeartbeats 115000 in -- one executor run over the allocation, its branches and their closing
set_option linter.unusedVariables false in -- context facts the executor's closers read by scanning
set_option rv_sym.heap true in
/-- **Labels 31 to 54, 78 to 84**: `n` in `a6`; to the tags (label 55, `n > 0`), the empty vector (label 85) or
`halt` without `Room`. -/
theorem alloc_opts (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hDA : L.d_ALLOCATOR.addr = 0xa0002008#64) (hF : AffSpecT env p L.allocateFirstFit.idx)
    (hH : HaltH env p L.halt.idx) (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    {Out : Word → Prop} {live lv : List Hole} {τ' : Nat} {regs : Reg → Word} {m M : MachineState}
    (hM : Mx env Out live lv τ' top ret regs m M) (hx2 : regs .x2 = top) (hl : ∀ b ∈ live, b ∈ lv) {n : Nat}
    (hn : n ≤ 0x0555555555555555)
    (hdat : (L.d_c8_d6dfd6bc.hi + L.d_c8_d6dfd6bc.lo, 0x0555555555555555#64) ∈ env.data) {r : Reg → Word}
    (h2 : r .x2 = top + 18446744073709551040#64) (h16' : r .x16 = BitVec.ofNat 64 n)
    (hstop : ∀ fr st r' m', r' .x10 = 2 ∧ 0 < n ∧ ¬ Room env.alloc τ' (alignSize (24 * n)) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (h0 : n = 0 → ∀ r', r' .x2 = top + 18446744073709551040#64 → r' .x8 = r .x8 → r' .x21 = r .x21 →
      r' .x22 = r .x22 → r' .x16 = 0#64 → r' .x18 = 0#64 → r' .x26 = 8#64 → At p i Q ret top rest 170 r' M)
    (hk : ∀ (qw : Word) r' M', 0 < n → r' .x2 = top + 18446744073709551040#64 → r' .x8 = r .x8 →
      r' .x21 = r .x21 → r' .x22 = r .x22 → r' .x18 = BitVec.ofNat 64 n → r' .x9 = BitVec.ofNat 64 (24 * n) →
      r' .x26 = qw → qw.toNat % 8 = 0 → env.alloc.bottom ≤ qw.toNat →
      qw.toNat + alignSize (24 * n) ≤ env.alloc.top →
      Mx env Out live (⟨qw.toNat, alignSize (24 * n)⟩ :: lv) (τ' + alignSize (24 * n)) top ret regs m M' →
      (∀ y : Word, top.toNat - 576 ≤ y.toNat → y.toNat < top.toNat - 128 → M'.getMem y = M.getMem y) →
      At p i Q ret top rest 110 r' M') :
    At p i Q ret top rest 62 r M := by
  obtain ⟨⟨g, hA, hτ⟩, -⟩ := id hM
  have hw := hM.2.2.2.2.1
  have hsl := hw.stackLimit_ge
  obtain ⟨i1, i2, -⟩ := imgFacts hae
  have hA8 : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64 := hL.d_ALLOCATOR.trans hDA
  have eA : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat = env.alloc.heap := by rw [hA8, i1]; rfl
  have ha := hF.site hae (g := g) (lv := lv) hτ eA
  have hA' := AllocAtS.intro hA
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hw
  have hst := hM.2.2.2.1
  have hd1 := hw.data_ok _ hdat
  have hdv : M.getMem (L.d_c8_d6dfd6bc.hi + L.d_c8_d6dfd6bc.lo) = 0x0555555555555555#64 := getMem_data hdat hst
  have hn64 : n < 2 ^ 64 := by omega
  have h24n := mul24 (w := BitVec.ofNat 64 n) (by rw [BitVec.toNat_ofNat]; omega)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64] at h24n
  have h24t : (BitVec.ofNat 64 (24 * n)).toNat = 24 * n := by rw [BitVec.toNat_ofNat]; omega
  have e128 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := toNat_neg rfl (by omega)
  have e496 : (top + 18446744073709551496#64).toNat = (top + 18446744073709551488#64).toNat + 8 := by
    rw [toNat_neg (k := 120) rfl (by omega), e128]; omega
  have e504 : (top + 18446744073709551504#64).toNat = (top + 18446744073709551488#64).toNat + 16 := by
    rw [toNat_neg (k := 112) rfl (by omega), e128]; omega
  have hR := And.intro h2 h16'
  unfold At
  rv_introT hR
  rv_symTH hp stop [110, 170, 244] with [hL] using [ha, hH]
  all_goals try (guard_target =ₛ inWindow (L.d_c8_d6dfd6bc.hi + L.d_c8_d6dfd6bc.lo) 8 = true; exact hd1.1)
  all_goals try (guard_target =ₛ (L.d_c8_d6dfd6bc.hi + L.d_c8_d6dfd6bc.lo).toNat % 8 = 0; exact hd1.2)
  all_goals try rw [hdv] at hc_1
  all_goals try rw [h24n] at hc_2
  all_goals try (show 0 < n; bv_omega)
  -- the capacity panic: excluded
  · rw [hdv] at hc; exfalso; bv_omega
  -- `24 n = 0` with `n ≥ 2`: impossible
  · exfalso; bv_omega
  -- `n = 0`: the empty vector
  · have hn0 : n = 0 := by bv_omega
    refine h0 hn0 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals first | rfl | (rw [Tactic.rf_get_x16]; bv_omega)
  -- `24 n = 0` with `n = 1`: impossible
  all_goals try (exfalso; bv_omega)
  -- `Ok`: the block
  · have hn0 : 0 < n := by bv_omega
    obtain ⟨q, g', hNw⟩ := AffNew.of_ne hret1_16 (w := top + 18446744073709551496#64) e496 hc
    have hN := hNw.done (top + 18446744073709551504#64) e504
    have hq := hNw.ptr (top + 18446744073709551488#64) rfl
    rw [h24n, h24t] at hN
    have hMa := Mx.alloc hM hx2 (by omega) hl hret1_14 hret1_15 hret1_17 eA hN
    refine hk (m1.getMem (top + 18446744073709551488#64)) _ _ hn0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ (fr_alloc hae hw (by omega) eA hret1_14)
    · rfl
    · rw [Tactic.rf_get_x8]
    · rw [Tactic.rf_get_x21]
    · rw [Tactic.rf_get_x22]
    · rw [Tactic.rf_get_x18]
    · rw [Tactic.rf_get_x9, h24n]
    · rfl
    · rw [hq]; exact hN.al8
    · rw [hq]; exact hN.lo
    · rw [hq]; exact hN.hi
    · rw [hq]; exact hMa
  -- `Err`: no room
  · have := galloc_none_not_room hA.1 hτ ⟨1, rfl⟩
      (AffErr.of_eq hret1_16 (w := top + 18446744073709551496#64) e496 hc)
    rwa [h24n, h24t] at this

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.alloc_opts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms alloc_opts

end Rv64mc.ProofF.Bus.TableSumcheck
