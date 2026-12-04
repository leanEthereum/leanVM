/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.PtAlloc

  **`table_sumcheck`'s point's allocation** (labels 138 to 163): `n = 0` to label 221; else `allocate_first_fit`
  of `16 n` bytes into the frame's `0x198` (`AffSpecT.site`, `halt` on `Err`, a stop only without `Room`), `used`
  raised, the buffer's address spilled to `0x20` and `n` to `0x48`, the reversal's cursors (label 164).

  ## Main results

  * `Mx.allocS`: `Mx.alloc` at any slot of the frame below the saves.
  * `pt_alloc`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.ScOk
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.Alloc

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bytecode.Evaluate (At)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Auto (AllocAtS AllocNew AffNew AffErr allocFacts)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

section Mx

variable {env : EnvH} {Out : Word → Prop} {live lv : List Hole} {τ' : Nat} {top ret : Word} {regs : Reg → Word}
  {m : MachineState}

/-- **`Mx` after an allocation** into the slot `sl` (its three words in the frame below the saves) by a call at
`sp = top - 576`, `used` raised at `A`: the new block in use, the top raised by its size. -/
theorem Mx.allocS {M0 m1 : MachineState} {A w sl : Word} {g g' : LHeap} {q s al : Nat}
    (h : Mx env Out live lv τ' top ret regs m M0) (hx2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat + 576 ≤ top.toNat) (hl : ∀ b ∈ live, b ∈ lv)
    (hsw : ∀ a : Word, (a = sl ∨ a = sl + 8 ∨ a = sl + 16) →
      top.toNat - 576 ≤ a.toNat ∧ a.toNat < top.toNat - 104)
    (hf : ∀ a, ¬ (StepW env lv (top + 18446744073709551040#64) a ∨ a = sl ∨ a = sl + 8 ∨ a = sl + 16) →
      m1.getMem a = M0.getMem a)
    (hs1 : env.Static m1) (hc1 : m1.code = M0.code) (hA : A.toNat = env.alloc.heap)
    (hN : AllocNew env g lv τ' s al q g' (m1.setMem A (m1.getMem A + m1.getMem w))) :
    Mx env Out live (⟨q, alignSize s⟩ :: lv) (τ' + alignSize s) top ret regs m
      (m1.setMem A (m1.getMem A + m1.getMem w)) := by
  obtain ⟨-, hFr, hSv, -, hW, hcd⟩ := h
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -, -, -, -, -, -, -, -, -, w18⟩ := hW.winFacts
  have hlay := env.layout
  have hsl := env.alloc_ok.2.2.2.2
  have e576 : (top + 18446744073709551040#64).toNat = top.toNat - 576 := toNat_neg rfl (by omega)
  have hst' : A.toNat < env.staticLo.toNat ∨ env.staticHi.toNat ≤ A.toNat := by
    rw [hA]; rcases hsl with h | h
    · left; omega
    · right; omega
  have hne : ∀ y : Word, y.toNat ≠ env.alloc.heap → (m1.setMem A (m1.getMem A + m1.getMem w)).getMem y =
      m1.getMem y := fun y hy => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))
  refine ⟨⟨g', hN.mem, hN.top⟩, fun y hy => ?_, fun y h1 h2 => ?_, EnvH.static_setMem hs1 hst',
    hW.after (by simp [hc1, hcd]), by simp [hc1, hcd]⟩
  · have hyA : y.toNat ≠ env.alloc.heap := fun he => hy (.inr (.inr (.inl ⟨by omega, by omega⟩)))
    rw [hne y hyA, hf y fun h => ?_]
    · exact hFr y hy
    rcases h with h | h
    · rcases h with ⟨h1, h2⟩ | h | h | ⟨h1, h2, hp⟩
      · exact hy (.inl ⟨h1, by rw [hx2]; omega⟩)
      · exact h.elim
      · exact hy (.inr (.inr (.inl h)))
      · exact hy (.inr (.inr (.inr ⟨h1, h2, fun ⟨b, hb, hbo, hm⟩ => hp ⟨b, hl b hb, by simp, hm⟩⟩)))
    · have := hsw y h
      exact hy (.inl ⟨by omega, by rw [hx2]; omega⟩)
  · rw [hne y (by omega), hf y fun h => ?_]
    · exact hSv y h1 h2
    rcases h with h | h
    · rcases h with ⟨-, h⟩ | h | ⟨-, h⟩ | ⟨-, h, -⟩
      · rw [e576] at h; omega
      · exact h
      · omega
      · omega
    · have := hsw y h; omega

end Mx

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame}

set_option maxHeartbeats 270000 in -- one executor run over the allocation, its branches and their closing
set_option linter.unusedVariables false in -- context facts the executor's closers read by scanning
set_option rv_sym.heap true in
/-- **Labels 138 to 163**: `n` in `a1`, `16 n` in `s2`, the challenges at `s1`; to label 221 (`n = 0`), to the
reversal (label 164, `n > 0`) with the point's block `⟨pp, alignSize (16 n)⟩` new, or `halt` without `Room`. -/
theorem pt_alloc (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hDA : L.d_ALLOCATOR_2.addr = 0xa0002008#64) (hF : AffSpecT env p L.allocateFirstFit.idx)
    (hH : HaltH env p L.halt.idx) (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    {Out : Word → Prop} {live lv : List Hole} {τ' : Nat} {regs : Reg → Word} {m M : MachineState}
    (hM : Mx env Out live lv τ' top ret regs m M) (hx2 : regs .x2 = top) (hl : ∀ b ∈ live, b ∈ lv) {n : Nat}
    (hn : n ≤ 0x0555555555555555) {r : Reg → Word}
    (h2 : r .x2 = top + 18446744073709551040#64) (h11 : r .x11 = BitVec.ofNat 64 n)
    (h18 : r .x18 = BitVec.ofNat 64 n <<< 4)
    (hstop : ∀ fr st r' m', r' .x10 = 2 ∧ 0 < n ∧ ¬ Room env.alloc τ' (alignSize (16 * n)) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (h0 : n = 0 → ∀ r', r' .x2 = top + 18446744073709551040#64 → r' .x8 = r .x8 → r' .x9 = r .x9 →
      r' .x19 = r .x19 → r' .x21 = r .x21 → r' .x22 = r .x22 → r' .x26 = r .x26 →
      At p i Q ret top rest 442 r' M)
    (hk : ∀ (pp : Word) r' M', 0 < n → r' .x2 = top + 18446744073709551040#64 → r' .x8 = r .x8 →
      r' .x9 = r .x9 → r' .x19 = r .x19 → r' .x21 = r .x21 → r' .x22 = r .x22 → r' .x26 = r .x26 →
      r' .x10 = r .x9 + BitVec.ofNat 64 (16 * (n - 1)) + 8#64 → r' .x11 = pp + BitVec.ofNat 64 (16 * 0) + 8#64 →
      r' .x18 = pp + BitVec.ofNat 64 (16 * n) + 8#64 → pp.toNat % 8 = 0 → env.alloc.bottom ≤ pp.toNat →
      pp.toNat + alignSize (16 * n) ≤ env.alloc.top →
      M'.getMem (top + 18446744073709551072#64) = pp →
      M'.getMem (top + 18446744073709551112#64) = BitVec.ofNat 64 n →
      Mx env Out live (⟨pp.toNat, alignSize (16 * n)⟩ :: lv) (τ' + alignSize (16 * n)) top ret regs m M' →
      (∀ y, ¬ StepW env lv (top + 18446744073709551040#64) y → y.toNat ≠ top.toNat - 168 →
        y.toNat ≠ top.toNat - 160 → y.toNat ≠ top.toNat - 152 → y.toNat ≠ top.toNat - 544 →
        y.toNat ≠ top.toNat - 504 → M'.getMem y = M.getMem y) →
      At p i Q ret top rest 328 r' M') :
    At p i Q ret top rest 276 r M := by
  obtain ⟨⟨g, hA, hτ⟩, -⟩ := id hM
  obtain ⟨i1, -⟩ := imgFacts hae
  have hw := hM.2.2.2.2.1
  have hsl := hw.stackLimit_ge
  have hlay := env.layout
  have hA8 : L.d_ALLOCATOR_2.hi + L.d_ALLOCATOR_2.lo = 0xa0002008#64 := hL.d_ALLOCATOR_2.trans hDA
  have eA : (L.d_ALLOCATOR_2.hi + L.d_ALLOCATOR_2.lo).toNat = env.alloc.heap := by rw [hA8, i1]; rfl
  have ha := hF.site hae (g := g) (lv := lv) hτ eA
  have hA' := AllocAtS.intro hA
  have hst := hM.2.2.2.1
  have hn64 : n < 2 ^ 64 := by omega
  have h16n : (BitVec.ofNat 64 n <<< 4).toNat = 16 * n := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  have e448 : (top + 18446744073709551448#64).toNat = top.toNat - 168 := toNat_neg rfl (by omega)
  have f456 : (top + 18446744073709551456#64).toNat = top.toNat - 160 := toNat_neg rfl (by omega)
  have f464 : (top + 18446744073709551464#64).toNat = top.toNat - 152 := toNat_neg rfl (by omega)
  have e072 : (top + 18446744073709551072#64).toNat = top.toNat - 544 := toNat_neg rfl (by omega)
  have e112 : (top + 18446744073709551112#64).toNat = top.toNat - 504 := toNat_neg rfl (by omega)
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
  have hsh : BitVec.ofNat 64 n <<< 4 = BitVec.ofNat 64 (16 * n) := by
    apply BitVec.eq_of_toNat_eq; rw [h16n, BitVec.toNat_ofNat]; omega
  have hR := And.intro h2 (And.intro h11 h18)
  unfold At
  rv_introT hR
  rv_symTH hp stop [328, 442] with [hL] using [ha, hH]
  all_goals try (show 0 < n; bv_omega)
  -- `n = 0`: to label 221
  · exact h0 (by bv_omega) _ rfl rfl rfl rfl rfl rfl rfl
  -- `Ok`: the block
  · have hn0 : 0 < n := by bv_omega
    obtain ⟨q, g', hNw⟩ := AffNew.of_ne hret1_16 (w := top + 18446744073709551456#64) e456 hc
    have hN := hNw.done (top + 18446744073709551464#64) e464
    have hq := hNw.ptr (top + 18446744073709551448#64) rfl
    rw [h16n] at hN
    have hMa := Mx.allocS hM hx2 (by omega) hl hsw hret1_14 hret1_15 hret1_17 eA hN
    have hMb := (hMa.stk hx2 (by omega) (a := top + 18446744073709551072#64)
      (v := m1.getMem (top + 18446744073709551448#64)) (by omega) (by omega)).stk hx2 (by omega)
      (a := top + 18446744073709551112#64) (v := (BitVec.ofNat 64 n <<< 4 + 18446744073709551600#64) >>> 4 + 1#64)
      (by omega) (by omega)
    have n72 : top + 18446744073709551112#64 ≠ top + 18446744073709551072#64 := Tactic.ne_of_toNat (by omega)
    refine hk (m1.getMem (top + 18446744073709551448#64)) _ _ hn0 rfl rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ fun y hy n1 n2 n3 n4 n5 => ?_
    · rw [Tactic.rf_get_x10, hsh]; bv_omega
    · rw [Tactic.rf_get_x11]; bv_omega
    · rw [Tactic.rf_get_x18, hsh]; bv_omega
    · rw [hq]; exact hN.al8
    · rw [hq]; exact hN.lo
    · rw [hq]; exact hN.hi
    · rw [MachineState.getMem_setMem_ne n72.symm, MachineState.getMem_setMem_eq]
    · rw [MachineState.getMem_setMem_eq, hsh]; bv_omega
    · rw [hq]; exact hMb
    · rw [MachineState.getMem_setMem_ne fun e => n5 (by subst e; omega),
        MachineState.getMem_setMem_ne fun e => n4 (by subst e; omega),
        MachineState.getMem_setMem_ne fun e => hy (by subst e; exact .inr (.inr (.inl ⟨by omega, by omega⟩)))]
      exact hret1_14 y fun h => by
        rcases h with h | h | h | h
        · exact hy h
        · exact n1 (by subst h; omega)
        · exact n2 (by subst h; omega)
        · exact n3 (by subst h; omega)
  -- `Err`: no room
  · have := galloc_none_not_room hA.1 hτ ⟨1, rfl⟩
      (AffErr.of_eq hret1_16 (w := top + 18446744073709551456#64) e456 hc)
    rwa [h16n] at this

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.pt_alloc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pt_alloc

end Rv64mc.ProofF.Bus.TableSumcheck
