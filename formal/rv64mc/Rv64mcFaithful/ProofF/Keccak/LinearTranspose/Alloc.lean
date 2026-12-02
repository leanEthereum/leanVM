/-
  Rv64mcFaithful.ProofF.Keccak.LinearTranspose.Alloc

  `linear_transpose`'s result buffer, labels 100 to 127: `allocate_first_fit` for `1600` `E`s (`alignSize 25600`
  bytes), the halt where it fails (only without `Room` for `ltP`, `galloc_none_not_room`), `used` raised (the inlined
  `alloc`), and the result loop's registers, to its head (label 161, index 322).

  ## Main definitions

  * `KH`, `RegsR`

  ## Main results

  * `ltP_eq`, `alloc`
-/

import Rv64mcFaithful.ProofF.Keccak.LinearTranspose.Cols
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitDefs

namespace Rv64mc.ProofF.Keccak.LinearTranspose

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.GenF.Verifier.Keccak.LinearTransposeE (Link tmpl)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT AffPre AffPost AffW)
open Rv64mc.Proof.Keccak (PairsAt)
open Rv64mc.Proof.Keccak.LinearTranspose (gF colsF)
open Rv64mc.Proof.Runtime.SavedT (Saved)

theorem ltP_eq : ltP = 25600 := by decide

/-- **What the parts after the allocation keep since the entry `m`**: the slots, the contract's frame, the static
data, the code map, the allocator in memory with the result's block `⟨P, ltP⟩` in use besides the entry's, fresh,
in the heap, the top at most `τ + ltP`. -/
def KH (env : EnvH) (live own : List Hole) (τ : Nat) (ret top : Word) (regs : Reg → Word) (m : MachineState)
    (P : Word) (M : MachineState) : Prop :=
  Saved top offs6 (vals6 ret regs) M ∧ FrameW (HeapW env live own LtOut regs m) m M ∧ env.Static M ∧
    M.code = m.code ∧ (∃ h', AllocAt env.alloc M h' (⟨P.toNat, ltP⟩ :: live) ∧ h'.list.hi ≤ τ + ltP) ∧
    (⟨P.toNat, ltP⟩ : Hole) ∉ live ∧ env.alloc.bottom ≤ P.toNat ∧ P.toNat + ltP ≤ env.alloc.top ∧
    P.toNat % 8 = 0

/-- Registers at the result loop's head (label 161), position `j`, the buffer at `P`. -/
def RegsR (top : Word) (regs R : Reg → Word) (P : Word) (j : Nat) : Prop :=
  RegsB top regs R ∧ R .x10 = P ∧ R .x11 = 0x3333333333333334#64 ∧
    R .x12 = top + gO + BitVec.ofNat 64 (16 * j) + 8#64 ∧ R .x13 = P + BitVec.ofNat 64 (16 * j) + 8#64 ∧
    R .x14 = top + cO ∧ R .x15 = 1600#64 ∧ R .x16 = BitVec.ofNat 64 j

set_option rv_sym.heap true in
/-- **The result's buffer** (label 100): allocated, or the halt without room, to the result loop's head. -/
theorem alloc (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hD : LtDataAt env L) (hO : Offs env.alloc) (hDA : L.d_ALLOCATOR.addr.toNat = env.alloc.heap)
    (hA8 : L.d_c8_e5d50e4a.addr.toNat % 8 = 0)
    (haff : AffSpecT env p L.allocateFirstFit.idx) (hhalt : HaltH env p L.halt.idx) {ws : List E}
    {live own : List Hole} {τ : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState} (htop : regs .x2 = top) (hW : WindowsH env top m)
    (hlim : env.stackLimit.toNat + 30816 ≤ top.toNat) (htal : top.toNat % 16 = 0)
    (hH : HeapPre env.alloc live own τ m)
    (hstop : ∀ fr st r' m', r' .x10 = 2 → ¬ Room env.alloc τ ltP →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    {R : Reg → Word} {M : MachineState} (hR : RegsB top regs R) (hK : KS env ret top regs m M)
    (hg : PairsAt M (top + gO) (gF ws) 1600) (hcols : PairsAt M (top + cO) (colsF ws 1600) 320)
    (hk : ∀ P R' M', RegsR top regs R' P 0 → KH env live own τ ret top regs m P M' →
      PairsAt M' (top + gO) (gF ws) 1600 → PairsAt M' (top + cO) (colsF ws 1600) 320 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 322, ret, top⟩ :: rest, R', M'⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 200, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨h2, b8, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27⟩ := hR
  have hR := And.intro h2 b18
  have hWM : WindowsH env top M := hW.after hK.2.2.2
  obtain ⟨hl, hA, ho, hτ⟩ := hH
  have hlay := env.layout
  have hss := env.stat_le_stack
  have hA' : AllocAt env.alloc M hl live := allocAt_keep hA hK.2.1 fun a ha => by
    unfold StkW at ha; omega
  have ha := haff hl.list.holes
  have hsf := env.alloc_fields.2.2.1 env.alloc.firstNextOff (by simp)
  have hag := hW.alloc_ge
  have ha8 := env.alloc_fields.1
  have hok := env.alloc_ok
  obtain ⟨hOs, hOn, hOfs, hOfn, hOb, hOt, hOp, hOu⟩ := hO
  have e8 : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64).toNat = env.alloc.heap + 8 := by
    rw [hL.d_ALLOCATOR, BitVec.toNat_add, hDA, BitVec.toNat_ofNat]; unfold AllocEnv.Ok at hok; omega
  have eA : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat = env.alloc.heap := by rw [hL.d_ALLOCATOR, hDA]
  have hHO := holesOk_of_canon hA'.1.2.2.1
  rw [hA'.1.1, hA'.1.2.1] at hHO
  have hHA := hA'.2.2.2.2.2.2
  rw [hOs, hOn, hOfn] at hHA
  have hslot : (top + rsO).toNat = top.toNat - 72 := toNat_off rfl (by omega)
  have hmw := magic_win hL hD hWM
  have hma : (L.d_c8_e5d50e4a.hi + L.d_c8_e5d50e4a.lo).toNat % 8 = 0 := by rw [hL.d_c8_e5d50e4a]; exact hA8
  have htl := hW.top_le
  -- the frame of `allocate_first_fit`: below the slot's words, the allocator's `next` and the holes
  have hs8 : (top + rsO + (8 : Word)).toNat = top.toNat - 64 := by
    rw [BitVec.toNat_add, hslot]; have : (8 : Word).toNat = 8 := rfl; omega
  have hs16 : (top + rsO + (16 : Word)).toNat = top.toNat - 56 := by
    rw [BitVec.toNat_add, hslot]; have : (16 : Word).toNat = 16 := rfl; omega
  have ea16 : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64 + (8 : Word)).toNat = env.alloc.heap + 16 := by
    rw [BitVec.toNat_add, e8]; have : (8 : Word).toNat = 8 := rfl; unfold AllocEnv.Ok at hok; omega
  have h256 : alignSize 25600 = 25600 := by decide
  have w0 : (top + rsO).toNat = top.toNat - 72 := hslot
  have w8 : (top + 18446744073709551552#64).toNat = top.toNat - 72 + 8 := by
    rw [toNat_off (k := 64) rfl (by omega)]; omega
  have w16 : (top + 18446744073709551560#64).toNat = top.toNat - 72 + 16 := by
    rw [toNat_off (k := 56) rfl (by omega)]; omega
  rv_introT hR
  rv_symTH hp stop [322] with [hL, hlim] using [ha]
  all_goals try first
    | exact hK.2.2.1
    | (rw [e8, show env.alloc.heap + 8 + 8 = env.alloc.heap + 16 by omega]; exact hHA)
    | exact hHO.1
    | exact hHO.2
    | exact ⟨1, rfl⟩
    | exact hmw
    | (rw [e8]; have := hsf.2; omega)
  all_goals
    simp only [show (25600#64 : Word).toNat = 25600 from rfl, show (8#64 : Word).toNat = 8 from rfl, h256, w0]
      at hret1_16
    rcases hff : firstFit hl.list.holes 25600 8 with _ | ⟨P, hs'⟩ <;> simp only [hff] at hret1_16
  · -- `Err`: the halt, without room
    obtain ⟨hz, -⟩ := hret1_16
    have hn : galloc hl 25600 8 = none := by unfold galloc LHeap.alloc HoleList.allocate; rw [h256, hff]; rfl
    have hnr := galloc_none_not_room hA'.1 hτ ⟨1, rfl⟩ hn
    rw [h256, ← ltP_eq] at hnr
    rv_symTH hp stop [] with [hL, hlim] using [hhalt]
    exact fun fr st r' m' h2 hacc => hstop fr st r' m' h2 hnr hacc
  · -- `Err` claimed where `allocate_first_fit` found a hole: impossible
    obtain ⟨-, hp8, -⟩ := hret1_16
    rw [show (top.toNat - 72 + 8) = (top + 18446744073709551552#64).toNat from w8.symm, memNat_word rfl, hc] at hp8
    exact absurd hp8 (by decide)
  · -- `Ok` claimed where it found none: impossible
    obtain ⟨hz, -⟩ := hret1_16
    rw [show (top.toNat - 72 + 8) = (top + 18446744073709551552#64).toNat from w8.symm, memNat_word rfl] at hz
    exact (hc (BitVec.eq_of_toNat_eq (by rw [hz]; rfl))).elim
  · -- `Ok`: `used` raised, the result loop's registers
    obtain ⟨hp0, hp8, hp16, hH'⟩ := hret1_16
    rw [memNat_word w0] at hp0
    subst hp0
    rw [show (top.toNat - 72 + 16) = (top + 18446744073709551560#64).toNat from w16.symm, memNat_word rfl] at hp16
    have hAW : ∀ x : Word, (env.stackLimit.toNat ≤ x.toNat ∧ x.toNat + 72 < top.toNat) ∨
        (top.toNat - 48 ≤ x.toNat ∧ x.toNat < top.toNat) → MachineState.getMem m1 x = M.getMem x := fun x hx =>
        hret1_14 x fun hw => by
      simp only [AffW, Lprog.updReg_apply, Tactic.rf_get_x10, Tactic.rf_get_x11, reduceCtorEq, ↓reduceIte] at hw
      rcases hw with h | h | h | h | ⟨g, hg, hgm⟩
      · rw [h, hslot] at hx; omega
      · rw [h, hs8] at hx; omega
      · rw [h, hs16] at hx; omega
      · rw [h, ea16] at hx; omega
      · have := hole_free hA'.1 hg hgm; omega
    -- the allocator's words `allocate_first_fit` keeps
    have hnW : ∀ o, o ∈ [env.alloc.firstSizeOff, env.alloc.bottomOff, env.alloc.topOff, env.alloc.pendingOff,
        env.alloc.usedOff] → memNat m1 (env.alloc.heap + o) = memNat M (env.alloc.heap + o) := fun o ho' =>
      memNat_keep hret1_14 fun hw => by
        have h8 := env.alloc_fields.2.2.1 o (by simp at ho' ⊢; omega)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho'
        unfold AllocEnv.Ok at hok
        have e : (BitVec.ofNat 64 (env.alloc.heap + o)).toNat = env.alloc.heap + o := by
          rw [BitVec.toNat_ofNat]; omega
        simp only [AffW, Lprog.updReg_apply, Tactic.rf_get_x10, Tactic.rf_get_x11, reduceCtorEq, ↓reduceIte] at hw
        rcases hw with h | h | h | h | ⟨g, hg, hgm⟩
        · have := congrArg BitVec.toNat h; rw [e, hslot] at this; omega
        · have := congrArg BitVec.toNat h; rw [e, hs8] at this; omega
        · have := congrArg BitVec.toNat h; rw [e, hs16] at this; omega
        · have := congrArg BitVec.toNat h; rw [e, ea16] at this; omega
        · rw [e] at hgm; have := hole_free hA'.1 hg hgm; omega
    have hu1 : (MachineState.getMem m1 (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)).toNat = hl.used := by
      have h1 := hnW env.alloc.usedOff (by simp)
      have hu := hA'.2.2.2.2.2.1
      rw [hOu, Nat.add_zero] at h1 hu
      rw [← memNat_word eA, h1, hu]
    have hul := GhostOk.used_le hA'.1
    have hv : (MachineState.getMem m1 (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) +
        MachineState.getMem m1 (top + 18446744073709551560#64)).toNat = hl.used + alignSize 25600 := by
      rw [BitVec.toNat_add, hu1, hp16, h256]
      have := env.staticLo.isLt; omega
    have hH2 : HolesAt (memNat m1) env.alloc.sizeOff env.alloc.nextOff (env.alloc.heap + env.alloc.firstNextOff)
        hs' := by
      rw [hOs, hOn, hOfn]; rw [e8, show env.alloc.heap + 8 + 8 = env.alloc.heap + 16 by omega] at hH'; exact hH'
    obtain ⟨hAS, hPR, hfr, hhi⟩ := alloc_step (own := own) hA' hτ ⟨1, rfl⟩ (by rw [h256]; exact hff) hH2
      (fun o ho' => hnW o (by simp at ho' ⊢; omega)) hOu eA hv
    rw [h256, ← ltP_eq] at hAS hPR hfr hhi
    have hSb := hAS.1.2.2.1.block _ (List.mem_cons_self ..)
    rw [hAS.1.1, hAS.1.2.1] at hSb
    simp only [Hole.stop, minSize, ltP_eq] at hSb
    -- every word the step changes but the allocator's static and the slot's is kept
    have eAh : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat < env.stackLimit.toNat := by
      rw [eA]; unfold AllocEnv.Ok at hok; omega
    have hk2 : ∀ x : Word, (env.stackLimit.toNat ≤ x.toNat ∧ x.toNat + 72 < top.toNat) ∨
        (top.toNat - 48 ≤ x.toNat ∧ x.toNat < top.toNat) →
        (MachineState.setMem m1 (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
          (MachineState.getMem m1 (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) +
            MachineState.getMem m1 (top + 18446744073709551560#64))).getMem x = M.getMem x := fun x hx => by
      rw [MachineState.getMem_setMem_ne fun e => by rw [e] at hx; omega]; exact hAW x hx
    have hgo : (top + gO).toNat = top.toNat - 30792 := toNat_off rfl (by omega)
    have hco : (top + cO).toNat = top.toNat - 5192 := toNat_off rfl (by omega)
    refine hk _ _ _ ⟨⟨rfl, by rw [Tactic.rf_get_x8]; exact b8, by rw [Tactic.rf_get_x18],
      by rw [Tactic.rf_get_x19]; exact b19, by rw [Tactic.rf_get_x20]; exact b20,
      by rw [Tactic.rf_get_x21]; exact b21, by rw [Tactic.rf_get_x22]; exact b22,
      by rw [Tactic.rf_get_x23]; exact b23, by rw [Tactic.rf_get_x24]; exact b24,
      by rw [Tactic.rf_get_x25]; exact b25, by rw [Tactic.rf_get_x26]; exact b26,
      by rw [Tactic.rf_get_x27]; exact b27⟩, rfl, by rw [Tactic.rf_get_x11]; exact magic_load hL hD hret1_15,
      by rw [Tactic.rf_get_x12, BitVec.add_assoc, BitVec.add_assoc]; rfl,
      by rw [Tactic.rf_get_x13]; exact (ofs_eq1 _ (by omega)).symm,
      rfl, rfl, rfl⟩ ⟨?_, ?_, ?_, ?_, ⟨_, hAS, hhi⟩, hfr, hSb.2.2.2.1, hSb.2.2.2.2, ?_⟩ ?_ ?_
    · exact Saved.keep (by omega) (fun a h1 h2 => hk2 a (.inr ⟨h1, h2⟩)) slots6 hK.1
    · intro a ha
      by_cases hA0 : a = L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo
      · exact absurd (HeapW.static (by rw [hA0, eA]) (by rw [hA0, eA]; have := hsf.2; omega)) ha
      rw [MachineState.getMem_setMem_ne hA0, hret1_14 a fun hw => ha ?_,
        hK.2.1 a fun hs => ha (HeapW.stack hs.1 (htop ▸ hs.2))]
      simp only [AffW, Lprog.updReg_apply, Tactic.rf_get_x10, Tactic.rf_get_x11, reduceCtorEq, ↓reduceIte] at hw
      rcases hw with h | h | h | h | ⟨g, hg, hgm⟩
      · exact HeapW.stack (by rw [h, hslot]; omega) (by rw [h, hslot, htop]; omega)
      · exact HeapW.stack (by rw [h, hs8]; omega) (by rw [h, hs8, htop]; omega)
      · exact HeapW.stack (by rw [h, hs16]; omega) (by rw [h, hs16, htop]; omega)
      · exact HeapW.static (by rw [h, ea16]; omega) (by rw [h, ea16]; have := hsf.2; omega)
      · have := hole_free hA'.1 hg hgm
        exact HeapW.free this.1 this.2.1 this.2.2
    · refine env.static_frame m1 _ (fun a h1 h2 => MachineState.getMem_setMem_ne fun e => ?_) hret1_15
      rw [e] at h1 h2; have := env.alloc_ok; unfold AllocEnv.Ok at this; rw [eA] at h1 h2; omega
    · rw [MachineState.code_setMem, hret1_17, hK.2.2.2]
    · exact Nat.mod_eq_zero_of_dvd hSb.2.1
    · exact hg.congr (by rw [hgo]; omega) fun b hb => hk2 b (.inl (by unfold InRange at hb; rw [hgo] at hb; omega))
    · exact hcols.congr (by rw [hco]; omega) fun b hb => hk2 b (.inl (by unfold InRange at hb; rw [hco] at hb; omega))

end Rv64mc.ProofF.Keccak.LinearTranspose
