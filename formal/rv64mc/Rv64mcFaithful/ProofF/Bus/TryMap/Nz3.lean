/-
  Rv64mcFaithful.ProofF.Bus.TryMap.Nz3

  **`try_map` with closure 1, from label 76 (pc 152) to the return** (wave B1b): the two claims' twelve stores and the
  return, from the state after the second copy: both copies' blocks in use and their elements, the saves, column 0's
  low limb in the slot `sp + 8`, the frame from entry and the composed `PostRel`.
-/

import Rv64mcFaithful.ProofF.Bus.TryMap.Cut
import Rv64mc.TacticH.SymTH
import Rv64mcFaithful.ProofF.Shared.Lemmas.ColumnClaim

namespace Rv64mc.ProofF.Bus.TryMap

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Core.Array.ArrUsizeN2.TryMapNeverShortCircuitCH2be087e3 (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat}

set_option maxHeartbeats 350000 in -- the stores, the return and the two claims
set_option rv_sym.heap true in
/-- **From label 76 to the return.** -/
theorem nz3 (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hD : L.d_ALLOCATOR.addr = 0xa0002008#64)
    (hae : env.alloc = AllocEnv.image)
    {live : List Hole} {τ : Nat} {low mem : List E} {bm : List Hole} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsTH.post env
      (fun regs m r' m' => HeapPost env.alloc live [] τ (tryMapP regs m)
        (TryMapPost low mem bm live [] τ regs m r' m') m')
      (HeapW env live [] TryMapOut) ret top regs m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (h2 : regs .x2 = top) (h3 : env.stackLimit.toNat + 144 ≤ top.toNat) (h33 : top.toNat % 16 = 0)
    (hx2a0 : (regs .x2).toNat ≤ (regs .x10).toNat)
    (ha0top : (regs .x10).toNat + 96 ≤ 0xc0000000) (ha08 : (regs .x10).toNat % 8 = 0)
    (hlowlen : low.length = lowLen regs m) (hN0 : lowLen regs m ≠ 0) (hN : lowLen regs m < 2 ^ 27)
    (hc0 : (regs .x11).toNat < mem.length) (hc1 : (regs .x12).toNat < mem.length)
    {g'' : LHeap} {q q2 : Nat} {r : Reg → Word} {M : MachineState} {Q2 w0 w1 v1 : Word}
    (hQ2 : Q2.toNat = q2)
    (hA : AllocAt env.alloc M g''
      (⟨q2, alignSize (16 * lowLen regs m)⟩ :: ⟨q, alignSize (16 * lowLen regs m)⟩ :: live))
    (hpr : PostRel live [] τ (alignSize (16 * lowLen regs m) + alignSize (16 * lowLen regs m))
      (⟨q2, alignSize (16 * lowLen regs m)⟩ :: ⟨q, alignSize (16 * lowLen regs m)⟩ :: live))
    (hf0 : (⟨q, alignSize (16 * lowLen regs m)⟩ : Hole) ∉ live)
    (hf1 : (⟨q2, alignSize (16 * lowLen regs m)⟩ : Hole) ∉ live)
    (hqt : q + alignSize (16 * lowLen regs m) ≤ env.alloc.top)
    (hq2t : q2 + alignSize (16 * lowLen regs m) ≤ env.alloc.top)
    (hsave : ∀ y : Word, top.toNat - 104 ≤ y.toNat → y.toNat < top.toNat →
      M.getMem y = (mem1 m top ret regs).getMem y)
    (he0 : ∀ k (h : k < low.length), EAtH M (BitVec.ofNat 64 q + BitVec.ofNat 64 (16 * k)) (Model.limbs low[k]))
    (he1 : ∀ k (h : k < low.length), EAtH M (Q2 + BitVec.ofNat 64 (16 * k)) (Model.limbs low[k]))
    (hv0 : Model.limbs (mem.getD (regs .x11).toNat 0) = (M.getMem (top + 18446744073709551480#64), v1))
    (hv1 : Model.limbs (mem.getD (regs .x12).toNat 0) = (w0, w1))
    (hfr : FrameW (HeapW env live [] TryMapOut regs m) m M) (hst : env.Static M) (hw : WindowsH env top M)
    (hcode : M.code = m.code) :
    rvIsa.Total p stmtCtx (WinOk p) Q
      ⟨⟨i, 152, ret, top⟩ :: rest, R3 L r regs m top (BitVec.ofNat 64 q) Q2 w0 w1 v1, M⟩ := by
  have hA8 : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64 := hL.d_ALLOCATOR.trans hD
  obtain ⟨w1', w2', w3', w4', w5', w6', w7', w8', -⟩ := hw.winFacts
  have hal := le_alignSize (16 * lowLen regs m)
  have h2n : (regs .x2).toNat = top.toNat := by rw [h2]
  have ha0 : (regs .x10 + 48#64).toNat = (regs .x10).toNat + 48 := toNat_add_lt (by omega)
  have hq64 : (BitVec.ofNat 64 q).toNat = q := by rw [BitVec.toNat_ofNat]; omega
  have hS : ∀ c : Word, ∀ k : Nat, c.toNat + k = 2 ^ 64 → 8 ≤ k → k ≤ 104 →
      M.getMem (top + c) = (mem1 m top ret regs).getMem (top + c) := fun c k hc hk1 hk2 => by
    have ec : (top + c).toNat = top.toNat - k := toNat_neg hc (by omega)
    exact hsave _ (by rw [ec]; omega) (by rw [ec]; omega)
  have hg := mem1_get m top ret regs
  have hnW : m.getMem (regs .x13 + 16#64) = BitVec.ofNat 64 low.length := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, hlowlen, Nat.mod_eq_of_lt (by omega)]; rfl
  have hfin : ∀ M0 : MachineState, ∀ n q0 c0 v0 v1 q1 c1 w0 w1 : Word,
      FrameW (fun y => (regs .x10).toNat ≤ y.toNat ∧ y.toNat < (regs .x10).toNat + 96) M0
        (claimStores (claimStores M0 (regs .x10) n q0 c0 v0 v1) (regs .x10 + 48#64) n q1 c1 w0 w1) :=
    fun M0 _ _ _ _ _ _ _ _ _ y hy => by
      rw [claimStores_keep (by rw [ha0]; omega) (by rw [ha0]; omega), claimStores_keep (by omega) (by omega)]
  unfold R3
  rv_symTH hp with [hL]
  -- the frame
  · intro a ha
    have ho : ¬ ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + 96) := fun h => ha (HeapW.out h)
    rw [two_claims]
    exact (hfin M _ _ _ _ _ _ _ _ _ a ho).trans (hfr a ha)
  -- the post
  · rw [two_claims]
    have hP2 : tryMapP regs m = alignSize (16 * lowLen regs m) + alignSize (16 * lowLen regs m) := by
      simp only [tryMapP, hN0, ite_false]; omega
    have hc0claim := claimAt_claimStores (M := M) (a := regs .x10) (q := BitVec.ofNat 64 q) (c := regs .x11)
      (v0 := M.getMem (top + 18446744073709551480#64)) (v1 := v1)
      (pt := low) (v := mem.getD (regs .x11).toNat 0) (bs := [⟨q, alignSize (16 * lowLen regs m)⟩])
      (by omega) (by omega) (by rw [hq64]; omega)
      (.inr ⟨by omega, _, rfl, hq64.symm, by rw [hlowlen]⟩) (.inr (.inl (by rw [hq64]; omega))) he0 hv0
    rw [hnW]
    have hc1claim := claimAt_claimStores
      (M := claimStores M (regs .x10) (BitVec.ofNat 64 low.length) (BitVec.ofNat 64 q) (regs .x11)
        (M.getMem (top + 18446744073709551480#64)) v1)
      (a := regs .x10 + 48#64) (q := Q2) (c := regs .x12) (v0 := w0) (v1 := w1)
      (pt := low) (v := mem.getD (regs .x12).toNat 0) (bs := [⟨q2, alignSize (16 * lowLen regs m)⟩])
      (by rw [ha0]; omega) (by omega) (by rw [hQ2]; omega)
      (.inr ⟨by omega, _, rfl, hQ2.symm, by rw [hlowlen]⟩) (.inr (.inl (by rw [hQ2, ha0]; omega)))
      (fun k hk => by
        have hx : (Q2 + BitVec.ofNat 64 (16 * k)).toNat = q2 + 16 * k := by
          rw [toNat_add_lt (by rw [hQ2]; omega), hQ2]
        exact EAtH.keep (fun y h1' h2' => claimStores_keep (by omega) (by omega)) (he1 k hk) (by omega))
      hv1
    refine ⟨g'', _, allocAt_keep hA (hfin M _ _ _ _ _ _ _ _ _) fun a ha => ⟨by omega, by omega⟩,
      by rw [hP2]; exact hpr, hc0, hc1, [_], [_], rfl, ?_, ?_, hc1claim⟩
    · intro b hb
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact hf0
      · exact hf1
    · refine ColumnClaimAtH.move hc0claim (by omega) (by omega) (fun j hj => ?_) (fun b hb y h1' h2' => ?_)
      · rw [claimStores_keep (by rw [ha0]; omega) (by rw [ha0, toNat_add_lt (by omega)]; omega)]
      · simp only [List.mem_singleton] at hb; subst hb
        simp only [Hole.stop] at h2'
        exact claimStores_keep (by rw [ha0]; omega) (by rw [ha0]; omega)

end Rv64mc.ProofF.Bus.TryMap
