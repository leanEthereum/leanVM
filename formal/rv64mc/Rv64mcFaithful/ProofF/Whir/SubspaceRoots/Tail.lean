/-
  Rv64mcFaithful.ProofF.Whir.SubspaceRoots.Tail

  `subspace_roots`' `layer.remove(0)` (index 964, `TailI i`): the layer's first word, the next root, loaded into
  `s1`, the rest moved one word down by `memmove` (`moved_common`); to the roots' capacity check (index 984,
  `MovedI i`).

  ## Main definitions

  * `MovedI`

  ## Main results

  * `layer_succ`, `root_succ`, `tail`
-/

import Rv64mcFaithful.ProofF.Whir.SubspaceRoots.Calls
import Rv64mcFaithful.ProofF.Whir.SubspaceRoots.Push

namespace Rv64mc.ProofF.Whir.SubspaceRoots

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters
open Rv64mc.GenF.Verifier.Whir.SubspaceRoots (Link tmpl)
open Rv64mc.ProofF.Whir.SubspaceAt (total_upd ofNat_inj live_in_heap le_alignSize subK)

/-- **The capacity check of pass `i`** (index 984): the layer moved, the next root in `s1`. -/
def MovedI (env : EnvH) (L : Link) (live : List Hole) (τ : Nat) (regs : Reg → Word) (m : MachineState) (i : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  let n := (regs .x11).toNat
  ∃ (rcap : Nat) (rp lp : Word) (g : LHeap) (X : MachineState) (w0 w1 w2 w3 w4 w5 : Word), i < n ∧
    FrameW (HeapW env live [] (SretOut GenF.Layouts.Vec.byteSize) regs m) m M ∧ env.Static M ∧ M.code = m.code ∧
    RootsW M rp (st n i).1 ∧ LayerW M lp (st n (i + 1)).2 ∧ i + 1 ≤ rcap ∧ rcap ≤ max 4 (2 * i) ∧
    RootsH env live τ n rcap rp lp g M ∧ n < 2 ^ 28 ∧ rp.toNat % 8 = 0 ∧ lp.toNat % 8 = 0 ∧
    R .x2 = spR (regs .x2) ∧ R .x9 = (rootOf n (i + 1)).toBitVec ∧
    R .x22 = 0x3333333333333333#64 ∧ R .x23 = lp ∧ R .x19 = 0x5555555555555555#64 ∧ R .x21 = 0xff0000#64 ∧
    R .x18 = 0x1111111111111111#64 ∧ R .x27 = 0x2222222222222222#64 ∧ R .x26 = 0x4444444444444444#64 ∧
    R .x8 = 0x8888888888888888#64 ∧
    ∀ a, spR (regs .x2) ≤ a → M.getMem a = (stores (itC (outC X (regs .x2) regs
      (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (BitVec.ofNat 64 n) lp (regs .x11) (BitVec.ofNat 64 rcap) rp
      (BitVec.ofNat 64 (i + 1))) (regs .x2) n i (lp + BitVec.ofNat 64 (8 * (n - i))) (rootOf n i).toBitVec)
      (regs .x2) (tmpL w0 w1 w2 w3 w4 w5)).getMem a

/-- **The next pass's layer**: the rewritten layer but its first word. -/
theorem layer_succ (n i : Nat) :
    (st n (i + 1)).2 = ((st n i).2.map (Rv64mc.Proof.Whir.SubspaceAtW.step (rootOf n i))).tail := rfl

/-- **The next root**: the rewritten layer's first word. -/
theorem root_succ (n i : Nat) (h : i < n) :
    rootOf n (i + 1) = ((st n i).2.map (Rv64mc.Proof.Whir.SubspaceAtW.step (rootOf n i)))[0]'(by
      simp [(st_len n i).2]; omega) := by
  have hl := (st_len n i).2
  obtain ⟨f, rest, he⟩ : ∃ f rest, (st n i).2.map (Rv64mc.Proof.Whir.SubspaceAtW.step (rootOf n i)) = f :: rest := by
    cases hc : (st n i).2.map (Rv64mc.Proof.Whir.SubspaceAtW.step (rootOf n i)) with
    | nil => rw [List.map_eq_nil_iff] at hc; rw [hc] at hl; simp at hl; omega
    | cons f rest => exact ⟨f, rest, rfl⟩
  simp only [he, List.getElem_cons_zero]
  show ((st n i).1 ++ [((st n i).2.map (Rv64mc.Proof.Whir.SubspaceAtW.step (rootOf n i))).headD 0]).getLastD 0 = f
  rw [he]
  simp

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
set_option rv_sym.heap true in
theorem tail {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : GenF.Verifier.Whir.SubspaceRoots.Link.WF p L) {needM : Nat}
    (hM : HoldsTH env p L.memmove.idx needM
      (fun regs _ => (Rv64mc.ProofF.BytecodeNew.ReadOk env (regs .x2) (regs .x11) (regs .x12).toNat ∧
        Rv64mc.ProofF.BytecodeNew.DstOk env (regs .x2) (regs .x10) (regs .x12).toNat) ∧
        (regs .x10).toNat + (regs .x12).toNat ≤ (regs .x2).toNat)
      (fun regs m _ m' => ((∀ k, k < (regs .x12).toNat →
          m'.getByte (regs .x10 + BitVec.ofNat 64 k) = m.getByte (regs .x11 + BitVec.ofNat 64 k)) ∧
        ∀ a : Word, ¬ ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + (regs .x12).toNat) →
          ¬ (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (regs .x2).toNat) → m'.getByte a = m.getByte a) ∧
        ∀ a : Word, regs .x2 ≤ a → m'.getMem a = m.getMem a)
      (fun regs _ a => StackW env (regs .x2)
        (fun a => (regs .x10).toNat / 8 * 8 ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + (regs .x12).toNat) a))
    {live : List Hole} {τ : Nat} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState} (hW : WindowsH env (regs .x2) m)
    (hlim : env.stackLimit.toNat + 0x1d0 + needM ≤ (regs .x2).toNat) (hal : (regs .x2).toNat % 16 = 0) {k : Nat}
    (hmoved : ∀ R M, MovedI env L live τ regs m k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 984, ret, regs .x2⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (hI : TailI env L live τ regs m k R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 964, ret, regs .x2⟩ :: rest, R, M⟩ := by
  obtain ⟨rcap, rp, lp, g, X, w0, w1, w2, w3, w4, w5, hk, hC, h2, h21, h18, h27, h26, h8, hmem⟩ := hI
  have hmem0 := hmem
  obtain ⟨hF, hS, hcode, hRW, hLW, hlly, hlr, hcr, hH, hn0, hn28, hrp8, hlp8⟩ := id hC
  simp only [spR, itC, itcList, outC, outList, stores, tmpL] at h2 hmem
  obtain ⟨hl1, hl2⟩ := st_len (regs .x11).toNat k
  obtain ⟨hA, hrf, hlf, hhi⟩ := hH
  have hlb := le_alignSize (8 * (regs .x11).toNat)
  have hlh := live_in_heap hA (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp only [Hole.stop] at hlh
  have htop := hW.heapEnd_le
  have hbot := hW.heap_ge
  have hsl := hW.stackLimit_ge
  have hl := env.layout
  have hlim' : env.stackLimit.toNat + 0x1d0 ≤ (regs .x2).toNat := by omega
  have hlen : (List.map (Rv64mc.Proof.Whir.SubspaceAtW.step (rootOf (regs .x11).toNat k))
      (st (regs .x11).toNat k).2).length = (regs .x11).toNat - k := by simp [hl2]
  have hv : M.getMem (lp + BitVec.ofNat 64 (8 * 0)) = (rootOf (regs .x11).toNat (k + 1)).toBitVec := by
    rw [hLW 0 (by omega), root_succ _ _ hk]
  simp only [Nat.mul_zero, BitVec.add_zero] at hv
  have tq : inWindow lp 8 = true := (inWindow_iff (w := 8)).2 (.inl ⟨by omega, by omega⟩)
  have hR := And.intro h2 (And.intro h21 (And.intro h18 (And.intro h27 (And.intro h26 h8))))
  have e12 : BitVec.ofNat 64 (8 * ((regs .x11).toNat - k)) + 0xfffffffffffffff8#64 =
      BitVec.ofNat 64 (8 * ((regs .x11).toNat - k - 1)) := ofNat_pred8 (by omega)
  have t12 : (BitVec.ofNat 64 (8 * ((regs .x11).toNat - k - 1))).toNat = 8 * ((regs .x11).toNat - k - 1) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have l8 : (lp + 8#64).toNat = lp.toNat + 8 := toNat_add_ofNat (by omega)
  have hsp : (regs .x2 + 0xfffffffffffffe30#64).toNat = (regs .x2).toNat - 0x1d0 := subK rfl (by omega)
  rv_introT hR
  rv_symTH hp stop [972] with [hL, hlim']
  refine total_upd .x9 (v := (rootOf (regs .x11).toNat (k + 1)).toBitVec) (by rv_mem; exact hv) ?_
  rv_symTH hp stop [984] with [hL, hlim'] using [hM]
  all_goals try rw [e12]
  · refine readOk_heap ?_ ?_ ?_ ?_ ?_ <;> simp only [l8, t12] <;> omega
  have hf := hret1_14
  have hb := hret1_16
  rw [e12, t12] at hf hb
  obtain ⟨F1, A1, R1, L1⟩ := moved_common hC (by omega) hlim' (by rw [hlen]; exact hf) (by rw [hlen]; exact hb)
  rw [hl1] at hlr hcr
  exact hmoved _ _ ⟨rcap, rp, lp, g, X, w0, w1, w2, w3, w4, w5, hk, F1, hret1_15, hret1_19.trans hcode, R1, L1,
    hlr, by simpa using hcr, ⟨A1, hrf, hlf, hhi⟩, hn28, hrp8, hlp8, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fun a ha => (hret1_18 a ha).trans (hmem0 a ha)⟩

end Rv64mc.ProofF.Whir.SubspaceRoots
