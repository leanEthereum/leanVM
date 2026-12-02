/-
  Rv64mcFaithful.ProofF.Whir.SubspaceRoots.Ret

  `subspace_roots`' return (index 1036, `RetI`): the result's header written, the layer freed; the saves restored,
  the return with `HeapPost` and `RootsPost`, the result's buffer the one fresh block.

  ## Main definitions

  * `RetI`

  ## Main results

  * `ret_post`, `ret`
-/

import Rv64mcFaithful.ProofF.Whir.SubspaceRoots.Grow

namespace Rv64mc.ProofF.Whir.SubspaceRoots

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters
open Rv64mc.GenF.Verifier.Whir.SubspaceRoots (Link tmpl)
open Rv64mc.ProofF.Whir.SubspaceAt (total_upd ofNat_inj live_in_heap le_alignSize subK)

/-- **The return** (index 1036): the roots' `Vec` in the result's slot, its buffer the one block in use besides
`live`, ending at most the peak above `τ`; the saves in the frame. -/
def RetI (env : EnvH) (L : Link) (live : List Hole) (τ : Nat) (regs : Reg → Word) (m : MachineState)
    (R : Reg → Word) (M : MachineState) : Prop :=
  let n := (regs .x11).toNat
  ∃ (rb : Hole) (g : LHeap) (X : MachineState) (lc lp rc rp len c0 c1 c2 : Word),
    KVecAtH M (regs .x10) ((st n n).1.map BF64.toBitVec) [rb] ∧ AllocAt env.alloc M g (rb :: live) ∧ rb ∉ live ∧
    rb.stop ≤ τ + Rv64mc.ProofF.Whir.rootsP regs m ∧
    FrameW (HeapW env live [] (SretOut GenF.Layouts.Vec.byteSize) regs m) m M ∧ env.Static M ∧ M.code = m.code ∧
    R .x2 = spR (regs .x2) ∧
    ∀ a, spR (regs .x2) ≤ a → M.getMem a = ((((outC X (regs .x2) regs (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) lc lp
      (regs .x11) rc rp len).setMem (regs .x10) c0).setMem (regs .x10 + 8#64) c1).setMem (regs .x10 + 16#64)
          c2).getMem a

/-- **A `Vec<K>` from its header's and its buffer's words.** -/
theorem kvec_of {M : MachineState} {a ptr : Word} {xs : List Word} {cap : Nat}
    (hc : M.getMem a = BitVec.ofNat 64 cap) (hp : M.getMem (a + 8#64) = ptr)
    (hl : M.getMem (a + 16#64) = BitVec.ofNat 64 xs.length)
    (hel : ∀ j (h : j < xs.length), M.getMem (ptr + BitVec.ofNat 64 (8 * j)) = xs[j])
    (hlen : xs.length ≤ cap) (hcap : 0 < cap) (hcap2 : cap < 2 ^ 61) (hptr : ptr.toNat + 8 * cap < 2 ^ 64) :
    KVecAtH M a xs [⟨ptr.toNat, alignSize (8 * cap)⟩] := by
  refine ⟨cap, ptr, [⟨ptr.toNat, alignSize (8 * cap)⟩], List.replicate xs.length [], ?_, ?_, ?_, hlen,
    by omega, by simpa using hptr, .inr ⟨by simp only [GenF.Layouts.K.byteSize]; omega, _, rfl, rfl, by simp⟩,
    by simp, fun k hk _ => ⟨?_, by simp⟩, by simp⟩
  · simpa [GenF.Layouts.Vec.cap] using hc
  · simpa [GenF.Layouts.Vec.ptr] using hp
  · simpa [GenF.Layouts.Vec.len] using hl
  · simpa [GenF.Layouts.K.byteSize] using hel k hk

/-- **Three stores agree where their bases agree.** -/
theorem setMem3_congr {M Y : MachineState} {lo b0 b1 b2 v0 v1 v2 : Word}
    (h : ∀ a, lo ≤ a → M.getMem a = Y.getMem a) (a : Word) (ha : lo ≤ a) :
    (((M.setMem b0 v0).setMem b1 v1).setMem b2 v2).getMem a
        = (((Y.setMem b0 v0).setMem b1 v1).setMem b2 v2).getMem a := by
  by_cases h2 : a = b2
  · subst h2; simp
  rw [MachineState.getMem_setMem_ne h2, MachineState.getMem_setMem_ne h2]
  by_cases h1 : a = b1
  · subst h1; simp
  rw [MachineState.getMem_setMem_ne h1, MachineState.getMem_setMem_ne h1]
  by_cases h0 : a = b0
  · subst h0; simp
  rw [MachineState.getMem_setMem_ne h0, MachineState.getMem_setMem_ne h0]
  exact h a ha

/-- **The post at the return.** -/
theorem ret_post {env : EnvH} {live : List Hole} {τ : Nat} {regs r' : Reg → Word} {m M : MachineState}
    {rb : Hole} {g : LHeap} (hv : KVecAtH M (regs .x10) ((st (regs .x11).toNat (regs .x11).toNat).1.map BF64.toBitVec)
      [rb]) (hA : AllocAt env.alloc M g (rb :: live)) (hrb : rb ∉ live)
    (hst : rb.stop ≤ τ + Rv64mc.ProofF.Whir.rootsP regs m) :
    HeapPost env.alloc live [] τ (Rv64mc.ProofF.Whir.rootsP regs m)
      (Rv64mc.ProofF.Whir.RootsPost live [] τ regs m r' M) M := by
  refine ⟨g, rb :: live, hA, ⟨fun b hb _ => List.mem_cons_of_mem _ hb, fun b hb hn => ?_⟩, ?_⟩
  · rcases List.mem_cons.1 hb with rfl | hb'
    · exact hst
    · exact absurd hb' hn
  · unfold Rv64mc.ProofF.Whir.RootsPost
    rw [rust_eq]
    exact ⟨[rb], hv, List.Perm.refl _, by simpa using hrb⟩

set_option maxHeartbeats 4000000 in
set_option rv_sym.heap true in
theorem ret {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {live : List Hole} {τ : Nat} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hra : regs .x1 = ret) (hlim : env.stackLimit.toNat + 0x1d0 ≤ (regs .x2).toNat)
    (hal : (regs .x2).toNat % 16 = 0) (hW : WindowsH env (regs .x2) m)
    (hslot : SlotH (regs .x2) (regs .x10) GenF.Layouts.Vec.byteSize)
    (hk : ∀ r' m', HoldsTH.post env (fun regs m r' m' => HeapPost env.alloc live [] τ
        (Rv64mc.ProofF.Whir.rootsP regs m) (Rv64mc.ProofF.Whir.RootsPost live [] τ regs m r' m') m')
        (HeapW env live [] (SretOut GenF.Layouts.Vec.byteSize)) ret (regs .x2) regs m r' m' →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    {R : Reg → Word} {M : MachineState} (hI : RetI env L live τ regs m R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1036, ret, regs .x2⟩ :: rest, R, M⟩ := by
  obtain ⟨rb, g, X, lc, lp, rc, rp, len, c0, c1, c2, hv, hA, hrb, hst, hF, hS, hcode, h2, hmem⟩ := hI
  obtain ⟨hs8, hs1, hs2⟩ := hslot
  have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
  simp only [spR, outC, outList, stores] at h2 hmem
  rv_introT h2
  rv_symTH hp with [hlim]
  · exact hF
  · exact ret_post hv hA hrb hst

end Rv64mc.ProofF.Whir.SubspaceRoots
