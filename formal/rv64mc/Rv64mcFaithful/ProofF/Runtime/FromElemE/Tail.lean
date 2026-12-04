/-
  Rv64mcFaithful.ProofF.Runtime.FromElemE.Tail

  **The last element, the header and the epilogue of `vec![E::ZERO; n]`** (labels 52 to 64, wave T4): from the new
  block with its first `n - 1` elements `(0, 0)`, the last element's two zero stores, the header `(n, ptr, n)` at
  `sret`, the saves restored, and `FromElemEC`'s post on return.

  ## Main results

  * `tailT`
-/

import Rv64mcFaithful.ProofF.Runtime.FromElemE.Defs
import Rv64mc.GenF.Tmpl.Alloc.Vec.SpecFromElem.E.AsSpecFromElem.FromElemGlobal
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Runtime.FromElemE

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bus.Shifted (mem0 mem0_frame mem0_read)
open Rv64mc.ProofF.Runtime.FromElemOpt (Kept keepA_of_unw heapW_of_blk apart_of_unw)
open Rv64mc.GenF.Alloc.Vec.SpecFromElem.E.AsSpecFromElem.FromElemGlobal (Link tmpl)

set_option linter.unusedVariables false in -- context facts the executor's closers read by scanning
set_option rv_sym.heap true in
/-- **The tail** (label 52 to the return): `FromElemEC`'s post. -/
theorem tailT {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {g : LHeap} {live : List Hole} {τ : Nat} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ (r' : Reg → Word) (m' : MachineState),
      HoldsTH.post env
          (fun regs m r' m' => HeapPost env.alloc live [] τ (allocP (eB * (regs .x11).toNat))
            (fun live' => FreshEVec live regs m' live' (List.replicate (regs .x11).toNat (0, 0)) ∧
              m'.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = regs .x11) m')
          (HeapW env live [] fun regs _ a => (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + vecB)
          ret top regs m r' m' →
        rvIsa.Total p stmtCtx (WinOk p) Q { «stack» := rest, regs := r', m := m' })
    (hpre_2 : regs .x2 = top) (hlim : env.stackLimit.toNat + 80 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hs : SretOk env live regs)
    (hnb : eB * (regs .x11).toNat ≤ 2 ^ 63 - 1)
    (hgk : GhostOk env.alloc g live) (hτ : g.list.hi ≤ τ) {q : Nat} {g' : LHeap} {Qb : Word}
    (hg : galloc g (16 * (regs .x11).toNat) 8 = some (q, g'))
    (hfresh : (⟨q, alignSize (16 * (regs .x11).toNat)⟩ : Hole) ∉ live) (hq : Qb.toNat = q)
    (hn0 : (regs .x11).toNat ≠ 0) {R : Reg → Word} {M : MachineState} (hR : TailR top Qb q regs R)
    (hK : Kept env live g' q (alignSize (16 * (regs .x11).toNat)) top ret regs m M)
    (hel : ∀ t, t < (regs .x11).toNat - 1 → ∀ w : Word, w.toNat = q + 16 * t → EAtH M w (0, 0)) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 104, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨hA, hFr, hSv, hSt, hW, hcd⟩ := hK
  obtain ⟨hs8, hsr, hunw'⟩ := sret_of (m := m) hgk hpre_2 hs
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := hW.winFacts
  obtain ⟨hR, r18⟩ := hR
  simp only [eB, GenF.Layouts.E.byteSize] at hnb
  have hly := env.layout
  have hao := env.alloc_ok.2.2.1
  have hkb0 := hA.1.2.2.1.block _ (List.mem_cons_self ..)
  rw [hA.1.1, hA.1.2.1] at hkb0
  simp only [Hole.stop] at hkb0
  obtain ⟨-, hq8, -, hqb, hqt⟩ := hkb0
  have hal := le_alignSize (16 * (regs .x11).toNat)
  have e8 : (R .x18 + 8#64).toNat = (R .x18).toNat + 8 := toNat_add_lt (by omega)
  have hM2k : ∀ y : Word, ¬ (q + 16 * ((regs .x11).toNat - 1) ≤ y.toNat ∧ y.toNat < q + 16 * (regs .x11).toNat) →
      ((M.setMem (R .x18) 0#64).setMem (R .x18 + 8#64) 0#64).getMem y = M.getMem y := fun y hy => by
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  have hMfk : ∀ y : Word, ¬ ((regs .x10).toNat ≤ y.toNat ∧ y.toNat < (regs .x10).toNat + 24) →
      (vecHdr ((M.setMem (R .x18) 0#64).setMem (R .x18 + 8#64) 0#64) (regs .x10) (regs .x11) Qb).getMem y =
      ((M.setMem (R .x18) 0#64).setMem (R .x18 + 8#64) 0#64).getMem y := fun y hy => vecHdr_keep (by omega) hy
  have hMs : ∀ y : Word, top.toNat - 48 ≤ y.toNat → y.toNat < top.toNat →
      (vecHdr ((M.setMem (R .x18) 0#64).setMem (R .x18 + 8#64) 0#64) (regs .x10) (regs .x11) Qb).getMem y =
      (mem0 m top ret regs).getMem y := fun y h1 h2 => by
    rw [hMfk y (by omega), hM2k y (by omega), hSv y h1 h2]
  have hsub : ∀ y, HeapW env live [] (fun _ _ _ => False) regs m y →
      HeapW env live [] (fun regs _ a => (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + vecB) regs m y :=
    fun y h => by
      rcases h with h | h | h | h
      · exact Or.inl h
      · exact h.elim
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
  have hFrame : FrameW
      (HeapW env live [] (fun regs _ a => (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + vecB) regs m) m
      (vecHdr ((M.setMem (R .x18) 0#64).setMem (R .x18 + 8#64) 0#64) (regs .x10) (regs .x11) Qb) := fun y hy => by
    rw [hMfk y fun h => hy (HeapW.out ⟨h.1, h.2⟩),
      hM2k y fun h => hy (heapW_of_blk hA.1 (by omega) (by omega)), hFr y fun h => hy (hsub y h)]
  have hkb : ∀ y : Word, q ≤ y.toNat → y.toNat < q + 16 * (regs .x11).toNat → Auto.KeepA env g' y :=
    fun y h1 h2 => Auto.keepA_live hA.1 (by omega) (List.mem_cons_self ..) (by simp only [Hole.Mem, Hole.stop]; omega)
  have hks : ∀ y : Word, (regs .x10).toNat ≤ y.toNat → y.toNat < (regs .x10).toNat + 24 → Auto.KeepA env g' y :=
    fun y h1 h2 => keepA_of_unw hA.1 (fun b hb => List.mem_cons_of_mem _ hb) (hunw' y h1 h2)
  have h10_8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_lt (by omega)
  have h10_16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_lt (by omega)
  have hPost : HeapPost env.alloc live [] τ (allocP (eB * (regs .x11).toNat))
      (fun live' => FreshEVec live regs
        (vecHdr ((M.setMem (R .x18) 0#64).setMem (R .x18 + 8#64) 0#64) (regs .x10) (regs .x11) Qb) live'
          (List.replicate (regs .x11).toNat (0, 0)) ∧
        (vecHdr ((M.setMem (R .x18) 0#64).setMem (R .x18 + 8#64) 0#64) (regs .x10) (regs .x11) Qb).getMem
          (regs .x10 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = regs .x11)
      (vecHdr ((M.setMem (R .x18) 0#64).setMem (R .x18 + 8#64) 0#64) (regs .x10) (regs .x11) Qb) := by
    have hAf : AllocAt env.alloc
        (vecHdr ((M.setMem (R .x18) 0#64).setMem (R .x18 + 8#64) 0#64) (regs .x10) (regs .x11) Qb) g'
        (⟨q, alignSize (16 * (regs .x11).toNat)⟩ :: live) := by
      unfold vecHdr
      refine Auto.allocAt_setMem (Auto.allocAt_setMem (Auto.allocAt_setMem (Auto.allocAt_setMem
        (Auto.allocAt_setMem hA ?_) ?_) (hks _ le_rfl (by omega))) (hks _ (by omega) (by omega)))
        (hks _ (by omega) (by omega))
      · exact hkb _ (by omega) (by omega)
      · exact hkb _ (by omega) (by omega)
    have hx : BitVec.ofNat 64 (List.replicate (regs .x11).toNat ((0, 0) : Word × Word)).length = regs .x11 := by
      simp
    have hv := vecAt_vecHdr (M := (M.setMem (R .x18) 0#64).setMem (R .x18 + 8#64) 0#64) (a := regs .x10) (q := Qb)
      (es := List.replicate (regs .x11).toNat ((0, 0) : Word × Word))
      (bs := [⟨q, alignSize (16 * (regs .x11).toNat)⟩]) (by omega) (by simp; omega) (by simp; omega)
      (.inr ⟨by simp; omega, _, rfl, hq.symm, by simp⟩) ?_ fun k hk => ?_
    · rw [hx] at hv
      refine ⟨g', _, hAf, by rw [allocP_eq hn0]; exact (ghost_alloc_fresh (own := []) hgk hτ ⟨1, rfl⟩ hg).2.1,
        ⟨[⟨q, alignSize (16 * (regs .x11).toNat)⟩], List.Perm.refl _, by simpa using hfresh, hv⟩, ?_⟩
      unfold vecHdr
      simp [GenF.Layouts.Vec.cap]
    · simp only [List.length_replicate]
      rcases apart_of_unw hunw' (by decide) (by omega) (n := 16 * (regs .x11).toNat)
        (fun y h1 h2 => heapW_of_blk hA.1 (by omega) (by omega)) with h | h | h <;> omega
    · simp only [List.length_replicate] at hk
      rw [List.getElem_replicate]
      rcases Nat.lt_or_ge k ((regs .x11).toNat - 1) with hk' | hk'
      · have hw : (Qb + BitVec.ofNat 64 (16 * k)).toNat = q + 16 * k := by rw [toNat_add_lt (by omega), hq]
        exact EAtH.keep (fun y h1 h2 => hM2k y (by omega)) (hel k hk' _ hw) (by omega)
      · have : Qb + BitVec.ofNat 64 (16 * k) = R .x18 :=
          BitVec.eq_of_toNat_eq (by rw [toNat_add_lt (by omega), hq, r18]; omega)
        rw [this]
        simp only [EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1]
        refine ⟨?_, ?_⟩
        · rw [show R .x18 + BitVec.ofNat 64 0 = R .x18 by simp,
            MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
          rfl
        · rw [show BitVec.ofNat 64 8 = 8#64 from rfl, MachineState.getMem_setMem_eq]
          rfl
  rv_introT hR
  rv_symTH hp with [hL]
  · omega
  · rw [e8]; omega
  · rw [Tactic.rf_get_x1]; exact (mem0_read (by omega)).1
  · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [Tactic.rf_get_x8]; exact (mem0_read (by omega)).2.1
    · rw [Tactic.rf_get_x9]; exact (mem0_read (by omega)).2.2.1
    · rw [Tactic.rf_get_x18]; exact (mem0_read (by omega)).2.2.2.1
    · rw [Tactic.rf_get_x19]; exact (mem0_read (by omega)).2.2.2.2.1
    · rw [Tactic.rf_get_x20]; exact (mem0_read (by omega)).2.2.2.2.2
  · exact hFrame
  · exact hPost

end Rv64mc.ProofF.Runtime.FromElemE
