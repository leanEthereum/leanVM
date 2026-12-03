/-
  Rv64mcFaithful.ProofF.Runtime.FromElemOpt.Tail

  **The last copy, the header and the epilogue of `vec![o; n]`** (labels 67 to 83, wave T3): from the new block with
  its first `n - 1` slots holding `o`, the element's three words copied into the last slot, the header
  `(n, ptr, n)` stored at `sret`, the saves restored, and `FromElemOptEC`'s post on return.

  ## Main definitions

  * `TailR`: the registers at label 67
  * `Cont`: the caller's continuation at `FromElemOptEC`'s post

  ## Main results

  * `tailT`
-/

import Rv64mcFaithful.ProofF.Runtime.FromElemOpt.Defs
import Rv64mc.GenF.Tmpl.Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Runtime.FromElemOpt

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bus.Shifted (mem0 mem0_frame mem0_read)
open Rv64mc.GenF.Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal (Link tmpl)

/-- **The registers at label 67**: the frame's stack pointer, `sret`, the element, `n` (also in `a4`), the block's
pointer `Qb`, the last slot in `a5`, the callee-saved registers above `s3` as at entry. -/
def TailR (top Qb : Word) (q : Nat) (regs R : Reg → Word) : Prop :=
  (R .x2 = top + 18446744073709551536#64 ∧ R .x10 = regs .x10 ∧ R .x11 = regs .x11 ∧ R .x12 = regs .x12 ∧
    R .x13 = Qb ∧ R .x14 = regs .x12 ∧ R .x21 = regs .x21 ∧ R .x22 = regs .x22 ∧ R .x23 = regs .x23 ∧
    R .x24 = regs .x24 ∧ R .x25 = regs .x25 ∧ R .x26 = regs .x26 ∧ R .x27 = regs .x27) ∧
    (R .x15).toNat = q + 24 * ((regs .x12).toNat - 1)

/-- **The caller's continuation** at `FromElemOptEC`'s post, as the executor introduces it. -/
def Cont (env : EnvH) (p : Lprog (Op Reg) Reg) (live : List Hole) (τ : Nat) (o : Option (Word × Word))
    (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame) (regs : Reg → Word) (m : MachineState) : Prop :=
  ∀ (r' : Reg → Word) (m' : MachineState),
    HoldsTH.post env
        (fun regs _ _ m' => HeapPost env.alloc live [] τ
          (allocP (GenF.Layouts.OptionE.byteSize * (regs .x12).toNat))
          (fun live' => ∃ bufs, live'.Perm (bufs ++ live) ∧ (∀ b ∈ bufs, b ∉ live) ∧
            OptEVecAtH m' (regs .x10) (List.replicate (regs .x12).toNat o) bufs) m')
        (HeapW env live [] fun regs _ a => (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + vecB)
        ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q { «stack» := rest, regs := r', m := m' }

set_option maxHeartbeats 450000 in -- the tail's executor run and the post's heap facts
set_option linter.unusedVariables false in -- context facts the executor's closers read by scanning
set_option rv_sym.heap true in
/-- **The tail** (label 67 to the return): `FromElemOptEC`'s post. -/
theorem tailT {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {g : LHeap} {live : List Hole} {τ : Nat} {o : Option (Word × Word)} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ (r' : Reg → Word) (m' : MachineState),
      HoldsTH.post env
          (fun regs m r' m' => HeapPost env.alloc live [] τ
            (allocP (GenF.Layouts.OptionE.byteSize * (regs .x12).toNat))
            (fun live' => ∃ bufs, live'.Perm (bufs ++ live) ∧ (∀ b ∈ bufs, b ∉ live) ∧
              OptEVecAtH m' (regs .x10) (List.replicate (regs .x12).toNat o) bufs) m')
          (HeapW env live [] fun regs _ a => (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + vecB)
          ret top regs m r' m' →
        rvIsa.Total p stmtCtx (WinOk p) Q { «stack» := rest, regs := r', m := m' })
    (hpre_2 : regs .x2 = top) (hlim : env.stackLimit.toNat + 80 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hpre : OptPre env o live regs m)
    (hgk : GhostOk env.alloc g live) (hτ : g.list.hi ≤ τ) {q : Nat} {g' : LHeap} {Qb : Word}
    (hg : galloc g (24 * (regs .x12).toNat) 8 = some (q, g'))
    (hfresh : (⟨q, alignSize (24 * (regs .x12).toNat)⟩ : Hole) ∉ live) (hq : Qb.toNat = q)
    (hn0 : (regs .x12).toNat ≠ 0) {R : Reg → Word} {M : MachineState} (hR : TailR top Qb q regs R)
    (hK : Kept env live g' q (alignSize (24 * (regs .x12).toNat)) top ret regs m M)
    (hel : ∀ t, t < (regs .x12).toNat - 1 → ∀ w : Word, w.toNat = q + 24 * t → OptEAtH M w o) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 134, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨hA, hFr, hSv, hSt, hW, hcd⟩ := hK
  obtain ⟨h11a, he, hwin, hunw, h10a, hsr, hunw', hap, hn⟩ := hpre
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := hW.winFacts
  obtain ⟨hR, r15⟩ := hR
  have hly := env.layout
  have hao := env.alloc_ok.2.2.1
  have hk := hA.1.2.2.1.block _ (List.mem_cons_self ..)
  rw [hA.1.1, hA.1.2.1] at hk
  simp only [Hole.stop] at hk
  obtain ⟨-, hq8, -, hqb, hqt⟩ := hk
  have hal := le_alignSize (24 * (regs .x12).toNat)
  have hw11 := inWindow_iff.1 hwin
  rw [hpre_2] at hsr
  have e8 : (R .x15 + 8#64).toNat = (R .x15).toNat + 8 := toNat_add_lt (by omega)
  have e16 : (R .x15 + 16#64).toNat = (R .x15).toNat + 16 := toNat_add_lt (by omega)
  have heM : OptEAtH M (regs .x11) o := optEAt_keep (by omega) (fun y h1 h2 => hFr y (hunw y h1 h2)) he
  have hM2k : ∀ y : Word, ¬ (q + 24 * ((regs .x12).toNat - 1) ≤ y.toNat ∧ y.toNat < q + 24 * (regs .x12).toNat) →
      (((M.setMem (R .x15) (M.getMem (regs .x11))).setMem (R .x15 + 8#64) (M.getMem (regs .x11 + 8#64))).setMem
        (R .x15 + 16#64) (M.getMem (regs .x11 + 16#64))).getMem y = M.getMem y := fun y hy => by
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  have hMfk : ∀ y : Word, ¬ ((regs .x10).toNat ≤ y.toNat ∧ y.toNat < (regs .x10).toNat + 24) →
      (vecHdr (((M.setMem (R .x15) (M.getMem (regs .x11))).setMem (R .x15 + 8#64) (M.getMem (regs .x11 + 8#64))).setMem
        (R .x15 + 16#64) (M.getMem (regs .x11 + 16#64))) (regs .x10) (regs .x12) Qb).getMem y =
      (((M.setMem (R .x15) (M.getMem (regs .x11))).setMem (R .x15 + 8#64) (M.getMem (regs .x11 + 8#64))).setMem
        (R .x15 + 16#64) (M.getMem (regs .x11 + 16#64))).getMem y := fun y hy => vecHdr_keep (by omega) hy
  have hMs : ∀ y : Word, top.toNat - 48 ≤ y.toNat → y.toNat < top.toNat →
      (vecHdr (((M.setMem (R .x15) (M.getMem (regs .x11))).setMem (R .x15 + 8#64) (M.getMem (regs .x11 + 8#64))).setMem
        (R .x15 + 16#64) (M.getMem (regs .x11 + 16#64))) (regs .x10) (regs .x12) Qb).getMem y =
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
      (vecHdr (((M.setMem (R .x15) (M.getMem (regs .x11))).setMem (R .x15 + 8#64) (M.getMem (regs .x11 + 8#64))).setMem
        (R .x15 + 16#64) (M.getMem (regs .x11 + 16#64))) (regs .x10) (regs .x12) Qb) := fun y hy => by
    rw [hMfk y fun h => hy (HeapW.out ⟨h.1, h.2⟩),
      hM2k y fun h => hy (heapW_of_blk hA.1 (by omega) (by omega)), hFr y fun h => hy (hsub y h)]
  have hkb : ∀ y : Word, q ≤ y.toNat → y.toNat < q + 24 * (regs .x12).toNat → Auto.KeepA env g' y :=
    fun y h1 h2 => Auto.keepA_live hA.1 (by omega) (List.mem_cons_self ..) (by simp only [Hole.Mem, Hole.stop]; omega)
  have hks : ∀ y : Word, (regs .x10).toNat ≤ y.toNat → y.toNat < (regs .x10).toNat + 24 → Auto.KeepA env g' y :=
    fun y h1 h2 => keepA_of_unw hA.1 (fun b hb => List.mem_cons_of_mem _ hb) (hunw' y h1 h2)
  have h10_8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_lt (by omega)
  have h10_16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_lt (by omega)
  have hP : allocP (GenF.Layouts.OptionE.byteSize * (regs .x12).toNat) = alignSize (24 * (regs .x12).toNat) := by
    unfold allocP
    split
    · rename_i h; simp only [GenF.Layouts.OptionE.byteSize] at h; omega
    · rfl
  have hPost : HeapPost env.alloc live [] τ (allocP (GenF.Layouts.OptionE.byteSize * (regs .x12).toNat))
      (fun live' => ∃ bufs, live'.Perm (bufs ++ live) ∧ (∀ b ∈ bufs, b ∉ live) ∧
        OptEVecAtH (vecHdr (((M.setMem (R .x15) (M.getMem (regs .x11))).setMem (R .x15 + 8#64)
          (M.getMem (regs .x11 + 8#64))).setMem (R .x15 + 16#64) (M.getMem (regs .x11 + 16#64))) (regs .x10)
          (regs .x12) Qb) (regs .x10) (List.replicate (regs .x12).toNat o) bufs)
      (vecHdr (((M.setMem (R .x15) (M.getMem (regs .x11))).setMem (R .x15 + 8#64) (M.getMem (regs .x11 + 8#64))).setMem
        (R .x15 + 16#64) (M.getMem (regs .x11 + 16#64))) (regs .x10) (regs .x12) Qb) := by
    have hAf : AllocAt env.alloc (vecHdr (((M.setMem (R .x15) (M.getMem (regs .x11))).setMem (R .x15 + 8#64)
        (M.getMem (regs .x11 + 8#64))).setMem (R .x15 + 16#64) (M.getMem (regs .x11 + 16#64))) (regs .x10)
        (regs .x12) Qb) g' (⟨q, alignSize (24 * (regs .x12).toNat)⟩ :: live) := by
      unfold vecHdr
      refine Auto.allocAt_setMem (Auto.allocAt_setMem (Auto.allocAt_setMem (Auto.allocAt_setMem
        (Auto.allocAt_setMem (Auto.allocAt_setMem hA ?_) ?_) ?_) (hks _ le_rfl (by omega)) )
          (hks _ (by omega) (by omega))) (hks _ (by omega) (by omega))
      · exact hkb _ (by omega) (by omega)
      · exact hkb _ (by omega) (by omega)
      · exact hkb _ (by omega) (by omega)
    refine ⟨g', _, hAf, by rw [hP]; exact (ghost_alloc_fresh (own := []) hgk hτ ⟨1, rfl⟩ hg).2.1,
      [⟨q, alignSize (24 * (regs .x12).toNat)⟩], List.Perm.refl _, by simpa using hfresh, ?_⟩
    refine optVecAt_vecHdr (by omega) (by omega) (.inr ⟨by omega, _, rfl, hq.symm, rfl⟩) ?_ fun k hk => ?_
    · rcases apart_of_unw hunw' (by decide) (by omega) (n := 24 * (regs .x12).toNat)
        (fun y h1 h2 => heapW_of_blk hA.1 (by omega) (by omega)) with h | h | h <;> omega
    · rcases Nat.lt_or_ge k ((regs .x12).toNat - 1) with hk' | hk'
      · have hw : (Qb + BitVec.ofNat 64 (24 * k)).toNat = q + 24 * k := by rw [toNat_add_lt (by omega), hq]
        exact optEAt_keep (by omega) (fun y h1 h2 => hM2k y (by omega)) (hel k hk' _ hw)
      · have : Qb + BitVec.ofNat 64 (24 * k) = R .x15 :=
          BitVec.eq_of_toNat_eq (by rw [toNat_add_lt (by omega), hq, r15]; omega)
        rw [this]; exact optEAt_copy heM
  rv_introT hR
  rv_symTH hp with [hL]
  · omega
  · omega
  · omega
  · rw [Tactic.rf_get_x1]; exact (mem0_read (by omega)).1
  · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [Tactic.rf_get_x8]; exact (mem0_read (by omega)).2.1
    · rw [Tactic.rf_get_x9]; exact (mem0_read (by omega)).2.2.1
    · rw [Tactic.rf_get_x18]; exact (mem0_read (by omega)).2.2.2.1
    · rw [Tactic.rf_get_x19]; exact (mem0_read (by omega)).2.2.2.2.1
    · rw [Tactic.rf_get_x20]; exact (mem0_read (by omega)).2.2.2.2.2
  · exact hFrame
  · exact hPost

end Rv64mc.ProofF.Runtime.FromElemOpt
