/-
  Rv64mcFaithful.ProofF.Multilinear.StackOffsets.Fin

  **The return** (labels 108 to 120): the `Vec`'s header (`n`, the buffer's pointer, `n`) and the log stored to the
  slot, the saved registers back. The post: the allocator with `bufs` added to the live set (`PostRel` at drift
  `stackOffsetsP n`), `U64VecAtH` of `Model.stackOffsetsRust`'s offsets at the slot owning `bufs` (`FreshBufs`,
  `rust_eq`), its log after the header, and the sizes' slice unchanged.

  ## Main results

  * `fin108`
-/

import Rv64mcFaithful.ProofF.Multilinear.StackOffsets.Cut

namespace Rv64mc.ProofF.Multilinear.StackOffsets

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts (stackOffsetsP StackOffsetsPre StackOffsetsPost)
open Rv64mc.Proof.Multilinear.StackOffsetsW (stF big rust_eq stF_len)
open Rv64mc.GenF.Verifier.Multilinear.StackOffsets (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needM : Nat} {top : Word}
  {m0 : MachineState} {live : List Hole} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}

set_option rv_sym.heap true in
/-- **Labels 108 to the return.** -/
theorem fin108 (F : Fx env p i L needM top m0) {regs : Reg → Word} {τ : Nat} {ns : List Nat}
    (h1 : regs .x1 = ret) (h2r : regs .x2 = top) (hpre : StackOffsetsPre env ns live [] τ regs m0)
    (hk : ∀ r' m', HoldsTH.post env (fun regs m r' m' => HeapPost env.alloc live [] τ (stackOffsetsP ns.length)
      (StackOffsetsPost env ns live [] τ regs m r' m') m')
      (HeapW env live [] (SlotOut (GenF.Layouts.Vec.byteSize + usizeBytes))) ret top regs m0
      r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (bufs : List Hole) (R : Reg → Word) (M : MachineState) (hI : I108 env top live τ regs m0 (wsOf ns) bufs R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 216, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hAr := Ar.of_pre hpre
  obtain ⟨h2, h8, h9, h10, hsv, hkeep, hF, hSt, hcode, hBuf, hZ, ⟨g, hA, hhi⟩, hbufs⟩ := hI
  obtain ⟨s22, s23, s24, s25, s26, s27⟩ := hsv
  have hWM : WindowsH env top M := hW.after hcode
  obtain ⟨-, hslot, hsl, hkept, hdisj⟩ := hpre
  rw [h2r] at hslot
  unfold pro at hkeep
  have hns := ns_wsOf (ns := ns) fun k h => (hsl.2.2.1 k h).1
  have hr := rust_eq (wsOf ns)
  rw [hns] at hr
  have hlw : (wsOf ns).length = ns.length := by simp
  have hsm := hAr.small
  have hlen := hAr.len
  rw [hlw] at hsm hlen hBuf hbufs
  generalize hS0 : regs .x10 = S at h9 hslot hdisj
  simp only [GenF.Layouts.Vec.byteSize, usizeBytes, GenF.Layouts.RawVecInner.ptr] at hslot hdisj
  obtain ⟨hS8, hSw, hloc⟩ := hslot
  have hbin : ∀ b ∈ bufs ++ live, env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top := fun b hb => by
    have := hA.1.2.2.1.mem (List.mem_append_right _ hb)
    rw [hA.1.1, hA.1.2.1] at this
    simp only [Hole.stop] at this
    exact ⟨this.2.2.2.1, this.2.2.2.2⟩
  have hSs : top.toNat ≤ S.toNat ∧ S.toNat + 32 ≤ 0xc0000000 ∨
      env.alloc.bottom ≤ S.toNat ∧ S.toNat + 32 ≤ env.alloc.top := by
    rcases hloc with h | ⟨b, hb, -, hb1, hb2⟩
    · exact .inl h
    · have := hbin b (List.mem_append_right _ hb)
      simp only [Hole.stop] at hb2
      exact .inr ⟨by omega, by omega⟩
  have eS : ∀ c : Word, c.toNat < 32 → (S + c).toNat = S.toNat + c.toNat := fun c hc => by
    rw [BitVec.toNat_add]; omega
  have hX : ∀ a, SlotOut (GenF.Layouts.Vec.byteSize + usizeBytes) regs m0 a →
      top.toNat ≤ a.toNat ∨ ∃ b ∈ live, b.Mem a.toNat := fun a h => by
    unfold SlotOut at h
    rw [hS0] at h
    simp only [GenF.Layouts.Vec.byteSize, usizeBytes, GenF.Layouts.RawVecInner.ptr] at h
    rcases hloc with h' | ⟨b, hb, -, hb1, hb2⟩
    · exact .inl (by omega)
    · exact .inr ⟨b, hb, by simp only [Hole.Mem, Hole.stop] at hb2 ⊢; omega⟩
  have hin : ∀ c : Word, c.toNat < 32 → SlotOut (GenF.Layouts.Vec.byteSize + usizeBytes) regs m0 (S + c) :=
    fun c hc => by
      unfold SlotOut
      rw [hS0, eS c hc]
      simp only [GenF.Layouts.Vec.byteSize, usizeBytes, GenF.Layouts.RawVecInner.ptr]
      omega
  have hO : FrameW (SlotOut (GenF.Layouts.Vec.byteSize + usizeBytes) regs m0) M
      ((((M.setMem S (regs .x12)).setMem (S + 8#64) (R .x18)).setMem (S + 16#64) (regs .x12)).setMem
        (S + 24#64) (BitVec.ofNat 64 (Model.log2CeilRust (stF (wsOf ns) 0).2))) :=
    ((((FrameW.refl _ M).setMem (by simpa using hin 0#64 (by decide))).setMem (hin _ (by decide))).setMem
      (hin _ (by decide))).setMem (hin _ (by decide))
  have hFall : FrameW (HeapW env live [] (SlotOut (GenF.Layouts.Vec.byteSize + usizeBytes)) regs m0) m0
      ((((M.setMem S (regs .x12)).setMem (S + 8#64) (R .x18)).setMem (S + 16#64) (regs .x12)).setMem
        (S + 24#64) (BitVec.ofNat 64 (Model.log2CeilRust (stF (wsOf ns) 0).2))) := by
    refine FrameW.trans (hF.mono fun a h => ?_) hO fun a h => HeapW.out h
    rcases h with h | h | h | h
    exacts [.inl h, h.elim, .inr (.inr (.inl h)), .inr (.inr (.inr h))]
  have hR := And.intro h2 (And.intro h8 (And.intro h9 h10))
  rv_introT hR
  rv_symTH hp
  · exact hFall
  · refine ⟨g, bufs ++ live, allocAt_keep' hA hO fun a h => ?_,
      ⟨fun b hb _ => List.mem_append_right _ hb, fun b hb hbl => ?_⟩, bufs, ⟨by rw [List.diff_nil],
      fun b hb => .inl (hbufs b hb).1⟩, ?_, ?_, ?_⟩
    · rcases hX a h with h' | ⟨b, hb, hm⟩
      · exact ⟨by omega, fun g' hg hm => by have := hole_free hA.1 hg hm; omega⟩
      · have := hbin b (List.mem_append_right _ hb)
        simp only [Hole.Mem, Hole.stop] at hm
        exact ⟨by omega, fun g' hg hm' => (hole_free hA.1 hg hm').2.2 b (List.mem_append_right _ hb)
          (by simp only [Hole.Mem, Hole.stop]; omega)⟩
    · rcases List.mem_append.1 hb with hb | hb
      · exact (hbufs b hb).2.1
      · exact absurd hb hbl
    · -- the offsets' `Vec`
      have hZ' : WordsAt _ (R .x18) (stF (wsOf ns) 0).1 := WordsAt.frame hZ hO fun a h => by
        rw [stF_len, hlw]
        rcases hBuf with ⟨h0, -⟩ | ⟨-, b, rfl, hb1, hb2⟩
        · omega
        · have hb := (hbufs b (List.mem_singleton_self _))
          have h8 := le_alignSize (8 * ns.length)
          simp only [Hole.stop] at hb
          rcases hX a h with h' | ⟨b', hb', hm⟩
          · omega
          · by_contra hc
            have := hA.1.2.2.1.eq_of_mem (List.mem_append_right _ (List.mem_append_left _ (List.mem_singleton_self b)))
              (List.mem_append_right _ (List.mem_append_right _ hb')) (x := a.toNat)
              (by simp only [Hole.Mem, Hole.stop]; omega) hm
            exact hb.1 (this ▸ hb')
      have n08 : S ≠ S + 8#64 := Tactic.ne_of_toNat (by rw [eS _ (by decide)]; simp)
      have n016 : S ≠ S + 16#64 := Tactic.ne_of_toNat (by rw [eS _ (by decide)]; simp)
      have n024 : S ≠ S + 24#64 := Tactic.ne_of_toNat (by rw [eS _ (by decide)]; simp)
      have n816 : S + 8#64 ≠ S + 16#64 := Tactic.ne_of_toNat (by rw [eS _ (by decide), eS _ (by decide)]; simp)
      have n824 : S + 8#64 ≠ S + 24#64 := Tactic.ne_of_toNat (by rw [eS _ (by decide), eS _ (by decide)]; simp)
      have n1624 : S + 16#64 ≠ S + 24#64 := Tactic.ne_of_toNat (by rw [eS _ (by decide), eS _ (by decide)]; simp)
      have hxl : (Model.stackOffsetsRust ns).1.length = ns.length := by rw [hr, stF_len, hlw]
      unfold U64VecAtH PVecAtH VecAtH
      refine ⟨ns.length, R .x18, bufs, List.replicate ns.length [], ?_, ?_, ?_, by omega, by omega, ?_, hBuf,
        by rw [List.length_replicate, hxl], fun k hk _ => ⟨?_, List.getElem_replicate ..⟩, by simp⟩
      · rw [hS0, show S + BitVec.ofNat 64 GenF.Layouts.Vec.cap = S by simp [GenF.Layouts.Vec.cap],
          MachineState.getMem_setMem_ne n024, MachineState.getMem_setMem_ne n016, MachineState.getMem_setMem_ne n08,
          MachineState.getMem_setMem_eq, hlen]
      · rw [hS0, show S + BitVec.ofNat 64 GenF.Layouts.Vec.ptr = S + 8#64 from rfl,
          MachineState.getMem_setMem_ne n824, MachineState.getMem_setMem_ne n816, MachineState.getMem_setMem_eq]
      · rw [hS0, show S + BitVec.ofNat 64 GenF.Layouts.Vec.len = S + 16#64 from rfl,
          MachineState.getMem_setMem_ne n1624, MachineState.getMem_setMem_eq, hlen, hxl]
      · have := hZ'.1; rw [stF_len, hlw] at this; exact this
      · simp only [GenF.Layouts.K.byteSize]
        rw [hZ'.2 k (by rw [stF_len, hlw]; omega)]
        simp only [hr]
    · rw [hS0, MachineState.getMem_setMem_eq, hr]
    · refine ⟨hsl.1, hsl.2.1, fun k hk => ⟨(hsl.2.2.1 k hk).1, ?_⟩, hsl.2.2.2⟩
      have hl := hsl.2.1
      simp only [usizeBytes, GenF.Layouts.RawVecInner.ptr] at hl
      have e := toNat_add_ofNat (a := regs .x11) (k := 8 * k) (by omega)
      rw [hFall _ fun hw => hkept _ (by rw [e]; omega)
        (by rw [e]; simp only [usizeBytes, GenF.Layouts.RawVecInner.ptr]; omega) ?_]
      · exact (hsl.2.2.1 k hk).2
      rcases hw with h | h | h | h
      · exact .inl h
      · exfalso
        unfold SlotOut at h
        rw [hS0, e] at h
        simp only [GenF.Layouts.Vec.byteSize, usizeBytes, GenF.Layouts.RawVecInner.ptr] at h
        rcases hdisj with h0 | h0 | h0
        · simp [h0] at hk
        · omega
        · omega
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))

end Rv64mc.ProofF.Multilinear.StackOffsets
