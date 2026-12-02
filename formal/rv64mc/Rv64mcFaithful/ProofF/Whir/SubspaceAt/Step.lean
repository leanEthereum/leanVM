/-
  Rv64mcFaithful.ProofF.Whir.SubspaceAt.Step

  **One iteration of `Subspace::at`'s loop on the heap and the frame**: from the head's memory `M`, the first
  `clmul` (writing its stack only, `M1`), the element's store into the buffer `b` (in use since the allocation) and
  the length's store at `sp + 0x50`, then the second `clmul` (`M2`): the allocator, `HeapW`, the static data and the
  code map are kept, the words from `sp` up are `M`'s with the new length, and the buffer's words are `M`'s with
  the new element.

  ## Main results

  * `iter_heap`
-/

import Rv64mcFaithful.ProofF.Whir.SubspaceAt.Mk

namespace Rv64mc.ProofF.Whir.SubspaceAt

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared

/-- **The heap and the frame across one iteration.** -/
theorem iter_heap {env : EnvH} {live : List Hole} {regs : Reg → Word} {m M M1 M2 : MachineState} {g : LHeap}
    {b : Hole} {e v w : Word} (hA : AllocAt env.alloc M g (b :: live))
    (hF : FrameW (HeapW env live [] (SretOut GenF.Layouts.Vec.byteSize) regs m) m M) (hcode : M.code = m.code)
    (hlim : env.stackLimit.toNat + 0xc0 ≤ (regs .x2).toNat) (he : b.addr ≤ e.toNat ∧ e.toNat < b.stop)
    (f1 : ∀ a, ¬ StackW env (regs .x2 + 0xffffffffffffff40#64) (fun _ => False) a → M1.getMem a = M.getMem a)
    (k1 : ∀ a, regs .x2 + 0xffffffffffffff40#64 ≤ a → M1.getMem a = M.getMem a) (c1 : M1.code = M.code)
    (f2 : ∀ a, ¬ StackW env (regs .x2 + 0xffffffffffffff40#64) (fun _ => False) a →
      M2.getMem a = ((M1.setMem e v).setMem (regs .x2 + 0xffffffffffffff90#64) w).getMem a)
    (k2 : ∀ a, regs .x2 + 0xffffffffffffff40#64 ≤ a →
      M2.getMem a = ((M1.setMem e v).setMem (regs .x2 + 0xffffffffffffff90#64) w).getMem a)
    (c2 : M2.code = ((M1.setMem e v).setMem (regs .x2 + 0xffffffffffffff90#64) w).code) :
    AllocAt env.alloc M2 g (b :: live) ∧
      FrameW (HeapW env live [] (SretOut GenF.Layouts.Vec.byteSize) regs m) m M2 ∧ M2.code = m.code ∧
      (∀ a, regs .x2 + 0xffffffffffffff40#64 ≤ a →
        M2.getMem a = (M.setMem (regs .x2 + 0xffffffffffffff90#64) w).getMem a) ∧
      M2.getMem e = v ∧ (∀ x : Word, x.toNat < env.stackLimit.toNat → x ≠ e → M2.getMem x = M.getMem x) := by
  have hl := env.layout
  have hss := env.stat_le_stack
  have hok := env.alloc_ok.2.2.2.1
  have hsh := env.alloc_ok.2.2.1
  have hsp : (regs .x2 + 0xffffffffffffff40#64).toNat = (regs .x2).toNat - 0xc0 := subK rfl (by omega)
  have h90 : (regs .x2 + 0xffffffffffffff90#64).toNat = (regs .x2).toNat - 0x70 := subK rfl (by omega)
  obtain ⟨hb1, hb2⟩ := live_in_heap hA (List.mem_cons_self ..)
  simp only [Hole.stop] at he hb2
  have heS : e.toNat < env.stackLimit.toNat := by omega
  have hdisj : ∀ c ∈ live, Disj b c := fun c hc =>
    (List.pairwise_cons.1 (List.pairwise_append.1 hA.1.2.2.1.disj).2.1).1 c hc
  -- the four steps' frames
  have F1 : FrameW (fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (regs .x2).toNat) M M1 := fun a ha =>
    f1 a fun h => h.elim (fun hh => ha ⟨hh.1, by omega⟩) fun h => h
  have F2 : FrameW (fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (regs .x2).toNat)
      ((M1.setMem e v).setMem (regs .x2 + 0xffffffffffffff90#64) w) M2 := fun a ha =>
    f2 a fun h => h.elim (fun hh => ha ⟨hh.1, by omega⟩) fun h => h
  have FS : FrameW (fun a => a = e) M1 (M1.setMem e v) := (FrameW.refl _ _).setMem rfl
  have FW : FrameW (fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (regs .x2).toNat) (M1.setMem e v)
      ((M1.setMem e v).setMem (regs .x2 + 0xffffffffffffff90#64) w) :=
    (FrameW.refl _ _).setMem ⟨by omega, by omega⟩
  have A1 := allocAt_stack (top := regs .x2) hA F1
  have A2 : AllocAt env.alloc (M1.setMem e v) g (b :: live) := allocAt_keep' A1 FS fun a ha => by
    subst ha
    refine ⟨by omega, fun h hh hm => (Canon.hole_live hA.1.2.2.1 hh (List.mem_cons_self ..)).not_mem hm ?_⟩
    simp only [Hole.Mem, Hole.stop]; omega
  have A3 := allocAt_stack (top := regs .x2) (allocAt_stack (top := regs .x2) A2 FW) F2
  refine ⟨A3, ?_, by rw [c2]; simp [c1, hcode], fun a ha => ?_, ?_, fun x hx hne => ?_⟩
  · have F3 : FrameW (fun a => (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (regs .x2).toNat) ∨ a = e) M M2 :=
      (F1.mono fun _ h => .inl h).trans ((FS.mono fun _ h => .inr h).trans
        ((FW.trans F2 fun _ h => h).mono fun _ h => .inl h) fun _ h => h) fun _ h => h
    refine hF.trans F3 fun a h => ?_
    rcases h with h | h
    · exact HeapW.stack h.1 h.2
    · subst h
      exact free_heapW hdisj (b := b) ⟨he.1, by simp only [Hole.stop]; omega⟩ (by omega) (by omega)
  · rw [k2 a ha]
    rw [BitVec.le_def, hsp] at ha
    by_cases hx : a = regs .x2 + 0xffffffffffffff90#64
    · subst hx; simp
    · rw [MachineState.getMem_setMem_ne hx, MachineState.getMem_setMem_ne hx,
        MachineState.getMem_setMem_ne (fun h => by subst h; omega), k1 a (by rw [BitVec.le_def, hsp]; exact ha)]
  · rw [f2 e fun h => h.elim (fun hh => by omega) fun h => h,
      MachineState.getMem_setMem_ne (fun h => by rw [h] at heS; omega)]
    simp
  · rw [f2 x fun h => h.elim (fun hh => by omega) fun h => h,
      MachineState.getMem_setMem_ne (fun h => by rw [h] at hx; omega), MachineState.getMem_setMem_ne hne,
      f1 x fun h => h.elim (fun hh => by omega) fun h => h]

/-- **The frame's words with a new length**, from the head's. -/
theorem mem_next {M Y : MachineState} {sp x w0 w : Word}
    (h : ∀ a, sp ≤ a → M.getMem a = (Y.setMem x w0).getMem a) (a : Word) (ha : sp ≤ a) :
    (M.setMem x w).getMem a = (Y.setMem x w).getMem a := by
  by_cases hx : a = x
  · subst hx; simp
  · rw [MachineState.getMem_setMem_ne hx, MachineState.getMem_setMem_ne hx, h a ha,
      MachineState.getMem_setMem_ne hx]

/-- **The spills keep the saves.** -/
theorem spills_saved {m X : MachineState} {top : Word} {regs : Reg → Word} {c : Nat} {ip rp : Word}
    (hlim : 0xc0 ≤ top.toNat) (h : SavedH m top regs X) : SavedH m top regs (spills X top c ip rp) := by
  intro a ha
  have e : ∀ k, 0x68 < k → k ≤ 0xc0 → ∀ d : Word, d.toNat + k = 2 ^ 64 → a ≠ top + d :=
    fun k h1 h2 d hd he => by
    subst he
    have := BitVec.le_def.1 ha
    rw [subK hd (by omega), subK (k := 0x68) rfl (by omega)] at this
    omega
  unfold spills
  rw [MachineState.getMem_setMem_ne (e 0xb8 (by omega) (by omega) _ rfl),
    MachineState.getMem_setMem_ne (e 0xb0 (by omega) (by omega) _ rfl),
    MachineState.getMem_setMem_ne (e 0xa8 (by omega) (by omega) _ rfl),
    MachineState.getMem_setMem_ne (e 0xa0 (by omega) (by omega) _ rfl),
    MachineState.getMem_setMem_ne (e 0x98 (by omega) (by omega) _ rfl),
    MachineState.getMem_setMem_ne (e 0x90 (by omega) (by omega) _ rfl),
    MachineState.getMem_setMem_ne (e 0x88 (by omega) (by omega) _ rfl)]
  exact h a ha

/-- **The spills keep the words at and above `sp + 0x40`.** -/
theorem spills_hi {X : MachineState} {top : Word} {c : Nat} {ip rp : Word} (hlim : 0xc0 ≤ top.toNat) {a : Word}
    (ha : (top + 0xffffffffffffff80#64).toNat ≤ a.toNat ∨ a = top + 0xffffffffffffff40#64) :
    (spills X top c ip rp).getMem a = X.getMem a := by
  have e : ∀ k, 0x88 ≤ k → k ≤ 0xb8 → ∀ d : Word, d.toNat + k = 2 ^ 64 → a ≠ top + d :=
    fun k h1 h2 d hd he => by
    subst he
    rw [subK hd (by omega), subK (k := 0x80) rfl (by omega)] at ha
    rcases ha with ha | ha
    · omega
    · have := congrArg BitVec.toNat ha
      rw [subK hd (by omega), subK (k := 0xc0) rfl (by omega)] at this
      omega
  unfold spills
  rw [MachineState.getMem_setMem_ne (e 0xb8 (by omega) (by omega) _ rfl),
    MachineState.getMem_setMem_ne (e 0xb0 (by omega) (by omega) _ rfl),
    MachineState.getMem_setMem_ne (e 0xa8 (by omega) (by omega) _ rfl),
    MachineState.getMem_setMem_ne (e 0xa0 (by omega) (by omega) _ rfl),
    MachineState.getMem_setMem_ne (e 0x98 (by omega) (by omega) _ rfl),
    MachineState.getMem_setMem_ne (e 0x90 (by omega) (by omega) _ rfl),
    MachineState.getMem_setMem_ne (e 0x88 (by omega) (by omega) _ rfl)]

/-- **The spills keep the header.** -/
theorem spills_hdr {X : MachineState} {top sret cap ptr : Word} {c : Nat} {ip rp : Word} (hlim : 0xc0 ≤ top.toNat)
    (h : HdrH X top sret cap ptr) : HdrH (spills X top c ip rp) top sret cap ptr := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [spills_hi hlim (.inr rfl)]; exact h1
  · rw [spills_hi hlim (.inl le_rfl)]; exact h2
  · rw [spills_hi hlim (.inl (by rw [subK (k := 0x80) rfl (by omega), subK (k := 0x78) rfl (by omega)]; omega))]
    exact h3

/-- **The return's heap post**: the header's three stores into the result's slot, in the caller's stack, give the
result's `Vec<K>` over the buffer, the live set the exit's. -/
theorem post_exit {env : EnvH} {s : Model.SubspaceRust} {live : List Hole} {τ : Nat} {regs r' : Reg → Word}
    {m M : MachineState} {top : Word} (hw : WindowsH env top m) {ptr : Word} {bufs : List Hole} {g : LHeap}
    (hs1 : env.stackLimit.toNat ≤ (regs .x10).toNat) (hs2 : (regs .x10).toNat + 24 ≤ 0xc0000000)
    (hbuf : BufH ptr (8 * s.roots.length) bufs) (hpb : ptr.toNat + 8 * s.roots.length < 2 ^ 64)
    (hel : ∀ j (h : j < (s.at (BF64.ofBitVec (regs .x12))).length),
      M.getMem (ptr + BitVec.ofNat 64 (8 * j)) = (s.at (BF64.ofBitVec (regs .x12)))[j].toBitVec)
    (hA : AllocAt env.alloc M g (bufs ++ live)) (hPR : PostRel live [] τ (atP s regs m) (bufs ++ live))
    (hfr : ∀ b ∈ bufs, b ∉ live)
    (hbnd : ∀ b ∈ bufs, env.alloc.bottom ≤ b.addr ∧ b.stop ≤ env.alloc.top) :
    HeapPost env.alloc live [] τ (atP s regs m) (AtPost s live [] τ regs m r'
      (((M.setMem (regs .x10) (BitVec.ofNat 64 s.roots.length)).setMem (regs .x10 + 8#64) ptr).setMem
        (regs .x10 + 16#64) (BitVec.ofNat 64 (min s.roots.length s.inverses.length))))
      (((M.setMem (regs .x10) (BitVec.ofNat 64 s.roots.length)).setMem (regs .x10 + 8#64) ptr).setMem
        (regs .x10 + 16#64) (BitVec.ofNat 64 (min s.roots.length s.inverses.length))) := by
  have hl := env.layout
  have hss := env.stat_le_stack
  have hok := env.alloc_ok.2.2.2.1
  have hsh := env.alloc_ok.2.2.1
  have hheap := hw.heapEnd_le
  have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
  have ne8 : regs .x10 ≠ regs .x10 + 8#64 := fun h => by have := congrArg BitVec.toNat h; omega
  have ne16 : regs .x10 ≠ regs .x10 + 16#64 := fun h => by have := congrArg BitVec.toNat h; omega
  have ne816 : regs .x10 + 8#64 ≠ regs .x10 + 16#64 := fun h => by have := congrArg BitVec.toNat h; omega
  have hF : FrameW (fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < 0xc0000000) M
      (((M.setMem (regs .x10) (BitVec.ofNat 64 s.roots.length)).setMem (regs .x10 + 8#64) ptr).setMem
        (regs .x10 + 16#64) (BitVec.ofNat 64 (min s.roots.length s.inverses.length))) :=
    (((FrameW.refl _ _).setMem ⟨hs1, by omega⟩).setMem ⟨by omega, by omega⟩).setMem ⟨by omega, by omega⟩
  have hlen := Rv64mc.Proof.Whir.SubspaceAtW.length_at s.roots s.inverses (BF64.ofBitVec (regs .x12))
  refine ⟨g, bufs ++ live, allocAt_keep hA hF fun a ha => ⟨by omega, by omega⟩, hPR, bufs, ?_,
    List.Perm.refl _, hfr⟩
  refine ⟨s.roots.length, ptr, bufs, List.replicate (min s.roots.length s.inverses.length) [], ?_, ?_, ?_, ?_,
    by omega, by simpa using hpb, hbuf, by simp [Model.SubspaceRust.at, hlen], fun j hj hj' => ⟨?_, by simp⟩,
    by simp⟩
  · simp only [Rv64mc.Layouts.Vec.cap, BitVec.add_zero]
    rw [MachineState.getMem_setMem_ne ne16, MachineState.getMem_setMem_ne ne8]; simp
  · simp only [Rv64mc.Layouts.Vec.ptr]
    rw [MachineState.getMem_setMem_ne ne816]; simp
  · simp [Rv64mc.Layouts.Vec.len, Model.SubspaceRust.at, hlen]
  · simp [Model.SubspaceRust.at, hlen]
  · simp only [List.length_map] at hj
    rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
    · rw [Model.SubspaceRust.at, hlen] at hj; omega
    · obtain ⟨hb1, hb2⟩ := hbnd b (by simp)
      have hj2 : j < s.roots.length := by rw [Model.SubspaceRust.at, hlen] at hj; omega
      have hbs' : 8 * s.roots.length ≤ b.size := by rw [hbs]; exact le_alignSize _
      simp only [Hole.stop] at hb2
      have ep : (ptr + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * j)).toNat = ptr.toNat + 8 * j :=
        toNat_add_ofNat (by simp only [GenF.Layouts.K.byteSize]; omega)
      have hx : ∀ y : Word, env.stackLimit.toNat ≤ y.toNat →
          ptr + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * j) ≠ y :=
        fun y hy h => by rw [h] at ep; omega
      rw [MachineState.getMem_setMem_ne (hx _ (by omega)), MachineState.getMem_setMem_ne (hx _ (by omega)),
        MachineState.getMem_setMem_ne (hx _ hs1), List.getElem_map]
      exact hel j hj

end Rv64mc.ProofF.Whir.SubspaceAt
