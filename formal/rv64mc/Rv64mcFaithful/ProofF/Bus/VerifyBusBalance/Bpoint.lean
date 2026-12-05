/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.Bpoint

  **Part B27 of `verify_bus_balance`, its tail** (wave B2), labels 2403 to 2414: from `Bs`, `bytecode_point =
  [bytecode_low, slot_point].concat()` (`ConcatSliceEC`), to `Bp` at 2415.

  ## Main results

  * `b27`: the run
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BpKeep

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- **Labels 2403 to 2414**: from `Bs`, `bytecode_point`'s concatenation; to `Bp` at 2415. -/
theorem b27 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nC : Nat}
    (hC : ConcatSliceEC env p L.sliceRefSliceE_AsConcatE_Concat.idx nC) (hnC : 0x5d0 + nC ≤ need)
    {bL wb bp bm bk : List Hole} {B : Bcv} {tb : Model.TState}
    (h : Bs env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk B tb)
    (hk : ∀ live' regs' m' bb, Bp env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb B tb →
      Run p i Q ret top rest m0 4830 regs' m') :
    Run p i Q ret top rest m0 4806 regs m := by
  intro hcd
  have hw : WindowsH env top m := V.win.after hcd
  have hp := V.hp
  have hL := V.hL
  have hs := V.sp_toNat
  have hlim := V.lim
  have h16 := V.al
  have hwt := V.win.top_le
  have hag := V.win.alloc_ge
  have hge := V.win.heap_ge
  have hle := V.win.heapEnd_le
  have hst := env.stat_le_stack
  have hlay := env.layout
  obtain ⟨-, hsl, hpl, hd64⟩ := bv_lens h.model
  have hlb : l.logBytecode ≤ busDepth l := V.pre.2.2.2.2.2.2.2.1
  have hbc := h.pt_bc
  have hl0 : ∀ b ∈ live0, b ∈ live := fun b hb => h.heap.perm.symm.subset (List.mem_append_right _ hb)
  have hown : ∀ b ∈ clOwn bL wb bp bm bk R0 m ++
      eBuf (m.getMem (spOf R0 + 0xb8#64)) (m.getMem (spOf R0 + 0xb0#64)).toNat, b ∈ live :=
    fun b hb => h.heap.perm.symm.subset (List.mem_append_left _ hb)
  obtain ⟨hA, -⟩ : (∃ g, AllocAt env.alloc m g live) ∧ True := by
    obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := h.heap.budget; exact ⟨⟨g, hA⟩, trivial⟩
  obtain ⟨g, hA⟩ := hA
  have e3c0 : top + 18446744073709551088#64 = spOf R0 + 0x3c0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e3c8 : top + 18446744073709551096#64 = spOf R0 + 0x3c8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e3d0 : top + 18446744073709551104#64 = spOf R0 + 0x3d0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e3d8 : top + 18446744073709551112#64 = spOf R0 + 0x3d8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e128 : top + 18446744073709550424#64 = spOf R0 + 0x128#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have eb8 : top + 18446744073709550312#64 = spOf R0 + 0xb8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e350 : top + 18446744073709550976#64 = spOf R0 + 0x350#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have f3c0 := V.frame_toNat (R0 := R0) (c := 0x3c0) (by decide)
  have f3c8 := V.frame_toNat (R0 := R0) (c := 0x3c8) (by decide)
  have f3d0 := V.frame_toNat (R0 := R0) (c := 0x3d0) (by decide)
  have f3d8 := V.frame_toNat (R0 := R0) (c := 0x3d8) (by decide)
  have f128 := V.frame_toNat (R0 := R0) (c := 0x128) (by decide)
  have fb8 := V.frame_toNat (R0 := R0) (c := 0xb8) (by decide)
  have f350 := V.frame_toNat (R0 := R0) (c := 0x350) (by decide)
  have hspc : (top + 18446744073709550128#64).toNat = (spOf R0).toNat := by rw [V.sp_eq]
  -- the slices: `bytecode_low` (the point's first `log_bytecode`) and the slot's point
  obtain ⟨cap, ptr, -, hptr, -, hle', -, hbp, hE0⟩ := evec_point h.kept.point.1
  have hx8 : regs .x8 = ptr := by
    have e := hptr
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at e
    exact h.point_ptr.trans e
  have hB0 : BufLive live ptr B.mid.pt.length cap := by
    rcases Nat.eq_zero_or_pos cap with h0 | h0
    · exact .inl ⟨h0, by omega⟩
    have hc0 : cap ≠ 0 := by omega
    have hmem : (⟨ptr.toNat, alignSize (16 * cap)⟩ : Hole) ∈ eBuf ptr cap := by simp [eBuf, vBuf, hc0]
    have hin : ∀ b ∈ eBuf ptr cap, b ∈ live := fun b hb => hown b (by unfold clOwn; rw [hbp]; simp [hb])
    exact .inr ⟨hin, hle', (allocAt_block hA (hin _ hmem)).2.2⟩
  have hsp := h.slot_point
  obtain ⟨M1, hM1⟩ : ∃ M1 : MachineState, M1 = (((m.setMem (spOf R0 + 0x3c0#64) (regs .x8)).setMem
      (spOf R0 + 0x3c8#64) (m.getMem (spOf R0 + 0x128#64))).setMem (spOf R0 + 0x3d0#64)
      (m.getMem (spOf R0 + 0xb8#64))).setMem (spOf R0 + 0x3d8#64) (regs .x9) := ⟨_, rfl⟩
  have ne : ∀ a b : Nat, a < 0x5d0 → b < 0x5d0 → a ≠ b →
      spOf R0 + BitVec.ofNat 64 a ≠ spOf R0 + BitVec.ofNat 64 b :=
    fun a b ha hb hab => Tactic.ne_of_toNat (by rw [V.frame_toNat ha, V.frame_toNat hb]; omega)
  obtain ⟨rd0, rd8, rd16, rd24⟩ : M1.getMem (spOf R0 + 0x3c0#64) = regs .x8 ∧
      M1.getMem (spOf R0 + 0x3c8#64) = m.getMem (spOf R0 + 0x128#64) ∧
      M1.getMem (spOf R0 + 0x3d0#64) = m.getMem (spOf R0 + 0xb8#64) ∧ M1.getMem (spOf R0 + 0x3d8#64) = regs .x9 := by
    rw [hM1]
    exact set4 (ne _ _ (by decide) (by decide) (by decide)) (ne _ _ (by decide) (by decide) (by decide))
      (ne _ _ (by decide) (by decide) (by decide)) (ne _ _ (by decide) (by decide) (by decide))
      (ne _ _ (by decide) (by decide) (by decide)) (ne _ _ (by decide) (by decide) (by decide))
  have kM1 : ∀ y : Word, y.toNat < (spOf R0).toNat + 0x3c0 ∨ (spOf R0).toNat + 0x3e0 ≤ y.toNat →
      M1.getMem y = m.getMem y := fun y hy => by
    rw [hM1]
    exact set4_far (Tactic.ne_of_toNat (by rw [f3c0]; omega)) (Tactic.ne_of_toNat (by rw [f3c8]; omega))
      (Tactic.ne_of_toNat (by rw [f3d0]; omega)) (Tactic.ne_of_toNat (by rw [f3d8]; omega))
  have kbuf : ∀ {a : Word} {cap : Nat}, (∀ b ∈ eBuf a cap, b ∈ live) → BKs m M1 (eBuf a cap) :=
    fun hin b hb y h1 h2 => kM1 y (.inl (by
      obtain ⟨-, c2, -⟩ := allocAt_block hA (hin b hb)
      simp only [Hole.stop] at h2
      omega))
  have hE0' : EsAt M1 ptr (B.mid.pt.take l.logBytecode) := by
    refine esAt_take (bufLive_esAt hA hB0 (Nat.le_refl _) hE0 ?_) _
    rcases hB0 with ⟨rfl, -⟩ | ⟨hin, -⟩
    · intro b hb; simp [eBuf, vBuf] at hb
    · exact kbuf hin
  have hE1' : EsAt M1 (m.getMem (spOf R0 + 0xb8#64)) B.slot := by
    refine bufLive_esAt hA hsp.2.1 (by omega) hsp.2.2 ?_
    rcases hsp.2.1 with ⟨h0, -⟩ | ⟨hin, -⟩
    · exact absurd h0 (by decide)
    · exact kbuf hin
  have hlb64 : l.logBytecode < 2 ^ 64 := by omega
  have rd8' : M1.getMem (spOf R0 + 0x3c0#64 + 8#64) = BitVec.ofNat 64 l.logBytecode := by
    rw [BitVec.add_assoc]; exact rd8.trans h.hd.lb
  have rd24' : M1.getMem (spOf R0 + 0x3c0#64 + 24#64) = 4#64 := by
    rw [BitVec.add_assoc]; exact rd24.trans h.slot_len
  have F1 := V.fr_store (c := 0x3d8) (by decide) (regs .x9) (V.fr_store (c := 0x3d0) (by decide)
    (m.getMem (spOf R0 + 0xb8#64)) (V.fr_store (c := 0x3c8) (by decide) (m.getMem (spOf R0 + 0x128#64))
      (V.fr_store (c := 0x3c0) (by decide) (regs .x8) h.fr h.fr.sp) h.fr.sp) h.fr.sp) h.fr.sp
  have H1 := V.heap_store (c := 0x3d8) (by decide) (regs .x9) (V.heap_store (c := 0x3d0) (by decide)
    (m.getMem (spOf R0 + 0xb8#64)) (V.heap_store (c := 0x3c8) (by decide) (m.getMem (spOf R0 + 0x128#64))
      (V.heap_store (c := 0x3c0) (by decide) (regs .x8) h.heap)))
  obtain ⟨τ, ⟨g1, hA1, -, hτg1⟩, hτ1⟩ := H1.budget
  rw [← hM1] at F1 H1 hA1
  subst hM1
  have hR : regs .x2 = top + 18446744073709550128#64 := h.fr.sp.trans V.sp_eq
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [4830] with [hL, hnC] using [hC [B.mid.pt.take l.logBytecode, B.slot] live [] τ]
  all_goals subst hP
  all_goals simp only [e3c0, e3c8, e3d0, e3d8, e128, eb8, e350] at *
  · rw [toNat_neg (k := 1488) rfl (by omega)]; have := V.stk; omega
  · exact V.static F1.frame
  · simp
  · rfl
  · refine .inr ⟨inWindow_iff.2 (.inr ⟨?_, ?_⟩), .inr ?_⟩ <;>
      simp only [f3c0, hspc, BitVec.toNat_ofNat, List.length_cons, List.length_nil, sliceB,
        GenF.Layouts.SliceE.byteSize] <;> omega
  · exact .inr (.inl ⟨.inr (by rw [f3c0]; omega), .inr (by rw [f3c0]; omega)⟩)
  · intro k hk
    have hk2 : k < 2 := hk
    unfold SliceEAt
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · rw [show (BitVec.ofNat 64 (sliceB * 0) : Word) = 0#64 from rfl,
        show (BitVec.ofNat 64 GenF.Layouts.SliceE.ptr : Word) = 0#64 from rfl,
        show (BitVec.ofNat 64 sliceLen : Word) = 8#64 from rfl]
      simp only [BitVec.add_zero, List.getElem_cons_zero]
      rw [rd0.trans hx8, rd8']
      exact slice_buf hA1 hB0 (by simp) hE0' (by rw [List.length_take, Nat.min_eq_left (by omega)]) hge hle
        (by rw [f350]; omega)
    · rw [show (BitVec.ofNat 64 (sliceB * 1) : Word) = 16#64 from rfl,
        show (BitVec.ofNat 64 GenF.Layouts.SliceE.ptr : Word) = 0#64 from rfl,
        show (BitVec.ofNat 64 sliceLen : Word) = 8#64 from rfl]
      simp only [BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd, List.getElem_cons_succ,
        List.getElem_cons_zero]
      rw [rd16, rd24.trans h.slot_len]
      exact slice_buf hA1 hsp.2.1 (by omega) hE1' (by rw [hsl]) hge hle (by rw [f350]; omega)
  · exact .inr (.inl ⟨.inr (by rw [f350]; omega), .inr (by rw [f350]; omega)⟩)
  · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append, List.length_take, eB,
      GenF.Layouts.E.byteSize]
    omega
  · exact ⟨g1, hA1, by simp, hτg1⟩
  · intro fr st r' m' hS hacc
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x11, Tactic.rf_get_x12] at hS
    rw [show (2#64 : Word).toNat = 2 from rfl, concat_bytes hlb64 rd8' rd24'] at hS
    exact V.hstop fr st r' m' ⟨hS.1, .inl (stop_room hS.2 hτ1 (by
      rw [← spentTo_twelve]; exact spentTo_le l bc (by decide)))⟩ hacc
  · obtain ⟨g', lv', hA', hPR, ⟨bufs, hlp, -, hev⟩, hcap⟩ := hret1_16
    rw [show (2#64 : Word).toNat = 2 from rfl, concat_bytes hlb64 rd8' rd24'] at hPR
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hev hcap
    rw [← V.sp_eq] at hret1_14
    have hF : FrameW (BpW env live R0) m m1 := by
      intro a ha
      have hn : ¬ ((spOf R0).toNat + 0x350 ≤ a.toNat ∧ a.toNat < (spOf R0).toNat + 0x3e0) := fun h' => ha (.inr h')
      refine (hret1_14 a fun hw => ?_).trans (kM1 a (by omega))
      rcases heapW_split hw with h' | ⟨h3, h4⟩
      · exact ha (.inl h')
      · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x10, f350, vecB,
          GenF.Layouts.Vec.byteSize] at h3 h4
        omega
    exact hk lv' _ _ bufs (V.bp_mk h hA H1 hA1 hτg1 hτ1 hF hA' hPR hlp hev hcap
      ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x18 ..)
      (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x22 ..)
      (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..)
      (Tactic.rf_get_x27 ..)) (by rw [hret1_17]; simp only [MachineState.code_setMem]; exact hcd)

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.b27' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms b27

end Rv64mc.ProofF.Bus.VerifyBusBalance
