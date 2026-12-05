/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BsPartE

  **Part B26 of `verify_bus_balance`, the sumcheck's result kept** (wave B2), labels 2334 to 2340: from `Sk`, the
  point's header stored at `sp + 0xb0`, the push blocks' pointer at `sp + 0x18`, the slot's address at `sp + 0x10`,
  the claim loaded into `x19`, `x18`: to `Sv` at 2341.

  ## Main definitions

  * `skStore`: the four stores
  * `Sv`: the state at label 2341

  ## Main results

  * `Vx.agr_at`: the agreement across stores into the frame's words `wr`
  * `Vx.sv_mk`: `Sv` from `Sk` across the stores
  * `s2b0`: the run
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BsPartD

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- Labels 2334 to 2338's stores: the point's capacity and pointer at `sp + 0xb0`, the push blocks' pointer at
`sp + 0x18`, the slot's address at `sp + 0x10`. -/
abbrev skStore (R0 regs : Reg → Word) (m : MachineState) : MachineState :=
  (((m.setMem (spOf R0 + 0xb0#64) (regs .x12)).setMem (spOf R0 + 0xb8#64) (regs .x11)).setMem (spOf R0 + 0x18#64)
    (regs .x21)).setMem (spOf R0 + 0x10#64) (regs .x25)

/-- **`Sv`, label 2341**: the sumcheck's point at `sp + 0xb0` (`SlotAt`), its claim in `x19`, `x18`, the slot's
address at `sp + 0x10`, the push blocks' pointer at `sp + 0x18` and `the_layout` in `x21`. -/
structure Sv (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (R0 : Reg → Word)
    (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState)
    (bc : Model.BytecodeRust) (bL wb bp bm bk : List Hole) (M : Mid) (tf : Model.TState) (sh : E)
    (ts : Model.TState) (slot : List E) (claim : E) (tc : Model.TState) : Prop where
  fr : Fr env live0 R0 m0 regs m
  k : Clk env l R0 m0 live m bL wb bp bm bk M (m.getMem (spOf R0 + 0x18#64)) (regs .x22)
  hd : PostHd env l R0 regs m M.b (m.getMem (spOf R0 + 0x10#64)) (regs .x21)
  fin : FinAt R0 regs m M.mf M.bf
  share : ShareAt R0 m (M.mi l) (M.bi l) sh
  slot_point : SlotAt R0 live m slot
  sc_claim : (regs .x19, regs .x18) = Model.limbs claim
  point_ptr : regs .x8 = m.getMem (spOf R0 + 0x2e0#64)
  slot_len : regs .x9 = 4#64
  tr : regs .x20 = R0 .x12
  heap : HeapAt env live0 τ0 live m (clOwn bL wb bp bm bk R0 m ++
    eBuf (m.getMem (spOf R0 + 0xb8#64)) (m.getMem (spOf R0 + 0xb0#64)).toNat) (spentTo l bc 11)
  transcript : TranscriptAtH env m (R0 .x12) tc bs
  model : (finRun l).run t = some (M, tf)
  step : Model.TM.nextScalar.run tf = some (sh, ts)
  sc : (Model.TM.sumcheck sh 3 (List.replicate 4 none)).run ts = some ((slot, claim), tc)

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

/-- **The agreement across stores into the frame's words `wr`.** -/
theorem agr_at {lv : List Hole} {M M' : MachineState} {g : Rv64mc.Heap.Llff.LHeap} (hA : AllocAt env.alloc M g lv)
    {W : Word → Prop} {wr : Nat → Prop} (hf : FrameW W M M')
    (hW : ∀ x, W x → ∃ c, c < 0x5d0 ∧ wr c ∧ x = spOf R0 + BitVec.ofNat 64 c) : Agr R0 lv wr M M' := by
  have hs := V.sp_toNat
  have ht := V.win.top_le
  have hlim := V.lim
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  refine ⟨fun c' hc' hw' => hf _ fun hx => ?_, fun b hb y h1 h2 => hf _ fun hx => ?_⟩
  · obtain ⟨c, hc, hwc, e⟩ := hW _ hx
    have := congrArg BitVec.toNat e
    rw [frame_ofNat hs ht hc', frame_ofNat hs ht hc] at this
    exact hw' ((show c' = c by omega) ▸ hwc)
  · obtain ⟨c, hc, -, rfl⟩ := hW _ hx
    obtain ⟨c1, c2, -⟩ := allocAt_block hA hb
    simp only [Hole.stop] at h2
    rw [frame_ofNat hs ht hc] at h1 h2
    omega

set_option maxRecDepth 8000 in
/-- **`Sv` from `Sk`** across labels 2334 to 2340: the four stores (`skStore`), `x21` set to `the_layout`, the
claim loaded. -/
theorem sv_mk {bL wb bp bm bk : List Hole} {M : Mid} {tf ts tc : Model.TState} {sh claim : E} {slot : List E}
    (h : Sk env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk M tf sh ts slot claim tc) {regs' : Reg → Word}
    (r2 : regs' .x2 = spOf R0) (r8 : regs' .x8 = regs .x8) (r9 : regs' .x9 = regs .x9)
    (r20 : regs' .x20 = regs .x20) (r21 : regs' .x21 = regs .x27) (r22 : regs' .x22 = regs .x22)
    (r23 : regs' .x23 = regs .x23) (r26 : regs' .x26 = regs .x26)
    (r19 : regs' .x19 = m.getMem (spOf R0 + 0x3d8#64)) (r18 : regs' .x18 = m.getMem (spOf R0 + 0x3e0#64)) :
    Sv env l t bs live0 R0 m0 τ0 live regs' (skStore R0 regs m) bc bL wb bp bm bk M tf sh ts slot claim tc := by
  have hs := V.sp_toNat
  have ht := V.win.top_le
  have hlim := V.lim
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := h.heap.budget
  have hl0 : ∀ b ∈ live0, b ∈ live := fun b hb => h.heap.perm.symm.subset (List.mem_append_right _ hb)
  have hown : ∀ b ∈ clOwn bL wb bp bm bk R0 m ++ eBuf (regs .x11) 4, b ∈ live :=
    fun b hb => h.heap.perm.symm.subset (List.mem_append_left _ hb)
  let W : Word → Prop := fun x => x = spOf R0 + BitVec.ofNat 64 0xb0 ∨ x = spOf R0 + BitVec.ofNat 64 0xb8 ∨
    x = spOf R0 + BitVec.ofNat 64 0x18 ∨ x = spOf R0 + BitVec.ofNat 64 0x10
  have hf : FrameW W m (skStore R0 regs m) :=
    FrameW.setMem (FrameW.setMem (FrameW.setMem (FrameW.setMem (FrameW.refl _ _) (.inl rfl)) (.inr (.inl rfl)))
      (.inr (.inr (.inl rfl)))) (.inr (.inr (.inr rfl)))
  have hWc : ∀ x, W x → ∃ c, c < 0x5d0 ∧ ClW c ∧ x = spOf R0 + BitVec.ofNat 64 c := by
    rintro x (rfl | rfl | rfl | rfl)
    · exact ⟨0xb0, by decide, by unfold ClW; decide, rfl⟩
    · exact ⟨0xb8, by decide, by unfold ClW; decide, rfl⟩
    · exact ⟨0x18, by decide, by unfold ClW; decide, rfl⟩
    · exact ⟨0x10, by decide, by unfold ClW; decide, rfl⟩
  have hWr : ∀ x, W x → (spOf R0).toNat ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0xc0 := by
    rintro x (rfl | rfl | rfl | rfl) <;> rw [frame_ofNat hs ht (by decide)] <;> omega
  have kf : ∀ c, c < 0x5d0 → c ≠ 0xb0 → c ≠ 0xb8 → c ≠ 0x18 → c ≠ 0x10 →
      (skStore R0 regs m).getMem (spOf R0 + BitVec.ofNat 64 c) = m.getMem (spOf R0 + BitVec.ofNat 64 c) :=
    fun c hc n1 n2 n3 n4 => hf _ fun hx => by
      rcases hx with e | e | e | e <;>
      · have := congrArg BitVec.toNat e
        rw [frame_ofNat hs ht hc, frame_ofNat hs ht (by decide)] at this
        omega
  have hag : Agr R0 (clOwn bL wb bp bm bk R0 m ++ eBuf (regs .x11) 4) ClW m (skStore R0 regs m) :=
    (V.agr_at hA hf hWc).mono (fun _ h => h) hown
  obtain ⟨K1, ecl⟩ := V.clk_move h.k hA (hag.mono (fun _ h => h) fun b hb => List.mem_append_left _ hb)
    fun b hb => hown b (List.mem_append_left _ hb)
  have H1 := V.heap_far h.heap hf fun x hx => .inl (by have := hWr x hx; omega)
  have nf : ∀ a b : Nat, a < 0x5d0 → b < 0x5d0 → a ≠ b →
      spOf R0 + BitVec.ofNat 64 a ≠ spOf R0 + BitVec.ofNat 64 b :=
    fun a b ha hb hab => Tactic.ne_of_toNat (by rw [frame_ofNat hs ht ha, frame_ofNat hs ht hb]; omega)
  have m10 : (skStore R0 regs m).getMem (spOf R0 + 0x10#64) = regs .x25 := MachineState.getMem_setMem_eq
  have m18 : (skStore R0 regs m).getMem (spOf R0 + 0x18#64) = regs .x21 := by
    simp only [skStore]
    rw [MachineState.getMem_setMem_ne (nf 0x18 0x10 (by decide) (by decide) (by decide)), MachineState.getMem_setMem_eq]
  have mb8 : (skStore R0 regs m).getMem (spOf R0 + 0xb8#64) = regs .x11 := by
    simp only [skStore]
    rw [MachineState.getMem_setMem_ne (nf 0xb8 0x10 (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_ne (nf 0xb8 0x18 (by decide) (by decide) (by decide)), MachineState.getMem_setMem_eq]
  have mb0 : (skStore R0 regs m).getMem (spOf R0 + 0xb0#64) = regs .x12 := by
    simp only [skStore]
    rw [MachineState.getMem_setMem_ne (nf 0xb0 0x10 (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_ne (nf 0xb0 0x18 (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_ne (nf 0xb0 0xb8 (by decide) (by decide) (by decide)), MachineState.getMem_setMem_eq]
  have hl4 : slot.length = 4 := by simpa using TableSumcheck.sumcheck_length h.sc
  rw [← m18, ← r22] at K1
  refine ⟨V.fr_keep h.fr hf (fun x hx => .inr (.inl (by have := hWr x hx; omega))) hl0 (Nat.le_refl _) r2, K1,
    ⟨K1.ta, m10.trans h.res, r21.trans h.la, ⟨r26.trans h.alloc, K1.alloc8⟩, K1.lm, K1.lb, K1.beta⟩,
    ⟨Prod.ext (r23.trans h.mf) K1.mf, K1.bf⟩, ShareAt.mk ?_ ?_ ?_,
    ⟨mb0.trans h.slot_cap, by rw [mb8]; exact h.sc_slot.1, by
      rw [mb8]
      exact bufLive_esAt hA h.sc_slot.1 (by omega) h.sc_slot.2 (hag.blk fun b hb => List.mem_append_right _ hb)⟩,
    ?_, r8.trans (h.point_ptr.trans (kf 0x2e0 (by decide) (by decide) (by decide) (by decide) (by decide)).symm),
    r9.trans h.slot_len, r20.trans h.tr, by rw [mb8, mb0, h.slot_cap, ecl]; exact H1,
    V.tr_keep h.transcript h.fr.proof hA hf (fun x hx => .inr (by have := hWr x hx; omega)) hl0 (Nat.le_refl _),
    h.model, h.step, h.sc⟩
  · rw [show (0x320#64 : Word) = BitVec.ofNat 64 0x320 from rfl,
      show (0x328#64 : Word) = BitVec.ofNat 64 0x328 from rfl,
      kf 0x320 (by decide) (by decide) (by decide) (by decide) (by decide),
      kf 0x328 (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h.share.mi
  · rw [show (0x330#64 : Word) = BitVec.ofNat 64 0x330 from rfl,
      show (0x338#64 : Word) = BitVec.ofNat 64 0x338 from rfl,
      kf 0x330 (by decide) (by decide) (by decide) (by decide) (by decide),
      kf 0x338 (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h.share.bi
  · rw [show (0x340#64 : Word) = BitVec.ofNat 64 0x340 from rfl,
      show (0x348#64 : Word) = BitVec.ofNat 64 0x348 from rfl,
      kf 0x340 (by decide) (by decide) (by decide) (by decide) (by decide),
      kf 0x348 (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h.share.share
  · rw [r19, r18]
    exact h.sc_claim

end Vx

set_option linter.unusedTactic false in
set_option maxRecDepth 8000 in
/-- **Labels 2334 to 2340**: the four stores, `x21` set to `the_layout`, the claim loaded; from `Sk` to `Sv` at
2341. -/
theorem s2b0 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    {bL wb bp bm bk : List Hole} {M : Mid} {tf ts tc : Model.TState} {sh claim : E} {slot : List E}
    (h : Sk env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk M tf sh ts slot claim tc)
    (hk : ∀ regs' m', Sv env l t bs live0 R0 m0 τ0 live regs' m' bc bL wb bp bm bk M tf sh ts slot claim tc →
      Run p i Q ret top rest m0 4682 regs' m') :
    Run p i Q ret top rest m0 4668 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hnd : 0x5d0 + 0 ≤ need := V.need
  obtain ⟨gb0, ab0⟩ := hdr_win V (c := 0xb0) hnd hw (by decide) (by decide)
  obtain ⟨gb8, ab8⟩ := hdr_win V (c := 0xb8) hnd hw (by decide) (by decide)
  obtain ⟨g18, a18⟩ := hdr_win V (c := 0x18) hnd hw (by decide) (by decide)
  obtain ⟨g10, a10⟩ := hdr_win V (c := 0x10) hnd hw (by decide) (by decide)
  obtain ⟨gd8, ad8⟩ := hdr_win V (c := 0x3d8) hnd hw (by decide) (by decide)
  obtain ⟨ge0, ae0⟩ := hdr_win V (c := 0x3e0) hnd hw (by decide) (by decide)
  simp only [V.sp_eq, BitVec.add_assoc, BitVec.reduceAdd] at gb0 ab0 gb8 ab8 g18 a18
  simp only [V.sp_eq, BitVec.add_assoc, BitVec.reduceAdd] at g10 a10 gd8 ad8 ge0 ae0
  have hR : regs .x2 = top + 18446744073709550128#64 := h.fr.sp.trans V.sp_eq
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [4682] with [hL] using []
  all_goals subst hP
  all_goals try first
    | with_reducible exact gb0 | with_reducible exact ab0 | with_reducible exact gb8 | with_reducible exact ab8
    | with_reducible exact g18 | with_reducible exact a18 | with_reducible exact g10 | with_reducible exact a10
    | with_reducible exact gd8 | with_reducible exact ad8 | with_reducible exact ge0 | with_reducible exact ae0
    | with_reducible exact hw.noCodeAt gb0 (by decide)
    | with_reducible exact (hw.after (by simp only [MachineState.code_setMem])).noCodeAt gb8 (by decide)
    | with_reducible exact (hw.after (by simp only [MachineState.code_setMem])).noCodeAt g18 (by decide)
    | with_reducible exact (hw.after (by simp only [MachineState.code_setMem])).noCodeAt g10 (by decide)
  have eb0 : top + 18446744073709550304#64 = spOf R0 + 0xb0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have eb8 : top + 18446744073709550312#64 = spOf R0 + 0xb8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e18 : top + 18446744073709550152#64 = spOf R0 + 0x18#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e10 : top + 18446744073709550144#64 = spOf R0 + 0x10#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have ed8 : top + 18446744073709551112#64 = spOf R0 + 0x3d8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have ee0 : top + 18446744073709551120#64 = spOf R0 + 0x3e0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  simp only [eb0, eb8, e18, e10, ed8, ee0]
  exact hk _ _ (V.sv_mk h ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..)
    (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..)
    (Tactic.rf_get_x26 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x18 ..))
    (by simp only [MachineState.code_setMem]; exact hcd)

end Rv64mc.ProofF.Bus.VerifyBusBalance

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Vx.sv_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.Vx.sv_mk

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.s2b0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.s2b0
