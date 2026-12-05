/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BsPartC

  **Part B26 of `verify_bus_balance`, before the bytecode sumcheck** (wave B2), labels 2319 and 2320: from `Sh`,
  `bytecode_share` stored at `sp + 0x340`, to `Ss` at 2321; the cut `Sk` after the sumcheck and its inputs, the four
  `None`s in the static data.

  ## Main definitions

  * `Sk`: the state at label 2334, the sumcheck's point (`x11`, capacity and length four) and claim
  * `Ss`: the state at label 2321

  ## Main results

  * `Vx.vbb_nones`: the four `None`s, given where the image's static data holds them
  * `Vx.sh_keep`: `Sh` across writes of the stack and of the frame from `sp + 0x340`
  * `s2a0`: the run
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BsPartN

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl d_c96_2ea9ab91_words)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- **`Sk`, label 2334**: `Sh` with `bytecode_share` at `sp + 0x340`, after the bytecode sumcheck at `tc`: its point
`slot` at `x11` (capacity `x12`, length `x9`, four), its claim at `sp + 0x3d8`; the point's buffer new. -/
structure Sk (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (R0 : Reg → Word)
    (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState)
    (bc : Model.BytecodeRust) (bL wb bp bm bk : List Hole) (M : Mid) (tf : Model.TState) (sh : E)
    (ts : Model.TState) (slot : List E) (claim : E) (tc : Model.TState) : Prop where
  fr : Fr env live0 R0 m0 regs m
  k : Clk env l R0 m0 live m bL wb bp bm bk M (regs .x21) (regs .x22)
  res : regs .x25 = R0 .x10
  la : regs .x27 = R0 .x11
  alloc : regs .x26 = allocW env
  mf : regs .x23 = (Model.limbs M.mf).1
  point_ptr : regs .x8 = m.getMem (spOf R0 + 0x2e0#64)
  tr : regs .x20 = R0 .x12
  share : ShareAt R0 m (M.mi l) (M.bi l) sh
  slot_cap : regs .x12 = 4#64
  sc_slot : BufLive live (regs .x11) 4 4 ∧ EsAt m (regs .x11) slot
  slot_len : regs .x9 = 4#64
  sc_claim : (m.getMem (spOf R0 + 0x3d8#64), m.getMem (spOf R0 + 0x3e0#64)) = Model.limbs claim
  heap : HeapAt env live0 τ0 live m (clOwn bL wb bp bm bk R0 m ++ eBuf (regs .x11) 4) (spentTo l bc 11)
  transcript : TranscriptAtH env m (R0 .x12) tc bs
  model : (finRun l).run t = some (M, tf)
  step : Model.TM.nextScalar.run tf = some (sh, ts)
  sc : (Model.TM.sumcheck sh 3 (List.replicate 4 none)).run ts = some ((slot, claim), tc)

/-- **The eleventh part of `spentTo`** is the bytecode sumcheck's peak. -/
theorem spentTo_eleven (l : Model.LayoutRust) (bc : Model.BytecodeRust) :
    spentTo l bc 11 = spentTo l bc 10 + sumcheckP 3 4 := by
  simp only [spentTo, vbbParts, List.take, List.sum_cons, List.sum_nil]
  omega

/-- **A word of the static data lies in the static range.** -/
theorem data_static {env : EnvH} {M : MachineState} (hS : env.Static M) {q : Word × Word} (hq : q ∈ env.data) :
    env.staticLo.toNat ≤ q.1.toNat ∧ q.1.toNat < env.staticHi.toNat := by
  by_contra h
  have hS' : env.Static (M.setMem q.1 (q.2 + 1#64)) := env.static_frame M _ (fun a h1 h2 =>
    MachineState.getMem_setMem_ne fun e => h (e ▸ ⟨h1, h2⟩)) hS
  have := env.static_data _ hS' q hq
  rw [MachineState.getMem_setMem_eq] at this
  have e := congrArg BitVec.toNat this
  rw [BitVec.toNat_add] at e
  have := q.2.isLt
  simp only [show (1#64 : Word).toNat = 1 from rfl] at e
  omega

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

/-- **The four `None`s** at the link's address, given the image's static data holds `d_c96_2ea9ab91_words` there,
below the stack limit: readable, off the heap, apart from the transcript, aligned, each tag `None`'s. -/
theorem vbb_nones (hD : DataWords env L.d_c96_2ea9ab91.addr d_c96_2ea9ab91_words)
    (hNB : L.d_c96_2ea9ab91.addr.toNat + 96 ≤ env.stackLimit.toNat) {M : MachineState}
    (hS : env.Static M) (hw : WindowsH env top M) (live : List Hole) :
    InputOk env live (top + 18446744073709550128#64) (R0 .x12) L.d_c96_2ea9ab91.addr
        (GenF.Layouts.OptionE.byteSize * (List.replicate 4 (none : Option E)).length) ∧
      ((List.replicate 4 (none : Option E)) = [] ∨ L.d_c96_2ea9ab91.addr.toNat % 8 = 0) ∧
      ∀ k (h : k < (List.replicate 4 (none : Option E)).length),
        OptEAtH M (L.d_c96_2ea9ab91.addr + BitVec.ofNat 64 (GenF.Layouts.OptionE.byteSize * k))
          ((List.replicate 4 (none : Option E))[k].map Model.limbs) := by
  have hw12 : d_c96_2ea9ab91_words = List.replicate 12 0#64 := by decide
  have q0 := hw.data_ok _ (hD 0 (by rw [hw12]; decide))
  simp only [Nat.mul_zero, BitVec.add_zero] at q0
  have i0 := data_static hS (hD 0 (by rw [hw12]; decide))
  simp only [Nat.mul_zero, BitVec.add_zero] at i0
  have i11 := data_static hS (hD 11 (by rw [hw12]; decide))
  rw [toNat_add_ofNat (by have := inWindow_iff.1 q0.1; omega)] at i11
  have q11 := hw.data_ok _ (hD 11 (by rw [hw12]; decide))
  have w0 := inWindow_iff.1 q0.1
  have w11 := inWindow_iff.1 q11.1
  rw [toNat_add_ofNat (by omega)] at w11
  have hlay := env.layout
  have hok := env.alloc_ok
  have hsl := hw.stackLimit_ge
  have hae := V.hae
  have hs := V.sp_toNat
  have hlim := V.lim
  have hwt := hw.top_le
  have e : (top + 18446744073709550128#64).toNat = top.toNat - 1488 := toNat_neg (k := 1488) rfl (by omega)
  have hd := V.pre.2.1.2.1.2.1
  rw [V.x2] at hd
  simp only [List.length_replicate, GenF.Layouts.OptionE.byteSize, Nat.reduceMul]
  refine ⟨⟨.inr ⟨?_, .inl (by omega)⟩, .inr (.inl ⟨.inr (by omega), ?_⟩), .inr ?_⟩, .inr q0.2,
    fun k hk => ?_⟩
  · rw [show L.d_c96_2ea9ab91.addr.toNat / 8 * 8 = L.d_c96_2ea9ab91.addr.toNat by omega,
      show (L.d_c96_2ea9ab91.addr.toNat + 96 + 7) / 8 * 8 - L.d_c96_2ea9ab91.addr.toNat = 96 by omega,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, inWindow_iff]
    omega
  · have h5 := hok.2.2.2.2
    rw [hae] at h5 ⊢
    simp only [AllocEnv.image] at h5 ⊢
    omega
  · simp only [GenF.Layouts.Transcript.byteSize] at hd ⊢
    unfold Apart
    rcases hd with hd | hd | hd <;> omega
  · simp only [List.getElem_replicate, Option.map_none, OptEAtH, GenF.Layouts.OptionE.tagOffset,
      GenF.Layouts.OptionE.None.tag, BitVec.add_zero]
    have e := env.static_data M hS _ (hD (3 * k) (by rw [hw12, List.length_replicate]; omega))
    simp only [hw12, List.getElem_replicate] at e
    rw [show 24 * k = 8 * (3 * k) by ring]
    exact e

/-- **`Sh` across writes** of the stack below `sp` or of the frame from `sp + 0x340` below the saves, at registers
keeping the ones it names. -/
theorem sh_keep {bL wb bp bm bk : List Hole} {M : Mid} {tf ts : Model.TState} {sh : E} {M' : MachineState}
    {W : Word → Prop} {regs' : Reg → Word}
    (h : Sh env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk M tf sh ts) (hf : FrameW W m M')
    (hW : ∀ x, W x → (env.stackLimit.toNat ≤ x.toNat ∧ x.toNat < (spOf R0).toNat) ∨
      ((spOf R0).toNat + 0x340 ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x568))
    (r2 : regs' .x2 = spOf R0) (r8 : regs' .x8 = regs .x8) (r12 : regs' .x12 = regs .x12)
    (r13 : regs' .x13 = regs .x13) (r20 : regs' .x20 = regs .x20) (r21 : regs' .x21 = regs .x21)
    (r22 : regs' .x22 = regs .x22) (r23 : regs' .x23 = regs .x23) (r25 : regs' .x25 = regs .x25)
    (r26 : regs' .x26 = regs .x26) (r27 : regs' .x27 = regs .x27) :
    Sh env l t bs live0 R0 m0 τ0 live regs' M' bc bL wb bp bm bk M tf sh ts := by
  have hs := V.sp_toNat
  have hlim := V.lim
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := h.heap.budget
  have hl0 : ∀ b ∈ live0, b ∈ live := fun b hb => h.heap.perm.symm.subset (List.mem_append_right _ hb)
  obtain ⟨hag, H'⟩ := V.agr_far h.heap hf fun x hx => by
    rcases hW x hx with h1 | ⟨h1, h2⟩
    · exact .inl h1
    · exact .inr (.inl ⟨by omega, by omega⟩)
  obtain ⟨K', ecl⟩ := V.clk_move h.k hA hag fun b hb => h.heap.perm.symm.subset (List.mem_append_left _ hb)
  have kw : ∀ c, c < 0x340 → M'.getMem (spOf R0 + BitVec.ofNat 64 c) = m.getMem (spOf R0 + BitVec.ofNat 64 c) :=
    fun c hc => hf _ fun hw => by
      have e := V.frame_toNat (R0 := R0) (c := c) (by omega)
      rcases hW _ hw with ⟨-, h2⟩ | ⟨h1, -⟩ <;> omega
  have hW' : ∀ x, W x → StepW env live (spOf R0) x ∨
      ((spOf R0).toNat ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x568) := fun x hx => by
    rcases hW x hx with h1 | ⟨h1, h2⟩
    · exact .inl (.inl h1)
    · exact .inr ⟨by omega, h2⟩
  rw [← r21, ← r22] at K'
  refine ⟨V.fr_keep h.fr hf (fun x hx => (hW' x hx).elim .inl fun h' => .inr (.inl h')) hl0 (Nat.le_refl _) r2,
    K', r25.trans h.res, r27.trans h.la, r26.trans h.alloc, r23.trans h.mf,
    r8.trans (h.point_ptr.trans (kw 0x2e0 (by decide)).symm), r20.trans h.tr, ?_, ?_,
    by rw [r12, r13]; exact h.share, by rw [ecl]; exact H',
    V.tr_keep h.transcript h.fr.proof hA hf hW' hl0 (Nat.le_refl _), h.model, h.step⟩
  · rw [show (0x320#64 : Word) = BitVec.ofNat 64 0x320 from rfl,
      show (0x328#64 : Word) = BitVec.ofNat 64 0x328 from rfl,
      kw 0x320 (by decide), kw 0x328 (by decide)]
    exact h.mi
  · rw [show (0x330#64 : Word) = BitVec.ofNat 64 0x330 from rfl,
      show (0x338#64 : Word) = BitVec.ofNat 64 0x338 from rfl,
      kw 0x330 (by decide), kw 0x338 (by decide)]
    exact h.bi

end Vx

/-- **`Ss`, label 2321**: `Sh` with `bytecode_share` stored at `sp + 0x340`. -/
structure Ss (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (R0 : Reg → Word)
    (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState)
    (bc : Model.BytecodeRust) (bL wb bp bm bk : List Hole) (M : Mid) (tf : Model.TState) (sh : E)
    (ts : Model.TState) : Prop where
  h : Sh env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk M tf sh ts
  stored : (m.getMem (spOf R0 + 0x340#64), m.getMem (spOf R0 + 0x348#64)) = Model.limbs sh

set_option linter.unusedTactic false in
/-- **Labels 2319 and 2320**: `bytecode_share` stored at `sp + 0x340`; to `Ss` at 2321. -/
theorem s2a0 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    {bL wb bp bm bk : List Hole} {M : Mid} {tf ts : Model.TState} {sh : E}
    (h : Sh env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk M tf sh ts)
    (hk : ∀ regs' m', Ss env l t bs live0 R0 m0 τ0 live regs' m' bc bL wb bp bm bk M tf sh ts →
      Run p i Q ret top rest m0 4642 regs' m') :
    Run p i Q ret top rest m0 4638 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hs := V.sp_toNat
  have hnd : 0x5d0 + 0 ≤ need := V.need
  obtain ⟨g340, a340⟩ := hdr_win V (c := 0x340) hnd hw (by decide) (by decide)
  obtain ⟨g348, a348⟩ := hdr_win V (c := 0x348) hnd hw (by decide) (by decide)
  simp only [V.sp_eq, BitVec.add_assoc, BitVec.reduceAdd] at g340 a340 g348 a348
  have e340 : top + 18446744073709550960#64 = spOf R0 + 0x340#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e348 : top + 18446744073709550968#64 = spOf R0 + 0x348#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have t340 := V.frame_toNat (R0 := R0) (c := 0x340) (by decide)
  have t348 := V.frame_toNat (R0 := R0) (c := 0x348) (by decide)
  have n01 : spOf R0 + 0x340#64 ≠ spOf R0 + 0x348#64 := Tactic.ne_of_toNat (by
    rw [show (0x340#64 : Word) = BitVec.ofNat 64 0x340 from rfl,
        show (0x348#64 : Word) = BitVec.ofNat 64 0x348 from rfl,
      t340, t348]; omega)
  have hR : regs .x2 = top + 18446744073709550128#64 := h.fr.sp.trans V.sp_eq
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [4642] with [hL] using []
  all_goals subst hP
  all_goals try first
    | with_reducible exact g340 | with_reducible exact a340 | with_reducible exact g348
    | with_reducible exact a348 | with_reducible exact hw.noCodeAt g340 (by decide)
    | with_reducible exact (hw.after (by simp only [MachineState.code_setMem])).noCodeAt g348 (by decide)
  simp only [e340, e348]
  have hf : FrameW (fun x => (env.stackLimit.toNat ≤ x.toNat ∧ x.toNat < (spOf R0).toNat) ∨
      ((spOf R0).toNat + 0x340 ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x568)) m
      ((m.setMem (spOf R0 + 0x340#64) (regs .x12)).setMem (spOf R0 + 0x348#64) (regs .x13)) :=
    FrameW.setMem (FrameW.setMem (FrameW.refl _ _) (.inr (by
      rw [show (0x340#64 : Word) = BitVec.ofNat 64 0x340 from rfl, t340]; omega))) (.inr (by
      rw [show (0x348#64 : Word) = BitVec.ofNat 64 0x348 from rfl, t348]; omega))
  refine hk _ _ ⟨V.sh_keep h hf (fun x hx => hx) ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm)
    (Tactic.rf_get_x8 ..) (Tactic.rf_get_x12 ..) (Tactic.rf_get_x13 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..)
    (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..)
    (Tactic.rf_get_x27 ..), ?_⟩ (by simp only [MachineState.code_setMem]; exact hcd)
  rw [MachineState.getMem_setMem_ne n01, MachineState.getMem_setMem_eq, MachineState.getMem_setMem_eq]
  exact h.share

end Rv64mc.ProofF.Bus.VerifyBusBalance

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Vx.sh_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.Vx.sh_keep

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.s2a0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.s2a0
