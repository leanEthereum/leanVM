/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.Layer

  **Part B10 of `verify_bus_balance`** (wave B2), labels 686 to 765: a GKR layer's combiner, its point's equalities
  and its sumcheck, from `GInv` to `Sc` (label 766) or `ErrL` (label 2355).

  ## Main definitions

  * `Cb`: label 703, the combiner sampled

  ## Main results

  * `Vx.tr_side`: what a transcript callee asks at a cut
  * `a1`: labels 686 to 702, `GInv` to `Cb`
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.LayerBase
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.LayerModel

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Shared.TranscriptStep (ground_word)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- **`Cb`, label 703**: the combiner `ti.sponge.sample.1` in `x23`, `x22` and the transcript past it; the values at
`vp` (in `x13`, capacity `vc` at `sp + 0xb8`), three of them (`x11`); the point's length in `x8`. -/
structure Cb (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (R0 : Reg → Word)
    (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState) (bL wb : List Hole)
    (w : List E) (b sh ct : E) (tc : Model.TState) (L : Nat) (vs pt : List E) (ti : Model.TState) (vp : Word)
    (vc : Nat) : Prop where
  lk : Lk env l live0 R0 m0 τ0 live regs m bL wb w b ct L vs pt vp vc [] 0
  vp : regs .x13 = vp
  vcap : (m.getMem (spOf R0 + 0xb8#64)).toNat = vc
  values_len : regs .x11 = 3#64 ∧ vs.length = 3
  point_len : regs .x8 = BitVec.ofNat 64 pt.length
  tr : regs .x9 = R0 .x12
  comb : (regs .x23, regs .x22) = Model.limbs ti.sponge.sample.1
  transcript : TranscriptAtH env m (R0 .x12) { ti with sponge := ti.sponge.sample.2 } bs
  model : Head l t w b sh ct tc L vs pt ti

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

/-- **What a transcript callee asks at a cut**: its stack, the static data, the sponge, its place, the windows of the
transcript's words. -/
theorem tr_side {t' : Model.TState} {nD : Nat} (hnD : 0x5d0 + nD ≤ need) (hfr : Fr env live0 R0 m0 regs m)
    (htr : TranscriptAtH env m (R0 .x12) t' bs) (hcd : m.code = m0.code) :
    env.stackLimit.toNat + nD ≤ (top + 18446744073709550128#64).toNat ∧ env.Static m ∧
      Spec.Transcript.SpongeAt m (R0 .x12) t'.sponge ∧
      DstOk env (top + 18446744073709550128#64) (R0 .x12) GenF.Layouts.Sponge.byteSize ∧
      (top + 18446744073709550128#64).toNat % 16 = 0 ∧ WindowsH env (top + 18446744073709550128#64) m ∧
      WindowsH env top m ∧ (∀ c : Nat, c + 8 ≤ 360 → inWindow (R0 .x12 + BitVec.ofNat 64 c) 8 = true) := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hstk := V.stk
  have hw : WindowsH env top m := V.win.after hcd
  have hwt := hw.top_le
  have hn := htr.nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hn
  have e : (top + 18446744073709550128#64).toNat = top.toNat - 1488 := toNat_neg (k := 1488) rfl (by omega)
  have hd := V.pre.2.1.2.1.2.1
  rw [V.x2] at hd
  refine ⟨by rw [e]; omega, V.static hfr.frame, TranscriptStep.sponge0 htr, ?_, by rw [e]; have := V.al; omega,
    hw.callee (by rw [e]; omega), hw, fun c hc => ?_⟩
  · unfold DstOk at hd ⊢
    simp only [GenF.Layouts.Transcript.byteSize, GenF.Layouts.Sponge.byteSize] at hd ⊢
    rw [e]
    omega
  · have e' : (R0 .x12 + BitVec.ofNat 64 c).toNat = (R0 .x12).toNat + c := toNat_add_ofNat (by omega)
    exact V.ta_win (by rw [e']; omega) (by rw [e']; simp only [GenF.Layouts.Transcript.byteSize]; omega)

end Vx

set_option maxHeartbeats 800000 in
/-- **Labels 686 to 702**: the values' capacity and the layer spilled, the combiner sampled (the cached challenge, or
`duplex` and the squeeze), to `Cb`. -/
theorem a1 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nD : Nat}
    (hD : DuplexC env p L.duplex.idx nD) (hnD : 0x5d0 + nD ≤ need) {bL wb : List Hole} {w : List E}
    {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E} {ti : Model.TState}
    (h : GInv env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti)
    (hk : ∀ regs' m', Cb env l t bs live0 R0 m0 τ0 live regs' m' bL wb w b sh ct tc Ly vs pt ti (regs .x13)
      (regs .x10).toNat → Run p i Q ret top rest m0 1406 regs' m') :
    Run p i Q ret top rest m0 1372 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have h16 := V.al
  have hs := V.sp_toNat
  have hst := V.static h.fr.frame
  obtain ⟨s1, s2, s3, s4, s5, s6, -, s8⟩ := V.tr_side hnD h.fr h.transcript hcd
  obtain ⟨hlk, htr2⟩ := V.lk_ginv h (regs' := regs) h.fr.sp rfl rfl rfl rfl rfl
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := hlk.heap.budget
  have hl : ∀ b ∈ live0, b ∈ live := fun b hb => hlk.heap.perm.symm.subset (List.mem_append_right _ hb)
  have hbs := V.bs_apart hA hl
  have hn := htr2.nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hn
  have t0 := V.ta_off (x := R0 .x12) (Nat.le_refl _) (by simp only [GenF.Layouts.Transcript.byteSize]; omega)
  have eb8 : top + 18446744073709550312#64 = spOf R0 + 0xb8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e158 : top + 18446744073709550472#64 = spOf R0 + 0x158#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have fb8 := V.frame_toNat (R0 := R0) (c := 0xb8) (by decide)
  have f158 := V.frame_toNat (R0 := R0) (c := 0x158) (by decide)
  -- the tag cleared: a sponge write
  have hlk3 := V.lk_keep hlk (W := (· = R0 .x12)) ((FrameW.refl _ _).setMem (v := 0#64) rfl)
    (fun x hx => .inr (.inr (.inl ⟨by rw [hx], by rw [hx]; simp only [GenF.Layouts.Sponge.byteSize]; omega⟩)))
    h.fr.sp rfl rfl rfl rfl rfl
  have vc3 : ((((m.setMem (spOf R0 + 0xb8#64) (regs .x10)).setMem (spOf R0 + 0x158#64) (regs .x12)).setMem
      (R0 .x12) 0#64).getMem (spOf R0 + 0xb8#64)).toNat = (regs .x10).toNat := by
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [fb8]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [fb8, f158]; omega)), MachineState.getMem_setMem_eq]
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x9 = R0 .x12 := ⟨h.fr.sp.trans V.sp_eq, h.tr⟩
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [1406] with [hL, hnD] using [hD ti.sponge]
  all_goals subst hP
  all_goals simp only [eb8, e158] at *
  · -- a challenge was cached
    rcases htr2.ground_cases with ⟨-, h0⟩ | ⟨e, hg, -, -, -⟩
    · rw [h0] at hc; exact absurd rfl hc
    obtain ⟨-, l8, l16, htr3⟩ := htr2.sample_take hbs hg
    refine hk _ _ ⟨V.lk_keep hlk3 (FrameW.refl (fun _ => False) _) (fun _ h => h.elim)
      ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x27 ..)
      (Tactic.rf_get_x26 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x19 ..), Tactic.rf_get_x13 .., vc3,
      ⟨(Tactic.rf_get_x11 ..).trans h.values_len.1, h.values_len.2⟩, (Tactic.rf_get_x8 ..).trans h.point_len,
      Tactic.rf_get_x9 .., ?_, htr3, h.model⟩ ?_
    · rw [Tactic.rf_get_x23, Tactic.rf_get_x22, l8, l16]
    · simp only [MachineState.code_setMem]; exact hcd
  · -- `duplex`'s sponge: no challenge waited
    rcases htr2.ground_cases with ⟨hg, -⟩ | ⟨e, -, h1, -, -⟩
    · exact TranscriptStep.sponge0 (htr2.take_none hbs hg)
    · rw [h1] at hc; exact absurd hc (by decide)
  · rcases htr2.ground_cases with ⟨hg, -⟩ | ⟨e, -, h1, -, -⟩
    swap
    · rw [h1] at hc; exact absurd hc (by decide)
    have htr3 := htr2.take_none hbs hg
    have hf : FrameW (StackW env (spOf R0) fun a =>
        (R0 .x12).toNat ≤ a.toNat ∧ a.toNat < (R0 .x12).toNat + GenF.Layouts.Sponge.byteSize)
        (((m.setMem (spOf R0 + 0xb8#64) (regs .x10)).setMem (spOf R0 + 0x158#64) (regs .x12)).setMem (R0 .x12) 0#64)
        m1 := by
      rw [← V.sp_eq] at hret1_14; exact hret1_14
    have hpl := V.ta_place hlk3.fr.proof
    have htr4 := htr3.of_duplex hbs hret1_16 hf hpl.1 hpl.2
    obtain ⟨l24, l32, htr5⟩ := TranscriptAtH.sample_squeeze hg htr4
    have vc1 : (m1.getMem (spOf R0 + 0xb8#64)).toNat = (regs .x10).toNat := by
      rw [hf _ fun hw => ?_]
      · exact vc3
      rcases hw with ⟨-, h2⟩ | ⟨h3, h4⟩
      · rw [fb8] at h2; omega
      · have := V.ta_off h3 (by simp only [GenF.Layouts.Sponge.byteSize,
          GenF.Layouts.Transcript.byteSize] at h4 ⊢; omega)
        rw [fb8] at this; omega
    refine hk _ _ ⟨V.lk_keep hlk3 hf (fun x hx => ?_) ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm)
      (Tactic.rf_get_x25 ..) (Tactic.rf_get_x27 ..)
      (Tactic.rf_get_x26 ..) (Tactic.rf_get_x21 ..)
      (Tactic.rf_get_x19 ..), Tactic.rf_get_x13 .., vc1,
      ⟨(Tactic.rf_get_x11 ..).trans h.values_len.1, h.values_len.2⟩, (Tactic.rf_get_x8 ..).trans h.point_len,
      Tactic.rf_get_x9 .., ?_, htr5, h.model⟩ ?_
    · rcases hx with ⟨h1, h2⟩ | h3
      · exact .inl ⟨h1, h2⟩
      · exact .inr (.inr (.inl h3))
    · rw [Tactic.rf_get_x23, Tactic.rf_get_x22, l24, l32]
    · rw [hret1_17]; simp only [MachineState.code_setMem]; exact hcd

/-- **`Eq0`, label 728**: the claim `poly_eval(vs, c)` in `x9`, `x20`, the equalities' buffer at `eqp` (in `x18`;
`|pt|` entries of 24 bytes, none for an empty point) new, its length at `sp + 0x80`, its byte size at `sp + 0x1f8`;
the values at `vp` (at `sp + 0xb0`, capacity `vc` at `sp + 0xb8`). -/
structure Eq0 (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (R0 : Reg → Word)
    (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState) (bL wb : List Hole)
    (w : List E) (b sh ct : E) (tc : Model.TState) (L : Nat) (vs pt : List E) (ti : Model.TState) (vp : Word)
    (vc : Nat) (eqp : Word) : Prop where
  lk : Lk env l live0 R0 m0 τ0 live regs m bL wb w b ct L vs pt vp vc
    (vBuf GenF.Layouts.OptionE.byteSize eqp pt.length) (layerSpent L pt.length 1)
  eqp : regs .x18 = eqp ∧ eqp.toNat % 8 = 0
  vp : m.getMem (spOf R0 + 0xb0#64) = vp
  vcap : (m.getMem (spOf R0 + 0xb8#64)).toNat = vc
  e80 : m.getMem (spOf R0 + 0x80#64) = BitVec.ofNat 64 pt.length
  e1f8 : m.getMem (spOf R0 + 0x1f8#64) = BitVec.ofNat 64 (24 * pt.length)
  values_len : vs.length = 3
  point_len : regs .x8 = BitVec.ofNat 64 pt.length ∧ pt.length < 64
  claim : (regs .x9, regs .x20) = Model.limbs (Model.polyEvalRust vs ti.sponge.sample.1)
  comb : (regs .x23, regs .x22) = Model.limbs ti.sponge.sample.1
  x24 : regs .x24 = -1#64
  transcript : TranscriptAtH env m (R0 .x12) { ti with sponge := ti.sponge.sample.2 } bs
  model : Head l t w b sh ct tc L vs pt ti

theorem take_sum_le (xs : List Nat) (k : Nat) : (xs.take k).sum ≤ xs.sum := by
  induction xs generalizing k with
  | nil => simp
  | cons x xs ih => cases k <;> simp [ih]

/-- What a layer spends is within `gkrP`. -/
theorem spent_le {L : Nat} (hL : 0 < L) (n k : Nat) : layerSpent L n k ≤ gkrP L n := by
  have h1 := take_sum_le (layerParts L n) k
  rw [layerParts_sum] at h1
  have h2 : layerP L n ≤ gkrP L n := by
    rw [gkrP]; simp only [hL, ↓reduceDIte]; omega
  exact h1.trans h2

theorem spent_one (L n : Nat) : layerSpent L n 1 = allocP (24 * n) := by
  simp [layerSpent, layerParts, GenF.Layouts.OptionE.byteSize]

/-- `(x <<< 4) + (x <<< 3)`, `24 x` for a small `x`. -/
theorem shl24 {x : Word} {n : Nat} (hx : x = BitVec.ofNat 64 n) (_hn : n < 64) :
    x <<< 4 + x <<< 3 = BitVec.ofNat 64 (24 * n) := by
  subst hx
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

omit V in
/-- **A layer's stop without room**, its peak `P` within what the layer has left. -/
theorem room_layer {Ly n spent P τ : Nat} (hτ : τ + gkrP Ly n ≤ τ0 + gkrTop l + spent) (hP : spent + P ≤ gkrP Ly n)
    (hr : ¬ Room env.alloc τ P) : ¬ Room env.alloc τ0 (vbbP l bc) := by
  have := vbbPSplit l bc
  unfold Room at hr ⊢
  omega

/-- **The values as `poly_eval`'s slice.** -/
theorem vs_slice {M : MachineState} {g : Rv64mc.Heap.Llff.LHeap} {vp : Word} {vc : Nat} {vs : List E}
    (hA : AllocAt env.alloc M g live) (hB : BufLive live vp vs.length vc) (hE : EsAt M vp vs) (h3 : vs.length = 3)
    (hw : WindowsH env top M) :
    Contracts.ESliceH env (top + 18446744073709550128#64) vp (BitVec.ofNat 64 vs.length) vs M := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have e : (top + 18446744073709550128#64).toNat = top.toNat - 1488 := toNat_neg (k := 1488) rfl (by omega)
  rcases hB with ⟨-, h0⟩ | ⟨hin, hle, h8⟩
  · omega
  have hc0 : vc ≠ 0 := by omega
  have hmem : (⟨vp.toNat, alignSize (16 * vc)⟩ : Hole) ∈ eBuf vp vc := by simp [eBuf, vBuf, hc0]
  obtain ⟨c1, c2, -⟩ := allocAt_block hA (hin _ hmem)
  have hle' := le_alignSize (16 * vc)
  dsimp only at c1 c2
  refine ⟨rfl, ⟨by simp only [List.length_map, GenF.Layouts.E.byteSize]; omega, fun k hk => ?_⟩, .inr ⟨h8,
    hw.heap (by omega) (by simp only [GenF.Layouts.E.byteSize]; omega), .inl (by
      simp only [GenF.Layouts.E.byteSize]; omega)⟩⟩
  simp only [List.length_map] at hk
  rw [List.getElem_map]
  exact hE k hk

end Vx

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

/-- **Labels 703 to 718** at `Cb`, across the values' spill, `poly_eval`'s stack (`hf1`) and the store of the
equalities' byte size `v`: `Lk`, the transcript and the allocator `g` kept, the frame's other words. -/
theorem a2_mid {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {vp : Word} {vc : Nat}
    (h : Cb env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti vp vc)
    {g : Rv64mc.Heap.Llff.LHeap} (hA : AllocAt env.alloc m g live) {m1 : MachineState}
    (hf1 : FrameW (StackW env (spOf R0) fun _ => False) (m.setMem (spOf R0 + 0xb0#64) (regs .x13)) m1) (v : Word) :
    Lk env l live0 R0 m0 τ0 live regs (m1.setMem (spOf R0 + 0x1f8#64) v) bL wb w b ct Ly vs pt vp vc [] 0 ∧
      TranscriptAtH env (m1.setMem (spOf R0 + 0x1f8#64) v) (R0 .x12) { ti with sponge := ti.sponge.sample.2 } bs ∧
      AllocAt env.alloc (m1.setMem (spOf R0 + 0x1f8#64) v) g live ∧
      (∀ c, c < 0x5d0 → c ≠ 0xb0 → c ≠ 0x1f8 → (m1.setMem (spOf R0 + 0x1f8#64) v).getMem
        (spOf R0 + BitVec.ofNat 64 c) = m.getMem (spOf R0 + BitVec.ofNat 64 c)) ∧
      (m1.setMem (spOf R0 + 0x1f8#64) v).getMem (spOf R0 + 0xb0#64) = vp := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hl : ∀ b ∈ live0, b ∈ live := fun b hb => h.lk.heap.perm.symm.subset (List.mem_append_right _ hb)
  have hn : ∀ e ∈ ([] : List Hole), e ∈ live := fun e he => by simp at he
  have hn' : ∀ {own : List Hole}, ∀ e ∈ ([] : List Hole), e ∈ own := fun e he => by simp at he
  have fwb0 := V.fwl_c (R0 := R0) (c := 0xb0) (by decide) (by decide) (by decide) (by decide)
  have fw1f8 := V.fwl_c (R0 := R0) (c := 0x1f8) (by decide) (by decide) (by decide) (by decide)
  have fb0 := V.frame_toNat (R0 := R0) (c := 0xb0) (by decide)
  have f1f8 := V.frame_toNat (R0 := R0) (c := 0x1f8) (by decide)
  have hfA : FrameW (· = spOf R0 + 0xb0#64) m (m.setMem (spOf R0 + 0xb0#64) (regs .x13)) :=
    (FrameW.refl _ _).setMem rfl
  have hWA : ∀ x, x = spOf R0 + 0xb0#64 → LWr env R0 [] x := fun x hx => .inr (.inl (hx ▸ fwb0))
  have hfB : FrameW (· = spOf R0 + 0x1f8#64) m1 (m1.setMem (spOf R0 + 0x1f8#64) v) := (FrameW.refl _ _).setMem rfl
  have hWB : ∀ x, x = spOf R0 + 0x1f8#64 → LWr env R0 [] x := fun x hx => .inr (.inl (hx ▸ fw1f8))
  have hW1 : ∀ x, StackW env (spOf R0) (fun _ => False) x → LWr env R0 [] x := fun x hx =>
    hx.elim (fun h => .inl h) False.elim
  have hlkA := V.lk_keep h.lk hfA hWA h.lk.fr.sp rfl rfl rfl rfl rfl
  have hlk1 := V.lk_keep hlkA hf1 hW1 h.lk.fr.sp rfl rfl rfl rfl rfl
  have hAA := V.alloc_lwr hA hl hn hfA hWA
  have hA1 := V.alloc_lwr hAA hl hn hf1 hW1
  have htrA := V.tr_lk hA h.lk.heap.perm hn' h.transcript h.lk.fr.proof hfA fun x hx => .inr (.inl (hx ▸ fwb0))
  have htr1 := V.tr_lk hAA hlkA.heap.perm hn' htrA hlkA.fr.proof hf1 fun x hx => hx.elim .inl False.elim
  have k1 : ∀ c, c < 0x5d0 → m1.getMem (spOf R0 + BitVec.ofNat 64 c) =
      (m.setMem (spOf R0 + 0xb0#64) (regs .x13)).getMem (spOf R0 + BitVec.ofNat 64 c) := fun c hc =>
    hf1 _ fun hw => by
      rcases hw with ⟨-, h2⟩ | h2
      · rw [V.frame_toNat hc] at h2; omega
      · exact h2
  refine ⟨V.lk_keep hlk1 hfB hWB h.lk.fr.sp rfl rfl rfl rfl rfl,
    V.tr_lk hA1 hlk1.heap.perm hn' htr1 hlk1.fr.proof hfB (fun x hx => .inr (.inl (hx ▸ fw1f8))),
    V.alloc_lwr hA1 hl hn hfB hWB, fun c hc h1 h2 => ?_, ?_⟩
  · have ec := V.frame_toNat (R0 := R0) hc
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [ec, f1f8]; omega)), k1 c hc,
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [ec, fb0]; omega))]
  · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [fb0, f1f8]; omega))]
    have := k1 0xb0 (by decide)
    rw [this, MachineState.getMem_setMem_eq]
    exact h.vp

end Vx

set_option maxHeartbeats 1000000 in
/-- **Labels 703 to 727**: the claim `poly_eval(vs, c)`, the capacity check (its `capacity_overflow` exit dead: the
point is shorter than the bus's depth, below `64`), the equalities' buffer allocated (`__rust_alloc`'s stop without
room), to `Eq0`. -/
theorem a2 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nP nA : Nat}
    (hPE : Contracts.PolyEvalC env p L.polyEval.idx nP) (hnP : 0x5d0 + nP ≤ need)
    (hRA : Rv64mc.ProofF.Alloc.Hyps.RustAllocSpecT env p L.rustAlloc.idx nA) (hnA : 0x5d0 + nA ≤ need)
    {bL wb : List Hole} {w : List E}
    {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E} {ti : Model.TState} {vp : Word} {vc : Nat}
    (h : Cb env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti vp vc)
    (hk : ∀ live' regs' m' eqp, Eq0 env l t bs live0 R0 m0 τ0 live' regs' m' bL wb w b sh ct tc Ly vs pt ti vp vc
      eqp → Run p i Q ret top rest m0 1456 regs' m') :
    Run p i Q ret top rest m0 1406 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have h16 := V.al
  have hs := V.sp_toNat
  have hstk := V.stk
  have hst := V.static h.lk.fr.frame
  obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := h.lk.heap.budget
  have hl : ∀ b ∈ live0, b ∈ live := fun b hb => h.lk.heap.perm.symm.subset (List.mem_append_right _ hb)
  have ha := hRA.site V.hae (g := g) (lv := live) hτg
  have hH := h.model
  have hLy := heads_layer hH
  have hd64 := gkr0_depth hH.1
  have hn64 : pt.length < 64 := by omega
  have e24 := shl24 h.point_len hn64
  have eb0 : top + 18446744073709550304#64 = spOf R0 + 0xb0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have ed8 : top + 18446744073709550344#64 = spOf R0 + 0xd8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e1f8 : top + 18446744073709550632#64 = spOf R0 + 0x1f8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e80 : top + 18446744073709550256#64 = spOf R0 + 0x80#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have fw80 := V.fwl_c (R0 := R0) (c := 0x80) (by decide) (by decide) (by decide) (by decide)
  have fb8 := V.frame_toNat (R0 := R0) (c := 0xb8) (by decide)
  have f1f8 := V.frame_toNat (R0 := R0) (c := 0x1f8) (by decide)
  have f80 := V.frame_toNat (R0 := R0) (c := 0x80) (by decide)
  have fd8 := V.frame_toNat (R0 := R0) (c := 0xd8) (by decide)
  have hfA : FrameW (· = spOf R0 + 0xb0#64) m (m.setMem (spOf R0 + 0xb0#64) (regs .x13)) :=
    (FrameW.refl _ _).setMem rfl
  have hAA := V.alloc_lwr (ex := []) hA hl (fun e he => by simp at he) hfA fun x hx =>
    .inr (.inl (hx ▸ V.fwl_c (R0 := R0) (c := 0xb0) (by decide) (by decide) (by decide) (by decide)))
  have hlkA := V.lk_keep h.lk hfA (fun x hx =>
    .inr (.inl (hx ▸ V.fwl_c (R0 := R0) (c := 0xb0) (by decide) (by decide) (by decide) (by decide))))
    h.lk.fr.sp rfl rfl rfl rfl rfl
  have hsl3 := V.vs_slice hAA hlkA.lc.values.1 hlkA.lc.values.2 h.values_len.2 (V.win.after (by
    simp only [MachineState.code_setMem]; exact hcd))
  rw [← h.vp] at hsl3
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x9 = R0 .x12 := ⟨h.lk.fr.sp.trans V.sp_eq, h.tr⟩
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [1456, 4190] with [hL, hnP, hnA] using [hPE vs ti.sponge.sample.1, ha]
  all_goals subst hP
  all_goals simp only [eb0, ed8, e1f8, e80] at *
  all_goals try rw [← V.sp_eq] at hret1_14
  · rw [h.values_len.1, h.values_len.2]
  · exact hsl3.2.1.2
  · exact hsl3.2.2
  · exact congrArg Prod.fst h.comb
  · exact congrArg Prod.snd h.comb
  · -- an empty point: no buffer
    obtain ⟨hlkB, htrB, hAB, kB, vB⟩ := V.a2_mid h hA hret1_14 (regs .x8 <<< 4 + regs .x8 <<< 3)
    have hn0 : pt.length = 0 := by
      rw [e24] at hc
      have := congrArg BitVec.toNat hc
      simp only [BitVec.toNat_ofNat] at this
      omega
    have hfC : FrameW (· = spOf R0 + 0x80#64) _ ((m1.setMem (spOf R0 + 0x1f8#64)
        (regs .x8 <<< 4 + regs .x8 <<< 3)).setMem (spOf R0 + 0x80#64) 0#64) := (FrameW.refl _ _).setMem rfl
    have hlkC := V.lk_keep hlkB hfC (fun x hx => .inr (.inl (hx ▸ fw80))) h.lk.fr.sp rfl rfl rfl rfl rfl
    have ev : vBuf GenF.Layouts.OptionE.byteSize (8#64) pt.length = [] := by simp [vBuf, hn0]
    have es : layerSpent Ly pt.length 1 = 0 := by rw [spent_one, hn0]; rfl
    refine hk _ _ _ (8#64) ⟨by
        rw [ev, es]
        exact V.lk_keep hlkC (FrameW.refl (fun _ => False) _) (fun _ h => h.elim)
          ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x27 ..)
          (Tactic.rf_get_x26 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x19 ..),
      ⟨Tactic.rf_get_x18 .., by decide⟩, ?_, ?_, ?_, ?_, h.values_len.2,
      ⟨(Tactic.rf_get_x8 ..).trans h.point_len, hn64⟩, ?_, ?_, Tactic.rf_get_x24 ..,
      V.tr_lk (ex := []) hAB hlkB.heap.perm (fun e he => by simp at he) htrB hlkB.fr.proof hfC
        (fun x hx => .inr (.inl (hx ▸ fw80))), h.model⟩ ?_
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
        rw [V.frame_toNat (by decide), f80]; omega))]; exact vB
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [fb8, f80]; omega)),
        kB 0xb8 (by decide) (by decide) (by decide)]
      exact h.vcap
    · rw [MachineState.getMem_setMem_eq, hn0]
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [f1f8, f80]; omega)),
        MachineState.getMem_setMem_eq, e24]
    · rw [Tactic.rf_get_x9, Tactic.rf_get_x20]
    · rw [Tactic.rf_get_x23, Tactic.rf_get_x22]; exact h.comb
    · simp only [MachineState.code_setMem]; rw [hret1_18]; simp only [MachineState.code_setMem]; exact hcd
  · obtain ⟨-, -, hAB, -, -⟩ := V.a2_mid h hA hret1_14 (regs .x8 <<< 4 + regs .x8 <<< 3)
    exact Auto.AllocAtS.intro hAB
  · rfl
  · rw [e24, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simp only [BitVec.toNat_ofNat]; omega
  · intro fr st r' m' hS hacc
    obtain ⟨h2, hg⟩ := hS
    have hg' : galloc g (BitVec.ofNat 64 (24 * pt.length)).toNat 8 = none := by rw [← e24]; exact hg
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hg'
    have hnr := galloc_none_not_room hA.1 hτg (by decide) hg'
    have hn0 : pt.length ≠ 0 := by
      intro h0; rw [e24, h0] at hc; exact hc rfl
    refine V.hstop fr st r' m' ⟨h2, .inl (Vx.room_layer hτ ?_ hnr)⟩ hacc
    have := spent_le hLy.1 pt.length 1
    rw [spent_one] at this
    simp only [allocP, Nat.mul_eq_zero, hn0, false_or, show (24 : Nat) ≠ 0 by decide, ↓reduceIte] at this
    omega
  · -- the buffer allocated
    obtain ⟨hlkB, htrB, hAB, kB, vB⟩ := V.a2_mid h hA hret1_14 (regs .x8 <<< 4 + regs .x8 <<< 3)
    rw [← V.sp_eq] at hret2_14
    obtain ⟨g', hN⟩ := hret2_16
    rw [e24, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hN
    have hn0 : pt.length ≠ 0 := by
      intro h0; rw [e24, h0] at hc; exact hc rfl
    have hlk2 := V.lk_alloc hlkB hAB hτ (Nat.le_refl _) hret2_14 hN h.lk.fr.sp rfl rfl rfl rfl rfl
    have htr2 := V.tr_keep htrB hlkB.fr.proof hAB hret2_14 (fun x hx => .inl hx) hl (Nat.le_refl _)
    have hfD : FrameW (· = spOf R0 + 0x80#64) m2 (m2.setMem (spOf R0 + 0x80#64) (regs .x8)) :=
      (FrameW.refl _ _).setMem rfl
    have hlkD := V.lk_keep hlk2 hfD (fun x hx => .inr (.inl (hx ▸ fw80))) h.lk.fr.sp rfl rfl rfl rfl rfl
    have k2 : ∀ c, c < 0x5d0 → m2.getMem (spOf R0 + BitVec.ofNat 64 c) =
        (m1.setMem (spOf R0 + 0x1f8#64) (regs .x8 <<< 4 + regs .x8 <<< 3)).getMem (spOf R0 + BitVec.ofNat 64 c) :=
      fun c hc => hret2_14 _ (notStep_frame (by omega) (Nat.le_refl _) (by rw [V.frame_toNat hc]; omega))
    have ev : vBuf GenF.Layouts.OptionE.byteSize (r2 .x10) pt.length =
        [⟨(r2 .x10).toNat, alignSize (24 * pt.length)⟩] := by simp [vBuf, hn0, GenF.Layouts.OptionE.byteSize]
    have es : layerSpent Ly pt.length 1 = alignSize (24 * pt.length) := by
      rw [spent_one]; simp [allocP, hn0]
    refine hk _ _ _ (r2 .x10) ⟨by
        rw [ev, es]
        exact V.lk_keep hlkD (FrameW.refl (fun _ => False) _) (fun _ h => h.elim)
          ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x27 ..)
          (Tactic.rf_get_x26 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x19 ..),
      ⟨Tactic.rf_get_x18 .., hN.al8⟩, ?_, ?_, ?_, ?_, h.values_len.2,
      ⟨(Tactic.rf_get_x8 ..).trans h.point_len, hn64⟩, ?_, ?_, Tactic.rf_get_x24 ..,
      V.tr_lk (ex := []) hN.mem hlk2.heap.perm (fun e he => by simp at he) htr2 hlk2.fr.proof hfD
        (fun x hx => .inr (.inl (hx ▸ fw80))), h.model⟩ ?_
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
        rw [V.frame_toNat (by decide), f80]; omega)), k2 0xb0 (by decide)]; exact vB
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [fb8, f80]; omega)), k2 0xb8 (by decide),
        kB 0xb8 (by decide) (by decide) (by decide)]
      exact h.vcap
    · rw [MachineState.getMem_setMem_eq]; exact h.point_len
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [f1f8, f80]; omega)), k2 0x1f8 (by decide),
        MachineState.getMem_setMem_eq, e24]
    · rw [Tactic.rf_get_x9, Tactic.rf_get_x20]
    · rw [Tactic.rf_get_x23, Tactic.rf_get_x22]; exact h.comb
    · simp only [MachineState.code_setMem]; rw [hret2_17]; simp only [MachineState.code_setMem]; rw [hret1_18]
      simp only [MachineState.code_setMem]; exact hcd
  · -- `capacity_overflow`: dead
    exfalso
    obtain ⟨-, -, -, kB, -⟩ := V.a2_mid h hA hret1_14 0#64
    have k := kB 0xd8 (by decide) (by decide) (by decide)
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [fd8, f1f8]; omega))] at k
    rw [k, h.lk.lc.consts.bound, h.point_len, BitVec.lt_def] at hc
    simp only [BitVec.toNat_ofNat] at hc
    omega

end Rv64mc.ProofF.Bus.VerifyBusBalance
