/-
  Rv64mcFaithful.ProofF.Layout.BuildLayout.FErr

  **The guards' `Err` of `build_layout`** (`GErr`, labels 163 to 165): `Err`'s tag (`-1`) and the error code in `a1`
  stored at `sret`, to the epilogue `CR` at the bound `0` with nothing built.

  ## Main results

  * in `FErr`: `sret_word` (a word of `sret`: in a window, aligned, off the allocator, the static data and the frame)
  * `gErr`
-/

import Rv64mcFaithful.ProofF.Layout.BuildLayout.FE0

namespace Rv64mc.ProofF.Layout.BuildLayout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.BuildLayout (Link tmpl)
open Rv64mc.ProofF.Auto (KeepA keepA_out keepA_live allocAt_setMem)
open Rv64mc.ProofF.Layout.Tables (sl)

namespace FErr

variable {V : Ent} {L : Link} {need : Nat}

/-- **Word `k` of `sret`'s 192 bytes**: its number, in a window, aligned, kept off the allocator and the static data,
above the frame or below `0x78000000`. -/
theorem sret_word (hO : Ok V L need) {M : MachineState} {g : LHeap} {lv : List Hole}
    (hA : AllocAt V.env.alloc M g lv) (hl : ∀ c ∈ V.live, c ∈ lv) {k : Nat} (hk : k + 8 ≤ 192) (hk8 : k % 8 = 0) :
    (V.R0 .x10 + BitVec.ofNat 64 k).toNat = (V.R0 .x10).toNat + k ∧
      inWindow (V.R0 .x10 + BitVec.ofNat 64 k) 8 = true ∧ (V.R0 .x10 + BitVec.ofNat 64 k).toNat % 8 = 0 ∧
      KeepA V.env g (V.R0 .x10 + BitVec.ofNat 64 k) ∧
      ((V.R0 .x10 + BitVec.ofNat 64 k).toNat < V.env.staticLo.toNat ∨
        V.env.staticHi.toNat ≤ (V.R0 .x10 + BitVec.ofNat 64 k).toNat) ∧
      (V.top.toNat ≤ (V.R0 .x10).toNat + k ∨ (V.R0 .x10).toNat + k + 8 ≤ 0x78000000) := by
  have hpre := hO.pre.1.2.2.2.1.1
  have hH := hO.fx.r0sp ▸ hpre.2.2.2.2.1
  obtain ⟨he, hout, hiw⟩ := FE0.hdr_word hO (k := k) hH hk
  have hfr := hO.fr
  have hwf := (hO.pre.2 : WindowsH V.env V.top V.m0).winFacts
  unfold WinFacts at hwf
  have hss := V.env.stat_le_stack
  have hae := hO.fx.ctx.hae
  have htop : V.env.alloc.top = 0x78000000 := by rw [hae]; rfl
  refine ⟨he, hiw, by rw [he]; have := hH.1; omega, ?_, ?_, hout⟩
  · rcases hH.2 with ⟨h1, -⟩ | ⟨c, hc, -, h1, h2⟩
    · exact keepA_out hA.1 ⟨.inr (by rw [he]; omega), .inr (by rw [he]; omega)⟩
    · have hb := Frame.blk_bd hO.fx.ctx hA (hl c hc)
      simp only [Hole.stop, GenF.Layouts.Layout.byteSize] at h2
      exact keepA_live hA.1 (.inl (by rw [he]; omega)) (hl c hc) (by simp only [Hole.Mem, Hole.stop]; rw [he]; omega)
  · rcases hH.2 with ⟨h1, -⟩ | ⟨c, hc, -, h1, h2⟩
    · exact .inr (by rw [he]; omega)
    · have hb := Frame.blk_bd hO.fx.ctx hA (hl c hc)
      simp only [Hole.stop, GenF.Layouts.Layout.byteSize] at h2
      exact .inl (by rw [he]; omega)

set_option rv_sym.heap true in
/-- **Labels 163 to 165**: `Err`'s tag and the code at `sret`, to `CR`. -/
theorem errT (hO : Ok V L need) (k : From V (V.on CR 0) 332) : From V (V.on CEg) 326 := by
  intro r M g lv ⟨h2, hsv, h10, h11, hH, hF, hst, hcd, hn⟩
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have hWs : WindowsH V.env V.top M := hO.pre.2.after hcd
  have hl : ∀ c ∈ V.live, c ∈ lv := fun c hc => hH.2.1.symm.subset (by simpa using hc)
  obtain ⟨e0, w0, a0, k0, s0, o0⟩ := sret_word hO hH.1 hl (k := 0) (by decide) rfl
  obtain ⟨e8, w8, a8, k8, s8, o8⟩ := sret_word hO hH.1 hl (k := 8) (by decide) rfl
  simp only [BitVec.add_zero] at e0 w0 a0 k0 s0
  unfold At Frame.At
  have hR := And.intro h2 h10
  rv_introT hR
  rv_symTH hp stop [332]
  · exact w0
  · exact (hO.pre.2.after hcd).noCodeAt w0 (by decide)
  · exact w8
  · exact (hO.pre.2.after (by simp only [MachineState.code_setMem, hcd])).noCodeAt w8 (by decide)
  have hne : V.R0 .x10 ≠ V.R0 .x10 + 8#64 := Tactic.ne_of_toNat (by rw [e8]; omega)
  have hk : ∀ o, o < 0x240 → ((M.setMem (V.R0 .x10) 18446744073709551615#64).setMem (V.R0 .x10 + 8#64)
      (r .x11)).getMem (sl V.sp o) = M.getMem (sl V.sp o) := fun o ho => by
    have := Frame.sl_toNat hO.fx.ctx (o := o) ho
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [this, e8]; show ¬ _ = _; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [this]; show ¬ _ = _; omega))]
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8', s9, s10, s11, s12, s13⟩ := hsv
  refine k _ _ g lv ⟨[], Tactic.rf_get_x2 .., ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨allocAt_setMem (allocAt_setMem hH.1 k0) k8, hH.2.1, hH.2.2.1, hH.2.2.2⟩,
    .inr ⟨hn, ?_, ?_, rfl⟩, ?_, V.env.static_setMem (V.env.static_setMem hst s0) s8,
    by simp only [MachineState.code_setMem, hcd]⟩
  · rw [hk 0x238 (by decide)]; exact s1
  · rw [hk 0x230 (by decide)]; exact s2
  · rw [hk 0x228 (by decide)]; exact s3
  · rw [hk 0x220 (by decide)]; exact s4
  · rw [hk 0x218 (by decide)]; exact s5
  · rw [hk 0x210 (by decide)]; exact s6
  · rw [hk 0x208 (by decide)]; exact s7
  · rw [hk 0x200 (by decide)]; exact s8'
  · rw [hk 0x1f8 (by decide)]; exact s9
  · rw [hk 0x1f0 (by decide)]; exact s10
  · rw [hk 0x1e8 (by decide)]; exact s11
  · rw [hk 0x1e0 (by decide)]; exact s12
  · rw [hk 0x1d8 (by decide)]; exact s13
  · rw [MachineState.getMem_setMem_ne hne, MachineState.getMem_setMem_eq]; rfl
  · unfold ErrWordOk; rw [MachineState.getMem_setMem_eq]; exact h11
  · refine FrameW.setMem (FrameW.setMem (hF.mono fun a h => Or.inl h) (Or.inr ⟨by omega, by
      simp only [GenF.Layouts.Layout.byteSize]; omega⟩)) (Or.inr ⟨by rw [e8]; omega, by
      rw [e8]; simp only [GenF.Layouts.Layout.byteSize]; omega⟩)

end FErr

/-- **The guards' `Err`** (labels 163 to 165). -/
theorem gErr : GErr := fun _ _ _ hO k => FErr.errT hO k

end Rv64mc.ProofF.Layout.BuildLayout

/-- info: 'Rv64mc.ProofF.Layout.BuildLayout.gErr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.BuildLayout.gErr
