/-
  Rv64mcFaithful.ProofF.Whir.SampleQueries.Frame

  **Writes to the sponge and below the frame** (the ground's tag store, `Sponge::duplex`) keep what the loops carry:
  what every part keeps, the allocator, the frame's locals and the result's words. The sponge lies on the caller's
  stack at or above `top`, or inside a block in use (`DstOk`, `ProtH`), apart from the result's new block.

  ## Main results

  * `spg_eq`, `sponge_in`, `sponge_frame`
-/

import Rv64mcFaithful.ProofF.Whir.SampleQueries.Entry
import Rv64mcFaithful.ProofF.BytecodeNew.Head

namespace Rv64mc.ProofF.Whir.SampleQueries

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.Spec.Transcript (SpongeAt)
open Rv64mc.ProofF.BytecodeNew (canon_apart)
open Rv64mc.GenF.Verifier.Whir.SampleQueries (Link tmpl)

theorem spg_eq (regs : Reg → Word) : spg regs = regs .x11 := by
  simp [spg, spongeAddr]

/-- **Where the sponge's bytes lie**: on the caller's stack at or above `top`, or inside a block in use. -/
theorem sponge_in {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needD : Nat} {t : Model.TState}
    {live : List Hole} {τ : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (E : Ent env p i L needD t live τ Q ret top rest regs m) {x : Word}
    (h1 : (regs .x11).toNat ≤ x.toNat) (h2 : x.toNat < (regs .x11).toNat + 328) :
    (top.toNat ≤ x.toNat ∧ x.toNat < 0xc0000000) ∨ (∃ b ∈ live, b.Mem x.toNat) := by
  have hsp := E.sp
  obtain ⟨-, -, -, hS0, -, hd, ⟨hlt, hpr⟩, -⟩ := E.pre
  have hwh := sponge_where hS0 (hsp ▸ hd)
  simp only [spg, spongeAddr, GenF.Layouts.Transcript.sponge, BitVec.add_zero] at hwh hpr
  rw [hsp] at hpr
  simp only [GenF.Layouts.Sponge.byteSize] at hpr
  rcases hwh with h | h
  · exact .inl ⟨by omega, by omega⟩
  · exact .inr ((hpr x h1 h2).2.2 (by omega) (by omega))

/-- **A frame writing the sponge and the stack below the frame** keeps what every part keeps (with the static
data and the code given), the allocator with the result's block, the locals and the result's words. -/
theorem sponge_frame {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needD : Nat} {t : Model.TState}
    {live : List Hole} {τ : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m M M' : MachineState} {W : Word → Prop} {P : Word} {k : Nat} {r : List Word} {h' : LHeap}
    (E : Ent env p i L needD t live τ Q ret top rest regs m)
    (hF : FrameW W M M')
    (hW : ∀ x, W x → (env.stackLimit.toNat ≤ x.toNat ∧ x.toNat < top.toNat - 176) ∨
      ((regs .x11).toNat ≤ x.toNat ∧ x.toNat < (regs .x11).toNat + 328))
    (hK : Kp env live top ret regs m M) (hst : env.Static M') (hc : M'.code = M.code)
    (hA : AllocAt env.alloc M h' (⟨P.toNat, alignSize (8 * (regs .x13).toNat)⟩ :: live))
    (hL : Loc top regs P k M) (hR : Res P r M) (hlen : r.length ≤ (regs .x13).toNat) :
    Kp env live top ret regs m M' ∧
      AllocAt env.alloc M' h' (⟨P.toNat, alignSize (8 * (regs .x13).toNat)⟩ :: live) ∧
      Loc top regs P k M' ∧ Res P r M' := by
  have hw := E.win
  have hstk := E.stk
  have hsp := E.sp
  have wf := hw.winFacts
  unfold WinFacts at wf
  have hc0 := hA.1.2.2.1
  have hb := hc0.block _ (List.mem_cons_self ..)
  have hbot := hA.1.1
  have htp := hA.1.2.1
  simp only [Hole.stop] at hb
  have hla : 8 * (regs .x13).toNat ≤ alignSize (8 * (regs .x13).toNat) := by
    unfold alignSize; exact (le_max_left _ _).trans (le_alignUp _ 8 (by omega))
  -- every word written lies below the frame, or in the sponge: on the stack at or above `top`, or in a block in use
  have hW' : ∀ x, W x → (env.stackLimit.toNat ≤ x.toNat ∧ x.toNat < top.toNat - 176) ∨
      (top.toNat ≤ x.toNat ∧ x.toNat < 0xc0000000) ∨ (∃ b ∈ live, b.Mem x.toNat) := fun x hx => by
    rcases hW x hx with h | ⟨h1, h2⟩
    · exact .inl h
    · exact .inr (sponge_in E h1 h2)
  obtain ⟨hsv, hfr, -, hcd⟩ := hK
  have far : ∀ y : Word, top.toNat - 176 ≤ y.toNat → y.toNat < top.toNat → M'.getMem y = M.getMem y :=
    fun y h1 h2 => hF y fun hy => by
      rcases hW' y hy with h | h | ⟨b, hb', hm⟩
      · omega
      · omega
      · have := hc0.block b (List.mem_cons_of_mem _ hb')
        simp only [Hole.Mem, Hole.stop] at hm this; omega
  have inP : ∀ y : Word, P.toNat ≤ y.toNat → y.toNat < P.toNat + alignSize (8 * (regs .x13).toNat) →
      M'.getMem y = M.getMem y := fun y h1 h2 => hF y fun hy => by
    have ha := canon_apart hc0 (x := y.toNat) (by simp only [Hole.Mem, Hole.stop]; omega)
    rcases hW' y hy with h | h | ⟨b, hb', hm⟩
    · omega
    · omega
    · exact ha.2 b hb' hm
  have e : ∀ c q : Nat, c + q = 2 ^ 64 → q ≤ 176 → 0 < q → (top + BitVec.ofNat 64 c).toNat = top.toNat - q :=
    fun c q h1 h2 h3 => by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have kf : ∀ c q : Nat, c + q = 2 ^ 64 → q ≤ 176 → 0 < q →
      M'.getMem (top + BitVec.ofNat 64 c) = M.getMem (top + BitVec.ofNat 64 c) := fun c q h1 h2 h3 => by
    have := e c q h1 h2 h3; exact far _ (by omega) (by omega)
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩ := hsv
  obtain ⟨l0, l1, l2, l3, l4, l5⟩ := hL
  refine ⟨⟨⟨(kf _ 8 rfl (by omega) (by omega)).trans s1, (kf _ 16 rfl (by omega) (by omega)).trans s2,
    (kf _ 24 rfl (by omega) (by omega)).trans s3, (kf _ 32 rfl (by omega) (by omega)).trans s4,
    (kf _ 40 rfl (by omega) (by omega)).trans s5, (kf _ 48 rfl (by omega) (by omega)).trans s6,
    (kf _ 56 rfl (by omega) (by omega)).trans s7, (kf _ 64 rfl (by omega) (by omega)).trans s8,
    (kf _ 72 rfl (by omega) (by omega)).trans s9, (kf _ 80 rfl (by omega) (by omega)).trans s10,
    (kf _ 88 rfl (by omega) (by omega)).trans s11, (kf _ 96 rfl (by omega) (by omega)).trans s12,
    (kf _ 104 rfl (by omega) (by omega)).trans s13⟩, hfr.trans hF fun x hx => ?_, hst, hc.trans hcd⟩,
    allocAt_keep' hA hF fun x hx => ?_, ⟨(kf _ 176 rfl (by omega) (by omega)).trans l0,
      (kf _ 168 rfl (by omega) (by omega)).trans l1, (kf _ 160 rfl (by omega) (by omega)).trans l2,
      (kf _ 152 rfl (by omega) (by omega)).trans l3, (kf _ 144 rfl (by omega) (by omega)).trans l4,
      (kf _ 136 rfl (by omega) (by omega)).trans l5⟩, fun j hj => ?_⟩
  · rcases hW x hx with h | ⟨h1, h2⟩
    · exact HeapW.stack h.1 (by rw [hsp]; omega)
    · exact HeapW.out (.inr ⟨by rw [spongeAddr]; simp; omega, by rw [spongeAddr]; simp; omega⟩)
  · rcases hW' x hx with h | h | ⟨b, hb', hm⟩
    · exact ⟨by omega, fun g hg hgm => by
        have := hc0.hole g hg; simp only [Hole.Mem, Hole.stop] at hgm this; omega⟩
    · exact ⟨by omega, fun g hg hgm => by
        have := hc0.hole g hg; simp only [Hole.Mem, Hole.stop] at hgm this; omega⟩
    · have := hc0.block b (List.mem_cons_of_mem _ hb')
      simp only [Hole.Mem, Hole.stop] at hm this
      exact ⟨by omega, fun g hg hgm => (hc0.hole_live hg (List.mem_cons_of_mem _ hb')).not_mem hgm
        (by simp only [Hole.Mem, Hole.stop]; omega)⟩
  · rw [inP _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)]
    exact hR j hj

end Rv64mc.ProofF.Whir.SampleQueries
