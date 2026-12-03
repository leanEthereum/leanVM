/-
  Rv64mcFaithful.ProofF.Whir.SampleQueries.Fin

  `sample_queries`' exit (label 140, program counter 280): the result's header read from the frame and stored into
  the slot (`Ok`: its capacity is the niche tag's other value), the epilogue, the return, which gives the contract's
  postcondition where the Model succeeds (`fin_post`: the slot lies above the heap and apart from the sponge).

  ## Main definitions

  * `FinS`

  ## Main results

  * `fin_post`, `fin`
-/

import Rv64mcFaithful.ProofF.Whir.SampleQueries.Entry

namespace Rv64mc.ProofF.Whir.SampleQueries

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.Spec.Transcript (SpongeAt)
open Rv64mc.GenF.Verifier.Whir.SampleQueries (Link tmpl)

/-- **The exit** (label 140): the Model's positions `qs` and next state `tf`, the result's header in the frame, its
words at `P`, its block (if any) new and ending below `τ` plus the peak, the sponge `tf`'s. -/
def FinS (env : EnvH) (t : Model.TState) (live : List Hole) (τ : Nat) (top ret : Word) (regs : Reg → Word)
    (m : MachineState) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551440#64 ∧ Kp env live top ret regs m M ∧
    ∃ (P : Word) (qs : List Word) (tf : Model.TState) (bufs : List Hole) (h' : LHeap),
      (Model.sampleQueriesRust (regs .x12) (regs .x13).toNat).run t = some (qs, tf) ∧ Loc top regs P qs.length M ∧
      Res P qs M ∧ SpongeAt M (spg regs) tf.sponge ∧ qs.length ≤ (regs .x13).toNat ∧
      P.toNat + 8 * (regs .x13).toNat < 2 ^ 64 ∧ BufH P (8 * (regs .x13).toNat) bufs ∧
      AllocAt env.alloc M h' (bufs ++ live) ∧ ∀ b ∈ bufs, b ∉ live ∧ b.stop ≤ τ + queriesP regs m

/-- **The header stored into the slot gives the postcondition**. -/
theorem fin_post {env : EnvH} {t : Model.TState} {live : List Hole} {τ : Nat} {top : Word} {regs r' : Reg → Word}
    {m M : MachineState} {P : Word} {qs : List Word} {tf : Model.TState} {bufs : List Hole} {h' : LHeap}
    (hstk : env.stackLimit.toNat + 176 ≤ top.toNat) (hw : WindowsH env top m) (hsp : regs .x2 = top)
    (hpre : QueriesPre env t live [] τ regs m)
    (hrun : (Model.sampleQueriesRust (regs .x12) (regs .x13).toNat).run t = some (qs, tf))
    (hR : Res P qs M) (hS : SpongeAt M (spg regs) tf.sponge) (hle : qs.length ≤ (regs .x13).toNat)
    (hpc : P.toNat + 8 * (regs .x13).toNat < 2 ^ 64) (hb : BufH P (8 * (regs .x13).toNat) bufs)
    (hA : AllocAt env.alloc M h' (bufs ++ live)) (hbs : ∀ b ∈ bufs, b ∉ live ∧ b.stop ≤ τ + queriesP regs m) :
    let M3 := ((M.setMem (regs .x10) (regs .x13)).setMem (regs .x10 + 8#64) P).setMem (regs .x10 + 16#64)
      (BitVec.ofNat 64 qs.length)
    FrameW (fun a => (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + 24) M M3 ∧
      HeapPost env.alloc live [] τ (queriesP regs m) (QueriesPost t live [] τ regs m r' M3) M3 := by
  intro M3
  have wf := hw.winFacts
  unfold WinFacts at wf
  obtain ⟨-, ⟨hs8, hs1, hs2⟩, -, -, -, hd, -, hap⟩ := hpre
  rw [hsp] at hs1 hd
  simp only [GenF.Layouts.ResultVecU64.byteSize] at hs2 hap
  have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
  have hF : FrameW (fun a => (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + 24) M M3 :=
    (((FrameW.refl _ _).setMem ⟨le_refl _, by omega⟩).setMem ⟨by omega, by omega⟩).setMem ⟨by omega, by omega⟩
  have hA3 := allocAt_keep hA hF fun a ha => ⟨by have := ha.1; omega, by have := ha.1; omega⟩
  refine ⟨hF, h', bufs ++ live, hA3, ⟨fun b hb _ => List.mem_append_right _ hb, fun b hb hbl => ?_⟩, ?_⟩
  · rcases List.mem_append.1 hb with hb | hb
    · exact (hbs b hb).2
    · exact absurd hb hbl
  simp only [QueriesPost, hrun]
  have hwh := sponge_where hS hd
  refine ⟨⟨bufs, ?_, List.Perm.refl _, fun b hb => (hbs b hb).1⟩,
    sponge_keep hS hF (fun x h1 h2 h => by
      unfold Rv64mc.Spec.Transcript.Apart at hap; simp only [GenF.Layouts.Sponge.byteSize] at h1 h2 hap; omega)
      (by unfold spg at hwh; rcases hwh with h | h <;> omega)⟩
  -- the buffer lies in the heap where it holds a word
  have hin : ∀ k, k < qs.length → env.alloc.bottom ≤ P.toNat + 8 * k ∧ P.toNat + 8 * k + 8 ≤ env.alloc.top := by
    intro k hk
    rcases hb with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs'⟩
    · omega
    · have hk' := hA.1.2.2.1.block b (by simp)
      have hbot := hA.1.1
      have htp := hA.1.2.1
      have hal : 8 * (regs .x13).toNat ≤ alignSize (8 * (regs .x13).toNat) := by
        unfold alignSize; exact (le_max_left _ _).trans (le_alignUp _ 8 (by omega))
      simp only [Hole.stop] at hk'
      omega
  refine ⟨(regs .x13).toNat, P, bufs, List.replicate qs.length [], ?_, ?_, ?_, hle, (regs .x13).isLt, hpc, hb,
    by simp, fun k hk _ => ⟨?_, by simp⟩, by simp⟩
  · simp only [GenF.Layouts.ResultVecU64.Ok.f0, GenF.Layouts.Vec.cap, BitVec.add_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, M3]
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
  · have e8' : (regs .x10 + BitVec.ofNat 64 8).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
    simp only [GenF.Layouts.ResultVecU64.Ok.f0, GenF.Layouts.Vec.ptr, BitVec.add_zero, M3]
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
  · simp only [GenF.Layouts.ResultVecU64.Ok.f0, GenF.Layouts.Vec.len, BitVec.add_zero, M3]
    rw [MachineState.getMem_setMem_eq]
  · have hk' := hin k hk
    have ep : (P + BitVec.ofNat 64 (8 * k)).toNat = P.toNat + 8 * k := toNat_add_ofNat (by omega)
    exact (hF (P + BitVec.ofNat 64 (8 * k)) fun h => by simp only at h; omega).trans (hR k hk)

end Rv64mc.ProofF.Whir.SampleQueries

namespace Rv64mc.ProofF.Whir.SampleQueries

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.Spec.Transcript (SpongeAt)
open Rv64mc.GenF.Verifier.Whir.SampleQueries (Link tmpl)

set_option rv_sym.heap true in
/-- **The exit** (label 140): the header into the slot, the epilogue, the return. -/
theorem fin {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needD : Nat} {t : Model.TState}
    {live : List Hole} {τ : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (E : Ent env p i L needD t live τ Q ret top rest regs m) :
    ∀ R M, FinS env t live τ top ret regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 280, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hF
  have hp := E.hp
  have hL := E.hL
  have hw := E.win
  have hstk := E.stk
  obtain ⟨h2, ⟨hsv, hfr, hst, hcd⟩, P, qs, tf, bufs, h', hrun, ⟨l0, l1, l2, l3, l4, l5⟩, hR, hS, hle, hpc, hb, hA,
    hbs⟩ := hF
  have hX : True → _ := fun _ => fin_post (r' := R) (by omega) hw E.sp E.pre hrun hR hS hle hpc hb hA hbs
  clear hR hS hb hA hbs
  rv_introT h2
  rv_symTH hp with [hL]
  rw [l0, l3, l4, l5]
  obtain ⟨hF3, hpost⟩ := hX trivial
  obtain ⟨-, ⟨-, hs1, hs2⟩, -⟩ := E.pre
  rw [E.sp] at hs1
  simp only [GenF.Layouts.ResultVecU64.byteSize] at hs2
  obtain ⟨-, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩ := hsv
  have hsl := hw.stackLimit_ge
  have hlay := env.layout
  have wf := hw.winFacts
  unfold WinFacts at wf
  have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
  refine E.hk _ _ ⟨⟨⟨rfl, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩,
    hfr.trans hF3 fun a ha => HeapW.out (.inl ⟨ha.1, by simp only [GenF.Layouts.ResultVecU64.byteSize]; omega⟩),
    EnvH.static_setMem (EnvH.static_setMem (EnvH.static_setMem hst (.inr (by omega))) (.inr (by omega)))
      (.inr (by omega)), hpost⟩, by simp only [MachineState.code_setMem, hcd]⟩

end Rv64mc.ProofF.Whir.SampleQueries
