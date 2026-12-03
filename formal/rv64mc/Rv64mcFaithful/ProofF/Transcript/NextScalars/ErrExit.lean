/-
  Rv64mcFaithful.ProofF.Transcript.NextScalars.ErrExit

  **The stream exhausted inside `next_scalars`' loop** (labels 150 to 165, then the epilogue): from the cut `Er`,
  `Err(StreamExhausted)` stored at `sret` (the niche `2^64 - 1`, then `2`), the buffer freed (the inlined
  `GlobalAlloc::dealloc`: `deallocate` through its site contract `DeallocSpecTC.site`, then `used -= size`), and the
  return with the contract's `none` post and the live set as at entry.

  ## Main results

  * `err_exit`
-/

import Rv64mcFaithful.ProofF.Transcript.NextScalars.Loop

namespace Rv64mc.ProofF.Transcript.NextScalars

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.ProofF.Auto (AllocAtS)
open Rv64mc.GenF.Verifier.Transcript.Transcript.NextScalars (Link tmpl)
open Rv64mc.ProofF.Runtime.FromElemOpt (keepA_of_unw apart_of_unw heapW_of_blk)

set_option rv_sym.heap true in
/-- **The exhausted stream's exit** (labels 150 to 165, then `ret_ok`): from `Er`, `Err(StreamExhausted)` at `sret`,
the buffer freed, the contract's return. -/
theorem err_exit {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hae : env.alloc = AllocEnv.image) {needF : Nat} (hDe : DeallocSpecTC env p L.deallocate.idx needF)
    {A : Word} (hAd : A.toNat = env.alloc.heap)
    {live bs : List Hole} {τ : Nat} {t : Model.TState} {Q : State rvIsa → Prop} {ret top : Word}
    {rest : List Lprog.Frame} {regs : Reg → Word} {m : MachineState}
    (C : Cx env live bs top regs m) (h2 : regs .x2 = top)
    (hnF : env.stackLimit.toNat + (160 + needF) ≤ top.toNat)
    (hk : ∀ r' m', HoldsTH.post env (fun regs m _ m' => Post env t bs live τ regs m m')
      (HeapW env live [] Out) ret top regs m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    {R : Reg → Word} {M : MachineState} (hE : Er env live τ A ret top regs m t R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 300, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨j, xs, g', Qw, hRr, hS, hcap, hQs, hj1, hjn, hnone, hnf, hB, hF⟩ := hE
  obtain ⟨hW, hroom, hal, -, -, -, hs8, hsw, hsst, -, -, -, -, -, -, -, -, -, -, huS⟩ := id C
  obtain ⟨hA, hhi, hfr, hQ8, hQb, hQt, hlen, hel⟩ := hB
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env hW
  have hcc := le_collectCap hj1 (by omega : j < 2 ^ 64)
  have halg := le_alignSize (16 * collectCap j)
  have hbk := hA.1.2.2.1.block _ (List.mem_cons_self ..)
  rw [hA.1.1, hA.1.2.1] at hbk
  simp only [Hole.stop] at hbk
  have hc60 : collectCap j < 2 ^ 60 := by omega
  have hsl : ∀ y : Word, (regs .x10).toNat ≤ y.toNat → y.toNat < (regs .x10).toNat + 24 → Auto.KeepA env g' y :=
    fun y h1 h2 => keepA_of_unw hA.1 (fun b hb => List.mem_cons_of_mem _ hb) (huS y h1 h2)
  have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_lt (by omega)
  have e160 : (top + 18446744073709551456#64).toNat = top.toNat - 160 := toNat_neg rfl (by omega)
  obtain ⟨l', hd', -, -, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 (List.mem_cons_self ..)
  have hgD := hDe.site hae (b := ⟨Qw.toNat, alignSize (16 * collectCap j)⟩) (lv := _ :: live)
    (List.mem_cons_self ..) (List.erase_cons_head ..) hd' hAd
  have hWM : WindowsH env top M := hF.2.2.1
  have hstM : env.Static M := hF.2.1
  rv_introT hRr
  rv_symTH hp stop [270] with [hL] using [hgD]
  -- the capacity is not zero
  · exfalso
    rw [hcap] at *
    have := congrArg BitVec.toNat ‹BitVec.ofNat 64 (collectCap j) = 0#64›
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    simp at this
    omega
  · exact AllocAtS.intro (Auto.allocAt_setMem (Auto.allocAt_setMem hA (hsl (regs .x10) le_rfl (by omega)))
      (hsl (regs .x10 + 8#64) (by omega) (by omega)))
  · change alignSize (M.getMem (top + 18446744073709551464#64) <<< 4).toNat = alignSize (16 * collectCap j)
    have e : (BitVec.ofNat 64 (collectCap j) <<< 4).toNat = 16 * collectCap j := by
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (by omega : collectCap j < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hcap, e]
  -- the return
  have hAs : A.toNat < env.staticLo.toNat ∨ env.staticHi.toNat ≤ A.toNat := by omega
  have hnS : ∀ y : Word, env.stackLimit.toNat ≤ y.toNat → top.toNat - 160 ≤ y.toNat →
      ¬ StepW env live (top + 18446744073709551456#64) y := fun y h1 h2 h => by
    rcases h with h | h | h | ⟨ha, hb, -⟩
    · rw [e160] at h; omega
    · exact h
    · omega
    · omega
  have hSW : ∀ {O : (Reg → Word) → MachineState → Word → Prop} (y : Word),
      StepW env live (top + 18446744073709551456#64) y → HeapW env live [] O regs m y := fun y h =>
    h.heapW (fun b hb _ => hb) (by rw [h2, e160]; omega)
  have hFW : FrameW (fun y => StepW env live (top + 18446744073709551456#64) y ∨
      ((regs .x10).toNat ≤ y.toNat ∧ y.toNat < (regs .x10).toNat + 24) ∨ y = A) M
      (m1.setMem A (m1.getMem A - r1 .x11)) := fun y hy => by
    simp only [not_or] at hy
    obtain ⟨hy1, hy2, hy3⟩ := hy
    rw [MachineState.getMem_setMem_ne hy3, hret1_14 y hy1,
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e8]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  have hK2 : ∀ y : Word, (regs .x10).toNat ≤ y.toNat → y.toNat < (regs .x10).toNat + 24 →
      (m1.setMem A (m1.getMem A - r1 .x11)).getMem y =
        ((M.setMem (regs .x10) 18446744073709551615#64).setMem (regs .x10 + 8#64) 2#64).getMem y := fun y h1 h3 => by
    rw [MachineState.getMem_setMem_ne (fun h => huS y h1 h3 (HeapW.static (by rw [h, hAd])
      (by rw [h, hAd]; omega))), hret1_14 y fun h => huS y h1 h3 (hSW y h)]
  have hcode : (m1.setMem A (m1.getMem A - r1 .x11)).code = M.code := by
    simp only [MachineState.code_setMem] at hret1_19 ⊢; exact hret1_19
  have hS' : Saves ret top regs (m1.setMem A (m1.getMem A - r1 .x11)) := saves_keep hS fun c hc => by
    have e : (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := by
      rw [BitVec.toNat_add]; have := c.isLt; omega
    refine hFW _ ?_
    rintro (h | h | h)
    · exact hnS _ (by rw [e]; omega) (by rw [e]; omega) h
    · rw [e] at h; omega
    · rw [h] at e; omega
  have hF' : Frame env live top regs m (m1.setMem A (m1.getMem A - r1 .x11)) := by
    refine ⟨fun y hy => (hFW y ?_).trans (hF.1 y hy), env.static_frameW hstM hFW fun a ha => ?_,
      hWM.after hcode, hcode.trans hF.2.2.2⟩
    · rintro (h | h | h)
      · exact hy (hSW y h)
      · exact hy (HeapW.out (.inl h))
      · exact hy (HeapW.static (by rw [h, hAd]) (by rw [h, hAd]; omega))
    · rcases ha with (h | h | h | ⟨ha, hb, -⟩) | h | h
      · rw [e160] at h; omega
      · exact h.elim
      · omega
      · omega
      · omega
      · rw [h]; exact hAs
  refine ret_ok hp h2 hroom hal hk ⟨by rw [Tactic.rf_get_x2], hS', ⟨_, live, hret1_18.get,
    ⟨fun b hb _ => hb, fun b hb hbl => absurd hb hbl⟩, ?_⟩, hF'⟩
  show match (Model.TM.nextScalars (regs .x12).toNat).run t with
    | some (vs, t') => _ | none => _
  rw [hnone]
  refine ⟨List.Perm.refl _, ⟨rfl, ?_⟩, ?_, hnf⟩
  · simp only [GenF.Layouts.ResultVecE.tagOffset, GenF.Layouts.ResultVecE.Err.tag]
    rw [BitVec.add_zero, hK2 _ le_rfl (by omega), MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_eq]
  · simp only [GenF.Layouts.ResultVecE.Err.f0, GenF.Layouts.VerifierError.StreamExhausted.tag]
    rw [show (BitVec.ofNat 64 8 : Word) = 8#64 from rfl, hK2 _ (by omega) (by omega), MachineState.getMem_setMem_eq]

end Rv64mc.ProofF.Transcript.NextScalars
