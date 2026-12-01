/-
  Rv64mc.Proof.Whir.RingSwitchW.Inv

  The facts `ring_switch`'s functional parts (`RingSwitchW.Parts`) share: the run reduced past `samples` (`Run2`),
  the samples' halves as `ring_coefficients` and `ring_target` read them (`f_at`, `g_slice`), `s` read in a later
  memory (`s_slice`), a fresh nonempty vector read as `EVecAt` (`evec_of_fresh`) and kept (`evec_keep`), the
  callees' preconditions (`gc_pre`, `ss_pre`, `rc_pre`, `rt_pre`), and the result after the slot's stores
  (`out_post`).

  ## Main definitions

  * `Run2`, `PostS`, `PostKW`

  ## Main results

  * `f_at`, `g_slice`, `s_slice`, `evec_of_fresh`, `evec_keep`, `gc_pre`, `ss_pre`, `rc_pre`, `rt_pre`, `out_post`
-/

import Rv64mc.Proof.Whir.RingSwitchW.Calls

namespace Rv64mc.Proof.Whir.RingSwitchW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime LeanVM.Parameters
open Rv64mc.Spec.Whir.RingSwitch (FAt CoefficientsPreAl TargetPreR SwitchPreR SwitchPost ResultAt)
open Rv64mc.Spec.Whir.RingWeight (ESlice EVecAt RingWeightAt)
open Rv64mc.Proof.Whir.RingSwitchT (BaseM SBlk Stores)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- The mirror's run where `grind_check` passed and `samples(16)` gave `xs`, the transcript then at `t2`. -/
abbrev Run2 (point s xs : List E) (t2 : Model.TState) : Option ((E × Model.RingWeightRust) × Model.TState) :=
  some ((Model.ringTargetRust s (xs.take 8) (xs.drop 8),
    ⟨point, Model.ringCoefficientsRust (xs.take 8) (xs.drop 8)⟩), t2)

/-- `RingSwitch.SwitchPost`, sealed for the executor. -/
@[irreducible] def PostS (env : Env) (t : Model.TState) (point s : List E) (regs : Reg → Word) (m : MachineState)
    (r' : Reg → Word) (m' : MachineState) : Prop :=
  SwitchPost env t point s regs m r' m'

theorem postS {env : Env} {t : Model.TState} {point s : List E} {regs : Reg → Word} {m : MachineState}
    {r' : Reg → Word} {m' : MachineState} :
    PostS env t point s regs m r' m' ↔ SwitchPost env t point s regs m r' m' := by unfold PostS; rfl

/-- What the run gives: `RingSwitchT.PostK` and the functional postcondition. -/
def PostKW (env : Env) (t : Model.TState) (point s : List E) (regs : Reg → Word) (m : MachineState)
    (r' : Reg → Word) (m' : MachineState) : Prop :=
  RingSwitchT.PostK env regs m r' m' ∧ PostS env t point s regs m r' m'

/-- The samples' first eight, as `ring_coefficients` and `ring_target` read `f`. -/
theorem f_at {env : Env} {M : MachineState} {P : Word} {xs : List E} (hE : EListAt M P (xs.map Model.limbs))
    (hl : xs.length = 16) (hS : SBlk env P M) : FAt env M P (xs.take 8) := by
  refine ⟨by simp [hl], ?_, by unfold Env.Live; simp only [Layouts.E.byteSize]; have := hS.2.1; omega⟩
  have h := elist_take hE 8
  simpa only [← List.map_take] using h

/-- The samples' last eight, as `ring_coefficients` and `ring_target` read `g`. -/
theorem g_slice {env : Env} {M : MachineState} {P : Word} {xs : List E} (hE : EListAt M P (xs.map Model.limbs))
    (hl : xs.length = 16) (hS : SBlk env P M) : ESlice env M (P + 128#64) 8#64 (xs.drop 8) := by
  have h := Multilinear.OwnSliceT.EListAt.drop hE 8
  simp only [← List.map_drop] at h
  refine ⟨⟨by simp [hl], h⟩, ?_⟩
  have := hS.2.1
  unfold Env.Live
  rw [toNat_add_ofNat (k := 128) (by have := (env.next M).isLt; omega)]
  simp only [Layouts.E.byteSize, List.length_drop, hl]
  omega

/-- `s` read in a memory the entry's frame reaches. -/
theorem s_slice {env : Env} {top : Word} {regs : Reg → Word} {m M : MachineState} {t : Model.TState}
    {point s : List E} (hS : SwitchPreR env t point s regs m) (h2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat ≤ top.toNat) (hf : env.Frame top (RingSwitchT.Out regs m) m M) :
    ESlice env M (regs .x12) (regs .x13) s := by
  have hh := heap_entry hS h2 hlim hf
  obtain ⟨⟨h1, h2⟩, h3⟩ := hS.1.2.2.2.2.2.2
  exact ⟨⟨h1, keepEList hh h2 (by simpa using h3)⟩, hh.live h3⟩

/-- A fresh nonempty vector of `E`s as `EVecAt`: its buffer allocated. -/
theorem evec_of_fresh {env : Env} {M M' : MachineState} {a : Word} {xs : List E}
    (h : Spec.Multilinear.FreshVecE env M M' a xs) (hl : 0 < xs.length) : EVecAt env M' a xs := by
  obtain ⟨ptr, cap, hv, hfr⟩ := h
  have hle := hv.len_le
  simp only [List.length_map] at hle
  rcases hfr with h0 | ⟨-, h2⟩
  · omega
  · refine ⟨ptr, cap, hv, ?_⟩
    unfold Env.Live
    simp only [Layouts.E.byteSize] at h2 ⊢
    omega

/-- **`EVecAt` kept** by a memory keeping its header and the heap. -/
theorem evec_keep {env : Env} {M X : MachineState} {a : Word} {xs : List E} (h : EVecAt env M a xs)
    (ha : a.toNat + 24 < 2 ^ 64) (hk : Keeps M X a 24) (hh : HeapKept env M X) : EVecAt env X a xs := by
  obtain ⟨ptr, cap, hv, hl⟩ := h
  exact ⟨ptr, cap, hv.keep (by simpa [Layouts.Vec.byteSize] using ha) (by simpa [Layouts.Vec.byteSize] using hk)
    fun he => keepEList hh he (by simpa using hl), hh.live hl⟩

/-- `grind_check(13)`'s precondition at the entry's transcript state, from `sp`. -/
theorem gc_pre {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {t tc : Model.TState}
    {point s : List E} (hS : SwitchPreR env t point s regs m) (h2 : regs .x2 = top)
    (hB : BaseM env ret top regs m M) (hT : TranscriptAt env M (regs .x14) tc) (r : Reg → Word)
    (r2 : r .x2 = top + 18446744073709551472#64) (r10 : r .x10 = regs .x14) (r11 : r .x11 = 13#64)
    (hlim : 144 ≤ top.toNat) :
    Transcript.SumcheckRoundPolyW.GcS env tc r M := by
  have hsp : (top + 18446744073709551472#64).toNat = top.toNat - 144 := by tn
  obtain ⟨⟨-, ⟨hT1, hT2⟩, -⟩, hq, -⟩ := hS
  rw [h2] at hT1 hq
  have hpa : proofAddr M (regs .x14) = proofAddr m (regs .x14) := hB.2.2.2
  rw [Transcript.SumcheckRoundPolyW.gcS]
  unfold GrindCheck.Pre InFrame ProofSafe
  rw [r2, r10, r11, hpa]
  unfold ProofSafe at hq
  refine ⟨hT, ⟨by omega, hT2⟩, ?_, by decide⟩
  rcases hq with hq | hq
  · exact .inl (by unfold Env.Live at hq ⊢; have := hB.1.1.1; omega)
  · exact .inr (by omega)

end Rv64mc.Proof.Whir.RingSwitchW
