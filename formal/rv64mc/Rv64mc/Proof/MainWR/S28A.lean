/-
  Rv64mc.Proof.MainWR.S28A

  `main`'s combined part `S28WR` to label 47 (`s28aWR`): `MainT.s28`'s run to the bytecode's move; `Bytecode::new`'s
  error niche returns `1`, not accepted (`MainW.x254W_one`, `MainW.not_mainAcc`); otherwise the `MainW` half as
  `MainW.s28aW` closes it (`bytecodeAt_move`) and the `MainB` half as `MainB.s28aB` does (`BcW.move`).

  ## Main definitions

  * `I47WR`

  ## Main results

  * `s28aWR`
-/

import Rv64mc.Proof.MainWR.Defs
import Rv64mc.Proof.MainW.S28A

namespace Rv64mc.Proof.MainWR

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.MainDecode
open Rv64mc.Proof.WalkT (Inv Goes offs slots)
open Rv64mc.Proof.MainT (Mem sp Grow I47 i47_of st1 X254)
open Rv64mc.Proof.MainB (DecodeAt MPartB I47B BcW.move s28_hw s28_kh)
open Rv64mc.Proof.MainW (I47W X254W x254W_one not_mainAcc bytecodeAt_move)
open Rv64mc.Gen.Main (Link tmpl)

variable {env : Env}

/-- Label 47 (pc 94) for both halves. -/
abbrev I47WR (words : List Word) : Inv := cj (I47W words) (I47B words)

/-- **`S28WR` to label 47**: `Bytecode::new`'s error niche returns `1` (`X254W`, not accepted); otherwise the
    bytecode moved, with both halves' facts. -/
theorem s28aWR (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) {need : Nat}
    (hn : 416 ≤ need) (words : List Word) :
    MPartB env words p i need 56 (I28WR words) [(94, I47WR words), (508, X254W words)] := by
  intro Q ret top rest regs m hstk hal hW h2 hC houts R M hI
  have g47 : Goes env p i Q ret top rest regs m 94 (I47WR words) := houts (94, I47WR words) (by simp)
  have g254 : Goes env p i Q ret top rest regs m 508 (X254W words) := houts (508, X254W words) (by simp)
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  obtain ⟨⟨-, -, -, hnx⟩, -, -, -⟩ := hC
  obtain ⟨⟨⟨hR, hM, hRB, hres⟩, bc, ⟨pos, hD⟩, hbr⟩, ⟨-, ⟨bc', pos', hD', hbud⟩, hbw⟩⟩ := hI
  have hR' : R .x2 = top + 18446744073709551200#64 := hR
  clear hR houts
  have hlay := env.layout
  have htop := hW.top_le
  have hW' : Windows env (top + 18446744073709551200#64) M :=
    (hW.after hM.2.1 hM.1.1).callee (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  have e432 : (top + 18446744073709551432#64).toNat = top.toNat - 184 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e288 : (top + 18446744073709551288#64).toNat = top.toNat - 328 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e0 : top + 18446744073709551432#64 + BitVec.ofNat 64 0 = top + 18446744073709551432#64 := BitVec.add_zero _
  rv_introT hR'
  rv_symT hp stop [94, 508] with [hlim]
  · exact g254 _ _ (x254W_one ⟨rfl, hM, .inr rfl⟩ rfl (not_mainAcc hD hbr hc))
  · rcases hres with h | ⟨hv, hb⟩
    · exact absurd h hc
    have hbw' := hbw.resolve_left hc
    obtain ⟨bm, hbm, hbA⟩ : ∃ bm, Model.newRust (bc.map BF64.toBitVec) = some bm ∧
        Spec.Walk.BytecodeAt env M (top + 18446744073709551432#64) bm := by
      cases e : Model.newRust (bc.map BF64.toBitVec) with
      | none =>
        rw [e] at hbr; simp only [Spec.Bytecode.New.ResultBytecodeAt, e0] at hbr; exact absurd hbr hc
      | some bm =>
        rw [e] at hbr; simp only [Spec.Bytecode.New.ResultBytecodeAt, e0] at hbr; exact ⟨bm, rfl, hbr.2⟩
    clear hc hbr hbw
    have hnM : 0x20000000 ≤ (env.next M).toNat := by have := hM.next_le; rw [hnx] at this; exact this
    have hnxM : (env.next M).toNat ≤ env.heapEnd.toNat := hM.1.2.1
    refine g47 _ _ ⟨⟨?_, bc, ⟨bm, hbm, ?_⟩, pos, ?_⟩, ?_, ?_, bc', pos', ?_, ?_⟩
    · refine i47_of rfl ?_ hlim htop hal hnM hRB ?_ ?_ hv hb ?_ ?_ ?_
      · iterate 8 refine st1 ?_ hlim
        exact ⟨hM, Grow.refl M⟩
      all_goals simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
    · refine bytecodeAt_move hbA ?_ (by omega) (by omega) (by omega) (by omega) ?_ (s28_hw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      · iterate 8 refine Grow.setMem_stack ?_ hnxM (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        exact Grow.refl M
      · intro x h1 _
        rw [e432] at h1
        simp (disch := rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) only [s28_kh]
      all_goals simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
    · simp (disch := decide) only [Transcript.getMem_setMem_off]
      exact hD
    · refine i47_of rfl ?_ hlim htop hal hnM hRB ?_ ?_ hv hb ?_ ?_ ?_
      · iterate 8 refine st1 ?_ hlim
        exact ⟨hM, Grow.refl M⟩
      all_goals simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
    · refine BcW.move hbw' hv hb ?_ (by omega) (by omega) (by omega) (by omega) ?_ (s28_hw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      · iterate 8 refine Grow.setMem_stack ?_ hnxM (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        exact Grow.refl M
      · intro x h1 _
        rw [e432] at h1
        simp (disch := rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) only [s28_kh]
      all_goals simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
    · simp (disch := decide) only [Transcript.getMem_setMem_off]
      exact hD'
    · simp (disch := exact Tactic.ne_of_toNat (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)) only
        [Tactic.next_setMem]
      exact hbud

end Rv64mc.Proof.MainWR

/-- info: 'Rv64mc.Proof.MainWR.s28aWR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainWR.s28aWR
