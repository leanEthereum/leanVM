/-
  Rv64mc.Proof.Transcript.NextErrB

  `Transcript::next`'s error word: where its result's tag is not `Ok`'s `0`, the word after it is `2`, the
  discriminant of `VerifierError::StreamExhausted`, the only error `next` returns (`ErrTwo`). `err` walks `next` from
  `NextSafeT.PreS` as `NextSafeT.safe` does; `totalE` is `NextSafeT.total` with `ErrTwo` besides (`HoldsT.and_post`).
  `next_scalars` reads it through `next_scalar` and its iterator: the error goes into the shunt's residual, whose
  `Ok` niche is `-1`, so an iterator returning `None` with the residual still `-1` has exhausted its range.

  ## Main definitions

  * `ErrTwo`, `specE`

  ## Main results

  * `err`, `totalE`
-/

import Rv64mc.Proof.Transcript.NextSafeT
import Rv64mc.Core.HoldsTComb

namespace Rv64mc.Proof.Transcript.NextErrB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.WinT
open Rv64mc.Proof.Transcript.NextSafeT (PreT PostT PreS)
open Rv64mc.Gen.Verifier.Transcript.Transcript.Next (Link tmpl)

/-- Where the result's tag at `a0` is not `Ok`'s `0`, its next word is `2` (`VerifierError::StreamExhausted`). -/
def ErrTwo (regs : Reg → Word) (m' : MachineState) : Prop :=
  m'.getMem (regs .x10) ≠ 0#64 → m'.getMem (regs .x10 + 8#64) = 2#64

/-- **`Transcript::next` with its error word**: `NextSafeT.specT`'s `PreT` to `PostT` and `ErrTwo`. -/
def specE (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) (fun regs m r' m' => PostT env regs m r' m' ∧ ErrTwo regs m') Next.Out

set_option rv_sym.heap true in
/-- **`Transcript::next` stores `2` after a tag not `0`**, from `PreS`: `NextSafeT.safe`'s walk. -/
theorem err (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (need : Nat) :
    HoldsT env p i need (PreS env) (fun regs _ _ m' => ErrTwo regs m') Next.Out := by
  rv_autoT hp
  all_goals
    simp only [Layouts.ResultE.byteSize, Layouts.Transcript.byteSize] at hpre_6 hpre_8
    have hW : InWin env (regs .x10) 24 := hpre_8
    have hT : InWin env (regs .x11) 360 := hpre_6
    have hlt := hW.lt
    have n0 : regs .x10 ≠ env.nextAddr := hW.ne_next (Nat.le_refl _) (by omega)
    have n8 : regs .x10 + 8#64 ≠ env.nextAddr := hW.ne_next_add (by omega)
    have o0 : Next.Out regs m (regs .x10) := Or.inl ⟨Nat.le_refl _, by simp only [Layouts.ResultE.byteSize]; omega⟩
    have o8 : Next.Out regs m (regs .x10 + 8#64) := Or.inl (by
      simp only [InRange, Layouts.ResultE.byteSize]; rw [toNat_add_ofNat (by omega)]; omega)
  -- past the stream: `Err` stored
  · exact Tactic.frame_out (Tactic.frame_out (Env.Frame.refl hpre_5) o0 n0) o8 n8
  -- within it: the element's two doublewords, then `Ok` and the offset stored
  all_goals
    have hlt : (MachineState.getMem m (regs .x11 + 336#64)).toNat <
        (MachineState.getMem m (MachineState.getMem m (regs .x11 + 328#64) + 16#64)).toNat := by
      rw [BitVec.lt_def] at hc; omega
    obtain ⟨hS, hSa⟩ := hpre_12.resolve_left (by omega)
    have hx := elem_toNat (s := 4) (q := MachineState.getMem m (MachineState.getMem m (regs .x11 + 328#64) + 8#64))
      (o := MachineState.getMem m (regs .x11 + 336#64)) (by have := hS.lt; omega)
    have hd0 := hS.dword hpre_14 hSa hx (by omega) (by omega)
    have hd8 := hS.dword_add hpre_14 hSa hx (k := 8) (by omega) (by omega)
  · exact hd8.1
  · exact hd8.2
  · exact hd0.1
  · exact hd0.2
  · have o16 : Next.Out regs m (regs .x10 + 16#64) := Or.inl (by
      simp only [InRange, Layouts.ResultE.byteSize]; rw [toNat_add_ofNat (by omega)]; omega)
    exact Tactic.frame_out (Tactic.frame_out (Tactic.frame_out (Tactic.frame_out (Env.Frame.refl hpre_5)
      (Or.inr rfl) (hT.ne_next_add (by omega))) o16 (hW.ne_next_add (by omega))) o0 n0) o8 n8
  · exact fun h => absurd rfl h

/-- **`Transcript::next` with its error word**: `NextSafeT.total` and `err`. -/
theorem totalE (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (need : Nat) : specE env p i need :=
  HoldsT.and_post (NextSafeT.total env p i L hp need) (HoldsT.mono_stop (Isa.TContract.mono (err env p i L hp need)
    (fun _ _ _ _ ⟨⟨he, hs, hst, hn, hP, hal⟩, hW⟩ => ⟨⟨he, hs, hst, hn,
      ⟨hP.1.2.1, hP.1.1.1, hP.2.2.1, hP.2.2.2.1, hP.1.2.2.2.2.1, hP.1.2.2.2.1, hP.1.2.2.2.2.2⟩, hal⟩, hW⟩)
    (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ h => h.elim)

end Rv64mc.Proof.Transcript.NextErrB

/-- info: 'Rv64mc.Proof.Transcript.NextErrB.totalE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Transcript.NextErrB.totalE
