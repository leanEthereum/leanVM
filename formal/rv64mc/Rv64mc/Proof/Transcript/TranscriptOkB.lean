/-
  Rv64mc.Proof.Transcript.TranscriptOkB

  The transcript's `ground` state for `MainSpecB`'s second contracts (no abort): `Sponge::absorb` asserts that no
  ground challenge waits (`assert!(self.ground.is_none())`), so a contract that absorbs must know it. The protocol
  dictates the state: a grind of nonzero bits (`Sponge::absorb_nonce`) leaves the challenge it drew as the ground one
  (`some`), and the next `Sponge::sample` takes it (`none`); every other step keeps it. A verifier that reads, absorbs
  or grinds only where the protocol does (a grind of nonzero bits is always followed by a sample) therefore meets
  `none` at every absorb.

  `Ground m a g`: the ground tag of the sponge at `a` (an `Option<E>` at offset `Layouts.Sponge.ground = 0`) is
  `Some`'s when `g`, `None`'s otherwise; `SpongeAt.ground_isSome` ties it to the Model's `SpongeRust.ground`.
  `TranscriptOk env m a g` is the transcript `TranscriptAtT` with ground state `g`.

  `HoldsT.within` asks the preconditions at a lower heap end (`Proof/Runtime/WinB`): the transcript and its proof
  are owned (`OwnedT`, so `Placed`), and the proof's stream buffer is `Placed` too (`StreamPlaced`: decoded before
  the verifier runs). `SpongeT.lower`, `TranscriptAtT.lower`.

  ## Main definitions

  * `Ground`, `TranscriptOk`, `StreamPlaced`

  ## Main results

  * `getMem_setMem_frame`, `owned_lt`, `SpongeAt.ground_isSome`, `SpongeT.lower`, `TranscriptAtT.lower`,
    `StreamPlaced.frame`, `nextKeep`
-/

import Rv64mc.Proof.Transcript.NextSafeT
import Rv64mc.Proof.Runtime.WinB
import Rv64mc.Core.HoldsB

namespace Rv64mc.Proof.Transcript.TranscriptOkB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT

variable {env : Env}

/-- **The ground state of the sponge at `a` is `g`**: a ground challenge waits iff `g`, the tag `Some`'s (`1`) or
    `None`'s (`0`). -/
def Ground (m : MachineState) (a : Word) : Bool → Prop
  | false => m.getMem a = 0#64
  | true => m.getMem a = 1#64

/-- **The transcript at `a`, for safety, with ground state `g`.** -/
def TranscriptOk (env : Env) (m : MachineState) (a : Word) (g : Bool) : Prop :=
  TranscriptAtT env m a ∧ Ground m a g

/-- The proof's stream buffer, of the transcript at `a`, empty or `Placed`. -/
def StreamPlaced (env : Env) (m : MachineState) (a : Word) : Prop :=
  (m.getMem (m.getMem (a + 328#64) + 0x10#64)).toNat = 0 ∨
    Placed env m (m.getMem (m.getMem (a + 328#64) + 8#64)) (16 * (m.getMem (m.getMem (a + 328#64) + 0x10#64)).toNat)

/-- A store into the `k` bytes of the frame below `top` misses an object below the heap's `NEXT` or at or above
    `top`. -/
theorem getMem_setMem_frame {M m : MachineState} {a top c v : Word} {k : Nat} (hc : 2 ^ 64 - k ≤ c.toNat)
    (ht : env.stackLimit.toNat + k ≤ top.toNat) (hn : (env.next m).toNat ≤ env.heapEnd.toNat)
    (ha : a.toNat < (env.next m).toNat ∨ top.toNat ≤ a.toNat) :
    (M.setMem (top + c) v).getMem a = M.getMem a :=
  MachineState.getMem_setMem_ne fun he => by
    have h := congrArg BitVec.toNat he
    have := env.layout
    rw [BitVec.toNat_add] at h
    omega

/-- An owned object's first word is below `NEXT` or at or above the stack top. -/
theorem owned_lt {m : MachineState} {top a : Word} {n : Nat} (h : env.Owned m top a n) (hn : 0 < n) :
    a.toNat < (env.next m).toNat ∨ top.toNat ≤ a.toNat := by
  rcases h.1 with h | h
  · exact .inl (by omega)
  · exact .inr h

/-- **The ground state is the Model's**: a sponge `SpongeAt` the Model's `r` has ground state `r.ground.isSome`. -/
theorem SpongeAt.ground_isSome {m : MachineState} {a : Word} {r : Model.SpongeRust} (h : SpongeAt m a r) :
    Ground m a r.ground.isSome := by
  have hg := h.ground
  cases hr : r.ground with
  | none =>
    simp only [hr, OptionEAt, Layouts.Sponge.ground, Layouts.OptionE.tagOffset, BitVec.add_zero] at hg
    exact hg
  | some e =>
    simp only [hr, OptionEAt, Layouts.Sponge.ground, Layouts.OptionE.tagOffset, BitVec.add_zero] at hg
    exact hg.1

/-- `SpongeT` at a heap end no lower than `NEXT`, for a sponge owned. -/
theorem SpongeT.lower {m : MachineState} {top a hE : Word} (h : SpongeT env m a) (ho : env.Owned m top a 328)
    (hlim : env.stackLimit.toNat ≤ top.toNat) (hn : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hle : (env.next m).toNat ≤ hE.toNat) : SpongeT (env.lowerHeap hE) m a := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, Runtime.WinB.InWin.lower h2 ?_ hn hle, h3, h4⟩
  rcases ho.1 with h | h
  · exact .inl h
  · exact .inr (by omega)

/-- `TranscriptAtT` at a heap end no lower than `NEXT`, for a transcript owned with its proof and its stream
    `Placed`. -/
theorem TranscriptAtT.lower {m : MachineState} {top a hE : Word} (h : TranscriptAtT env m a)
    (ho : OwnedT env m top a) (hsp : StreamPlaced env m a) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hn : (env.next m).toNat ≤ env.heapEnd.toNat) (hle : (env.next m).toNat ≤ hE.toNat) :
    TranscriptAtT (env.lowerHeap hE) m a := by
  obtain ⟨hs, hw, hap, hq8, hqw, hst⟩ := h
  have pl : ∀ {b n}, env.Owned m top b n → Placed env m b n := fun ho => by
    rcases ho.1 with h | h
    · exact .inl h
    · exact .inr (by omega)
  have ho1 : env.Owned m top a 328 := by
    obtain ⟨h1, h2⟩ := ho.1
    simp only [Layouts.Transcript.byteSize] at h1 h2
    exact ⟨by omega, by omega⟩
  refine ⟨SpongeT.lower hs ho1 hlim hn hle, Runtime.WinB.InWin.lower hw (pl ho.1) hn hle, hap, hq8,
    Runtime.WinB.InWin.lower hqw (pl ho.2) hn hle, ?_⟩
  unfold NextT.StreamWin at hst ⊢
  rcases hst with h0 | ⟨hw', ha'⟩
  · exact .inl h0
  · rcases hsp with h0 | hp
    · exact .inl h0
    · exact .inr ⟨Runtime.WinB.InWin.lower hw' hp hn hle, ha'⟩

/-- **`StreamPlaced` across a frame** whose writes miss the proof's address and the stream's words, the transcript
    owned with its proof: the words read kept, `NEXT` no lower. -/
theorem StreamPlaced.frame {m m' : MachineState} {top a : Word} {out : Word → Prop} (h : StreamPlaced env m a)
    (ho : OwnedT env m top a) (hf : env.Frame top out m m') (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hlim : env.stackLimit.toNat ≤ top.toNat) (hout : ¬ out (a + BitVec.ofNat 64 328))
    (hq : ∀ k, (k = 8 ∨ k = 16) → ¬ out (m.getMem (a + 328#64) + BitVec.ofNat 64 k)) :
    StreamPlaced env m' a := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := ho
  simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at h1 h2 h3 h4
  have e328 : m'.getMem (a + 328#64) = m.getMem (a + 328#64) :=
    getMem_owned_out hf hnx hlim ⟨h1, h2⟩ (by omega) hout
  have e8 := getMem_owned_out hf hnx hlim ⟨h3, h4⟩ (by omega) (hq 8 (by omega))
  have e16 := getMem_owned_out hf hnx hlim ⟨h3, h4⟩ (by omega) (hq 16 (by omega))
  have hn := hf.1
  unfold StreamPlaced Placed at h ⊢
  rw [e328]
  rw [e8, e16]
  omega

/-- **`Transcript::next` keeps the ground tag**: `NextSafeT`'s contract, the tag word kept, since `next` writes only
    its result's slot (apart from the transcript) and the stream offset (at `336`). -/
theorem nextKeep {p : Lprog (Op Reg) Reg} {i need : Nat} (h : NextSafeT.specT env p i need) :
    HoldsT env p i need (NextSafeT.PreT env)
      (fun regs m r' m' => NextSafeT.PostT env regs m r' m' ∧ m'.getMem (regs .x11) = m.getMem (regs .x11))
      Spec.Transcript.Next.Out :=
  Isa.TContract.mono h (fun _ _ _ _ h => h)
    (fun _ top regs m _ _ ⟨⟨he, hs, _, hn, hP, _⟩, _⟩ ⟨⟨ha, hf, hst', hK⟩, hc⟩ => by
      obtain ⟨⟨_, hT, -⟩, ⟨ho, -⟩, -, -, hA, -⟩ := hP
      have hlt := hT.lt
      simp only [Layouts.Transcript.byteSize, Layouts.ResultE.byteSize, Apart] at hA hlt ho
      have hk := getMem_owned_out (k := 0) hf hn (by omega) (he.2 ▸ ho) (by omega) (by
        simp only [Spec.Transcript.Next.Out, InRange, Layouts.ResultE.byteSize, not_or, BitVec.add_zero]
        refine ⟨by omega, fun he => ?_⟩
        have := congrArg BitVec.toNat he
        rw [toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)] at this
        simp only [Layouts.Transcript.stream_offset] at this
        omega)
      simp only [BitVec.add_zero] at hk
      exact ⟨⟨ha, hf, hst', hK, hk⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.Transcript.TranscriptOkB
