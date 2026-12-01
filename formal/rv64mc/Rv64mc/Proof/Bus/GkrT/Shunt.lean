/-
  Rv64mc.Proof.Bus.GkrT.Shunt

  The `GenericShunt::next` over `next_scalars` (171) at `verify_gkr_grand_products`' two calls, sealed
  (`ss_sealed`): from the slot `S` and the shunt `H` in the frame, the shunt's transcript, size word (`sp + 0x68`) and
  residual (`sp + 0xf8`) words, and `BaseM`, to `BaseM`, the frame kept but for the slot, the start word and the
  residual (`FKeepP`), and `ShuntScalarsT.Adv` with the vector's words `VecOk`.

  ## Main definitions

  * `SsPre`, `SsOut`, `SsPost`

  ## Main results

  * `ss_sealed`, `fk_ss`, `kp_above`
-/

import Rv64mc.Proof.Bus.GkrT.Head
import Rv64mc.Proof.Bus.ShuntScalarsT

namespace Rv64mc.Proof.Bus.GkrT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-- The shunt's `next` at a call, sealed: the stack pointer, the slot `S`, the shunt `H` holding the transcript, the
    size word's address `sp + 0x68` and the residual's `sp + 0xf8`; `BaseM`. -/
@[irreducible] def SsPre (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (S H : Word)
    (r : Reg → Word) (M' : MachineState) : Prop :=
  r .x2 = top + 18446744073709551200#64 ∧ r .x10 = S ∧ r .x11 = H ∧ M'.getMem H = regs .x12 ∧
    M'.getMem (H + 8#64) = top + 18446744073709551304#64 ∧ M'.getMem (H + 32#64) = top + 18446744073709551448#64 ∧
    BaseM env ret top regs m M'

/-- What the shunt's `next` may write of the frame: the slot, the start word, the residual. -/
def SsOut (top S H : Word) (x : Nat) : Prop :=
  (S.toNat ≤ x ∧ x < S.toNat + 24) ∨ x = H.toNat + 16 ∨ (top.toNat - 168 ≤ x ∧ x < top.toNat - 152)

/-- After the shunt's `next`, sealed: `BaseM`, the frame kept but `SsOut`, the function's heap kept,
    `ShuntScalarsT.Adv` with the vector's
    words `VecOk`. -/
@[irreducible] def SsPost (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (S H : Word)
    (_r : Reg → Word) (M' : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  BaseM env ret top regs m m' ∧ FKeepP top (SsOut top S H) M' m' ∧ HKeep env m M' m' ∧
    (¬ M'.getMem (H + 16#64) < M'.getMem (H + 24#64) → m'.getMem S = 18446744073709551615#64) ∧
    (M'.getMem (H + 16#64) < M'.getMem (H + 24#64) → m'.getMem (H + 16#64) = M'.getMem (H + 16#64) + 1#64) ∧
    (m'.getMem S ≠ 18446744073709551615#64 →
      VecOk env m' (m'.getMem S) (m'.getMem (S + 8#64)) (m'.getMem (S + 16#64)))

/-- **The shunt's `next` at a call**, from `SsPre` to `SsPost`, for a slot `S` and a shunt `H` of the frame, apart
    from each other and the shunt from the residual. -/
theorem ss_sealed {p : Lprog (Op Reg) Reg} {j needN : Nat} (hss : ShuntScalarsT.specT env p j needN)
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 416 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) {S H : Word} (kS kH : Nat)
    (eS : S.toNat = top.toNat - 416 + kS) (eH : H.toNat = top.toNat - 416 + kH) (hkS : kS + 24 + 104 ≤ 416)
    (hkH : kH + 40 + 104 ≤ 416) (aS : kS % 8 = 0) (aH : kH % 8 = 0) (apSH : kS + 24 ≤ kH ∨ kH + 40 ≤ kS)
    (apRH : 248 + 16 ≤ kH ∨ kH + 40 ≤ 248) :
    HoldsT env p j needN (SsPre env ret top regs m S H) (SsPost env ret top regs m S H) ShuntScalarsT.OutT
      (Stop := AbortStop) := by
  have eR : (top + 18446744073709551448#64).toNat = top.toNat - 168 := by tn
  have eW : (top + 18446744073709551304#64).toNat = top.toNat - 312 := by tn
  have e16 : (H + 16#64).toNat = H.toNat + 16 := toNat_add_ofNat (by omega)
  refine Isa.TContract.mono hss (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold SsPre at hcp
    obtain ⟨e2, e10, e11, hT, hW8, hR32, hB⟩ := hcp
    obtain ⟨hwH, hoH, hapH1, hapH2⟩ := frs hO hB hlim htop (a := H) (n := 40) (by omega) (by omega)
    obtain ⟨hwS, hoS, hapS1, hapS2⟩ := frs hO hB hlim htop (a := S) (n := 24) (by omega) (by omega)
    obtain ⟨hwR, hoR, hapR1, hapR2⟩ := frs hO hB hlim htop (a := top + 18446744073709551448#64) (n := 16)
      (by omega) (by omega)
    unfold ShuntScalarsT.PreT ShuntScalarsT.ObjT
    rw [e2, e10, e11, hT, hW8, hR32]
    refine ⟨hB.2.1, hB.2.2.1.mono (by tn), ⟨hwH, by omega, hoH, hapH1, hapH2⟩, ⟨hwS, by omega, hoS, hapS1, hapS2⟩,
      ?_, ⟨hwR, by omega, hoR, hapR1, hapR2⟩, ?_, .inr ⟨by omega, by omega⟩, by omega⟩
    · unfold Apart; omega
    · unfold Apart; omega
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold SsPre at hcp
    obtain ⟨e2, e10, e11, hT, -, hR32, hB⟩ := hcp
    have e2' : top' = top + 18446744073709551200#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold SsPost
    obtain ⟨hTT, -, -, hA1, hA2, hA3⟩ := hP
    rw [e11, hT] at hTT
    simp only [e10, e11] at hA1 hA2 hA3
    have ho : ∀ a, ShuntScalarsT.OutT r M' a → SsOut top S H a.toNat ∨
        InRange (regs .x12) Layouts.Sponge.byteSize a ∨
        a = regs .x12 + BitVec.ofNat 64 Layouts.Transcript.stream_offset := fun a h => by
      unfold ShuntScalarsT.OutT at h
      rw [e10, e11, hT, hR32] at h
      rcases h with h | h | h | h | h
      · unfold InRange at h; exact .inl (.inl h)
      · rw [h, e16]; exact .inl (.inr (.inl rfl))
      · exact .inr (.inl h)
      · exact .inr (.inr h)
      · unfold InRange at h; rw [eR] at h; exact .inl (.inr (.inr ⟨h.1, by omega⟩))
    refine ⟨base_post hB hlim hf hc hst (fun a h => ?_) hTT.1, fkeepP_of hO hB hlim hf ho,
      hkeep_of hO hB hlim hf fun a h => ?_, hA1, hA2, fun h => ?_⟩
    · rcases ho a h with h | h | h
      · unfold SsOut at h; exact .inl (by omega)
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    · rcases ho a h with h | h | h
      · unfold SsOut at h; exact .inl (by omega)
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    · have := vecOk_of (hA3 h)
      exact this

/-- **A frame word kept by the shunt's `next`**: `top + c` outside the slot `top + s`, the start word `top + h + 16`
    and the residual, each by `decide` on the literals. -/
theorem fk_ss {M' m' : MachineState} {s h c : Word} (hf : FKeepP top (SsOut top (top + s) (top + h)) M' m')
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (hs1 : 18446744073709551200 ≤ s.toNat)
    (hh1 : 18446744073709551200 ≤ h.toNat) (hh2 : h.toNat + 16 < 2 ^ 64) (hc1 : 18446744073709551200 ≤ c.toNat)
    (hd : (c.toNat + 8 ≤ s.toNat ∨ s.toNat + 24 ≤ c.toNat) ∧ c.toNat ≠ h.toNat + 16 ∧
      (c.toNat + 8 ≤ 18446744073709551448 ∨ 18446744073709551464 ≤ c.toNat)) :
    m'.getMem (top + c) = M'.getMem (top + c) := by
  have := c.isLt
  have := s.isLt
  have := h.isLt
  have ec : (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := by rw [BitVec.toNat_add]; omega
  have es : (top + s).toNat = top.toNat - (2 ^ 64 - s.toNat) := by rw [BitVec.toNat_add]; omega
  have eh : (top + h).toNat = top.toNat - (2 ^ 64 - h.toNat) := by rw [BitVec.toNat_add]; omega
  refine hf _ (by omega) (by omega) fun hP => ?_
  unfold SsOut at hP
  rw [ec, es, eh] at hP
  omega

/-- A frame word kept by a callee whose frame keeps what is at or above the frame's stack pointer. -/
theorem kp_above {X Y : MachineState} (h : ∀ a : Word, top + 18446744073709551200#64 ≤ a → X.getMem a = Y.getMem a)
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) {c : Word} (hc1 : 18446744073709551200 ≤ c.toNat) :
    X.getMem (top + c) = Y.getMem (top + c) := by
  have := c.isLt
  refine h _ (Tactic.le_of_toNat ?_)
  rw [BitVec.toNat_add, BitVec.toNat_add]
  simp only [BitVec.toNat_ofNat]
  omega

end Rv64mc.Proof.Bus.GkrT
