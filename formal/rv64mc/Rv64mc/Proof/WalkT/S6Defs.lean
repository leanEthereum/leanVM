/-
  Rv64mc.Proof.WalkT.S6Defs

  What the part `S6` (labels 524 to 541, around `verify_keccak` (60)) needs besides its run: the frame objects it
  carries (`B6`), the sixth row's two vectors (`row5`), and `verify_keccak`'s contract at its call (`vk_sealed`),
  from `VkPre` (the call's registers, the two slices `OwnSlice`, `B6`) to `VkPost` (`B6`, the claims' length word
  kept, `ResOk` of the result).

  ## Main definitions

  * `B6`, `VkPre`, `VkPost`

  ## Main results

  * `row5`, `vk_sealed`
-/

import Rv64mc.Proof.WalkT.S4Keep
import Rv64mc.Proof.Multilinear.OwnSliceT

namespace Rv64mc.Proof.WalkT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Layout.FormReprT (vecT_lt vecT_keep vecT_buf)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.MerkleT (OpeningsT)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **The frame objects `S6` carries**, at `I524` and `I541`: `BaseM`, the openings, the `Layout`, `W3`, the column
    claims' vector at `sp + 0x3c8` (`ClaimsV`), its length two more than the word at `sp + 0x70`. -/
def B6 (env : Env) (ret top : Word) (regs : Reg → Word) (m M : MachineState) : Prop :=
  BaseM env ret top regs m M ∧ OpeningsT env M (regs .x13) ∧ LayS env top regs M ∧ W3 env top M ∧
    ClaimsV env M (M.getMem (top + 18446744073709551320#64)) (M.getMem (top + 18446744073709551328#64))
      (M.getMem (top + 18446744073709551336#64)) ∧
    M.getMem (top + 18446744073709551336#64) = M.getMem (top + 18446744073709550464#64) + 2#64

/-- **The sixth row's vectors** (`+ 240`, its point, and `+ 264`, its values) when there are more than five. -/
theorem row5 {q n : Word} (h : RowsV env M q n) (h5 : 5 < n.toNat) :
    VecT env M (q + 240#64) 16 ∧ VecT env M (q + 264#64) 16 := h 5 h5

/-- **A vector header's second and third words** in a window and aligned. -/
private theorem hdr_w {a : Word} {s : Nat} {t : Word} {M' : MachineState} (h : VecT env M a s)
    (hW : Windows env t M') {o : Nat} (ho : o = 8 ∨ o = 16) :
    inWindow (a + BitVec.ofNat 64 o) 8 = true ∧ (a + BitVec.ofNat 64 o).toNat % 8 = 0 := by
  have hlt := vecT_lt h
  have hw : InWin env a 24 := h.1
  have hal : a.toNat % 8 = 0 := h.2.1.2.1
  have e : (a + BitVec.ofNat 64 o).toNat = a.toNat + o := toNat_add_ofNat (by omega)
  exact ⟨(hw.sub (by omega) (by omega)).inWindow hW, by omega⟩

/-- **The sixth row's header words** read at labels 527 and 531 to 533, in a window and aligned, when the check
    `5 < n` passed. -/
theorem row5_w {q n r13 : Word} {t : Word} {M' : MachineState} (h : RowsV env M q n) (h13 : r13 = 5#64)
    (hc : r13 < n) (hW : Windows env t M') :
    (inWindow (q + 248#64) 8 = true ∧ (q + 248#64).toNat % 8 = 0) ∧
      (inWindow (q + 256#64) 8 = true ∧ (q + 256#64).toNat % 8 = 0) ∧
      (inWindow (q + 272#64) 8 = true ∧ (q + 272#64).toNat % 8 = 0) ∧
      (inWindow (q + 280#64) 8 = true ∧ (q + 280#64).toNat % 8 = 0) := by
  rw [h13] at hc
  obtain ⟨v1, v2⟩ := row5 h (BitVec.lt_def.1 hc)
  have a1 := hdr_w v1 hW (o := 8) (.inl rfl)
  have a2 := hdr_w v1 hW (o := 16) (.inr rfl)
  have a3 := hdr_w v2 hW (o := 8) (.inl rfl)
  have a4 := hdr_w v2 hW (o := 16) (.inr rfl)
  simp only [BitVec.add_assoc] at a1 a2 a3 a4
  exact ⟨a1, a2, a3, a4⟩

/-- `verify_keccak`'s arguments at its call (label 540), sealed: the stack pointer, the result at `sp + 0x2c0`, the
    transcript, the instance (`a4`, `a5`) and the outputs (`a6`, 25) `OwnSlice`, `B6`. -/
@[irreducible] def VkPre (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  r .x2 = sp top ∧ r .x10 = top + 18446744073709551056#64 ∧ r .x11 = tr top ∧
    OwnSlice env M' (sp top) (r .x14) (r .x15).toNat ∧ OwnSlice env M' (sp top) (r .x16) 25 ∧
    B6 env ret top regs m M'

/-- After `verify_keccak`, sealed: `B6`, the claims' length word kept, `ResOk` of the result at `sp + 0x2c0`. -/
@[irreducible] def VkPost (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (_r : Reg → Word)
    (M' : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  B6 env ret top regs m m' ∧
    m'.getMem (top + 18446744073709551336#64) = M'.getMem (top + 18446744073709551336#64) ∧
    Keccak.VerifyKeccakT.ResOk env m' (top + 18446744073709551056#64)

/-- A word between `t - lo` and `t - lo + n` lies in the frame below the saved slots. -/
private theorem win6 {t a lo n : Nat} (h1 : t - lo ≤ a) (h2 : a < t - lo + n) (hl : lo ≤ 1264) (hn : n + 104 ≤ lo)
    (ht : 1264 ≤ t) : t - 1264 ≤ a ∧ a + 104 < t := by omega

/-- A word of the result is none of the frame words `B6` reads. -/
private theorem nwS {t a b : Nat} (h1 : t - 560 ≤ a) (h2 : a < t - 560 + 88) (ht : 1264 ≤ t)
    (hb : (t - 1184 ≤ b ∧ b < t - 1112) ∨ (t - 752 ≤ b ∧ b < t - 560) ∨ (t - 296 ≤ b ∧ b < t - 272)) :
    a ≠ b := by omega

/-- A word of the sponge is none of the frame words `B6` reads. -/
private theorem nwT {t a b : Nat} (h1 : t - 1112 ≤ a) (h2 : a < t - 1112 + 328) (ht : 1264 ≤ t)
    (hb : (t - 1184 ≤ b ∧ b < t - 1112) ∨ (t - 752 ≤ b ∧ b < t - 560) ∨ (t - 296 ≤ b ∧ b < t - 272)) :
    a ≠ b := by omega

/-- **`verify_keccak`'s contract at its call** (label 540), from `VkPre` to `VkPost`. -/
theorem vk_sealed {p : Lprog (Op Reg) Reg} {j needK : Nat} (hvk : Keccak.VerifyKeccakT.specT env p j needK)
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000)
    (hal : top.toNat % 16 = 0) :
    HoldsT env p j needK (VkPre env ret top regs m) (VkPost env ret top regs m) Keccak.VerifyKeccakT.Out
      (Stop := AbortStop) := by
  have hl := env.layout
  have hsp : (sp top).toNat = top.toNat - 1264 := by tn
  have es : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
  have etr' : (tr top).toNat = top.toNat - 1112 := by tn
  refine Isa.TContract.mono hvk (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold VkPre at hcp
    obtain ⟨e2, e10, e11, s1, s2, hB, -⟩ := hcp
    have hnM : (env.next M').toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
    have hnm : (env.next m).toNat ≤ (env.next M').toNat := hB.1.1.1
    have hP1 := hC.pO.1
    simp only [Layouts.Proof.byteSize] at hP1
    unfold Keccak.VerifyKeccakT.PreT
    rw [e2, e10, e11]
    refine ⟨hB.2.1, hB.2.2.1, .inr ⟨by omega, by omega⟩, by rw [es]; omega, ⟨.inr (by rw [es, hsp]; omega),
      by omega⟩, by unfold Rv64mc.Spec.Transcript.Apart; simp only [Layouts.Transcript.byteSize]; rw [es, etr']; omega,
      by rw [hB.2.2.2]; unfold Rv64mc.Spec.Transcript.Apart; simp only [Layouts.Proof.byteSize]; rw [es]
         rcases hP1 with h | h <;> omega, s1, s2⟩
  · have he2 := hpre.1.1.2
    have hcp := hpre.1.2.2.2.2.1
    unfold VkPre at hcp
    obtain ⟨e2, e10, e11, -, -, hB, hO, hL, h3, hCl, h70⟩ := hcp
    have e2' : top' = sp top := he2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold Keccak.VerifyKeccakT.PostT at hP
    rw [e11, e10] at hP
    obtain ⟨hT, -, hP328, hres⟩ := hP
    have e336 : (tr top + BitVec.ofNat 64 Layouts.Transcript.stream_offset).toNat = top.toNat - 776 := by
      simp only [Layouts.Transcript.stream_offset]; rw [toNat_add_ofNat (by omega)]; omega
    have hO' : ∀ a, Keccak.VerifyKeccakT.Out r M' a → InRange (top + 18446744073709551056#64) 88 a ∨
        InRange (tr top) Layouts.Sponge.byteSize a ∨ a = tr top + BitVec.ofNat 64 Layouts.Transcript.stream_offset :=
      fun a h => by unfold Keccak.VerifyKeccakT.Out at h; rwa [e10, e11] at h
    have ho : ∀ a, Keccak.VerifyKeccakT.Out r M' a → top.toNat - 1264 ≤ a.toNat ∧ a.toNat + 104 < top.toNat :=
      fun a h => by
        rcases hO' a h with h | h | h
        · unfold InRange at h; rw [es] at h; exact win6 h.1 h.2 (by decide) (by decide) (by omega)
        · unfold InRange at h; simp only [Layouts.Sponge.byteSize] at h; rw [etr'] at h
          exact win6 h.1 h.2 (by decide) (by decide) (by omega)
        · rw [h, e336]; omega
    have nw : ∀ b : Word, (top.toNat - 1184 ≤ b.toNat ∧ b.toNat < top.toNat - 1112) ∨
        (top.toNat - 752 ≤ b.toNat ∧ b.toNat < top.toNat - 560) ∨
        (top.toNat - 296 ≤ b.toNat ∧ b.toNat < top.toNat - 272) → ¬ Keccak.VerifyKeccakT.Out r M' b :=
      fun b hb h => by
        rcases hO' b h with h | h | h
        · unfold InRange at h; rw [es] at h
          exact nwS h.1 h.2 (by omega) hb rfl
        · unfold InRange at h; simp only [Layouts.Sponge.byteSize] at h; rw [etr'] at h
          exact nwT h.1 h.2 (by omega) hb rfl
        · rw [h, e336] at hb; omega
    obtain ⟨hB', hO'', rd, hb⟩ := base_call_b hB hO hC hlim hf hc hst ho
      (fun a h1 h2 => hf.getMem_above (by omega) (BitVec.le_def.1 h1) h2) hT hP328
    have k : ∀ b : Word, (top.toNat - 1184 ≤ b.toNat ∧ b.toNat < top.toNat - 1112) ∨
        (top.toNat - 752 ≤ b.toNat ∧ b.toNat < top.toNat - 560) ∨
        (top.toNat - 296 ≤ b.toNat ∧ b.toNat < top.toNat - 272) → m'.getMem b = M'.getMem b :=
      fun b hb' => rd b (by rcases hb' with h | h | h <;> exact (Nat.sub_le_sub_left (by decide) _).trans h.1)
        (nw b hb')
    have k3c8 := k (top + 18446744073709551320#64) (.inr (.inr ⟨by tn, by tn⟩))
    have k3d0 := k (top + 18446744073709551328#64) (.inr (.inr ⟨by tn, by tn⟩))
    have k3d8 := k (top + 18446744073709551336#64) (.inr (.inr ⟨by tn, by tn⟩))
    have k70 := k (top + 18446744073709550464#64) (.inl ⟨by tn, by tn⟩)
    unfold VkPost B6
    rw [k3c8, k3d0, k3d8, k70]
    exact ⟨⟨hB', hO'', layS_keep_b hL hlim hf.1 hb fun b h1 h2 => k b (.inr (.inl ⟨h1, h2⟩)),
      w3_keep_b h3 hlim hf.1 hb fun b h1 h2 =>
        k b (.inl ⟨h1, Nat.lt_of_lt_of_le h2 (Nat.sub_le_sub_left (by decide) _)⟩),
      claimsV_keep_b hCl hf.1 hb, h70⟩, rfl, hres⟩

end Rv64mc.Proof.WalkT
