/-
  Rv64mc.Proof.Bus.BusBalT.SideB2

  The block loop's memory invariant `XMem` (template labels 674 to 781): `DMem`'s facts with `LInv`'s snapshot `M0`
  exposed, bounded by a word `W` (`NEXT M0 ≤ W`, every piece below `W`), and every piece of the forms at or above
  `NEXT` at the function's entry. The last fact is what lets `add_scaled` write into the forms (label 740) within
  the function's frame; it follows from `DMem` (`dmem_nlo`: `LInv`'s snapshot has `NEXT m ≤ NEXT M0`). With `W`
  the value of `NEXT` at the block's `constant` call, every word the constant form occupies is at or above `W`,
  so `add_scaled` into the constant form (label 725) keeps `XMem` (`xmem_out`).

  ## Main definitions

  * `NLo`, `XMem`

  ## Main results

  * `xmem_of`, `xmem_dmem`, `dmem_nlo`, `sponge_up`, `xmem_out`, `xmem_none`, `xmem_slot`, `foot_of_formIn`
-/

import Rv64mc.Proof.Bus.BusBalT.SideB1
import Rv64mc.Proof.Layout.ConstantAlT

namespace Rv64mc.Proof.Bus.BusBalT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Bus.GkrT (HKeep VecOk)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

/-- The forms' header in the frame (`sp + 0x298`). -/
abbrev FH (top : Word) : Word := top + 18446744073709551128#64

/-- **Every piece of the forms at or above `NEXT` at the entry.** -/
def NLo (env : Env) (top : Word) (m M : MachineState) : Prop :=
  ∀ b, FPiece M (vecPtr M (FH top)) (vecLen M (FH top)).toNat b → (env.next m).toNat ≤ b.toNat

/-- **The block loop's memory**: `DMem` with `LInv`'s snapshot `M0` bounded by `W`, every piece at or above
    `NEXT` at the entry and below `W`. -/
def XMem (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (M1 : MachineState)
    (t1 t2 t3 : Word) (W : Nat) (M : MachineState) : Prop :=
  BaseM env ret top regs m M ∧ (∃ R1, LInv env ret top regs m k R1 M1) ∧ BKeep top M1 M ∧
    (env.next M1).toNat ≤ (env.next M).toNat ∧ TabOk env M1 M t1 (vecLen M1 (BLA top k)).toNat ∧
    TabOk env M1 M t2 (M1.getMem (BLA top k + 40#64)).toNat ∧ TabOk env M1 M t3 (RW top k 16 M1).toNat ∧
    ∃ M0, (env.next m).toNat ≤ (env.next M0).toNat ∧ (env.next M0).toNat ≤ W ∧ Since env m M0 M ∧
      ClaimsT env M0 (top + 18446744073709550968#64) ∧ FR (top.toNat - 648) (top.toNat - 624) M0 M ∧
      Pieces env top (env.next M0) M (vecPtr M (FH top)) (vecLen M (FH top)).toNat k ∧
      ∀ b, FPiece M (vecPtr M (FH top)) (vecLen M (FH top)).toNat b →
        (env.next m).toNat ≤ b.toNat ∧ b.toNat < W

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- **`XMem` at `W = NEXT`** from `DMem` and `NLo`. -/
theorem xmem_of {k : Nat} {M1 M : MachineState} {t1 t2 t3 : Word} (h : DMem env ret top regs m k M1 t1 t2 t3 M)
    (hN : NLo env top m M) : XMem env ret top regs m k M1 t1 t2 t3 (env.next M).toNat M := by
  obtain ⟨hB, hI, hK, hn, hT1, hT2, hT3, M0, hm0, hS0, hCl, hFc, hP⟩ := h
  exact ⟨hB, hI, hK, hn, hT1, hT2, hT3, M0, hm0, hS0.1, hS0, hCl, hFc, hP, fun b hb => ⟨hN b hb, (hP.1.1 b hb).2⟩⟩

/-- **`DMem` and `NLo` from `XMem`.** -/
theorem xmem_dmem {k : Nat} {M1 M : MachineState} {t1 t2 t3 : Word} {W : Nat}
    (h : XMem env ret top regs m k M1 t1 t2 t3 W M) : DMem env ret top regs m k M1 t1 t2 t3 M ∧ NLo env top m M := by
  obtain ⟨hB, hI, hK, hn, hT1, hT2, hT3, M0, hm0, -, hS0, hCl, hFc, hP, hb⟩ := h
  exact ⟨⟨hB, hI, hK, hn, hT1, hT2, hT3, M0, hm0, hS0, hCl, hFc, hP⟩, fun b h => (hb b h).1⟩

/-- **`NLo` from `DMem`**: every piece is at or above `NEXT` at `LInv`'s snapshot, itself no lower than at the
    entry. -/
theorem dmem_nlo {k : Nat} {M1 M : MachineState} {t1 t2 t3 : Word} (h : DMem env ret top regs m k M1 t1 t2 t3 M) :
    NLo env top m M := by
  obtain ⟨-, -, -, -, -, -, -, M0, hm0, -, -, -, hP⟩ := h
  exact fun b hb => le_trans hm0 (hP.1.1 b hb).1

/-- `XMem` for a larger bound. -/
theorem XMem.mono {k : Nat} {M1 M : MachineState} {t1 t2 t3 : Word} {W W' : Nat}
    (h : XMem env ret top regs m k M1 t1 t2 t3 W M) (hW : W ≤ W') : XMem env ret top regs m k M1 t1 t2 t3 W' M := by
  obtain ⟨hB, hI, hK, hn, hT1, hT2, hT3, M0, hm0, h0, hS0, hCl, hFc, hP, hb⟩ := h
  exact ⟨hB, hI, hK, hn, hT1, hT2, hT3, M0, hm0, by omega, hS0, hCl, hFc, hP, fun b h => ⟨(hb b h).1, by
    have := (hb b h).2; omega⟩⟩

/-- **The sponge kept** by a memory agreeing at and above `top`. -/
theorem sponge_up {M X : MachineState} (hB : BaseM env ret top regs m M) (hT0 : top.toNat ≤ (regs .x12).toNat)
    (hk : ∀ a : Word, top.toNat ≤ a.toNat → X.getMem a = M.getMem a) : SpongeT env X (regs .x12) := by
  obtain ⟨-, hT, -, -⟩ := hB
  have hlT := hT.2.1.lt
  simp only [Layouts.Transcript.byteSize] at hlT
  have e320 : (regs .x12 + 320#64).toNat = (regs .x12).toNat + 320 := toNat_add_ofNat (k := 320) (by omega)
  exact spongeT_of_get hT.1 (hk _ (by omega)) (hk _ (by omega))

/-- **`XMem` across a call** writing at most the temporary header (`[sp + 0x3d0, sp + 0x3e8)`) and words at or
    above `W` (itself at or above `NEXT` at the entry). -/
theorem xmem_out {out' : Word → Prop} {k : Nat} {M1 M X : MachineState} {t1 t2 t3 : Word} {W : Nat}
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (h : XMem env ret top regs m k M1 t1 t2 t3 W M) (hWm : (env.next m).toNat ≤ W)
    (hf : env.Frame (top + 18446744073709550464#64) out' M X) (hc : X.code = M.code) (hs : env.Static X)
    (hout : ∀ a, out' a → (top.toNat - 176 ≤ a.toNat ∧ a.toNat < top.toNat - 152) ∨
      (W ≤ a.toNat ∧ a.toNat < (env.next X).toNat))
    (hk : ∀ a : Word, top + 18446744073709550464#64 ≤ a → ¬ out' a → X.getMem a = M.getMem a) :
    XMem env ret top regs m k M1 t1 t2 t3 W X ∧
      ∀ a : Word, (a.toNat < (env.next M).toNat ∨ top.toNat - 1152 ≤ a.toNat) → ¬ out' a →
        X.getMem a = M.getMem a := by
  obtain ⟨hB, hI, hK, hn, hT1, hT2, hT3, M0, hm0, h0, hS0, hCl, hFc, hP, hb⟩ := h
  have hlay := env.layout
  have hnx := hB.1.1.2.1
  have hnX := hf.2.1
  have hf1 := hf.1
  have hsp : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
  have hup : ∀ a : Word, top.toNat ≤ a.toNat → X.getMem a = M.getMem a := fun a ha =>
    hk a (Tactic.le_of_toNat (by omega)) fun h => by rcases hout a h with h | h <;> omega
  obtain ⟨b, kk⟩ := base_call hC.tO hB hlim hf hc hs (fun a h => by
      rcases hout a h with h | h
      · exact .inl ⟨by omega, by omega⟩
      · exact .inr (.inl ⟨by omega, h.2⟩)) hk (sponge_up hB hC.hT hup)
  have no : ∀ a : Word, (top.toNat - 1152 ≤ a.toNat ∧ a.toNat < top.toNat - 184 ∨
      top.toNat - 152 ≤ a.toNat ∧ a.toNat < top.toNat - 104 ∨ a.toNat < W ∧ a.toNat < (env.next M).toNat) →
      ¬ out' a := fun a ha h => by rcases hout a h with h | h <;> omega
  have fr : ∀ {a b : Nat}, top.toNat - 1152 ≤ a → b ≤ top.toNat - 184 → FR a b M X := fun ha hb x h1 h2 =>
    kk x (.inr (by omega)) (no x (.inl ⟨by omega, by omega⟩))
  have kF : BKeep top M X := ⟨fr (by omega) (by omega), fr (by omega) (by omega), fr (by omega) (by omega),
    fr (by omega) (by omega)⟩
  have eT : (top + 18446744073709551104#64).toNat = top.toNat - 512 := by tn
  have e68 : (top + 18446744073709550568#64).toNat = top.toNat - 1048 := by tn
  have kP : ∀ c : Word, FPiece M (vecPtr M (FH top)) (vecLen M (FH top)).toNat c → X.getMem c = M.getMem c :=
    fun c hc => kk c (.inl (hP.1.1 c hc).2) (no c (.inr (.inr ⟨(hb c hc).2, (hP.1.1 c hc).2⟩)))
  obtain ⟨hF', hBF', hiff⟩ := fsep_congr hP.1 hP.2.1 hf1 kP
  have hT' := totOk_keep hP.2.2 hf1 (fun c h1 h2 => kk c (.inr (by omega)) (no c (.inl ⟨by omega, by omega⟩)))
    (kk _ (.inr (by omega)) (no _ (.inl ⟨by omega, by omega⟩))) fun b hb => .inl ((hiff b).1 hb)
  have ep := (forms_hdr kF hlim).1
  have el := (forms_hdr kF hlim).2
  refine ⟨⟨b, hI, hK.trans kF, by omega, hT1.mono hf1, hT2.mono hf1, hT3.mono hf1, M0, hm0, h0,
    since_add hS0 hf1 (fun c hc => kk c (.inl (by have := hS0.1; omega))
      (no c (.inr (.inr ⟨by omega, by have := hS0.1; omega⟩)))), hCl,
    hFc.trans (fr (by omega) (by omega)), ?_, ?_⟩, kk⟩
  · rw [ep, el]; exact ⟨hF', hBF', hT'⟩
  · rw [ep, el]; exact fun b' hb' => hb b' ((hiff b').1 hb')

/-- **`XMem` across a call writing nothing of the caller's.** -/
theorem xmem_none {k : Nat} {M1 M X : MachineState} {t1 t2 t3 : Word} {W : Nat}
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (h : XMem env ret top regs m k M1 t1 t2 t3 W M) (hWm : (env.next m).toNat ≤ W)
    (hf : env.Frame (top + 18446744073709550464#64) (fun _ => False) M X) (hc : X.code = M.code)
    (hs : env.Static X) (hk : ∀ a : Word, top + 18446744073709550464#64 ≤ a → X.getMem a = M.getMem a) :
    XMem env ret top regs m k M1 t1 t2 t3 W X ∧
      ∀ a : Word, (a.toNat < (env.next M).toNat ∨ top.toNat - 1152 ≤ a.toNat) → X.getMem a = M.getMem a := by
  obtain ⟨h1, h2⟩ := xmem_out hC hlim h hWm hf hc hs (fun _ h => h.elim) (fun a ha _ => hk a ha)
  exact ⟨h1, fun a ha => h2 a ha id⟩

/-- **`XMem` across a store into a free frame slot.** -/
theorem xmem_slot {k : Nat} {M1 M : MachineState} {t1 t2 t3 c v : Word} {W : Nat}
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (hc1 : 18446744073709550464 ≤ c.toNat) (hc2 : c.toNat ≤ 18446744073709551504) (hd : SlotFree c.toNat)
    (h : XMem env ret top regs m k M1 t1 t2 t3 W M) :
    XMem env ret top regs m k M1 t1 t2 t3 W (M.setMem (top + c) v) := by
  obtain ⟨hB, hI, hK, hn, hT1, hT2, hT3, M0, hm0, h0, hS0, hCl, hFc, hP, hb⟩ := h
  have hlay := env.layout
  have hnx := hB.1.1.2.1
  have e : (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := by have := c.isLt; rw [BitVec.toNat_add]; omega
  have hN := next_slot (X := M) (v := v) hlim hc1
  unfold SlotFree at hd
  have kF : BKeep top M (M.setMem (top + c) v) :=
    ⟨FR.refl.set (by omega), FR.refl.set (by omega), FR.refl.set (by omega), FR.refl.set (by omega)⟩
  have eT : (top + 18446744073709551104#64).toNat = top.toNat - 512 := by tn
  have e68 : (top + 18446744073709550568#64).toNat = top.toNat - 1048 := by tn
  have kP : ∀ c' : Word, FPiece M (vecPtr M (FH top)) (vecLen M (FH top)).toNat c' →
      (M.setMem (top + c) v).getMem c' = M.getMem c' := fun c' hc' =>
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by have := (hP.1.1 c' hc').2; omega))
  obtain ⟨hF', hBF', hiff⟩ := fsep_congr hP.1 hP.2.1 (by rw [hN]) kP
  have hT' := totOk_keep hP.2.2 (by rw [hN])
    (fun c' h1 h2 => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)))
    (MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))) fun b hb => .inl ((hiff b).1 hb)
  have ep := (forms_hdr kF hlim).1
  have el := (forms_hdr kF hlim).2
  refine ⟨bs_slot hO hlim hc1 hc2 hB, hI, hK.trans kF, by rw [hN]; exact hn, hT1.mono (by rw [hN]),
    hT2.mono (by rw [hN]), hT3.mono (by rw [hN]), M0, hm0, h0,
    since_add hS0 (by rw [hN]) (fun c' hc' => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
      have := hS0.1; omega))), hCl, hFc.set (by omega), ?_, ?_⟩
  · rw [ep, el]; exact ⟨hF', hBF', hT'⟩
  · rw [ep, el]; exact fun b' hb' => hb b' ((hiff b').1 hb')

/-- **The heap of a `Form` in a region** lies in the region. -/
theorem foot_of_formIn {M : MachineState} {a : Word}
    {f : LeanVM.Protocol.Verifier.Form} {l h : Word} (hF : Spec.Layout.FormIn l h M a f) :
    ∀ b, FormFoot M a b → l.toNat ≤ b.toNat ∧ b.toNat < h.toNat := by
  obtain ⟨q, cap, hv, hb⟩ := hF
  have hcl : (vecCap M a).toNat = cap := by rw [hv.cap_eq]; simp; have := hv.cap_lt; omega
  have hll : (vecLen M a).toNat = f.terms.length := by
    rw [hv.len_eq]; simp; have := hv.len_le; have := hv.cap_lt; omega
  intro b hb'
  rcases hb' with hb' | ⟨t, ht, hb'⟩
  · rw [hv.ptr_eq, hcl] at hb'
    unfold InRange at hb'
    rcases hb with h0 | ⟨h1, h2⟩
    · omega
    · simp only [Layouts.VecUsizeE.byteSize] at h2; omega
  · rw [hv.ptr_eq] at hb'
    rw [hll] at ht
    obtain ⟨q', cap', hv', hb2, -⟩ := hv.elems.2 t ht
    simp only [Layouts.VecUsizeE.byteSize] at hv'
    have hcl' : (vecCap M (q + BitVec.ofNat 64 (40 * t))).toNat = cap' := by
      rw [hv'.cap_eq]; simp; have := hv'.cap_lt; omega
    rw [hv'.ptr_eq, hcl'] at hb'
    unfold InRange at hb'
    rcases hb2 with h0 | ⟨h1, h2⟩
    · omega
    · omega

end Rv64mc.Proof.Bus.BusBalT
