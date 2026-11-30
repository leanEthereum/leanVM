/-
  Rv64mc.Proof.Bus.BusBalB.PCB3

  What the block body of the side loop with no abort carries from its `constant` call to the `add_scaled` into one
  of the forms (template labels 692 to 740), where the block's form grows at or above `N` (`NEXT` at the `constant`
  call) and the words below `N` stay: `BXC`, `BXJ` with the entry's Model layout `l` named and the placements and
  forms bounded by `N` instead of `NEXT`, every piece of the forms below `N`. It is kept by a step keeping the frame
  words `BXJ` reads, the ground word and every word below `N` (`SK`, `bxc_keep`); `SK` composes (`SK.trans`) and
  holds across a store into a frame slot apart from those words (`sk_set`) and across a call writing only the
  constant form's header and words at or above `N` (`sk_call`).

  ## Main definitions

  * `SK`, `LayWL`, `BXC`

  ## Main results

  * `SK.trans`, `sk_set`, `sk_call`, `bxc_of`, `bxj_of`, `bxc_mono`, `bxc_keep`
-/

import Rv64mc.Proof.Bus.BusBalB.PCB2

namespace Rv64mc.Proof.Bus.BusBalB.PC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT (Ctx FR BKeep FPiece Pieces fsep_congr pieces_congr)
open LeanVM.Protocol.Verifier (BusBlock)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

/-! ## The words a step keeps -/

/-- **A step keeping what `BXC` reads**: the frame words `BKeep` names, the totals' header and pointer copy, the
    ground word `g` and every word below `N`. -/
def SK (top g : Word) (N : Nat) (M X : MachineState) : Prop :=
  BKeep top M X ∧ FR (top.toNat - 512) (top.toNat - 488) M X ∧ FR (top.toNat - 1048) (top.toNat - 1040) M X ∧
    FR 0 N M X ∧ X.getMem g = M.getMem g

theorem SK.refl {top g : Word} {N : Nat} {M : MachineState} : SK top g N M M :=
  ⟨BKeep.refl, FR.refl, FR.refl, FR.refl, rfl⟩

theorem SK.trans {top g : Word} {N : Nat} {M X Y : MachineState} (h1 : SK top g N M X) (h2 : SK top g N X Y) :
    SK top g N M Y :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.1.trans h2.2.2.2.1,
    h2.2.2.2.2.trans h1.2.2.2.2⟩

/-- **`SK` across a store** at a word apart from what it keeps. -/
theorem sk_set {top g a v : Word} {N : Nat} {M : MachineState} (ht : 1152 ≤ top.toNat) (hN : N ≤ a.toNat)
    (hg : a ≠ g)
    (hd : a.toNat + 1056 ≤ top.toNat ∨ (top.toNat ≤ a.toNat + 1040 ∧ a.toNat + 1000 ≤ top.toNat) ∨
      (top.toNat ≤ a.toNat + 984 ∧ a.toNat + 976 ≤ top.toNat) ∨
      (top.toNat ≤ a.toNat + 904 ∧ a.toNat + 872 ≤ top.toNat) ∨ top.toNat ≤ a.toNat + 184) :
    SK top g N M (M.setMem a v) := by
  have hg' := hg.symm
  have r : ∀ lo hi, (a.toNat + 8 ≤ top.toNat - lo ∨ top.toNat - hi ≤ a.toNat) → FR (top.toNat - lo)
      (top.toNat - hi) M (M.setMem a v) := fun _ _ h => FR.refl.set h
  clear hg
  refine ⟨⟨r _ _ ?_, r _ _ ?_, r _ _ ?_, r _ _ ?_⟩, r _ _ ?_, r _ _ ?_, FR.refl.set (.inr hN), ?_⟩
  all_goals first
    | (rcases hd with h | h | h | h | h <;> omega)
    | exact MachineState.getMem_setMem_ne hg'

/-- **`SK` across a call** writing only the constant form's header (`[top - 176, top - 152)`) and words at or above
    `N`, below the stack's frame. -/
theorem sk_call {top g : Word} {N : Nat} {out : Word → Prop} {M X : MachineState}
    (hg : top.toNat ≤ g.toNat) (hNt : N + 1152 ≤ top.toNat)
    (hout : ∀ a, out a → (top.toNat - 176 ≤ a.toNat ∧ a.toNat < top.toNat - 152) ∨
      (N ≤ a.toNat ∧ a.toNat + 1152 < top.toNat))
    (hk : ∀ a : Word, (a.toNat < N ∨ top.toNat - 1152 ≤ a.toNat) → ¬ out a → X.getMem a = M.getMem a) :
    SK top g N M X := by
  have no : ∀ a : Word, (a.toNat < top.toNat - 176 ∨ top.toNat - 152 ≤ a.toNat) →
      (a.toNat < N ∨ top.toNat ≤ a.toNat + 1152) → ¬ out a := fun a h1 h2 h => by
    rcases hout a h with h | h <;> omega
  have fr : ∀ {a b : Nat}, top.toNat - 1152 ≤ a → b ≤ top.toNat - 176 → FR a b M X := fun ha hb x h1 h2 =>
    hk x (.inr (by omega)) (no x (.inl (by omega)) (.inr (by omega)))
  refine ⟨⟨fr (by omega) (by omega), fr (by omega) (by omega), fr (by omega) (by omega),
    fr (by omega) (by omega)⟩, fr (by omega) (by omega), fr (by omega) (by omega), ?_, ?_⟩
  · intro x _ h2
    have : x.toNat < top.toNat - 176 := by clear fr no hk hout; omega
    exact hk x (.inl h2) (no x (.inl this) (.inl h2))
  · have h1 : top.toNat - 152 ≤ g.toNat := by clear fr no hk hout; omega
    have h2 : top.toNat ≤ g.toNat + 1152 := by clear fr no hk hout; omega
    have h3 : top.toNat - 1152 ≤ g.toNat := by clear fr no hk hout; omega
    exact hk g (.inr h3) (no g (.inr h1) (.inr h2))

/-! ## The block body's facts -/

/-- **`LayW` at the Model layout `l`**, the placements' bound at most `N`. -/
def LayWL (env : Env) (top : Word) (regs : Reg → Word) (m M : MachineState) (k N : Nat) (l : Model.LayoutRust) :
    Prop :=
  ∃ bc W, Spec.Bus.LayoutAt env m (regs .x11) l bc ∧ Layout.LayoutOkB.LayoutOkI l ∧ RowsOk l ∧ BLM top l M ∧
    PLW top l M W.toNat ∧ W.toNat ≤ N ∧
    Pieces env top W M (vecPtr M (FHt top)) (vecLen M (FHt top)).toNat k

/-- **`BXJ` at the Model layout `l` and a bound `N`**: the placements and the forms below `N`, every piece of the
    forms below `N`. -/
def BXC (env : Env) (top : Word) (regs : Reg → Word) (m : MachineState) (c k j N : Nat) (l : Model.LayoutRust)
    (M : MachineState) : Prop :=
  TXB env regs m c M ∧ ValLenW top M ∧ DepthW top M ∧ PtLenW top M ∧ LayWL env top regs m M k N l ∧
    SideX top M ∧ (vecLen M (FHt top)).toNat = 6 ∧
    (∃ W : Word, W.toNat ≤ N ∧ FormsM env (env.next m) W M (vecPtr M (FHt top)) (FB k j)) ∧
    ∀ b, FPiece M (vecPtr M (FHt top)) (vecLen M (FHt top)).toNat b → b.toNat < N

variable {top : Word} {regs : Reg → Word} {m : MachineState}

/-- **`BXC` at `N = NEXT` from `BXJ`.** -/
theorem bxc_of {c k j : Nat} {M : MachineState} (h : BXJ env top regs m c k j M) :
    ∃ l, BXC env top regs m c k j (env.next M).toNat l M := by
  obtain ⟨hT, hV, hD, hP, ⟨l, bc, W, a1, a2, a3, a4, a5, a6, a7⟩, hX, h6, hF⟩ := h
  exact ⟨l, hT, hV, hD, hP, ⟨bc, W, a1, a2, a3, a4, a5, a6, a7⟩, hX, h6, hF, fun b hb => (a7.1.1 b hb).2⟩

/-- **`BXJ` from `BXC`** with `N` at most `NEXT`. -/
theorem bxj_of {c k j N : Nat} {l : Model.LayoutRust} {M : MachineState} (h : BXC env top regs m c k j N l M)
    (hN : N ≤ (env.next M).toNat) : BXJ env top regs m c k j M := by
  obtain ⟨hT, hV, hD, hP, ⟨bc, W, a1, a2, a3, a4, a5, a6, a7⟩, hX, h6, ⟨Wf, hW, hF⟩, -⟩ := h
  exact ⟨hT, hV, hD, hP, ⟨l, bc, W, a1, a2, a3, a4, a5, by omega, a7⟩, hX, h6, Wf, by omega, hF⟩

/-- `BXC` within a larger budget. -/
theorem bxc_mono {c c' k j N : Nat} {l : Model.LayoutRust} {M : MachineState} (h : BXC env top regs m c k j N l M)
    (hc : c ≤ c') : BXC env top regs m c' k j N l M :=
  ⟨⟨h.1.1, by have := h.1.2; omega⟩, h.2⟩

/-- **`BXC` kept** by a step `SK` at `N`, `NEXT` no lower, at least `N` and within the budget `c'`. -/
theorem bxc_keep {c c' k j N : Nat} {l : Model.LayoutRust} {M M' : MachineState}
    (h : BXC env top regs m c k j N l M) (hS : SK top (regs .x12) N M M')
    (hn : N ≤ (env.next M').toNat) (hnn : (env.next M).toNat ≤ (env.next M').toNat)
    (hc : (env.next M').toNat ≤ (env.next m).toNat + c') (hlim : 1152 ≤ top.toNat) :
    BXC env top regs m c' k j N l M' := by
  obtain ⟨⟨hG, -⟩, hV, hD, hP, ⟨bc, W, hL, hI, hR, hB, hPL, hWN, hPc⟩, hX, h6, ⟨Wf, hWf, hF⟩, hlo⟩ := h
  obtain ⟨hK, hh, h68, hk, hg⟩ := hS
  have hk' : ∀ b : Word, b.toNat < N → M'.getMem b = M.getMem b := fun b hb => hk b (Nat.zero_le _) hb
  obtain ⟨hB', hP'⟩ := blm_keep hB hPL hK (fun b hb => hk' b (by omega)) hlim
  have hFp : vecPtr M' (FHt top) = vecPtr M (FHt top) := by
    rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecPtr_eq]; exact hK.2.2.2 _ (by tn) (by tn)
  have hFl : vecLen M' (FHt top) = vecLen M (FHt top) := by
    rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecLen_eq]; exact hK.2.2.2 _ (by tn) (by tn)
  have kP : ∀ b, FPiece M (vecPtr M (FHt top)) (vecLen M (FHt top)).toNat b → M'.getMem b = M.getMem b :=
    fun b hb => hk' b (hlo b hb)
  have hiff := (fsep_congr hPc.1 hPc.2.1 hnn kP).2.2
  have hh' : ∀ c : Word, (top + 18446744073709551104#64).toNat ≤ c.toNat →
      c.toNat < (top + 18446744073709551104#64).toNat + 24 → M'.getMem c = M.getMem c := fun x h1 h2 =>
    hh x (by revert h1; tn) (by revert h2; tn)
  have h68' : M'.getMem (top + 18446744073709550568#64) = M.getMem (top + 18446744073709550568#64) :=
    h68 _ (by tn) (by tn)
  obtain ⟨k1, k2, k3, k4⟩ := hK
  refine ⟨⟨by unfold Transcript.TranscriptOkB.Ground at hG ⊢; rw [hg]; exact hG, hc⟩, ?_, ?_, ?_,
    ⟨bc, W, hL, hI, hR, hB', hP', hWN, ?_⟩, fun i hi => ?_, by rw [hFl]; exact h6,
    ⟨Wf, hWf, ?_⟩, fun b hb => ?_⟩
  · unfold ValLenW at hV ⊢; rw [k1 _ (by tn) (by tn)]; exact hV
  · unfold DepthW at hD ⊢; rw [k3 _ (by tn) (by tn)]; exact hD
  · unfold PtLenW at hP ⊢; rw [k2 _ (by tn) (by tn), k3 _ (by tn) (by tn)]; exact hP
  · rw [hFp, hFl]; exact pieces_congr hPc hnn kP hh' h68'
  · obtain ⟨x1, x2⟩ := hX i hi
    have e : ∀ c, c ≤ 216 → (top + 18446744073709551192#64 + BitVec.ofNat 64 c).toNat = top.toNat - 424 + c :=
      fun c hc => by rw [toNat_add_ofNat (by tn)]; tn
    have r : ∀ c, c ≤ 216 → M'.getMem (top + 18446744073709551192#64 + BitVec.ofNat 64 c) =
        M.getMem (top + 18446744073709551192#64 + BitVec.ofNat 64 c) := fun c hc =>
      k4 _ (by rw [e c hc]; omega) (by rw [e c hc]; omega)
    have e16 : top + 18446744073709551192#64 + BitVec.ofNat 64 (80 * i) + 16#64 =
        top + 18446744073709551192#64 + BitVec.ofNat 64 (80 * i + 16) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine ⟨?_, by rw [r _ (by omega)]; exact x2⟩
    rw [Runtime.VecHdrT.vecLen_eq, e16, r _ (by omega), ← e16, ← Runtime.VecHdrT.vecLen_eq]; exact x1
  · rw [hFp]
    exact formsM_keepW hF (fun b hb => hk' b (by omega)) (by omega)
  · rw [hFp, hFl] at hb
    exact hlo b ((hiff b).1 hb)

end Rv64mc.Proof.Bus.BusBalB.PC

/-- info: 'Rv64mc.Proof.Bus.BusBalB.PC.bxc_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalB.PC.bxc_keep
