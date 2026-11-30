/-
  Rv64mc.Proof.WalkC.S7A

  Helpers for `walk`'s combined part `S7E` (template labels 541 to 559, `S7EA.pa0E`): the openings kept
  (`openingsAt_keep`) and their first capacity word (`openings_tag`), `F541` kept by the frame stores (`f541_keep`: by
  a memory agreeing on the heap and above `top`, keeping the frame words `W541`), the `Err` exit's `RetW`
  (`retW_err3`), the five frame stores (`set5_keep`).

  ## Main definitions

  * `W541`

  ## Main results

  * `openingsAt_keep`, `openings_tag`, `f541_keep`, `retW_err3`, `set5_keep`
-/

import Rv64mc.Proof.WalkC.S6Defs
import Rv64mc.Proof.WalkB.S7XA

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.WalkT (Goes Ctx sp tr R7 x192_out st7 rd_ne rd_eq)
open Rv64mc.Proof.WalkW (InvW RunEq Rest RetW F541 slot lay)
open Rv64mc.Proof.WalkB (I541X J559X FK claims_below b7_541 PO)
open Rv64mc.Proof.Bus.GkrT (vecOk_of)
open Rv64mc.Spec.Keccak.VerifyKeccak (OpeningsAt)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-! ## `F541` kept -/

/-- **Keccak openings kept** by a memory with the heap's words, `NEXT` no lower, and the openings' `88` bytes. -/
theorem openingsAt_keep {M X : MachineState} {a : Word} {o : Model.KeccakOpenings} (h : OpeningsAt env M a o)
    (hH : HeapKept env M X) (ha : a.toNat + 88 < 2 ^ 64) (hk : Keeps M X a 88) : OpeningsAt env X a o := by
  have sub : ∀ k n, k + n ≤ 88 → (a + BitVec.ofNat 64 k).toNat + n < 2 ^ 64 ∧ Keeps M X (a + BitVec.ofNat 64 k) n :=
    fun k n hkn => by
      have e : (a + BitVec.ofNat 64 k).toNat = a.toNat + k := toNat_add_ofNat (by omega)
      exact ⟨by omega, hk.mono (by omega) (by omega)⟩
  have hv : ∀ k, k + 24 ≤ 88 → ∀ {xs : List (Word × Word)},
      LiveVecAt env Layouts.E.byteSize EListAt M (a + BitVec.ofNat 64 k) xs →
      LiveVecAt env Layouts.E.byteSize EListAt X (a + BitVec.ofNat 64 k) xs := fun k hk24 _ hl =>
    hl.keep' hH (sub k 24 hk24).1 (sub k 24 hk24).2 fun _ hlv he => keepEList hH he hlv
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨hv 0 (by decide) h1, hv 24 (by decide) h2, ?_⟩
  revert h3
  cases o.outputs with
  | none =>
    intro h3
    have e : (a + BitVec.ofNat 64 Layouts.KeccakOpenings.outputs).toNat = a.toNat + 48 :=
      toNat_add_ofNat (by simp only [Layouts.KeccakOpenings.outputs]; omega)
    exact (hk _ ⟨by rw [e]; omega, by rw [e]; omega⟩).trans h3
  | some pw =>
    intro h3
    exact ⟨hv 48 (by decide) h3.1, h3.2.keep (sub 72 16 (by decide)).1 (sub 72 16 (by decide)).2⟩

/-- **The openings' first word is a capacity**, not the `Err` niche. -/
theorem openings_tag {M : MachineState} {a : Word} {o : Model.KeccakOpenings} (h : OpeningsAt env M a o) :
    M.getMem a ≠ 18446744073709551615#64 := by
  obtain ⟨_, cap, hv, -⟩ := h.1
  have e := hv.cap_eq
  have hc := hv.cap_lt
  unfold vecCap at e
  simp only [Layouts.KeccakOpenings.inputs, Layouts.Vec.cap, BitVec.add_zero] at e
  rw [e]
  intro h'
  have := congrArg BitVec.toNat h'
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  simp only [BitVec.toNat_ofNat] at this
  omega

/-- The frame words `F541` reads: `FrW`, the transcript (`sp + 0x98`, `360` bytes), the openings at `slot` (`88`
    bytes), the column claims' pointer and count (`sp + 0x3d0`, `sp + 0x3d8`). -/
def W541 (top b : Word) : Prop :=
  FrW top b ∨ (top.toNat - 1112 ≤ b.toNat ∧ b.toNat < top.toNat - 752) ∨
    (top.toNat - 560 ≤ b.toNat ∧ b.toNat < top.toNat - 472) ∨ (top.toNat - 288 ≤ b.toNat ∧ b.toNat < top.toNat - 272)

/-- **`F541` kept** by a memory agreeing on the heap and above `top`, keeping the frame words `W541`; the `Layout`'s
    bytecode header (`q`) and the transcript's proof (`pq`) owned. -/
theorem f541_keep {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {top q pq : Word}
    {M X : MachineState} (h : F541 env bc pi pf top M) (hA : WalkT.Agree env top M X)
    (hk : ∀ b, W541 top b → X.getMem b = M.getMem b) (hlim : 1264 ≤ top.toNat) (htop : top.toNat < 2 ^ 63)
    (hal : top.toNat % 8 = 0) (hq : M.getMem (lay top + 144#64) = q) (hqa : q.toNat % 8 = 0)
    (hqo : env.Owned M top q Layouts.Bytecode.byteSize) (hpq : M.getMem (tr top + 328#64) = pq)
    (hpo : env.Owned M top pq Layouts.Proof.byteSize) : F541 env bc pi pf top X := by
  obtain ⟨g, bus, claims, o, ks, tk, ⟨hR, hT⟩, hG, hF, hCC, hO⟩ := h
  have hH : HeapKept env M X := ⟨hA.next, hA.below⟩
  have etr : (tr top).toNat = top.toNat - 1112 := by tn
  have es : (slot top).toNat = top.toNat - 560 := by tn
  refine ⟨g, bus, claims, o, ks, tk, ⟨hR, ?_⟩, hG, frF_keep hF hA (fun b hb => hk b (.inl hb)) hlim hal hq hqa hqo,
    ?_, openingsAt_keep hO hH (by omega) fun b hb => hk b (.inr (.inr (.inl ?_)))⟩
  · refine hT.keep (by simp only [Layouts.Transcript.byteSize]; omega)
      (fun b hb => hk b (.inr (.inl ?_))) ?_ hH
    · unfold InRange at hb; simp only [Layouts.Transcript.byteSize] at hb; omega
    · simp only [Layouts.Transcript.proof]
      rw [show tr top + BitVec.ofNat 64 328 = tr top + 328#64 from rfl, hpq]
      intro b hb
      unfold InRange at hb
      rcases hpo.1 with h1 | h1
      · exact hA.below b (by omega)
      · exact hA.above b (by omega)
  · rw [hk _ (.inr (.inr (.inr ⟨by tn, by tn⟩))), hk _ (.inr (.inr (.inr ⟨by tn, by tn⟩)))]
    exact WalkW.cCs_keep hH hCC
  · unfold InRange at hb; omega

/-! ## The `Err` exit -/

/-- A store at `t + d`, `d ≠ 0`, keeps the word at `t`. -/
private theorem getMem_setMem_add {M : MachineState} {t d v : Word} (h : (0#64) ≠ d) :
    (M.setMem (t + d) v).getMem t = M.getMem t :=
  MachineState.getMem_setMem_ne fun he => h ((BitVec.add_right_inj t).1 ((BitVec.add_zero t).trans he))

/-- **`RetW` at an `Err` stored** (its tag and two words) where the whole run fails. -/
theorem retW_err3 {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {regs : Reg → Word}
    {M : MachineState} {v1 v2 : Word} (h : ((WalkW.kAnn bc pi).run (WalkW.t0 bc pi pf)).isSome = false) :
    RetW bc pi pf regs (((M.setMem (regs .x10) 18446744073709551615#64).setMem (regs .x10 + 8#64) v1).setMem
      (regs .x10 + 16#64) v2) := by
  refine WalkW.RetW.of_err h ?_
  simp (disch := decide) only [Layouts.ResultSummary.tagOffset, BitVec.add_zero, getMem_setMem_add,
    MachineState.getMem_setMem_eq]

/-! ## Labels 541 to 559 -/

/-- The five stores of labels 554 to 558 (`sp + 0x430` to `sp + 0x450`) keep every word off `[top - 192, top - 152)`. -/
theorem set5_keep {M : MachineState} {top v1 v2 v3 v4 v5 b : Word} (hlim : 1264 ≤ top.toNat)
    (hb : b.toNat < top.toNat - 192 ∨ top.toNat - 152 ≤ b.toNat) :
    (((((M.setMem (top + 18446744073709551424#64) v1).setMem (top + 18446744073709551432#64) v2).setMem
      (top + 18446744073709551440#64) v3).setMem (top + 18446744073709551448#64) v4).setMem
      (top + 18446744073709551456#64) v5).getMem b = M.getMem b := by
  rw [MachineState.getMem_setMem_ne, MachineState.getMem_setMem_ne, MachineState.getMem_setMem_ne,
    MachineState.getMem_setMem_ne, MachineState.getMem_setMem_ne] <;>
    exact Tactic.ne_of_toNat (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)

end Rv64mc.Proof.WalkC
