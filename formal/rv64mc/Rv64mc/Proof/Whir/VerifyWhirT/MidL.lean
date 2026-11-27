/-
  Rv64mc.Proof.Whir.VerifyWhirT.MidL

  `verify_whir::<verify_stacked_opening::{closure#1}>`, part 6b (the query loop, template steps 374 to 514): what one
  iteration keeps. `QD` is `QL`'s memory part at query `j`; `IT X0 X` relates the memory `X` inside an iteration to
  the memory `X0` at its start: `BaseM` at `X`, `NEXT` no lower, every word below `X0`'s `NEXT` kept, every frame word
  outside the body's writes (`QW`) kept. `qd_keep` carries `QD` from `X0` to `X`.

  ## Main definitions

  * `QW`, `IT`, `QD`

  ## Main results

  * `it_refl`, `it_call`, `it_st`, `it_heap`, `qd_keep`
-/

import Rv64mc.Proof.Whir.VerifyWhirT.MidJ

namespace Rv64mc.Proof.Whir.VerifyWhirT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.MerkleT (SliceKT)

/-- The frame words (offsets `k` from `sp`) the query loop's body writes: the spills at `sp + 0x8`, `0xb0`, `0xe8`,
    `0x108`, `0x110`, `0x118`, `0x128`, and the slots `[sp + 0x1e8, sp + 0x240)`. -/
def QW (k : Nat) : Prop :=
  k = 8 ∨ k = 176 ∨ k = 232 ∨ k = 264 ∨ k = 272 ∨ k = 280 ∨ k = 296 ∨ (488 ≤ k ∧ k < 576)

instance (k : Nat) : Decidable (QW k) := by unfold QW; infer_instance

/-- **One iteration's frame**, from the memory `X0` at its start to `X`: `BaseM` at `X`, `NEXT` at the entry at most
    `X0`'s, at most `X`'s; the words below `X0`'s `NEXT` kept; the frame words `top + c` outside `QW` kept. -/
def IT (env : Env) (ret top : Word) (regs : Reg → Word) (m X0 X : MachineState) : Prop :=
  BaseM env ret top regs m X ∧ (env.next m).toNat ≤ (env.next X0).toNat ∧
    (env.next X0).toNat ≤ (env.next X).toNat ∧
    (∀ a : Word, a.toNat < (env.next X0).toNat → X.getMem a = X0.getMem a) ∧
    ∀ c : Word, 18446744073709550912 ≤ c.toNat → ¬ QW (c.toNat - 18446744073709550912) →
      X.getMem (top + c) = X0.getMem (top + c)

/-- **`QL`'s memory part** at query `j`: `j` below the queries' count, at most the rows' and weights' counts, the three
    ends, `WK`, `QM`. -/
def QD (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv j nw : Nat) (wp : Word)
    (X : MachineState) : Prop :=
  j < (X.getMem (top + 18446744073709550928#64)).toNat ∧ j ≤ nw ∧
    j ≤ (X.getMem (top + 18446744073709551504#64)).toNat ∧
    X.getMem (top + 18446744073709551008#64) = X.getMem (top + 18446744073709550936#64) +
      BitVec.ofNat 64 (8 * (X.getMem (top + 18446744073709550928#64)).toNat) ∧
    X.getMem (top + 18446744073709551056#64) = wp + BitVec.ofNat 64 (16 * nw) ∧
    X.getMem (top + 18446744073709551048#64) = X.getMem (top + 18446744073709551496#64) +
      BitVec.ofNat 64 (16 * (X.getMem (top + 18446744073709551504#64)).toNat) ∧
    WK env X wp nw ∧ QM env ret top regs m lv X

theorem it_refl {env : Env} {ret top : Word} {regs : Reg → Word} {m X : MachineState}
    (hB : BaseM env ret top regs m X) : IT env ret top regs m X X :=
  ⟨hB, hB.1.1.1, Nat.le_refl _, fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- A frame word `top + c` as a number. -/
theorem fr_toNat' {top c : Word} (hc : 18446744073709550912 ≤ c.toNat) (ht : 704 ≤ top.toNat) :
    (top + c).toNat + 18446744073709551616 = top.toNat + c.toNat := by
  rw [BitVec.toNat_add]; have := c.isLt; omega

/-- **`IT` across a call** from `sp` writing at most frame words in `QW` and words allocated in this iteration. -/
theorem it_call {env : Env} {ret top : Word} {regs : Reg → Word} {m X0 X X' : MachineState} {out' : Word → Prop}
    (h : IT env ret top regs m X0 X) (hO0 : OwnedT env m top (regs .x10))
    (hlim : env.stackLimit.toNat + 704 ≤ top.toNat)
    (hf : env.Frame (top + 18446744073709550912#64) out' X X') (hc : X'.code = X.code) (hs : env.Static X')
    (hout : ∀ a, out' a → (top.toNat ≤ a.toNat + 704 ∧ QW (a.toNat + 704 - top.toNat)) ∨
      ((env.next X0).toNat ≤ a.toNat ∧ a.toNat < (env.next X).toNat))
    (hk : ∀ a : Word, top + 18446744073709550912#64 ≤ a → ¬ out' a → X'.getMem a = X.getMem a) :
    IT env ret top regs m X0 X' := by
  obtain ⟨hB, hm0, h0X, hH, hF⟩ := h
  have hlay := env.layout
  have hnX := hB.1.1.2.1
  have hnX' := hf.2.1
  have hsp : (top + 18446744073709550912#64).toNat = top.toNat - 704 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hout' : ∀ a, out' a → (top.toNat - 704 ≤ a.toNat ∧ a.toNat + 128 ≤ top.toNat) ∨
      ((env.next X0).toNat ≤ a.toNat ∧ a.toNat < (env.next X).toNat) := fun a ha => by
    rcases hout a ha with ⟨h1, h2⟩ | h
    · unfold QW at h2; exact .inl ⟨by omega, by omega⟩
    · exact .inr h
  have hT := tr_frame hB hO0 (by omega) (by omega) hf fun a ha => by
    rcases hout' a ha with h | h <;> omega
  obtain ⟨hM, -, hO, hP0⟩ := hB
  refine ⟨⟨hM.call slots (by omega) (by omega) hf hc hs (fun a ha => ?_) (fun a h1 h2 => hk a
    (Tactic.le_of_toNat (by omega)) fun ho => by rcases hout' a ho with h | h <;> omega), hT.1,
    OwnedT.of_next hO hf.1 hT.2, hT.2.trans hP0⟩, hm0, le_trans h0X hf.1, fun a ha => ?_, fun c h1 h2 => ?_⟩
  · rcases hout' a ha with h | h
    · exact Tactic.mw_stack ⟨by omega, by omega⟩
    · exact Tactic.mw_fresh ⟨by have := hM.1.1; omega, by have := hf.1; omega⟩
  · rw [← hH a ha]
    refine hf.2.2 a fun hw => ?_
    rcases hw with hw | hw | hw | hw
    · omega
    · omega
    · subst hw; omega
    · rcases hout' a hw with h | h <;> omega
  · have e := fr_toNat' (top := top) h1 (by omega)
    rw [← hF c h1 h2]
    refine hk _ (Tactic.le_of_toNat (by omega)) fun ho => ?_
    rcases hout (top + c) ho with ⟨-, h⟩ | h
    · exact h2 (by have : (top + c).toNat + 704 - top.toNat = c.toNat - 18446744073709550912 := by omega
                   rw [this] at h; exact h)
    · omega

/-- **`IT` across a store into the frame** at `top + c`, `c` in `QW`. -/
theorem it_st {env : Env} {ret top c v : Word} {regs : Reg → Word} {m X0 X : MachineState}
    (h : IT env ret top regs m X0 X) (hO0 : OwnedT env m top (regs .x10))
    (hlim : env.stackLimit.toNat + 704 ≤ top.toNat) (h1 : 18446744073709550912 ≤ c.toNat)
    (hw : QW (c.toNat - 18446744073709550912)) :
    IT env ret top regs m X0 (X.setMem (top + c) v) := by
  obtain ⟨hB, hm0, h0X, hH, hF⟩ := h
  have hlay := env.layout
  have hnX := hB.1.1.2.1
  have e := fr_toNat' (top := top) h1 (by omega)
  have hq : c.toNat - 18446744073709550912 < 576 := by unfold QW at hw; omega
  obtain ⟨b1, n1⟩ := base_slot (a := top + c) (v := v) hB hO0 hlim (le_trans hm0 (le_trans h0X hnX)) (by omega)
    (by omega)
  refine ⟨b1, hm0, by rw [n1]; exact h0X, fun a ha => ?_, fun c' h1' h2' => ?_⟩
  · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]; exact hH a ha
  · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat fun hh => ?_)]
    · exact hF c' h1' h2'
    · have e' := fr_toNat' (top := top) h1' (by omega)
      have : c'.toNat = c.toNat := by omega
      rw [this] at h2'; exact h2' hw

/-- **`IT` across a store into a block allocated in this iteration.** -/
theorem it_heap {env : Env} {ret top a v : Word} {regs : Reg → Word} {m X0 X : MachineState}
    (h : IT env ret top regs m X0 X) (hO0 : OwnedT env m top (regs .x10))
    (hlim : env.stackLimit.toNat + 704 ≤ top.toNat) (hlo : (env.next X0).toNat ≤ a.toNat)
    (hhi : a.toNat + 8 ≤ (env.next X).toNat) :
    IT env ret top regs m X0 (X.setMem a v) := by
  obtain ⟨hB, hm0, h0X, hH, hF⟩ := h
  have hlay := env.layout
  have hnX := hB.1.1.2.1
  obtain ⟨b1, n1⟩ := base_fresh (a := a) (v := v) hB hO0 hlim (le_trans hm0 hlo) hhi
  refine ⟨b1, hm0, by rw [n1]; exact h0X, fun b hb => ?_, fun c h1 h2 => ?_⟩
  · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]; exact hH b hb
  · have e := fr_toNat' (top := top) h1 (by omega)
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]; exact hF c h1 h2

/-- **`QD` carried** from the iteration's start to any memory `IT` relates to it. -/
theorem qd_keep {env : Env} {ret top : Word} {regs : Reg → Word} {m X0 X : MachineState} {lv j nw : Nat}
    {wp : Word} (hD : QD env ret top regs m lv j nw wp X0) (h : IT env ret top regs m X0 X) :
    QD env ret top regs m lv j nw wp X := by
  obtain ⟨hB, -, h0X, hH, hF⟩ := h
  have hlay := env.layout
  have kf : ∀ c : Word, 18446744073709550912 ≤ c.toNat → ¬ QW (c.toNat - 18446744073709550912) →
      X.getMem (top + c) = X0.getMem (top + c) := hF
  have k928 := kf (18446744073709550928#64) (by decide) (by decide)
  have k936 := kf (18446744073709550936#64) (by decide) (by decide)
  have k960 := kf (18446744073709550960#64) (by decide) (by decide)
  have k992 := kf (18446744073709550992#64) (by decide) (by decide)
  have k1000 := kf (18446744073709551000#64) (by decide) (by decide)
  have k1008 := kf (18446744073709551008#64) (by decide) (by decide)
  have k1048 := kf (18446744073709551048#64) (by decide) (by decide)
  have k1056 := kf (18446744073709551056#64) (by decide) (by decide)
  have k1064 := kf (18446744073709551064#64) (by decide) (by decide)
  have k1072 := kf (18446744073709551072#64) (by decide) (by decide)
  have k1216 := kf (18446744073709551216#64) (by decide) (by decide)
  have k1312 := kf (18446744073709551312#64) (by decide) (by decide)
  have k1496 := kf (18446744073709551496#64) (by decide) (by decide)
  have k1504 := kf (18446744073709551504#64) (by decide) (by decide)
  obtain ⟨d1, d2, d3, d4, d5, d6, ⟨w1, w2⟩, hN, hS, hOP, hWS, hT30, hq, hV⟩ := hD
  have hnX := hB.1.1.2.1
  obtain ⟨-, -, -, -, lA⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 X
  obtain ⟨-, -, -, -, lA0⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 X0
  simp only [BitVec.reduceAdd] at lA lA0
  refine ⟨by rw [k928]; exact d1, d2, by rw [k1504]; exact d3,
    by rw [k1008, k936, k928]; exact d4, by rw [k1056]; exact d5,
    by rw [k1048, k1496, k1504]; exact d6, ⟨?_, fun i hi => ?_⟩,
    nm_keep_m hN hB h0X (fun c c1 c2 c3 => kf c (by omega) fun hq => c3 (by unfold QW at hq; unfold NX; omega))
      (fun b b1 b2 => hH b ?_), ?_, ?_, ?_, by rw [k960]; exact hT30, ?_, ?_⟩
  · rcases w1 with h | ⟨a1, a2, a3⟩
    · exact .inl h
    · exact .inr ⟨a1, a2, by unfold Env.Live at a3 ⊢; omega⟩
  · rcases w1 with h | ⟨a2, -, a3⟩
    · omega
    unfold Env.Live at a3
    have hw := a2.lt
    have es : (wp + BitVec.ofNat 64 (16 * i)).toNat = wp.toNat + 16 * i := toNat_add_ofNat (by omega)
    have es8 : (wp + BitVec.ofNat 64 (16 * i) + 8#64).toNat = wp.toNat + 16 * i + 8 := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, toNat_add_ofNat (by omega), es]
    exact sliceKT_keep (w2 i hi) (hH _ (by omega)) (hH _ (by omega)) h0X
  · obtain ⟨-, ⟨-, -, hb, -⟩, -⟩ := hN.lv.g.1
    rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hb
    rcases hb with hb | ⟨-, hb, -⟩
    · omega
    · unfold Env.Live at hb; omega
  · unfold HS at hS ⊢; rw [k1064, k1072]; exact hS
  · unfold OP at hOP ⊢; rw [k992, k1000]; exact ownSlice_mono hOP h0X
  · unfold WS at hWS ⊢; rw [k1496, k1504]; exact hWS
  · rw [k936, k928]; exact hq
  · rw [lA, k1216, k1312, hV, lA0]

end Rv64mc.Proof.Whir.VerifyWhirT
