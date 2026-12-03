/-
  Rv64mcFaithful.ProofF.Layout.AddScaled.Shift

  **The insert path's shift** (labels 222 to 232): where the new term goes before the last, the `len - idx` terms
  from `idx` move up one term (`memmove(x21 + 40, x21, 40 (len - idx))`, `MemmoveGH`), then `self` and its length are
  reloaded from the frame; on to label 33. The exit (`ShiftMem`) is word-level: each moved term's five words are the
  old ones one term lower (`word_of_bytes`), every word outside the destination and the callee's stack is kept (the
  callee's frame).

  ## Main definitions

  * `ShiftMem`

  ## Main results

  * `shift`
-/

import Rv64mcFaithful.ProofF.Layout.AddScaled.Grow
import Rv64mcFaithful.ProofF.Shared.Lemmas.Bytes

namespace Rv64mc.ProofF.Layout.AddScaled

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.GenF.Verifier.Layout.Form.AddScaled (Link tmpl)
open Rv64mc.ProofF.Shared (word_of_bytes)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {top : Word} {m0 : MachineState}
  {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}

/-- **The memory after the shift**: the terms `idx` to `len - 1` of the buffer at `ptr` one term up, every word
outside the moved range `[ptr + 40 (idx + 1), ptr + 40 (len + 1))` and from the stack below `sp` kept;
static data and code kept. -/
def ShiftMem (env : EnvH) (sp : Word) (ptr idx len : Nat) (M M' : MachineState) : Prop :=
  (∀ j o, idx ≤ j → j < len → o < 5 →
    M'.getMem (BitVec.ofNat 64 (ptr + 40 * (j + 1) + 8 * o)) = M.getMem (BitVec.ofNat 64 (ptr + 40 * j + 8 * o))) ∧
  (∀ a : Word, (a.toNat < ptr + 40 * (idx + 1) ∨ ptr + 40 * (len + 1) ≤ a.toNat) →
    (a.toNat < env.stackLimit.toNat ∨ sp.toNat ≤ a.toNat) → M'.getMem a = M.getMem a) ∧
  env.Static M' ∧ M'.code = M.code

set_option linter.unusedTactic false in
/-- **The shift** (labels 222 to 232): from label 222 with `x21` the term at `idx` of the buffer at `ptr` (room for
`len + 1` terms, in the heap), `x6` the length `len > idx`, to label 33 with `x5` and `x6` reloaded from the frame and
`ShiftMem`; the callee-saved registers kept. -/
theorem shift (F : Fx env p i L top m0) (hae : env.alloc = AllocEnv.image) {needV : Nat}
    (hV : Hyp.MemmoveGH env p L.memmove.idx needV) (hroomV : env.stackLimit.toNat + 0xc0 + needV ≤ top.toNat)
    {M : MachineState} {r : Reg → Word} {ptr idx len : Nat}
    (h2 : r .x2 = top + 0xffffffffffffff40#64) (hS : env.Static M) (hcode : M.code = m0.code)
    (h6 : r .x6 = BitVec.ofNat 64 len) (h19 : r .x19 = BitVec.ofNat 64 idx)
    (h21 : r .x21 = BitVec.ofNat 64 (ptr + 40 * idx)) (hidx : idx < len)
    (hp8 : ptr % 8 = 0) (hpb : env.alloc.bottom ≤ ptr) (hpt : ptr + 40 * (len + 1) ≤ env.alloc.top)
    (hk : ∀ r' M', ShiftMem env (r .x2) ptr idx len M M' → r' .x2 = r .x2 → r' .x5 = M.getMem (r .x2 + 32#64) →
      r' .x6 = M.getMem (r .x2 + 56#64) → r' .x8 = r .x8 → r' .x9 = r .x9 → r' .x18 = r .x18 →
      r' .x19 = r .x19 → r' .x20 = r .x20 → r' .x21 = r .x21 → r' .x22 = r .x22 → r' .x23 = r .x23 →
      r' .x24 = r .x24 → r' .x25 = r .x25 → r' .x26 = r .x26 → r' .x27 = r .x27 → At p i Q ret top rest 66 r' M') :
    At p i Q ret top rest 444 r M := by
  have hp := F.hp
  have hL := F.hL
  obtain ⟨wf1, -, -, -, -, -, -, wf8, -⟩ := F.win.winFacts
  obtain ⟨Ih, Is, -, -, -, -, -, -, -, -, Ib, It⟩ := imgFacts hae
  have hroom := F.room
  have hal := F.al
  have hss := env.stat_le_stack
  have hlay := env.layout
  have hsp : (r .x2).toNat = top.toNat - 192 := by rw [h2]; exact Rv64mc.ProofF.Heap.toNat_neg rfl (by omega)
  have hn : 40 * (len - idx) < 2 ^ 32 := by omega
  -- the call's arguments, as numbers
  have eSub : (r .x6 - r .x19).toNat = len - idx := by
    rw [h6, h19, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have eN : ((r .x6 - r .x19) <<< 5 + (r .x6 - r .x19) <<< 3).toNat = 40 * (len - idx) := by
    rw [sh53 (by rw [eSub]; omega), eSub]
  have eD : (r .x21 + 40#64).toNat = ptr + 40 * (idx + 1) := by
    rw [h21, BitVec.toNat_add, BitVec.toNat_ofNat]; have : (40#64 : Word).toNat = 40 := rfl; omega
  have h21n : (r .x21).toNat = ptr + 40 * idx := by rw [h21, BitVec.toNat_ofNat]; omega
  unfold At
  rv_symT hp stop [66] with [hL] using [hV]
  · omega
  · exact hS
  · rw [eN, h21n]
    refine .inr ⟨?_, .inl ?_⟩
    · rw [inWindow_iff, BitVec.toNat_ofNat]; omega
    · omega
  · rw [eN, eD]
    exact .inr (.inr ⟨by omega, by omega⟩)
  · omega
  · exact (F.win.callee (by omega)).after hcode
  · have hns : ∀ {a : Word} {k : Nat}, a.toNat = (r .x2).toNat + k → k < 0xc0 →
        ¬ StackW env (r .x2) (fun a => (r .x21 + 40#64).toNat / 8 * 8 ≤ a.toNat ∧
          a.toNat < (r .x21 + 40#64).toNat + ((r .x6 - r .x19) <<< 5 + (r .x6 - r .x19) <<< 3).toNat) a :=
      fun h _ hw => by rcases hw with hw | hw <;> [omega; (rw [eD] at hw; omega)]
    have e32 : (r .x2 + 32#64).toNat = (r .x2).toNat + 32 := toNat_add_ofNat (by omega)
    have e56 : (r .x2 + 56#64).toNat = (r .x2).toNat + 56 := toNat_add_ofNat (by omega)
    refine hk _ _ ⟨fun j o hj hjl ho => ?_, fun a hapart hst => ?_, hret1_15, hret1_18⟩
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · have hb := word_of_bytes (M := M) (M' := m1) (d := r .x21 + 40#64) (s := r .x21)
        (n := 40 * (len - idx)) (o := 40 * (j - idx) + 8 * o) (by rw [eD]; omega) (by rw [h21n]; omega)
        (by rw [eD]; omega) (by rw [h21n]; omega) (by omega) (by omega) (fun k hk => by
          rw [← eN] at hk; exact hret1_16 k hk)
      have a1 : r .x21 + 40#64 + BitVec.ofNat 64 (40 * (j - idx) + 8 * o) =
          BitVec.ofNat 64 (ptr + 40 * (j + 1) + 8 * o) := by
        apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat (by rw [eD]; omega), eD, BitVec.toNat_ofNat]; omega
      have a2 : r .x21 + BitVec.ofNat 64 (40 * (j - idx) + 8 * o) =
          BitVec.ofNat 64 (ptr + 40 * j + 8 * o) := by
        apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat (by rw [h21n]; omega), h21n, BitVec.toNat_ofNat]; omega
      rw [← a1, ← a2]; exact hb
    · refine hret1_14 a fun hw => ?_
      rcases hw with hw | hw
      · omega
      · rw [eD, eN] at hw; omega
    all_goals first | rfl | exact hret1_14 _ (hns e32 (by decide)) | exact hret1_14 _ (hns e56 (by decide))

/-- info: 'Rv64mc.ProofF.Layout.AddScaled.shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.AddScaled.shift
