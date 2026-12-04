/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.RowNs

  **`table_sumcheck`'s row's `next_scalars`** (labels 1132 to 1144): `TABLE_WIDTHS[opcode]` read, then
  `next_scalars(sp + 0x198, tr, width)` through `NextScalarsC`, its result's three words into `s11`, `s9`, `s1`; to the
  row's push (label 1145) on `Ok`, to the error exit (label 1378) on `Err` (the niche `-1` in the first word).

  ## Main definitions

  * `NsPost`

  ## Main results

  * `rw_ns`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.Mem
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.Basic
import Rv64mcFaithful.ProofF.Shared.Contracts.Transcript

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bytecode.Evaluate (At)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame}

/-- **`next_scalars`' post** at the slot `sl` and the transcript `trp`, for `n` scalars: `Ok` with the `Vec<E>` (its
buffers new and in use), the transcript `t'`, its proof's address kept; or `Err` with the live set as it was and not
at `absorb`'s panic. -/
def NsPost (env : EnvH) (t : Model.TState) (bs : List Hole) (n : Nat) (sl trp : Word) (live live' : List Hole)
    (M M' : MachineState) : Prop :=
  match (Model.TM.nextScalars n).run t with
  | some (vs, t') => ∃ bufs, live'.Perm (bufs ++ live) ∧ (∀ b ∈ bufs, b ∉ live) ∧
      ResultVecEAt M' sl (some (vs.map Model.limbs)) bufs ∧
      M'.getMem (sl + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 (collectCap n) ∧
      TranscriptAtH env M' trp t' bs ∧ proofAddr M' trp = proofAddr M trp
  | none => live'.Perm live ∧ ResultVecEAt M' sl none [] ∧
      M'.getMem (sl + BitVec.ofNat 64 GenF.Layouts.ResultVecE.Err.f0) =
        BitVec.ofNat 64 GenF.Layouts.VerifierError.StreamExhausted.tag ∧ ¬ nextScalarsFail n t

set_option linter.unusedVariables false in -- context facts the executor's closers read by scanning
set_option rv_sym.heap true in
/-- **Labels 1132 to 1144**: the width `wd = TABLE_WIDTHS[opcode]` (`a0` the opcode, the table at the frame's
`0x190`), `next_scalars(sp + 0x198, trp, wd)` (`trp` at `top + 24`); to label 1145 or 1378 by the result's first
word, with `NextScalarsC`'s post (`NsPost`); the stop is `next_scalars`'. -/
theorem rw_ns (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {nN : Nat}
    (hNS : NextScalarsC env p L.nextScalars.idx nN) (hroom : env.stackLimit.toNat + 0x240 + nN ≤ top.toNat)
    (h16 : top.toNat % 16 = 0) {Out : Word → Prop} {live lv : List Hole} {τ' : Nat} {regs : Reg → Word}
    {m M : MachineState} (hM : Mx env Out live lv τ' top ret regs m M) (hx2 : regs .x2 = top)
    {t : Model.TState} {bs : List Hole} {wd : Nat} {TW trp : Word} {r : Reg → Word}
    (h2 : r .x2 = top + 18446744073709551040#64)
    (m440 : M.getMem (top + 18446744073709551440#64) = TW) (mw : M.getMem (TW + r .x10 <<< 3) = BitVec.ofNat 64 wd)
    (hwd : wd < 2 ^ 64) (ww : inWindow (TW + r .x10 <<< 3) 8 = true) (aw : (TW + r .x10 <<< 3).toNat % 8 = 0)
    (m258 : M.getMem (top + 24#64) = trp) (w258 : inWindow (top + 24#64) 8 = true)
    (hpre : TranscSlotPre env lv bs (top + 18446744073709551040#64) trp (top + 18446744073709551448#64)
      GenF.Layouts.ResultVecE.byteSize t M)
    (hstop : ∀ fr st r' m', r' .x10 = 2 → (¬ Room env.alloc τ' (collectP wd) ∨ nextScalarsFail wd t) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' M' lv' (g' : LHeap) pc, r' .x2 = top + 18446744073709551040#64 → r' .x8 = r .x8 →
      r' .x18 = r .x18 → r' .x19 = r .x19 → r' .x20 = r .x20 → r' .x21 = r .x21 → r' .x22 = r .x22 →
      r' .x23 = r .x23 → r' .x24 = r .x24 → r' .x26 = r .x26 →
      r' .x27 = M'.getMem (top + 18446744073709551448#64) → r' .x25 = M'.getMem (top + 18446744073709551456#64) →
      r' .x9 = M'.getMem (top + 18446744073709551464#64) →
      (M'.getMem (top + 18446744073709551448#64) = 18446744073709551615#64 → pc = 2756) →
      (M'.getMem (top + 18446744073709551448#64) ≠ 18446744073709551615#64 → pc = 2290) →
      FrameW (MayWriteH env.stackLimit env.alloc lv [] (top + 18446744073709551040#64) fun a =>
        ((top + 18446744073709551448#64).toNat ≤ a.toNat ∧
          a.toNat < (top + 18446744073709551448#64).toNat + GenF.Layouts.ResultVecE.byteSize) ∨
        (trp.toNat ≤ a.toNat ∧ a.toNat < trp.toNat + GenF.Layouts.Transcript.byteSize)) M M' →
      AllocAt env.alloc M' g' lv' → PostRel lv [] τ' (collectP wd) lv' → env.Static M' → M'.code = M.code →
      NsPost env t bs wd (top + 18446744073709551448#64) trp lv lv' M M' →
      At p i Q ret top rest pc r' M') :
    At p i Q ret top rest 2264 r M := by
  obtain ⟨⟨g, hA, hτ⟩, -, -, hst, hW, -⟩ := id hM
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := hW.winFacts
  have hwn : (BitVec.ofNat 64 wd).toNat = wd := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hwd
  subst m258 m440
  obtain ⟨hbs, ⟨hT, hd0, hr0, hap⟩, hoa, hoq, hd, hal8, hof, hat, haq, hab⟩ := hpre
  have hR := h2
  unfold At
  rv_introT hR
  rv_symTH hp stop [2290, 2756] with [hL] using [hNS t bs lv [] τ']
  all_goals try first
    | with_reducible exact ww
    | with_reducible exact w258
    | exact hr0
    | exact hoa
    | exact hoq
    | exact hof
    | exact ⟨g, hA, by simp, hτ⟩
    | (intro fr st r' m' hs hacc
       simp only [Tactic.rf_set_x1, Tactic.rf_get_x12, mw, hwn] at hs
       exact hstop fr st r' m' hs.1 hs.2 hacc)
  all_goals (
      obtain ⟨g', lv', hA', hP', hpost⟩ := hret1_16
      simp only [mw, hwn] at hP' hpost
      refine hk _ m1 lv' g' _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun h => ?_) (fun h => ?_) hret1_14 hA' hP'
        hret1_15 hret1_17 hpost
      all_goals first
        | rw [Tactic.rf_get_x2]
        | rw [Tactic.rf_get_x8]
        | rw [Tactic.rf_get_x9]
        | rw [Tactic.rf_get_x18]
        | rw [Tactic.rf_get_x19]
        | rw [Tactic.rf_get_x20]
        | rw [Tactic.rf_get_x21]
        | rw [Tactic.rf_get_x22]
        | rw [Tactic.rf_get_x23]
        | rw [Tactic.rf_get_x24]
        | rw [Tactic.rf_get_x25]
        | rw [Tactic.rf_get_x26]
        | rw [Tactic.rf_get_x27]
        | rfl
        | exact absurd hc h
        | exact absurd h hc)

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.rw_ns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rw_ns

end Rv64mc.ProofF.Bus.TableSumcheck
