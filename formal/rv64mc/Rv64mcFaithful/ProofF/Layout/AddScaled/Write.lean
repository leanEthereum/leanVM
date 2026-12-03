/-
  Rv64mcFaithful.ProofF.Layout.AddScaled.Write

  **The insert path's reduction and stores** (labels 33 to 80): from the three products of the weight `w` and
  `other`'s coefficient `c` (in `x26`, `x25`, `x24`, `x22`, `x23`, `x27`, as `ins_mid`'s `MidRegs` leaves them), the
  inlined reduction gives `Model.eMul w c`; the new term `(monomial, w c)` is written at `x21` (the monomial's length
  `x18` as capacity and length, its buffer from `sp + 0x28`), `self`'s length becomes `len + 1`; then to the outer
  loop's head (label 81) with `other`'s next term from `sp + 0x30`, or past its last term to the epilogue (label 308).

  ## Main definitions

  * `insMem`

  ## Main results

  * `write`
-/

import Rv64mcFaithful.ProofF.Layout.AddScaled.Update
import Rv64mcFaithful.ProofF.Shared.Lemmas.Bytes

namespace Rv64mc.ProofF.Layout.AddScaled

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Field
open Rv64mc.GenF.Verifier.Layout.Form.AddScaled (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {top : Word} {m0 : MachineState}
  {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}

/-- **The memory after the insert's stores**: the term at `t` (capacity and length `n`, buffer `q`, coefficient
`e`), then `self`'s length `l` at `self + 16`. -/
def insMem (M : MachineState) (t self n q : Word) (e : Word × Word) (l : Word) : MachineState :=
  (((((M.setMem t n).setMem (t + 8#64) q).setMem (t + 16#64) n).setMem (t + 24#64) e.1).setMem (t + 32#64)
    e.2).setMem (self + 16#64) l

set_option hygiene false in
/-- Two addresses apart, from their offsets' `toNat` facts. -/
local macro "anes" : tactic => `(tactic| simp only [et8, et16, et24, et32, es16, ep8, ep40, ep48])

set_option hygiene false in
local macro "ane" : tactic => `(tactic| (apply Tactic.ne_of_toNat; anes; omega))

set_option hygiene false in
/-- A store into the term or `self`'s header misses the code. -/
local macro "anc" : tactic => `(tactic| exact (F.win.after (by simp only [MachineState.code_setMem, hcode])).noCodeAt
  (by rw [inWindow_iff]; anes; omega) (by decide))

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
/-- **The reduction and the stores** (labels 33 to 80): the new term at `x21` with coefficient `Model.eMul (w0, w1)
(c0, c1)`, `self`'s length `x6 + 1`; out at label 81 with `x23` the frame's `sp + 0x30` where it is not the end
(`sp + 8`), else at label 308. `self`'s header (at `x5`, in a window, above the frame or in the heap) and the term
(in the heap) are apart. -/
theorem write (F : Fx env p i L top m0) {M : MachineState} {r : Reg → Word} {w0 w1 c0 c1 : Word}
    (h2 : r .x2 = top + 0xffffffffffffff40#64) (hcode : M.code = m0.code)
    (h26 : r .x26 = lo128 (Model.clmul w0 c0)) (h25 : r .x25 = hi128 (Model.clmul w0 c0))
    (h24 : r .x24 = lo128 (Model.clmul w1 c1)) (h22 : r .x22 = hi128 (Model.clmul w1 c1))
    (h23 : r .x23 = lo128 (Model.clmul (w0 ^^^ w1) (c1 ^^^ c0)))
    (h27 : r .x27 = hi128 (Model.clmul (w0 ^^^ w1) (c1 ^^^ c0)))
    (ht : (r .x21).toNat + 40 ≤ 0x78000000) (ht0 : 0x10000000 ≤ (r .x21).toNat) (ht8 : (r .x21).toNat % 8 = 0)
    (hsw : inWindow (r .x5) 24 = true) (hs8 : (r .x5).toNat % 8 = 0)
    (hsa : top.toNat ≤ (r .x5).toNat ∨ (r .x5).toNat + 24 ≤ 0x78000000)
    (hst : (r .x5).toNat + 24 ≤ (r .x21).toNat ∨ (r .x21).toNat + 40 ≤ (r .x5).toNat)
    (hnext : ∀ r' e0 e1, e0 = (Model.eMul (w0, w1) (c0, c1)).1 → e1 = (Model.eMul (w0, w1) (c0, c1)).2 →
        r' .x2 = r .x2 → r' .x5 = r .x5 → r' .x8 = r .x8 → r' .x23 = M.getMem (r .x2 + 48#64) →
        r' .x27 = 1#64 → M.getMem (r .x2 + 48#64) ≠ M.getMem (r .x2 + 8#64) →
        At p i Q ret top rest 162 r' (insMem M (r .x21) (r .x5) (r .x18) (M.getMem (r .x2 + 40#64)) (e0, e1)
          (r .x6 + 1#64)))
    (hend : ∀ r' e0 e1, e0 = (Model.eMul (w0, w1) (c0, c1)).1 → e1 = (Model.eMul (w0, w1) (c0, c1)).2 →
        r' .x2 = r .x2 → M.getMem (r .x2 + 48#64) = M.getMem (r .x2 + 8#64) →
        At p i Q ret top rest 616 r' (insMem M (r .x21) (r .x5) (r .x18) (M.getMem (r .x2 + 40#64)) (e0, e1)
          (r .x6 + 1#64))) :
    At p i Q ret top rest 66 r M := by
  have hp := F.hp
  obtain ⟨wf1, -, -, -, -, -, -, wf8, -⟩ := F.win.winFacts
  have hroom := F.room
  have hsp : (r .x2).toNat = top.toNat - 192 := by rw [h2]; exact Rv64mc.ProofF.Heap.toNat_neg rfl (by omega)
  have et : ∀ {k : Nat}, k ≤ 32 → (r .x21 + BitVec.ofNat 64 k).toNat = (r .x21).toNat + k :=
    fun hk => toNat_add_ofNat (by omega)
  have et8 := et (k := 8) (by omega)
  have et16 := et (k := 16) (by omega)
  have et24 := et (k := 24) (by omega)
  have et32 := et (k := 32) (by omega)
  have hsw' := hsw
  rw [inWindow_iff] at hsw'
  have es16 : (r .x5 + 16#64).toNat = (r .x5).toNat + 16 := toNat_add_ofNat (by omega)
  have ep : ∀ {k : Nat}, k < 192 → (r .x2 + BitVec.ofNat 64 k).toNat = (r .x2).toNat + k :=
    fun hk => toNat_add_ofNat (by omega)
  have ep8 := ep (k := 8) (by omega)
  have ep40 := ep (k := 40) (by omega)
  have ep48 := ep (k := 48) (by omega)
  have hx : c1 ^^^ c0 = c0 ^^^ c1 := BitVec.xor_comm c1 c0
  unfold At
  rv_symT hp stop [162, 616]
  all_goals try anc
  all_goals try (exact (F.win.after hcode).noCodeAt (by rw [inWindow_iff]; omega) (by decide))
  all_goals simp (disch := ane) only [MachineState.getMem_setMem_ne] at hc ⊢
  · refine hend _ _ _ ?_ ?_ ?_ (by simpa using hc)
    · simp only [h22, h23, h24, h25, h26, h27, hx]; rw [Rv64mc.ProofF.Shared.eMul_eq_halves]; field_norm; ac_rfl
    · simp only [h22, h23, h24, h25, h26, h27, hx]; rw [Rv64mc.ProofF.Shared.eMul_eq_halves]; field_norm; ac_rfl
    · simp only [updReg, reduceCtorEq, ↓reduceIte]
  · refine hnext _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [h22, h23, h24, h25, h26, h27, hx]; rw [Rv64mc.ProofF.Shared.eMul_eq_halves]; field_norm; ac_rfl
    · simp only [h22, h23, h24, h25, h26, h27, hx]; rw [Rv64mc.ProofF.Shared.eMul_eq_halves]; field_norm; ac_rfl
    all_goals try simp only [updReg, reduceCtorEq, ↓reduceIte]
    simpa using hc

end Rv64mc.ProofF.Layout.AddScaled

/-- info: 'Rv64mc.ProofF.Layout.AddScaled.write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.AddScaled.write
