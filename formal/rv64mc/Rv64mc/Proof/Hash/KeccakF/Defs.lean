/-
  Rv64mc.Proof.Hash.KeccakF.Defs

  The invariants of `keccak_f`'s functional total proof, over `Proof.Hash.KeccakFT`'s (`Inv`, `Head`, `Body`,
  `Inner`, `MemInv`): the lanes the round loop's head holds (`Lanes`: fifteen in registers, ten in stack slots), the
  round constants' copy (`RCAt`), and the state after `k` of the `24` rounds left (`stAt`).

  ## Main definitions

  * `stAt`, `Lanes`, `RCAt`, `HeadF`, `ContF`, `CtxF`
-/

import Rv64mc.Proof.Hash.KeccakFT
import Rv64mc.Proof.Hash.KeccakF.Round

namespace Rv64mc.Proof.Hash.KeccakF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Hash.KeccakF Rv64mc.Proof.Hash.KeccakFT
open Rv64mc.Proof.Runtime.MemsetT (MemsetSafeT)
open Rv64mc.Gen.Verifier.Hash.KeccakF

/-- The state with `k` of the `24` rounds left. -/
def stAt (ws : List Word) (k : Nat) : List Word := (Model.keccakRCRust.take (24 - k)).foldl Model.keccakRoundRust ws

attribute [local irreducible] Model.keccakRoundRust in
theorem length_foldl_round (rcs : List Word) {a : List Word} (ha : a.length = 25) :
    (rcs.foldl Model.keccakRoundRust a).length = 25 := by
  induction rcs generalizing a with
  | nil => exact ha
  | cons rc rcs ih => rw [List.foldl_cons]; exact ih (length_round ha rc)

theorem length_stAt {ws : List Word} (h : ws.length = 25) (k : Nat) : (stAt ws k).length = 25 :=
  length_foldl_round _ h

attribute [local irreducible] Model.keccakRoundRust in
/-- A round from `k` rounds left to `k - 1`. -/
theorem stAt_pred (ws : List Word) {k : Nat} (h0 : 0 < k) (h24 : k ≤ 24) :
    stAt ws (k - 1) = Model.keccakRoundRust (stAt ws k) (Model.keccakRCRust.getD (24 - k) 0) := by
  have e : 24 - (k - 1) = (24 - k) + 1 := by omega
  have hl : (24 - k) < Model.keccakRCRust.length := by simp only [Model.keccakRCRust, List.length_cons]; omega
  unfold stAt
  rw [e, List.take_add_one, List.foldl_append, List.getElem?_eq_getElem hl, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hl, Option.toList_some, List.foldl_cons, List.foldl_nil, Option.getD_some]

theorem stAt_24 (ws : List Word) : stAt ws 24 = ws := rfl

theorem stAt_0 (ws : List Word) : stAt ws 0 = Model.keccakFRust ws := rfl

/-- The lanes `st` at the round loop's head: fifteen in registers, ten in the frame's slots (`sp + 0x38` ...). -/
def Lanes (top : Word) (st : List Word) (r : Reg → Word) (M : MachineState) : Prop :=
  r .x5 = st.getD 0 0 ∧ r .x14 = st.getD 4 0 ∧ r .x15 = st.getD 5 0 ∧ r .x26 = st.getD 7 0 ∧
    r .x24 = st.getD 9 0 ∧ r .x11 = st.getD 10 0 ∧ r .x30 = st.getD 13 0 ∧ r .x21 = st.getD 14 0 ∧
    r .x12 = st.getD 15 0 ∧ r .x28 = st.getD 17 0 ∧ r .x1 = st.getD 18 0 ∧ r .x29 = st.getD 19 0 ∧
    r .x7 = st.getD 20 0 ∧ r .x19 = st.getD 23 0 ∧ r .x17 = st.getD 24 0 ∧
    M.getMem (top + 0xfffffffffffffda8#64) = st.getD 1 0 ∧ M.getMem (top + 0xfffffffffffffdc8#64) = st.getD 2 0 ∧
    M.getMem (top + 0xfffffffffffffdf0#64) = st.getD 3 0 ∧ M.getMem (top + 0xfffffffffffffdf8#64) = st.getD 6 0 ∧
    M.getMem (top + 0xfffffffffffffdb0#64) = st.getD 8 0 ∧ M.getMem (top + 0xfffffffffffffde0#64) = st.getD 11 0 ∧
    M.getMem (top + 0xfffffffffffffdd0#64) = st.getD 12 0 ∧ M.getMem (top + 0xfffffffffffffdc0#64) = st.getD 16 0 ∧
    M.getMem (top + 0xfffffffffffffdb8#64) = st.getD 21 0 ∧ M.getMem (top + 0xfffffffffffffdd8#64) = st.getD 22 0

/-- The round constants' copy at `sp + 0xa0`. -/
def RCAt (top : Word) (M : MachineState) : Prop :=
  ∀ c < 24, M.getMem (top + 0xfffffffffffffe10#64 + BitVec.ofNat 64 (8 * c)) = Model.keccakRCRust.getD c 0

/-- The round loop's head, `k` rounds left, with the lanes and the round constants. -/
def HeadF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (ws : List Word) (k : Nat)
    (r : Reg → Word) (M : MachineState) : Prop :=
  Head env ret top regs m k r M ∧ Lanes top (stAt ws k) r M ∧ RCAt top M

/-- The `π` loop's head, `n` lanes left: `Inner`, the round constants, this round's constant in its slot, the
    θ-lanes in the state, and the array's entries the loop has written. -/
def InnerF (env : Env) (L : Link) (ret top : Word) (regs : Reg → Word) (m : MachineState) (ws : List Word)
    (k n : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  Inner env L ret top regs m k n r M ∧ RCAt top M ∧
    M.getMem (top + 0xfffffffffffffde0#64) = Model.keccakRCRust.getD (24 - k) 0 ∧
    (∀ j < 25, M.getMem (regs .x10 + BitVec.ofNat 64 (8 * j)) = (thetaR (stAt ws k)).getD j 0) ∧
    ∀ j < 25 - n, M.getMem (top + 0xfffffffffffffed0#64 + BitVec.ofNat 64 (8 * Model.keccakPiRust.getD j 0)) =
      ((thetaR (stAt ws k)).getD j 0).rotateLeft (Model.keccakRhoRust.getD j 0)

/-- After the `π` loop: `Body`, the round constants, this round's constant in its slot, and the array `ρ` and `π`
    made of the θ-lanes. -/
def ChiF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (ws : List Word) (k : Nat)
    (r : Reg → Word) (M : MachineState) : Prop :=
  Body env ret top regs m k r M ∧ RCAt top M ∧
    M.getMem (top + 0xfffffffffffffde0#64) = Model.keccakRCRust.getD (24 - k) 0 ∧
    ∀ j < 25, M.getMem (top + 0xfffffffffffffed0#64 + BitVec.ofNat 64 (8 * Model.keccakPiRust.getD j 0)) =
      ((thetaR (stAt ws k)).getD j 0).rotateLeft (Model.keccakRhoRust.getD j 0)

/-- After χ and ι, before the round loop's test (`pc` 751): `Inv`, the array's base, the round counter incremented in
    `a3`, `24` in `a0`, and the round's lanes in the head's registers and slots and in the state. -/
def PostChiF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (ws : List Word) (k : Nat)
    (r : Reg → Word) (M : MachineState) : Prop :=
  Inv env ret top regs m r M ∧ r .x23 = top + 0xfffffffffffffed0#64 ∧ (r .x13).toNat + k = 25 ∧ r .x10 = 24#64 ∧
    0 < k ∧ Lanes top (stAt ws (k - 1)) r M ∧ RCAt top M ∧
    ∀ j < 25, M.getMem (regs .x10 + BitVec.ofNat 64 (8 * j)) = (stAt ws (k - 1)).getD j 0

/-- The continuation every part is proved against: the functional contract's, at the return. -/
abbrev ContF (env : Env) (p : Lprog (Op Reg) Reg) (Q : State rvIsa → Prop) (ws : List Word) (ret top : Word)
    (rest : List Frame) (regs : Reg → Word) (m : MachineState) : Prop :=
  ∀ r' m', HoldsT.post env (Post ws) Out ret top regs m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩

/-- The fixed facts every part takes. -/
structure CtxF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (needC : Nat) (Q : State rvIsa → Prop)
    (ws : List Word) (ret top : Word) (rest : List Frame) (regs : Reg → Word) (m : MachineState) : Prop where
  hp : p[i]? = some (tmpl L)
  hL : L.WF p
  hset : MemsetSafeT env p L.memset.idx needC
  F : Fx env L needC top regs m
  hws : ws.length = 25
  own : env.Owned m top (regs .x10) stateBytes
  hk : ContF env p Q ws ret top rest regs m

end Rv64mc.Proof.Hash.KeccakF
