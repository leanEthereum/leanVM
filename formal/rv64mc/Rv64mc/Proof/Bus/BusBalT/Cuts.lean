/-
  Rv64mc.Proof.Bus.BusBalT.Cuts

  The invariants at `verify_bus_balance`'s remaining cut points (template label = program counter / 2), so that the
  parts between them have fixed interfaces: `C1Inv` at 364 (the second claims part's start, `Cl1.lean`), `C2Inv` at
  532 (after the four claims and the two `index_mle`s), `BInv` at 728 (after the bytecode's share), `LInv k` at 954
  (the side loop's head, side `k`) and `OInv` at 1686 (the loop's exit, before the result's stores, which end in
  `Fin.lean`'s `FInv` at 138).

  Every invariant names the registers the code reads later and facts about the frame's words. From the loop's head
  on, `add_scaled` writes heap objects the function allocated (the forms' headers and buffers), so `HKeep` no longer
  carries what was allocated before: `LInv` keeps the claims' facts at a snapshot `M0` taken before the forms were
  allocated (`Since`: the heap below `NEXT` at `M0` kept since; `FR` over the claims' header), and states the
  forms and the totals at the current memory, every piece of them (`FPiece`) at or above `NEXT` at `M0` and apart
  from the others (`FSep`, `TotOk`). Only the claims need the snapshot: every other fact `LInv` states reads frame
  words alone (headers, and `NEXT` through `Live`), which the loop's calls keep by their frames.

  ## Main definitions

  * `ClaimsC`, `C2Inv`, `BInv`, `Since`, `SideOk`, `FormFoot`, `FPiece`, `FSep`, `TotOk`, `LInv`, `CSep`, `OInv`
-/

import Rv64mc.Proof.Bus.BusBalT.Cw
import Rv64mc.Proof.Layout.FromElemVecFormT

namespace Rv64mc.Proof.Bus.BusBalT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Bus.GkrT (HKeep VecOk)

/-- **The claims at `a`, allocated since the entry `m`**: `ClaimsT`, the buffer at or above `NEXT` at `m`. -/
def ClaimsC (env : Env) (m M : MachineState) (a : Word) : Prop :=
  ClaimsT env M a ∧ (env.next m).toNat ≤ (vecPtr M a).toNat

/-- At the bytecode's share (instruction 266): `C1Inv`'s registers but `x9`; `BaseM`, `BL3`, the weights, `PtOk`,
    the values `SlOk`, `memory`, the four claims at `sp + 0x1f8` `ClaimsC`. -/
def C2Inv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 ∧ R .x23 = regs .x11 ∧
    R .x19 = m.getMem (regs .x11 + 152#64) ∧ R .x18 = m.getMem (regs .x11 + 160#64) ∧
    R .x24 = m.getMem (regs .x11 + 32#64) ∧ R .x26 = m.getMem (regs .x11 + 40#64) ∧
    R .x27 = m.getMem (regs .x11 + 56#64) ∧ R .x20 = m.getMem (regs .x11 + 64#64) ∧
    R .x21 = m.getMem (regs .x11 + 80#64) ∧ R .x25 = m.getMem (regs .x11 + 88#64) ∧
    BaseM env ret top regs m M ∧ BL3 env top m M (regs .x11) ∧
    VecT env M (top + 18446744073709550920#64) 16 ∧ vecLen M (top + 18446744073709550920#64) = 16#64 ∧
    PtOk env top m M (regs .x11) ∧
    SlOk env M (M.getMem (top + 18446744073709550688#64)) (M.getMem (top + 18446744073709550624#64)) ∧
    VecT env M (top + 18446744073709550944#64) 16 ∧ ClaimsC env m M (top + 18446744073709550968#64)

/-- At the framework (instruction 364): `C2Inv`'s registers but `x19`; its memory facts, and the bytecode point at
    `sp + 0x240` a vector of `E`s. -/
def BInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 ∧ R .x23 = regs .x11 ∧
    R .x18 = m.getMem (regs .x11 + 160#64) ∧
    R .x24 = m.getMem (regs .x11 + 32#64) ∧ R .x26 = m.getMem (regs .x11 + 40#64) ∧
    R .x27 = m.getMem (regs .x11 + 56#64) ∧ R .x20 = m.getMem (regs .x11 + 64#64) ∧
    R .x21 = m.getMem (regs .x11 + 80#64) ∧ R .x25 = m.getMem (regs .x11 + 88#64) ∧
    BaseM env ret top regs m M ∧ BL3 env top m M (regs .x11) ∧
    VecT env M (top + 18446744073709550920#64) 16 ∧ vecLen M (top + 18446744073709550920#64) = 16#64 ∧
    PtOk env top m M (regs .x11) ∧
    SlOk env M (M.getMem (top + 18446744073709550688#64)) (M.getMem (top + 18446744073709550624#64)) ∧
    VecT env M (top + 18446744073709550944#64) 16 ∧ ClaimsC env m M (top + 18446744073709550968#64) ∧
    VecT env M (top + 18446744073709551040#64) 16

/-- **Since `M0`**: `NEXT` no lower, and every word below `NEXT` at `M0` kept (the caller's data and what the
    function allocated before `M0`). -/
def Since (env : Env) (_m M0 M : MachineState) : Prop :=
  (env.next M0).toNat ≤ (env.next M).toNat ∧ ∀ a : Word, a.toNat < (env.next M0).toNat → M.getMem a = M0.getMem a

/-- **Side `j`'s record** at `S + 80 j` (`S = sp + 0x2d8`, the `sides` array): its framework fingerprints a vector of
    `E`s; its blocks the `Layout`'s `push`, `pull` or `count` (pointer and length at `+ 24`, `+ 32`); its bus layout
    `BL3`'s (at `+ 40`); its weights (pointer and length at `+ 48`, `+ 56`) in a window and aligned. -/
def SideOk (env : Env) (top : Word) (m M : MachineState) (a S : Word) (j : Nat) : Prop :=
  VecT env M (S + BitVec.ofNat 64 (80 * j)) 16 ∧
    M.getMem (S + BitVec.ofNat 64 (80 * j + 24)) = m.getMem (a + BitVec.ofNat 64 (32 + 24 * j)) ∧
    M.getMem (S + BitVec.ofNat 64 (80 * j + 32)) = m.getMem (a + BitVec.ofNat 64 (40 + 24 * j)) ∧
    M.getMem (S + BitVec.ofNat 64 (80 * j + 40)) = top + 18446744073709550752#64 + BitVec.ofNat 64 (56 * j) ∧
    inWindow (M.getMem (S + BitVec.ofNat 64 (80 * j + 48)))
      (16 * (M.getMem (S + BitVec.ofNat 64 (80 * j + 56))).toNat) = true ∧
    (M.getMem (S + BitVec.ofNat 64 (80 * j + 48))).toNat % 8 = 0

/-- **The `Form` at `h`'s heap**: its terms' buffer and each term's monomial's buffer. -/
def FormFoot (M : MachineState) (h b : Word) : Prop :=
  InRange (vecPtr M h) (40 * (vecCap M h).toNat) b ∨
    ∃ t, t < (vecLen M h).toNat ∧ InRange (vecPtr M (vecPtr M h + BitVec.ofNat 64 (40 * t)))
      (8 * (vecCap M (vecPtr M h + BitVec.ofNat 64 (40 * t))).toNat) b

/-- **A piece of the forms** at `P` (`n` `Vec<Form>`s): its buffer, an element's buffer (its `Form`s' headers), a
    `Form`'s heap. -/
def FPiece (M : MachineState) (P : Word) (n : Nat) (b : Word) : Prop :=
  InRange P (24 * n) b ∨
    (∃ i, i < n ∧ InRange (vecPtr M (P + BitVec.ofNat 64 (24 * i)))
      (24 * (vecLen M (P + BitVec.ofNat 64 (24 * i))).toNat) b) ∨
    ∃ i s, i < n ∧ s < (vecLen M (P + BitVec.ofNat 64 (24 * i))).toNat ∧
      FormFoot M (vecPtr M (P + BitVec.ofNat 64 (24 * i)) + BitVec.ofNat 64 (24 * s)) b

/-- **The forms' pieces apart**: every piece at or above `W` and below `NEXT`; the elements' buffers, each unless
    empty, apart from the buffer and from each other; each `Form`'s heap apart from both and from every other
    `Form`'s. -/
def FSep (env : Env) (W : Word) (M : MachineState) (P : Word) (n : Nat) : Prop :=
  (∀ b, FPiece M P n b → W.toNat ≤ b.toNat ∧ b.toNat < (env.next M).toNat) ∧
    (∀ i, i < n → (vecLen M (P + BitVec.ofNat 64 (24 * i))).toNat = 0 ∨
      Apart (vecPtr M (P + BitVec.ofNat 64 (24 * i))) (24 * (vecLen M (P + BitVec.ofNat 64 (24 * i))).toNat) P
        (24 * n)) ∧
    (∀ i i', i < i' → i' < n →
      Layout.FromElemVecFormT.BufApart M (P + BitVec.ofNat 64 (24 * i)) (P + BitVec.ofNat 64 (24 * i'))) ∧
    (∀ i s b, i < n → s < (vecLen M (P + BitVec.ofNat 64 (24 * i))).toNat →
      FormFoot M (vecPtr M (P + BitVec.ofNat 64 (24 * i)) + BitVec.ofNat 64 (24 * s)) b →
      ¬ InRange P (24 * n) b ∧ ∀ i', i' < n → ¬ InRange (vecPtr M (P + BitVec.ofNat 64 (24 * i')))
        (24 * (vecLen M (P + BitVec.ofNat 64 (24 * i'))).toNat) b) ∧
    (∀ i s i' s' b, i < n → i' < n → s < (vecLen M (P + BitVec.ofNat 64 (24 * i))).toNat →
      s' < (vecLen M (P + BitVec.ofNat 64 (24 * i'))).toNat → (i ≠ i' ∨ s ≠ s') →
      FormFoot M (vecPtr M (P + BitVec.ofNat 64 (24 * i)) + BitVec.ofNat 64 (24 * s)) b →
      ¬ FormFoot M (vecPtr M (P + BitVec.ofNat 64 (24 * i')) + BitVec.ofNat 64 (24 * s')) b)

/-- **The totals** at `sp + 0x280` (`k` pushed): a vector of `E`s of length `k`, its pointer also at `sp + 0x68`, its
    buffer none or at or above `W`, apart from every piece of the forms at `P`. -/
def TotOk (env : Env) (top W : Word) (M : MachineState) (P : Word) (n k : Nat) : Prop :=
  VecT env M (top + 18446744073709551104#64) 16 ∧ (vecLen M (top + 18446744073709551104#64)).toNat = k ∧
    M.getMem (top + 18446744073709550568#64) = vecPtr M (top + 18446744073709551104#64) ∧
    ((vecCap M (top + 18446744073709551104#64)).toNat = 0 ∨
      (W.toNat ≤ (vecPtr M (top + 18446744073709551104#64)).toNat ∧
        ∀ b, InRange (vecPtr M (top + 18446744073709551104#64))
          (16 * (vecCap M (top + 18446744073709551104#64)).toNat) b → ¬ FPiece M P n b))

/-- At the side loop's head (instruction 477), side `k`: the stack pointer, the result `x8`, the sides' array `x9`,
    `k` in `x23`, the size bound `2^63 - 8` in `x24`; `BaseM`; `BL3`, `PtOk`, the values `SlOk`, the bytecode point,
    the three sides' records (`SideOk`), the tables' pointer and length at `sp + 0xb8`, `sp + 0xc0`; the forms at
    `sp + 0x298` a vector of `Vec<Form>`s, as many as the tables, `BusFormsT`, their pointer and length also at
    `sp + 0xc8`, `sp + 0xd0`; `k` at most the values' length; the claims' buffer at or above `NEXT` at the entry;
    the claims `ClaimsT` at a snapshot `M0` taken after the entry and before the forms were allocated (`NEXT` at
    `M0` no lower than at the entry), every word below `NEXT` at `M0` kept since (`Since`) and the claims' header
    words too; the forms' pieces `FSep` at or above `NEXT` at `M0`; the totals `TotOk`. -/
def LInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x9 = top + 18446744073709551192#64 ∧
    R .x23 = BitVec.ofNat 64 k ∧ R .x24 = 9223372036854775800#64 ∧ k < 3 ∧
    BaseM env ret top regs m M ∧ BL3 env top m M (regs .x11) ∧ PtOk env top m M (regs .x11) ∧
    SlOk env M (M.getMem (top + 18446744073709550688#64)) (M.getMem (top + 18446744073709550624#64)) ∧
    VecT env M (top + 18446744073709551040#64) 16 ∧
    (∀ j, j < 3 → SideOk env top m M (regs .x11) (top + 18446744073709551192#64) j) ∧
    M.getMem (top + 18446744073709550648#64) = m.getMem (regs .x11 + 8#64) ∧
    M.getMem (top + 18446744073709550656#64) = m.getMem (regs .x11 + 16#64) ∧
    VecT env M (top + 18446744073709551128#64) 24 ∧
    vecLen M (top + 18446744073709551128#64) = m.getMem (regs .x11 + 16#64) ∧
    BusFormsT env M (vecPtr M (top + 18446744073709551128#64)) (vecLen M (top + 18446744073709551128#64)).toNat ∧
    M.getMem (top + 18446744073709550664#64) = vecPtr M (top + 18446744073709551128#64) ∧
    M.getMem (top + 18446744073709550672#64) = vecLen M (top + 18446744073709551128#64) ∧
    k ≤ (M.getMem (top + 18446744073709550624#64)).toNat ∧
    (env.next m).toNat ≤ (vecPtr M (top + 18446744073709550968#64)).toNat ∧
    ∃ M0, (env.next m).toNat ≤ (env.next M0).toNat ∧ Since env m M0 M ∧
      ClaimsT env M0 (top + 18446744073709550968#64) ∧ FR (top.toNat - 648) (top.toNat - 624) M0 M ∧
      FSep env (env.next M0) M (vecPtr M (top + 18446744073709551128#64))
        (vecLen M (top + 18446744073709551128#64)).toNat ∧
      TotOk env top (env.next M0) M (vecPtr M (top + 18446744073709551128#64))
        (vecLen M (top + 18446744073709551128#64)).toNat k

/-- **The claims apart from the forms** (headers at `sp + 0x1f8` and `sp + 0x298`): the claims' buffer at or above
    `NEXT` at the entry `m`, the forms' pieces `FSep` (at or above some `W`), none of them in the claims' buffer. -/
def CSep (env : Env) (top : Word) (m M : MachineState) : Prop :=
  (env.next m).toNat ≤ (vecPtr M (top + 18446744073709550968#64)).toNat ∧
    (∃ W, FSep env W M (vecPtr M (top + 18446744073709551128#64))
      (vecLen M (top + 18446744073709551128#64)).toNat) ∧
    ∀ b, FPiece M (vecPtr M (top + 18446744073709551128#64)) (vecLen M (top + 18446744073709551128#64)).toNat b →
      ¬ InRange (vecPtr M (top + 18446744073709550968#64)) (48 * (vecCap M (top + 18446744073709550968#64)).toNat) b

/-- At the loop's exit (instruction 843): the stack pointer, the result `x8`, `BaseM`; the claims `ClaimsT`, the
    bytecode point, the point (`VecOk` by its words at `sp + 0xd8`, `sp + 0xf0`, `sp + 0xe8`), the forms (a vector
    of `Vec<Form>`s, `BusFormsT`), the totals: what `ResOk` reads after the result's stores; `CSep`. -/
def OInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ BaseM env ret top regs m M ∧
    ClaimsT env M (top + 18446744073709550968#64) ∧ VecT env M (top + 18446744073709551040#64) 16 ∧
    VecOk env M (M.getMem (top + 18446744073709550680#64)) (M.getMem (top + 18446744073709550704#64))
      (M.getMem (top + 18446744073709550696#64)) ∧
    VecT env M (top + 18446744073709551128#64) 24 ∧
    BusFormsT env M (vecPtr M (top + 18446744073709551128#64)) (vecLen M (top + 18446744073709551128#64)).toNat ∧
    VecT env M (top + 18446744073709551104#64) 16 ∧ CSep env top m M

end Rv64mc.Proof.Bus.BusBalT
