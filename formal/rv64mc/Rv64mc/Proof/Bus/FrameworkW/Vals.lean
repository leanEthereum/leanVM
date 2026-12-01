/-
  Rv64mc.Proof.Bus.FrameworkW.Vals

  What `verify_bus_balance::{closure#2}` returns, against its entry memory (`FinR`): the code's checks on the
  lengths of `weights` and `memory`, and the three fingerprints `fwVals` at the result's pointer. `finR_of` reads
  them through the stores of the run's one return: each `dot`'s value (`DotFnT.val`) at the stack array it built
  (`elemsAt_st3`, `elemsAt_st5`) and the weights it was passed, kept from the entry by the frames of the calls and
  stores before it (`elemsAt_frame`); the last value plus `bytecode_share` by XOR of limbs (`limbs_add`).

  ## Main definitions

  * `eAt`, `fwVals`, `FinR`, `st4`, `st5`, `st9`, `stF`

  ## Main results

  * `elemsAt_frame`, `elemsAt_st3`, `elemsAt_st5`, `finR_of`
-/

import Rv64mc.Proof.Bus.FrameworkT
import Rv64mc.Proof.Multilinear.DotFnT

namespace Rv64mc.Proof.Bus.FrameworkW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime
open Rv64mc.Proof.Multilinear.DotSafeT (elemsAt)

/-- The `E` whose limbs are the words at `a` and `a + 8`. -/
def eAt (m : MachineState) (a : Word) : E := Model.ofLimbsW (m.getMem a, m.getMem (a + 8#64))

/-- The first fingerprint, from the entry: `weights` from the captures at `a1`, `pc` in `a2`, `a3`. -/
def fw0 (regs : Reg → Word) (m : MachineState) : E :=
  LeanVM.Protocol.Verifier.dot (elemsAt m (m.getMem (m.getMem (regs .x11) + 8#64)) 3)
    [1, Model.ofLimbsW (regs .x12, regs .x13), Model.gpowRust 0#64]

/-- The second fingerprint: `memory_index` and `memory` from the captures, `memory_count` in `a4`, `a5`. -/
def fw1 (regs : Reg → Word) (m : MachineState) : E :=
  LeanVM.Protocol.Verifier.dot (elemsAt m (m.getMem (m.getMem (regs .x11) + 8#64)) 5)
    [LeanVM.Protocol.Verifier.gen, eAt m (m.getMem (regs .x11 + 8#64)), Model.ofLimbsW (regs .x14, regs .x15),
      eAt m (m.getMem (m.getMem (regs .x11 + 16#64) + 8#64)),
      eAt m (m.getMem (m.getMem (regs .x11 + 16#64) + 8#64) + 16#64)]

/-- The third fingerprint: `bytecode_index` and `bytecode_share` from the captures, `bytecode_count` in `a6`,
    `a7`. -/
def fw2 (regs : Reg → Word) (m : MachineState) : E :=
  LeanVM.Protocol.Verifier.dot (elemsAt m (m.getMem (m.getMem (regs .x11) + 8#64)) 3)
    [Model.sepBytecodeRust, eAt m (m.getMem (regs .x11 + 24#64)), Model.ofLimbsW (regs .x16, regs .x17)] +
    eAt m (m.getMem (regs .x11 + 32#64))

/-- The three fingerprints, from the entry: the captures at `a1` (`&weights`, `&memory_index`, `&memory`,
    `&bytecode_index`, `&bytecode_share`), `pc`, `memory_count`, `bytecode_count` in `a2` to `a7`. -/
def fwVals (regs : Reg → Word) (m : MachineState) : List E := [fw0 regs m, fw1 regs m, fw2 regs m]

/-- What a return gives beyond `FrameworkT.PostR`: `weights` longer than four, `memory` than one, and the three
    fingerprints at the result's pointer. -/
@[irreducible] def FinR (regs : Reg → Word) (m m' : MachineState) : Prop :=
  4 < (m.getMem (m.getMem (regs .x11) + 16#64)).toNat ∧
    2 ≤ (m.getMem (m.getMem (regs .x11 + 16#64) + 16#64)).toNat ∧
    EListAt m' (m'.getMem (regs .x10 + 8#64)) ((fwVals regs m).map Model.limbs)

/-- The first array's stores (`[ONE, pc, gpow(0)]` at `sp + 8`). -/
def st4 (M : MachineState) (top x12 x13 : Word) : MachineState :=
  (((((M.setMem (top + 18446744073709551336#64) 1#64).setMem (top + 18446744073709551344#64) 0#64).setMem
    (top + 18446744073709551352#64) x12).setMem (top + 18446744073709551360#64) x13).setMem
    (top + 18446744073709551368#64) (Model.limbs (Model.gpowRust 0#64)).1).setMem
    (top + 18446744073709551376#64) (Model.limbs (Model.gpowRust 0#64)).2

/-- The second array's stores (`[SEP_MEM, memory_index, memory_count, memory[0], memory[1]]` at `sp + 0x38`),
    `memory`'s buffer `B` read from `M`. -/
def st5 (M : MachineState) (top i0 i1 x14 x15 B : Word) : MachineState :=
  (((((((((M.setMem (top + 18446744073709551384#64) 2#64).setMem (top + 18446744073709551392#64) 0#64).setMem
    (top + 18446744073709551400#64) i0).setMem (top + 18446744073709551408#64) i1).setMem
    (top + 18446744073709551416#64) x14).setMem (top + 18446744073709551424#64) x15).setMem
    (top + 18446744073709551432#64) (M.getMem B)).setMem (top + 18446744073709551440#64) (M.getMem (B + 8#64))).setMem
    (top + 18446744073709551448#64) (M.getMem (B + 16#64))).setMem
    (top + 18446744073709551456#64) (M.getMem (B + 24#64))

/-- The third array's stores (`[SEP_BYTECODE, bytecode_index, bytecode_count]` at `sp + 0x88`). -/
def st9 (M : MachineState) (top b0 b1 x16 x17 : Word) : MachineState :=
  (((((M.setMem (top + 18446744073709551464#64) 4#64).setMem (top + 18446744073709551472#64) 0#64).setMem
    (top + 18446744073709551480#64) b0).setMem (top + 18446744073709551488#64) b1).setMem
    (top + 18446744073709551496#64) x16).setMem (top + 18446744073709551504#64) x17

/-- The result's stores: the three values into the block `P`, then the slot `S`. -/
def stF (M : MachineState) (P S w0 w1 w2 w3 w4 w5 : Word) : MachineState :=
  ((((((((M.setMem P w0).setMem (P + 8#64) w1).setMem (P + 16#64) w2).setMem (P + 24#64) w3).setMem
    (P + 32#64) w4).setMem (P + 40#64) w5).setMem S 3#64).setMem (S + 8#64) P).setMem (S + 16#64) 3#64

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- Elements below `NEXT` are kept by a frame. -/
theorem elemsAt_frame {env : Env} {top : Word} {m X : MachineState} {W : Word} {n : Nat}
    (hF : env.Frame top Tactic.F m X) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (h : W.toNat + 16 * n ≤ (env.next m).toNat) : elemsAt X W n = elemsAt m W n := by
  unfold elemsAt
  congr 1
  funext j
  have hj := j.2
  have e1 : (W + BitVec.ofNat 64 (16 * j.1)).toNat = W.toNat + 16 * j.1 := toNat_add_ofNat (by omega)
  have e2 : (W + BitVec.ofNat 64 (16 * j.1) + 8#64).toNat = W.toNat + 16 * j.1 + 8 := by
    rw [toNat_add_ofNat (k := 8) (by omega), e1]
  rw [hF.getMem_below_next hnx (by omega) id, hF.getMem_below_next hnx (by omega) id]

/-- A store at another offset of the same base. -/
theorem rd_off {M : MachineState} {t c d v : Word} (h : c ≠ d) :
    (M.setMem (t + d) v).getMem (t + c) = M.getMem (t + c) :=
  MachineState.getMem_setMem_ne fun he => h ((BitVec.add_right_inj t).1 he)

/-- Three elements stored at `a`. -/
theorem elemsAt_st3 {Y : MachineState} {a a0 a1 a2 a3 a4 a5 w0 w1 w2 w3 w4 w5 : Word} (e0 : a0 = a + 0#64)
    (e1 : a1 = a + 8#64) (e2 : a2 = a + 16#64) (e3 : a3 = a + 24#64) (e4 : a4 = a + 32#64) (e5 : a5 = a + 40#64) :
    elemsAt ((((((Y.setMem a0 w0).setMem a1 w1).setMem a2 w2).setMem a3 w3).setMem a4 w4).setMem a5 w5) a 3 =
      [Model.ofLimbsW (w0, w1), Model.ofLimbsW (w2, w3), Model.ofLimbsW (w4, w5)] := by
  subst e0 e1 e2 e3 e4 e5
  simp (disch := decide) only [elemsAt, List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ, Nat.reduceMul,
    Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, MachineState.getMem_setMem_eq, rd_off]

/-- Five elements stored at `a`. -/
theorem elemsAt_st5 {Y : MachineState} {a a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 : Word}
    (e0 : a0 = a + 0#64) (e1 : a1 = a + 8#64) (e2 : a2 = a + 16#64) (e3 : a3 = a + 24#64) (e4 : a4 = a + 32#64)
    (e5 : a5 = a + 40#64) (e6 : a6 = a + 48#64) (e7 : a7 = a + 56#64) (e8 : a8 = a + 64#64) (e9 : a9 = a + 72#64) :
    elemsAt ((((((((((Y.setMem a0 w0).setMem a1 w1).setMem a2 w2).setMem a3 w3).setMem a4 w4).setMem a5 w5).setMem
      a6 w6).setMem a7 w7).setMem a8 w8).setMem a9 w9) a 5 =
      [Model.ofLimbsW (w0, w1), Model.ofLimbsW (w2, w3), Model.ofLimbsW (w4, w5), Model.ofLimbsW (w6, w7),
        Model.ofLimbsW (w8, w9)] := by
  subst e0 e1 e2 e3 e4 e5 e6 e7 e8 e9
  simp (disch := decide) only [elemsAt, List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ, Nat.reduceMul,
    Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, MachineState.getMem_setMem_eq, rd_off]

theorem ne_of_toNat {a b : Word} (h : a.toNat ≠ b.toNat) : a ≠ b := fun e => h (e ▸ rfl)

set_option hygiene false in
/-- Two words apart, as numbers (a discharger for `simp`). -/
local macro "apart" : tactic =>
  `(tactic| (apply ne_of_toNat; (try simp only [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

/-- The result's stores read back: the slot's pointer `P`, and the six words at `P`. -/
theorem stF_get {M : MachineState} {P S w0 w1 w2 w3 w4 w5 : Word} (hPS : P.toNat + 48 ≤ S.toNat)
    (hS : S.toNat + 24 < 2 ^ 64) :
    (stF M P S w0 w1 w2 w3 w4 w5).getMem (S + 8#64) = P ∧ (stF M P S w0 w1 w2 w3 w4 w5).getMem P = w0 ∧
      (stF M P S w0 w1 w2 w3 w4 w5).getMem (P + 8#64) = w1 ∧
      (stF M P S w0 w1 w2 w3 w4 w5).getMem (P + 16#64) = w2 ∧
      (stF M P S w0 w1 w2 w3 w4 w5).getMem (P + 24#64) = w3 ∧
      (stF M P S w0 w1 w2 w3 w4 w5).getMem (P + 32#64) = w4 ∧
      (stF M P S w0 w1 w2 w3 w4 w5).getMem (P + 40#64) = w5 := by
  unfold stF
  simp (disch := apart) only [MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne, and_self]

/-- Three elements whose words are at `P`. -/
theorem elist3 {M : MachineState} {P : Word} {x y z : Model.Limbs} (hP : P.toNat + 48 < 2 ^ 64)
    (h0 : M.getMem P = x.1) (h1 : M.getMem (P + 8#64) = x.2) (h2 : M.getMem (P + 16#64) = y.1)
    (h3 : M.getMem (P + 24#64) = y.2) (h4 : M.getMem (P + 32#64) = z.1) (h5 : M.getMem (P + 40#64) = z.2) :
    EListAt M P [x, y, z] := by
  refine ⟨by simpa [Layouts.E.byteSize] using hP, fun k hk => ?_⟩
  simp only [List.length_cons, List.length_nil] at hk
  rcases k with _ | _ | _ | k
  · simp [EAt, Layouts.E.c0, Layouts.E.c1, Layouts.E.byteSize, h0, h1]
  · simp [EAt, Layouts.E.c0, Layouts.E.c1, Layouts.E.byteSize, BitVec.add_assoc, h2, h3]
  · simp [EAt, Layouts.E.c0, Layouts.E.c1, Layouts.E.byteSize, BitVec.add_assoc, h4, h5]
  · omega

/-- A sum's limbs, the second term's first, as the code XORs them. -/
theorem limbs_add (t p : E) :
    Model.limbs (t + p) = ((Model.limbs p).1 ^^^ (Model.limbs t).1, (Model.limbs p).2 ^^^ (Model.limbs t).2) := by
  rw [← Model.eAdd_eq]; simp only [Model.eAdd, BitVec.xor_comm]

theorem ofLimbsW_one : Model.ofLimbsW (1#64, 0#64) = 1 := by
  rw [show ((1#64, 0#64) : Model.Limbs) = Model.limbs 1 by rw [Model.limbs_one]; rfl, Model.ofLimbsW_limbs]

theorem ofLimbsW_gen : Model.ofLimbsW (2#64, 0#64) = LeanVM.Protocol.Verifier.gen := by
  rw [show ((2#64, 0#64) : Model.Limbs) = Model.limbs LeanVM.Protocol.Verifier.gen by rw [Model.limbs_gen]; rfl,
    Model.ofLimbsW_limbs]

theorem ofLimbsW_pair (x : E) : Model.ofLimbsW ((Model.limbs x).1, (Model.limbs x).2) = x := Model.ofLimbsW_limbs x

set_option hygiene false in
/-- Stores into the frame below `top` over a memory in `m`'s frame stay in it. -/
local macro "fstores " h:term : tactic =>
  `(tactic| ((repeat' (first | exact $h | refine Tactic.frame_store ?_ ?_ ?_)) <;> tn))

set_option hygiene false in
/-- `top + c = (top + c₀) + d`, constants folded. -/
local macro "ad" : tactic => `(tactic| simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero])

/-- The first `dot`'s value: the weights kept from the entry, the array `[ONE, pc, gpow(0)]`. -/
theorem val4 {env : Env} {m M : MachineState} {top W x12 x13 : Word}
    (hF : env.Frame top Tactic.F m (st4 M top x12 x13)) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hW : W.toNat + 48 ≤ (env.next m).toNat) :
    Multilinear.DotFnT.val (st4 M top x12 x13) W 3#64 (top + 18446744073709551336#64) =
      LeanVM.Protocol.Verifier.dot (elemsAt m W 3) [1, Model.ofLimbsW (x12, x13), Model.gpowRust 0#64] := by
  rw [Multilinear.DotFnT.val, show (3#64).toNat = 3 by decide, elemsAt_frame hF hnx hW, st4,
    elemsAt_st3 (a := top + 18446744073709551336#64) (by ad) (by ad) (by ad) (by ad) (by ad) (by ad), ofLimbsW_one,
    ofLimbsW_pair]

/-- The second `dot`'s value: the array `[SEP_MEM, memory_index, memory_count, memory[0], memory[1]]`. -/
theorem val5 {env : Env} {m M : MachineState} {top W i0 i1 x14 x15 B : Word}
    (hF : env.Frame top Tactic.F m (st5 M top i0 i1 x14 x15 B)) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hW : W.toNat + 80 ≤ (env.next m).toNat) :
    Multilinear.DotFnT.val (st5 M top i0 i1 x14 x15 B) W 5#64 (top + 18446744073709551384#64) =
      LeanVM.Protocol.Verifier.dot (elemsAt m W 5) [LeanVM.Protocol.Verifier.gen, Model.ofLimbsW (i0, i1),
        Model.ofLimbsW (x14, x15), Model.ofLimbsW (M.getMem B, M.getMem (B + 8#64)),
        Model.ofLimbsW (M.getMem (B + 16#64), M.getMem (B + 24#64))] := by
  rw [Multilinear.DotFnT.val, show (5#64).toNat = 5 by decide, elemsAt_frame hF hnx hW, st5,
    elemsAt_st5 (a := top + 18446744073709551384#64) (by ad) (by ad) (by ad) (by ad) (by ad) (by ad) (by ad) (by ad)
      (by ad) (by ad), ofLimbsW_gen]

/-- The third `dot`'s value: the array `[SEP_BYTECODE, bytecode_index, bytecode_count]`. -/
theorem val9 {env : Env} {m M : MachineState} {top W b0 b1 x16 x17 : Word}
    (hF : env.Frame top Tactic.F m (st9 M top b0 b1 x16 x17)) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hW : W.toNat + 48 ≤ (env.next m).toNat) :
    Multilinear.DotFnT.val (st9 M top b0 b1 x16 x17) W 3#64 (top + 18446744073709551464#64) =
      LeanVM.Protocol.Verifier.dot (elemsAt m W 3) [Model.sepBytecodeRust, Model.ofLimbsW (b0, b1),
        Model.ofLimbsW (x16, x17)] := by
  rw [Multilinear.DotFnT.val, show (3#64).toNat = 3 by decide, elemsAt_frame hF hnx hW, st9,
    elemsAt_st3 (a := top + 18446744073709551464#64) (by ad) (by ad) (by ad) (by ad) (by ad) (by ad)]
  rfl

/-- **The return's `FinR`**, from the frames of the calls and the stores of the run (the arrays `st4`, `st5`,
    `st9` each passed to `dot`, the result `stF`), the lengths the code checked, and the buffers of `weights`
    and `memory` below `NEXT`. -/
theorem finR_of {env : Env} {regs : Reg → Word} {m M4 M5 M9 M10 : MachineState} {top P : Word}
    (hlim : env.stackLimit.toNat + 288 ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hS : top.toNat ≤ (regs .x10).toNat) (hSw : (regs .x10).toNat + 24 < 2 ^ 64)
    (hP : P.toNat + 48 ≤ env.heapEnd.toNat)
    (hwl : 4 < (m.getMem (m.getMem (regs .x11) + 16#64)).toNat)
    (hml : 2 ≤ (m.getMem (m.getMem (regs .x11 + 16#64) + 16#64)).toNat)
    (hWl : (m.getMem (m.getMem (regs .x11) + 8#64)).toNat + 80 ≤ (env.next m).toNat)
    (hBl : (m.getMem (m.getMem (regs .x11 + 16#64) + 8#64)).toNat + 32 ≤ (env.next m).toNat)
    (hF4 : env.Frame top Tactic.F m M4)
    (hF5 : env.Frame (top + 18446744073709551328#64) Tactic.F (st4 M4 top (regs .x12) (regs .x13)) M5)
    (hF9 : env.Frame (top + 18446744073709551328#64) Tactic.F
      (st5 M5 top (m.getMem (m.getMem (regs .x11 + 8#64))) (m.getMem (m.getMem (regs .x11 + 8#64) + 8#64))
        (regs .x14) (regs .x15) (m.getMem (m.getMem (regs .x11 + 16#64) + 8#64))) M9) :
    FinR regs m (stF M10 P (regs .x10)
      (Model.limbs (Multilinear.DotFnT.val (st4 M4 top (regs .x12) (regs .x13))
        (m.getMem (m.getMem (regs .x11) + 8#64)) 3#64 (top + 18446744073709551336#64))).1
      (Model.limbs (Multilinear.DotFnT.val (st4 M4 top (regs .x12) (regs .x13))
        (m.getMem (m.getMem (regs .x11) + 8#64)) 3#64 (top + 18446744073709551336#64))).2
      (Model.limbs (Multilinear.DotFnT.val
        (st5 M5 top (m.getMem (m.getMem (regs .x11 + 8#64))) (m.getMem (m.getMem (regs .x11 + 8#64) + 8#64))
          (regs .x14) (regs .x15) (m.getMem (m.getMem (regs .x11 + 16#64) + 8#64)))
        (m.getMem (m.getMem (regs .x11) + 8#64)) 5#64 (top + 18446744073709551384#64))).1
      (Model.limbs (Multilinear.DotFnT.val
        (st5 M5 top (m.getMem (m.getMem (regs .x11 + 8#64))) (m.getMem (m.getMem (regs .x11 + 8#64) + 8#64))
          (regs .x14) (regs .x15) (m.getMem (m.getMem (regs .x11 + 16#64) + 8#64)))
        (m.getMem (m.getMem (regs .x11) + 8#64)) 5#64 (top + 18446744073709551384#64))).2
      (m.getMem (m.getMem (regs .x11 + 32#64)) ^^^ (Model.limbs (Multilinear.DotFnT.val
        (st9 M9 top (m.getMem (m.getMem (regs .x11 + 24#64))) (m.getMem (m.getMem (regs .x11 + 24#64) + 8#64))
          (regs .x16) (regs .x17))
        (m.getMem (m.getMem (regs .x11) + 8#64)) 3#64 (top + 18446744073709551464#64))).1)
      (m.getMem (m.getMem (regs .x11 + 32#64) + 8#64) ^^^ (Model.limbs (Multilinear.DotFnT.val
        (st9 M9 top (m.getMem (m.getMem (regs .x11 + 24#64))) (m.getMem (m.getMem (regs .x11 + 24#64) + 8#64))
          (regs .x16) (regs .x17))
        (m.getMem (m.getMem (regs .x11) + 8#64)) 3#64 (top + 18446744073709551464#64))).2)) := by
  have hl := env.layout
  have hsp : (top + 18446744073709551328#64).toNat ≤ top.toNat := by tn
  have hF4' : env.Frame top Tactic.F m (st4 M4 top (regs .x12) (regs .x13)) := by unfold st4; fstores hF4
  have hF5' := Tactic.frame_call hF4' hF5 hsp
  have hF5'' : env.Frame top Tactic.F m (st5 M5 top (m.getMem (m.getMem (regs .x11 + 8#64)))
      (m.getMem (m.getMem (regs .x11 + 8#64) + 8#64)) (regs .x14) (regs .x15)
      (m.getMem (m.getMem (regs .x11 + 16#64) + 8#64))) := by unfold st5; fstores hF5'
  have hF9' := Tactic.frame_call hF5'' hF9 hsp
  have hF9'' : env.Frame top Tactic.F m (st9 M9 top (m.getMem (m.getMem (regs .x11 + 24#64)))
      (m.getMem (m.getMem (regs .x11 + 24#64) + 8#64)) (regs .x16) (regs .x17)) := by unfold st9; fstores hF9'
  -- `memory`'s first two elements, kept to the second array's stores
  have hB : ∀ k, k < 32 → M5.getMem (m.getMem (m.getMem (regs .x11 + 16#64) + 8#64) + BitVec.ofNat 64 k) =
      m.getMem (m.getMem (m.getMem (regs .x11 + 16#64) + 8#64) + BitVec.ofNat 64 k) := fun k hk =>
    hF5'.getMem_below_next hnx
      (by rw [toNat_add_ofNat (a := m.getMem (m.getMem (regs .x11 + 16#64) + 8#64)) (k := k) (by omega)]; omega) id
  have hB0 := hB 0 (by omega)
  rw [BitVec.add_zero] at hB0
  have v0 : Multilinear.DotFnT.val (st4 M4 top (regs .x12) (regs .x13)) (m.getMem (m.getMem (regs .x11) + 8#64)) 3#64
      (top + 18446744073709551336#64) = fw0 regs m := by
    rw [val4 hF4' hnx (by omega), fw0]
  have v1 : Multilinear.DotFnT.val
      (st5 M5 top (m.getMem (m.getMem (regs .x11 + 8#64))) (m.getMem (m.getMem (regs .x11 + 8#64) + 8#64))
        (regs .x14) (regs .x15) (m.getMem (m.getMem (regs .x11 + 16#64) + 8#64)))
      (m.getMem (m.getMem (regs .x11) + 8#64)) 5#64 (top + 18446744073709551384#64) = fw1 regs m := by
    rw [val5 hF5'' hnx (by omega), hB0, hB 8 (by omega), hB 16 (by omega), hB 24 (by omega), fw1]
    simp only [eAt, BitVec.add_assoc, BitVec.reduceAdd]
  have v2 : Multilinear.DotFnT.val
      (st9 M9 top (m.getMem (m.getMem (regs .x11 + 24#64))) (m.getMem (m.getMem (regs .x11 + 24#64) + 8#64))
        (regs .x16) (regs .x17))
      (m.getMem (m.getMem (regs .x11) + 8#64)) 3#64 (top + 18446744073709551464#64) +
      eAt m (m.getMem (regs .x11 + 32#64)) = fw2 regs m := by
    rw [val9 hF9'' hnx (by omega), fw2]
    rfl
  obtain ⟨g8, g0, g1, g2, g3, g4, g5⟩ := stF_get (M := M10) (P := P) (S := regs .x10)
    (w0 := (Model.limbs (Multilinear.DotFnT.val (st4 M4 top (regs .x12) (regs .x13))
        (m.getMem (m.getMem (regs .x11) + 8#64)) 3#64 (top + 18446744073709551336#64))).1)
    (by have := hl; omega) hSw
  unfold FinR
  refine ⟨hwl, hml, ?_⟩
  rw [g8]
  simp only [fwVals, List.map_cons, List.map_nil]
  refine elist3 (by omega) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [g0, ← v0]
  · rw [g1, ← v0]
  · rw [g2, ← v1]
  · rw [g3, ← v1]
  · rw [g4, ← v2, limbs_add, eAt, Model.limbs_ofLimbsW]
  · rw [g5, ← v2, limbs_add, eAt, Model.limbs_ofLimbsW]

end Rv64mc.Proof.Bus.FrameworkW
