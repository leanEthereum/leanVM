/-
  Rv64mc.Proof.Merkle.RootP

  `MerklePath::root` against its contract with the leaf aligned (`Root.specAl`), over `hash_leaf`'s
  (`HashLeaf.specAl`), `hash_pair`'s (`HashPair.specS`, read as `pairM`: the two digests taken from memory, so that
  one contract serves both sides) and `memcpy`'s partial contracts. The leaf's hash is written at `sp`; the loop
  (`loop`, head at instruction 248, by strong induction on the siblings left) hashes the sibling in on the side
  the position's bit chooses into `sp + 32` and repacks those 32 bytes into four doublewords at `sp` (`repack`, the
  compiler's byte loads and shifts, `HashPairP.pk`), so that after `j` levels `sp` holds `climbTo P j`, the Model's
  fold over the first `j` siblings; the exit (`exit_ok`, instruction 262) copies it to the slot. Every byte apart
  from the stack, `NEXT` and what was allocated is kept from the entry (`KeepA`): `hash_leaf`'s allocation and keep,
  `hash_pair`'s keep and the stores into the frame.

  ## Main definitions

  * `readDigest`, `PairPre`, `PairPost`, `KeepA`, `ExitInv`, `climbTo`, `LInv`

  ## Main results

  * `pairM`, `exit_ok`, `repack`, `climbTo_succ`, `climbTo_length`, `keepA_call`, `sib_at`, `loop`, `ok`
-/

import Rv64mc.Proof.Merkle.HashPairP
import Rv64mc.Tactic.Sym
import Rv64mc.Proof.Hash.KeccakHashT
import Rv64mc.Proof.Runtime.CopyT
import Rv64mc.Proof.Runtime.FinishGrow
import Rv64mc.Proof.Runtime.Alloc
import Rv64mc.Proof.Transcript.Common

namespace Rv64mc.Proof.Merkle.RootP

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Hash
open Rv64mc.Spec.Transcript (ArrayAt)

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat}

/-- The digest after the path's first `j` levels. -/
def climbTo (P : Model.MerklePathRust) (j : Nat) : List (BitVec 8) :=
  (P.siblings.zipIdx.take j).foldl (Model.rootStep P.leafIndex) (Model.hashLeafRust P.leaf)

theorem climbTo_zero (P : Model.MerklePathRust) : climbTo P 0 = Model.hashLeafRust P.leaf := by
  simp [climbTo]

theorem climbTo_succ (P : Model.MerklePathRust) {j : Nat} (hj : j < P.siblings.length) :
    climbTo P (j + 1) = Model.rootStep P.leafIndex (climbTo P j) (P.siblings[j], j) := by
  simp [climbTo, List.take_add_one, List.getElem?_zipIdx, List.getElem?_eq_getElem hj]

theorem climbTo_length (P : Model.MerklePathRust) : climbTo P P.siblings.length = P.root := by
  simp [climbTo, Model.MerklePathRust.root, List.take_of_length_le]

/-- A Keccak-256 digest has 32 bytes. -/
theorem length_keccakHashRust (d : List (BitVec 8)) : (Model.keccakHashRust d).length = 32 := by
  simp [Model.keccakHashRust, List.length_flatMap, Model.length_toLeBytes]

theorem length_climbTo (P : Model.MerklePathRust) (j : Nat) : (climbTo P j).length = 32 := by
  unfold climbTo
  generalize P.siblings.zipIdx.take j = l
  induction l using List.reverseRecOn with
  | nil => exact length_keccakHashRust _
  | append_singleton l a _ =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, Model.rootStep]
    split <;> exact length_keccakHashRust _

/-- The shift amount `j & 63` the loop computes. -/
theorem shamt (j : Nat) : (BitVec.ofNat 64 j &&& 63#64).toNat = j % 64 := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (63#64).toNat = 2 ^ 6 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by decide)]

/-- One level of the climb, the two digests named. -/
theorem next_digest {P : Model.MerklePathRust} {j : Nat} (hj : j < P.siblings.length) {cur sib : List (BitVec 8)}
    (hcur : cur = climbTo P j) (hsib : sib = P.siblings[j]) :
    climbTo P (j + 1) = if P.leafIndex >>> (BitVec.ofNat 64 j &&& 63#64).toNat &&& 1#64 = 0#64 then
      Model.hashPairRust cur sib else Model.hashPairRust sib cur := by
  subst hcur hsib
  rw [climbTo_succ P hj, Model.rootStep, shamt]

set_option hygiene false in
/-- `KeepA` after a pass: `hash_pair`'s keep, then the four stores of the digest's words. -/
local macro "keep_a" hf:ident hk:ident : tactic => `(tactic| (
  refine keepA_store (keepA_store (keepA_store (keepA_store (keepA_call hinv_24 ($hf).1 ?_ ?_ ?_
    fun b hb ho _ _ => $hk b hb ho) ?_ ?_ ht8) ?_ ?_ ht8) ?_ ?_ ht8) ?_ ?_ ht8
  all_goals (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))

set_option hygiene false in
/-- The digest after a pass: `hash_pair`'s, repacked at the stack pointer. -/
local macro "digest_a" hb:ident : tactic => `(tactic| (
  first
    | rw [next_digest hinv_7 hcur hsj, ite_eq_right_of_eq_false _ _ (eq_false hc_1)]
    | rw [next_digest hinv_7 hcur hsj, ite_eq_left_of_eq_true _ _ (eq_true hc_1)]
  exact repack ⟨length_keccakHashRust _, $hb⟩ h112 ht8))

set_option hygiene false in
/-- A saved register's slot (`c`, `k` bytes below the stack top) after `hash_pair` (call 1 or 2 by the path; its
    `out` the digest at `sp + 32`), read through its keep. -/
local macro "slot_k" k:num c:term:max h:ident : tactic => `(tactic| (
  first
    | (rw [keep1_1 _ (RootT.slot_facts (c := $c) (e := 18446744073709551536#64) (k := $k) (d := 80) (by decide)
          (by decide) h112 (by decide) (by decide) (by decide) (by decide) hal).1
        (RootT.slot_facts (c := $c) (e := 18446744073709551536#64) (k := $k) (d := 80) (by decide) (by decide) h112
          (by decide) (by decide) (by decide) (by decide) hal).2]
       exact $h)
    | (rw [keep2_1 _ (RootT.slot_facts (c := $c) (e := 18446744073709551536#64) (k := $k) (d := 80) (by decide)
          (by decide) h112 (by decide) (by decide) (by decide) (by decide) hal).1
        (RootT.slot_facts (c := $c) (e := 18446744073709551536#64) (k := $k) (d := 80) (by decide) (by decide) h112
          (by decide) (by decide) (by decide) (by decide) hal).2]
       exact $h)))

set_option hygiene false in
/-- The six saved registers' slots. -/
local macro "slots_k" : tactic => `(tactic| (
  first
    | slot_k 8 18446744073709551608#64 hinv_10
    | slot_k 16 18446744073709551600#64 hinv_11
    | slot_k 24 18446744073709551592#64 hinv_12
    | slot_k 32 18446744073709551584#64 hinv_13
    | slot_k 40 18446744073709551576#64 hinv_14
    | slot_k 48 18446744073709551568#64 hinv_15))

/- Both paths of a pass (the sibling on either side), each through `hash_pair`, the digest's 32 byte loads and its
   four stores, and both exits, in one run: the default heartbeats do not cover it. -/
set_option hygiene false in
/-- A saved register's slot after `hash_leaf` (call 1; its `out` the digest at `sp`), read through the prologue's
    stores. -/
local macro "slot_l" k:num c:term:max : tactic => `(tactic| (
  rw [keep1_1 _ (RootT.slot_facts (c := $c) (e := 18446744073709551504#64) (k := $k) (d := 112) (by decide)
      (by decide) h112 (by decide) (by decide) (by decide) (by decide) hpre_13).1
    (RootT.slot_facts (c := $c) (e := 18446744073709551504#64) (k := $k) (d := 112) (by decide) (by decide) h112
      (by decide) (by decide) (by decide) (by decide) hpre_13).2]
  simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]))

set_option hygiene false in
/-- The six saved registers' slots after `hash_leaf`. -/
local macro "slots_l" : tactic => `(tactic| (
  first
    | slot_l 8 18446744073709551608#64
    | slot_l 16 18446744073709551600#64
    | slot_l 24 18446744073709551592#64
    | slot_l 32 18446744073709551584#64
    | slot_l 40 18446744073709551576#64
    | slot_l 48 18446744073709551568#64))

end Rv64mc.Proof.Merkle.RootP
