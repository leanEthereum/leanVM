/-
  Rv64mc.Proof.Layout.FlushesKeccakBudB

  The heap `flushes_keccak` (187) may use, and the arithmetic its no-abort parts share. Before the outer loop:
  `state_step` (`946`, `self` empty), `alloc` of the block (`288 + 7`), `reserve` (`1063`, its header `(12, B, 0)`
  and `12` more), twelve `col`s (`62` each), so `3048`; then `bytecode` (`bcK` and `pair`'s, at most `pb 3048`):
  `preT bc`. Each cell `k` of pass `j` adds its two `layout_limb`s' (`llA`, `llB`), the address `prod`'s (`70`) and
  `memory`'s or `memory_if`'s (`mR`) with `pair`'s, at most `pb` of the heap used before it (`pair_leK`: `self`'s
  buffers allocated since the entry and below `NEXT`): `cellT`. The cells fold to `passT D j k`; the whole is
  `kT bc = passT (preT bc) 1 13`. Every bound is stated over its atoms (`X`, `a`, `b`, `c`, `D`, `K`), never as a
  closed sum. Since `pair`'s bound grows with the heap it is charged against, a cell at least multiplies the heap
  used by `7` (`loopT_ge`), and `kT bc` exceeds `2 ^ 64` (`kT_big`).

  ## Main definitions

  * `lst`, `llA`, `llB`, `memRest`, `miRest`, `mR`, `cellT'`, `cellT`, `loopT`, `startT`, `passT`, `bcK`, `preT`,
    `kT`

  ## Main results

  * `pair_leK`, `loopT_ge`, `kT_big`, `limbL_eq`, `limbL_valA`, `limbL_valB`, `loopT_mono`, `passT_le`,
    `passT_one`, the call fits `fA`..`fM` and bounds `bA`..`bM`, `fitPre`, `fitBC`, `bndBC`
-/

import Rv64mc.Proof.Layout.FlushesKeccakBodyF
import Rv64mc.Proof.Layout.FlushesSetB
import Rv64mc.Proof.Layout.LayoutLimbB
import Rv64mc.Proof.Layout.MemoryIfB

namespace Rv64mc.Proof.Layout.FlushesKeccakBudB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq)
open Rv64mc.Proof.Layout.PairFormT (lo hi)
open Rv64mc.Proof.Layout.LayoutLimbF (optW)
open Rv64mc.Proof.Layout.SumFlatB (listBudget)
open Rv64mc.Proof.Layout.ConcatFormB (ccBudget rsvC)
open Rv64mc.Proof.Layout.SpecExtendFormB (formsB)
open Rv64mc.Proof.Layout.FlushesSetB (pb cap_le)
open Rv64mc.Proof.Layout.FlushesKeccakBaseT (KInv)
open Rv64mc.Proof.Layout.FlushesKeccakVals
open LeanVM.Protocol.Verifier (Form)

variable {env : Env}

/-! ## `pair`'s budget at `self` -/

theorem cap_leK {m M : MachineState} {v : Word} {N : Nat} (hV : VecT env M v 24)
    (hl : (vecCap M v).toNat = 0 ∨ (env.next m).toNat ≤ (vecPtr M v).toNat)
    (hf : ∀ x : Word, lo M v ≤ x.toNat → x.toNat < hi M v → x.toNat < N) (hN : N ≤ (env.next M).toNat) :
    24 * (M.getMem v).toNat ≤ (env.next M).toNat - (env.next m).toNat := by
  rcases hl with h0 | hl
  · rw [← vecCap_eq, h0]; omega
  · exact cap_le hV fun x l1 l2 => ⟨by unfold lo at l1; omega, by have := hf x l1 l2; omega⟩

/-- **`pair`'s budget at `self` under `KInv`**: at most `pb` of the heap used since the entry. -/
theorem pair_leK {m M : MachineState} {a : Word} {N : Nat} {R : Reg → Word} (hK : KInv env m a N M)
    (hmM : (env.next m).toNat ≤ (env.next M).toNat) (r10 : R .x10 = a) :
    PairB.pairBudget R M + 6 * (env.next m).toNat ≤ 6 * (env.next M).toNat + 446 := by
  obtain ⟨⟨hV1, hV2, -⟩, hf, hN, l1, l2⟩ := hK
  have c1 := cap_leK hV1 l1 (fun x h1 h2 => hf x (.inl ⟨h1, h2⟩)) hN
  have c2 := cap_leK hV2 l2 (fun x h1 h2 => hf x (.inr (.inl ⟨h1, h2⟩))) hN
  unfold PairB.pairBudget PairB.g24
  rw [r10]
  omega

/-! ## The cells' budgets -/

/-- `layout_limb`'s list (`LayoutLimbB.limbL`) over its options' values. -/
def lst (a b : Option Nat) (f : Nat) (ms : Option Nat) : List Form :=
  [(a.or ms).map (Model.colRust · 0), (a.or ms).map (Model.prodRust f · 0), (b.or ms).map (Model.prodRust f · 0)
  ].filterMap id

theorem limbL_eq (r : Reg → Word) :
    LayoutLimbB.limbL r = lst (optW (r .x11) (r .x12)) (optW (r .x13) (r .x14)) (r .x15).toNat
      (optW (r .x16) (r .x17)) := rfl

/-- The first `layout_limb`'s budget at cell `k` of pass `j`. -/
def llA (j k : Nat) : Nat :=
  202 + listBudget (lst (laneOf j (Model.keccakCellLanesRust false k).1) (laneOf j (Model.keccakCellLanesRust true k).1)
    (flagOf j) (missOf j))

/-- The second `layout_limb`'s budget at cell `k` of pass `j`. -/
def llB (j k : Nat) : Nat :=
  202 + listBudget (lst (laneOf j (Model.keccakCellLanesRust false k).2) (laneOf j (Model.keccakCellLanesRust true k).2)
    (flagOf j) (missOf j))

/-- `memory`'s budget at cell `k` of pass `j` but for `pair`'s. -/
def memRest (j k : Nat) : Nat :=
  47 + 62 + ccBudget [Model.constantRust LeanVM.Protocol.Verifier.gen, addrF j k] [Model.colRust (65 + 13 * j + k) 1]
    (limbs j k) + 62 +
    ccBudget [Model.constantRust LeanVM.Protocol.Verifier.gen, addrF j k] [Model.colRust (65 + 13 * j + k) 0]
      (limbs j k)

/-- `memory_if`'s budget at cell `k` of the second pass but for `pair`'s. -/
def miRest (k : Nat) : Nat :=
  MemoryIfB.preBudget (if k = 1 then 12 else 13) (78 + k) +
    ccBudget [Model.constantRust LeanVM.Protocol.Verifier.gen, Model.prodRust 1 9 k]
      [MemoryIfF.counter (if k = 1 then 12 else 13) (78 + k)] (limbs 1 k) + 62 +
    ccBudget [Model.constantRust LeanVM.Protocol.Verifier.gen, Model.prodRust 1 9 k] [Model.colRust (78 + k) 0]
      (limbs 1 k)

/-- The step's budget at cell `k` of pass `j` but for `pair`'s. -/
def mR (j k : Nat) : Nat := if j = 1 ∧ k ≠ 0 then miRest k else memRest j k

theorem mR_mem {j k : Nat} (hj : j = 0 ∨ (j = 1 ∧ k = 0)) : mR j k = memRest j k := by
  unfold mR; rw [ite_eq_right (by omega)]

theorem mR_mi {k : Nat} (hk : k ≠ 0) : mR 1 k = miRest k := by
  unfold mR; rw [ite_eq_left ⟨rfl, hk⟩]

theorem mem_eq {j k : Nat} {R : Reg → Word} {M : MachineState} :
    MemoryB.memBudget (addrF j k) (65 + 13 * j + k) (limbs j k) R M = memRest j k + PairB.pairBudget R M := rfl

theorem mi_eq {k : Nat} {R : Reg → Word} {M : MachineState} :
    MemoryIfB.miBudget (if k = 1 then 12 else 13) (Model.prodRust 1 9 k) (78 + k) (limbs 1 k) R M =
      miRest k + PairB.pairBudget R M := rfl

/-- One cell from `X`: the two `layout_limb`s, the `prod`, the step and `pair`'s at the heap used before it. -/
def cellT' (X a b c : Nat) : Nat := X + (a + b + 70) + c + pb (X + (a + b + 70))

/-- Cell `k` of pass `j` from `X`. -/
def cellT (X j k : Nat) : Nat := cellT' X (llA j k) (llB j k) (mR j k)

/-- The first `k` cells of pass `j` from `D`. -/
def loopT (D j : Nat) : Nat → Nat
  | 0 => D
  | k + 1 => cellT (loopT D j k) j k

/-- Pass `j`'s start from the loops' `D`. -/
def startT (D j : Nat) : Nat := if j = 0 then D else loopT D 0 13

/-- **The heap used before cell `k` of pass `j`**, `D` that before the loops. -/
def passT (D j k : Nat) : Nat := loopT (startT D j) j k

theorem passT_succ (D j k : Nat) : passT D j (k + 1) = cellT (passT D j k) j k := rfl

theorem cell_ge (X a b c : Nat) : X ≤ cellT' X a b c := by unfold cellT' pb; omega

theorem loopT_mono {D j k k' : Nat} (h : k ≤ k') : loopT D j k ≤ loopT D j k' := by
  induction k' with
  | zero => rw [Nat.le_zero.1 h]
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le h) with h' | rfl
    · exact Nat.le_trans (ih (Nat.lt_succ_iff.1 h')) (cell_ge _ _ _ _)
    · exact Nat.le_refl _

theorem startT_zero (D : Nat) : startT D 0 = D := by unfold startT; rw [ite_eq_left rfl]

theorem startT_one (D : Nat) : startT D 1 = loopT D 0 13 := by unfold startT; rw [ite_eq_right (by decide)]

/-- **Pass `0`'s end is pass `1`'s start.** -/
theorem passT_one (D : Nat) : passT D 1 0 = passT D 0 13 := by
  unfold passT; rw [startT_one, startT_zero]; rfl

theorem passT_le {D j k : Nat} (hj : j ≤ 1) (hk : k ≤ 13) : passT D j k ≤ passT D 1 13 := by
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · have h1 : passT D 0 k ≤ passT D 0 13 := loopT_mono hk
    have h2 : passT D 1 0 ≤ passT D 1 13 := loopT_mono (Nat.zero_le _)
    rw [passT_one] at h2
    omega
  · exact loopT_mono hk

theorem passT_ge (D j k : Nat) (hj : j ≤ 1) : D ≤ passT D j k := by
  have h : D ≤ passT D 0 0 := by unfold passT; rw [startT_zero]; exact Nat.le_refl _
  have h2 : passT D 0 0 ≤ passT D 1 13 := passT_le (by omega) (by omega)
  have h3 : passT D j 0 ≤ passT D j k := loopT_mono (Nat.zero_le _)
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · omega
  · have h4 : passT D 1 0 = passT D 0 13 := passT_one D
    have h5 : passT D 0 0 ≤ passT D 0 13 := loopT_mono (Nat.zero_le _)
    omega

/-! ## The budget compounds -/

theorem cell_ge7 (X a b c : Nat) : 7 * X ≤ cellT' X a b c := by unfold cellT' pb; omega

/-- Each cell at least multiplies the heap used by `7`, since `pair`'s bound is `pb` of all the heap used so far. -/
theorem loopT_ge (D j k : Nat) : 7 ^ k * D ≤ loopT D j k := by
  induction k with
  | zero => simp [loopT]
  | succ n ih =>
    show 7 ^ (n + 1) * D ≤ cellT' (loopT D j n) (llA j n) (llB j n) (mR j n)
    have h := cell_ge7 (loopT D j n) (llA j n) (llB j n) (mR j n)
    rw [Nat.pow_succ, Nat.mul_comm (7 ^ n) 7, Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left 7 ih) h

/-! ## A cell's calls -/

section Cell

variable {n0 n n' p X a b c K E : Nat}

theorem fA (hn : n ≤ n0 + X) (hK : cellT' X a b c ≤ K) (hE : n0 + K ≤ E) : n + a ≤ E := by
  unfold cellT' pb at hK; omega

theorem bA (hn : n ≤ n0 + X) (h : n' ≤ n + a) : n' ≤ n0 + (X + a) := by omega

theorem fB (hn : n ≤ n0 + (X + a)) (hK : cellT' X a b c ≤ K) (hE : n0 + K ≤ E) : n + b ≤ E := by
  unfold cellT' pb at hK; omega

theorem bB (hn : n ≤ n0 + (X + a)) (h : n' ≤ n + b) : n' ≤ n0 + (X + a + b) := by omega

theorem fP (hn : n ≤ n0 + (X + a + b)) (hK : cellT' X a b c ≤ K) (hE : n0 + K ≤ E) : n + 70 ≤ E := by
  unfold cellT' pb at hK; omega

theorem bP (hn : n ≤ n0 + (X + a + b)) (h : n' ≤ n + 70) : n' ≤ n0 + (X + (a + b + 70)) := by omega

theorem fM (hn : n ≤ n0 + (X + (a + b + 70))) (hp : p + 6 * n0 ≤ 6 * n + 446) (hK : cellT' X a b c ≤ K)
    (hE : n0 + K ≤ E) : n + (c + p) ≤ E := by
  unfold cellT' pb at hK; omega

theorem bM (hn : n ≤ n0 + (X + (a + b + 70))) (hp : p + 6 * n0 ≤ 6 * n + 446) (h : n' ≤ n + (c + p)) :
    n' ≤ n0 + cellT' X a b c := by
  unfold cellT' pb; omega

end Cell

/-! ## Before the loops -/

/-- `bytecode`'s budget at its call (`count = 91`, `opcode = 5`, the twelve operands) but for `pair`'s. -/
def bcK : Nat :=
  31 + 47 + (24 * (ops.length + 1) + 7) + 2 * rsvC (ops.length + 1) +
    formsB [Model.constantRust (Model.gpowRust 5#64)] + formsB ops +
    (47 + 62 + 62 + ccBudget BytecodeB.pre0 [Model.colRust 91 1] (BytecodeF.sfx 5#64 ops) + 62 +
      ccBudget BytecodeB.pre0 [Model.colRust 91 0] (BytecodeF.sfx 5#64 ops))

theorem bc_eq {R : Reg → Word} {M : MachineState} (h11 : R .x11 = 91#64) (h12 : R .x12 = 5#64) :
    BytecodeB.bcBudget ops R M = bcK + PairB.pairBudget R M := by
  unfold BytecodeB.bcBudget BytecodeB.tailB bcK
  rw [h11, h12]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

/-- The heap used before the loops: `3048` and `bytecode`'s, `bc` but for `pair`'s. -/
def preT (bc : Nat) : Nat := 3048 + bc + pb 3048

/-- **The heap `flushes_keccak` may use**, `bc` `bytecode`'s but for `pair`'s. -/
def kT (bc : Nat) : Nat := passT (preT bc) 1 13

/-- **The budget exceeds every word**: `7 ^ 26` times the heap used before the loops. -/
theorem kT_big (bc : Nat) : 2 ^ 64 < kT bc := by
  have h1 := loopT_ge (loopT (preT bc) 0 13) 1 13
  have h2 := loopT_ge (preT bc) 0 13
  have h3 : 3048 ≤ preT bc := by unfold preT; omega
  have e : kT bc = loopT (loopT (preT bc) 0 13) 1 13 := by unfold kT passT; rw [startT_one]
  rw [e]
  have h4 : 7 ^ 13 * (7 ^ 13 * 3048) ≤ 7 ^ 13 * (7 ^ 13 * preT bc) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3)
  have h5 : 7 ^ 13 * (7 ^ 13 * preT bc) ≤ 7 ^ 13 * loopT (preT bc) 0 13 := Nat.mul_le_mul_left _ h2
  have h6 : (2 : Nat) ^ 64 < 7 ^ 13 * (7 ^ 13 * 3048) := by decide
  omega

theorem fitPre {n0 n c x bc E : Nat} (hn : n ≤ n0 + c) (hx : c + x ≤ 3048) (hE : n0 + kT bc ≤ E) : n + x ≤ E := by
  have h := passT_ge (preT bc) 1 13 (Nat.le_refl _)
  unfold kT at hE
  generalize passT (preT bc) 1 13 = K at h hE
  unfold preT at h
  omega

theorem fitBC {n0 n p bc E : Nat} (hn : n ≤ n0 + 3048) (hp : p + 6 * n0 ≤ 6 * n + 446) (hE : n0 + kT bc ≤ E) :
    n + (bc + p) ≤ E := by
  have h := passT_ge (preT bc) 1 13 (Nat.le_refl _)
  unfold kT at hE
  generalize passT (preT bc) 1 13 = K at h hE
  unfold preT pb at h
  omega

theorem bndBC {n0 n n' p bc : Nat} (hn : n ≤ n0 + 3048) (hp : p + 6 * n0 ≤ 6 * n + 446) (h : n' ≤ n + (bc + p)) :
    n' ≤ n0 + preT bc := by
  unfold preT pb; omega

/-! ## `layout_limb`'s list at a cell -/

/-- **The first `layout_limb`'s list**, from the tables' first lanes of cell `k`. -/
theorem limbL_valA {M : MachineState} {top : Word} {j k : Nat} {r : Reg → Word} (hD : FD M top) (hk : k < 13)
    (r11 : r .x11 = M.getMem (top + 18446744073709550464#64 + BitVec.ofNat 64 (32 * k)))
    (r12 : r .x12 = M.getMem (top + 18446744073709550464#64 + BitVec.ofNat 64 (32 * k) + 8#64) +
      BitVec.ofNat 64 (lanesOf j))
    (r13 : r .x13 = M.getMem (top + 18446744073709550880#64 + BitVec.ofNat 64 (32 * k)))
    (r14 : r .x14 = M.getMem (top + 18446744073709550880#64 + BitVec.ofNat 64 (32 * k) + 8#64) +
      BitVec.ofNat 64 (lanesOf j))
    (r15 : r .x15 = BitVec.ofNat 64 (flagOf j)) (r16 : optW (r .x16) (r .x17) = missOf j) :
    LayoutLimbB.limbBudget r M = llA j k := by
  have hl : lanesOf j ≤ 40 := by unfold lanesOf; split <;> omega
  have hf : flagOf j < 2 ^ 64 := by unfold flagOf; split <;> omega
  unfold LayoutLimbB.limbBudget llA laneOf
  rw [limbL_eq, r11, r12, r13, r14, r15, r16,
    optW_lane (hD.1 k hk).1 fun v hv => by have := (lanes_lt false k).1 v hv; omega,
    optW_lane (hD.2.1 k hk).1 fun v hv => by have := (lanes_lt true k).1 v hv; omega, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hf]

/-- **The second `layout_limb`'s list**, from the tables' second lanes of cell `k`. -/
theorem limbL_valB {M : MachineState} {top : Word} {j k : Nat} {r : Reg → Word} (hD : FD M top) (hk : k < 13)
    (r11 : r .x11 = M.getMem (top + 18446744073709550464#64 + BitVec.ofNat 64 (32 * k + 16)))
    (r12 : r .x12 = M.getMem (top + 18446744073709550464#64 + BitVec.ofNat 64 (32 * k + 16) + 8#64) +
      BitVec.ofNat 64 (lanesOf j))
    (r13 : r .x13 = M.getMem (top + 18446744073709550880#64 + BitVec.ofNat 64 (32 * k + 16)))
    (r14 : r .x14 = M.getMem (top + 18446744073709550880#64 + BitVec.ofNat 64 (32 * k + 16) + 8#64) +
      BitVec.ofNat 64 (lanesOf j))
    (r15 : r .x15 = BitVec.ofNat 64 (flagOf j)) (r16 : optW (r .x16) (r .x17) = missOf j) :
    LayoutLimbB.limbBudget r M = llB j k := by
  have hl : lanesOf j ≤ 40 := by unfold lanesOf; split <;> omega
  have hf : flagOf j < 2 ^ 64 := by unfold flagOf; split <;> omega
  unfold LayoutLimbB.limbBudget llB laneOf
  rw [limbL_eq, r11, r12, r13, r14, r15, r16,
    optW_lane (hD.1 k hk).2 fun v hv => by have := (lanes_lt false k).2 v hv; omega,
    optW_lane (hD.2.1 k hk).2 fun v hv => by have := (lanes_lt true k).2 v hv; omega, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hf]

end Rv64mc.Proof.Layout.FlushesKeccakBudB
