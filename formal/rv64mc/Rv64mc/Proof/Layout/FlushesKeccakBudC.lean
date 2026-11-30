/-
  Rv64mc.Proof.Layout.FlushesKeccakBudC

  The additive heap budget of `flushes_keccak` (187) with no abort, and the capacity invariant that makes it
  additive. `CapOk top C M`: each of `self`'s vectors (at `top - 1200`) has capacity at most `C + 2 len + 8`. It holds
  at the loops' entry with `C = preT bc / 24` (`capOk_ofK`: the buffers were allocated since the entry, below
  `NEXT`), is kept by every call and store that keeps `self`'s 48 bytes (`CapOk.congr`), and by each cell's push
  (`capOk_step`, from `memory`'s and `memory_if`'s capacity steps). The lengths before cell `k` of pass `j` are
  `lenK j k = 2 + 13 j + k` (`flC_len`), so `pair`'s charge at that cell is at most the closed `pc C j k`
  (`pair_leC`), and each cell adds a closed amount: `cellC`. The cells fold to `passC`; the whole is
  `kTC bc = passC (preT bc / 24) (preT bc) 1 13`. Every bound is stated over its atoms, never as a closed sum.

  ## Main definitions

  * `lenK`, `gC`, `pc`, `cellC'`, `cellC`, `loopC`, `startC`, `passC`, `kTC`, `CapOk`

  ## Main results

  * `cellF_len`, `flC_len`, `CapOk.congr`, `capOk_ofK`, `capOk_step`, `pair_leC`, `passC_le`, `passC_one`,
    `passC_ge`, the call fits `fA'`..`fM'` and bounds `bA'`..`bM'`, `fitPreC`, `fitBCC`
-/

import Rv64mc.Proof.Layout.FlushesKeccakBudB
import Rv64mc.Proof.Layout.CountedCapB

namespace Rv64mc.Proof.Layout.FlushesKeccakBudC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecLen_eq)
open Rv64mc.Proof.Layout.StateDerivedT (top_sub)
open Rv64mc.Proof.Layout.PairW (FlushesIn)
open Rv64mc.Proof.Layout.CountedCapB (CapSteps CapStep.bound)
open Rv64mc.Proof.Layout.FlushesKeccakBaseT (KInv)
open Rv64mc.Proof.Layout.FlushesKeccakVals
open Rv64mc.Proof.Layout.FlushesKeccakBudB
open LeanVM.Protocol.Verifier (Flushes)

variable {env : Env}

/-! ## `self`'s lengths -/

/-- The length of each of `self`'s vectors before cell `k` of pass `j`. -/
def lenK (j k : Nat) : Nat := 2 + 13 * j + k

/-- **A cell pushes one entry to each vector.** -/
theorem cellF_len (j k : Nat) (fl : Flushes) :
    (cellF j fl k).push.length = fl.push.length + 1 ∧ (cellF j fl k).pull.length = fl.pull.length + 1 := by
  unfold cellF Model.keccakCellRust
  split_ifs <;>
    simp [Model.FlushesRust.memory, Model.FlushesRust.memoryIf, Model.FlushesRust.counted,
      Model.FlushesRust.pair]

theorem flB_len : flB.push.length = 2 ∧ flB.pull.length = 2 := ⟨rfl, rfl⟩

/-- **The lengths before cell `k` of pass `j`**: `lenK j k`. -/
theorem flC_len {j k : Nat} (hj : j ≤ 1) :
    (flC j k).push.length = lenK j k ∧ (flC j k).pull.length = lenK j k := by
  have h0 : ∀ j k, (flS j).push.length = lenK j 0 ∧ (flS j).pull.length = lenK j 0 →
      (flC j k).push.length = lenK j k ∧ (flC j k).pull.length = lenK j k := by
    intro j k h
    induction k with
    | zero => exact h
    | succ n ih =>
      rw [flC_succ]
      obtain ⟨e1, e2⟩ := cellF_len j n (flC j n)
      unfold lenK at ih ⊢
      omega
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · exact h0 0 k flB_len
  · refine h0 1 k ?_
    rw [flS_one]
    exact h0 0 13 flB_len

/-! ## The capacity invariant -/

/-- **`self`'s capacities bounded by their lengths**: each at most `C + 2 len + 8`. -/
def CapOk (top : Word) (C : Nat) (M : MachineState) : Prop :=
  (vecCap M (top + 18446744073709550416#64)).toNat ≤
      C + 2 * (vecLen M (top + 18446744073709550416#64)).toNat + 8 ∧
    (vecCap M (top + 18446744073709550416#64 + 24#64)).toNat ≤
      C + 2 * (vecLen M (top + 18446744073709550416#64 + 24#64)).toNat + 8

/-- **Kept** by a memory agreeing on `self`'s 48 bytes. -/
theorem CapOk.congr {M M' : MachineState} {top : Word} {C : Nat} (ht : 1248 ≤ top.toNat)
    (hs : ∀ b : Word, top.toNat - 1200 ≤ b.toNat → b.toNat < top.toNat - 1152 → M'.getMem b = M.getMem b)
    (h : CapOk top C M) : CapOk top C M' := by
  have a := top_sub (top := top) (c := 18446744073709550416#64) (k := 1200) rfl (by omega)
  have e : ∀ k : Nat, k ≤ 40 →
      (top + 18446744073709550416#64 + BitVec.ofNat 64 k).toNat = top.toNat - 1200 + k :=
    fun k hk => by rw [toNat_add_ofNat (by omega), a]
  have a40 : top + 18446744073709550416#64 + 24#64 + 16#64 = top + 18446744073709550416#64 + 40#64 := by
    rw [BitVec.add_assoc]; rfl
  unfold CapOk at h ⊢
  simp only [vecCap_eq, vecLen_eq] at h ⊢
  rw [a40] at h ⊢
  rw [hs _ (by rw [a]) (by rw [a]; omega), hs _ (by rw [e 16 (by omega)]; omega) (by rw [e 16 (by omega)]; omega),
    hs _ (by rw [e 24 (by omega)]; omega) (by rw [e 24 (by omega)]; omega),
    hs _ (by rw [e 40 (by omega)]; omega) (by rw [e 40 (by omega)]; omega)]
  exact h

/-- **At the loops' entry**: the buffers allocated since the entry and below `NEXT`, at most `D` above it, so each
    capacity is at most `D / 24`. -/
theorem capOk_ofK {m M : MachineState} {top : Word} {N D : Nat}
    (hK : KInv env m (top + 18446744073709550416#64) N M) (hN : (env.next M).toNat ≤ (env.next m).toNat + D) :
    CapOk top (D / 24) M := by
  obtain ⟨⟨hV1, hV2, -⟩, hf, hN', l1, l2⟩ := hK
  have c1 := cap_leK hV1 l1 (fun x h1 h2 => hf x (.inl ⟨h1, h2⟩)) hN'
  have c2 := cap_leK hV2 l2 (fun x h1 h2 => hf x (.inr (.inl ⟨h1, h2⟩))) hN'
  unfold CapOk
  rw [vecCap_eq, vecCap_eq]
  omega

/-- **A cell's push keeps `CapOk`**: the capacity steps and each length one longer. -/
theorem capOk_step {M M1 : MachineState} {top : Word} {C : Nat} {fl fl' : Flushes} (hC : CapOk top C M)
    (hs : CapSteps M M1 (top + 18446744073709550416#64)) (hl : FlushesIn env M (top + 18446744073709550416#64) fl)
    (hl' : FlushesIn env M1 (top + 18446744073709550416#64) fl') (e1 : fl'.push.length = fl.push.length + 1)
    (e2 : fl'.pull.length = fl.pull.length + 1) : CapOk top C M1 :=
  ⟨CapStep.bound hs.1 hC.1 (by rw [hl'.1, hl.1, e1]),
    CapStep.bound hs.2 hC.2 (by rw [hl'.2.1, hl.2.1, e2])⟩

/-- `grow_one`'s charge (`PairB.g24`) at a capacity `x`. -/
def gC (x : Nat) : Nat := (3 * x + 9) * 24 + 7

/-- **`pair`'s charge before cell `k` of pass `j`**, `C` the capacities' slack. -/
def pc (C j k : Nat) : Nat := 2 * gC (C + 2 * lenK j k + 8)

/-- **`pair`'s budget at `self` under `CapOk`**: at most `pc C j k`. -/
theorem pair_leC {M : MachineState} {top : Word} {C j k : Nat} {R : Reg → Word} (hj : j ≤ 1)
    (hC : CapOk top C M) (hl : FlushesIn env M (top + 18446744073709550416#64) (flC j k))
    (r10 : R .x10 = top + 18446744073709550416#64) : PairB.pairBudget R M ≤ pc C j k := by
  obtain ⟨e1, e2⟩ := flC_len (k := k) hj
  have l1 := hl.1
  have l2 := hl.2.1
  obtain ⟨c1, c2⟩ := hC
  rw [vecCap_eq] at c1 c2
  unfold PairB.pairBudget PairB.g24 pc gC
  rw [r10]
  generalize lenK j k = L at e1 e2
  omega

/-! ## The cells' budgets -/

/-- One cell from `X`: the two `layout_limb`s, the `prod`, the step and `pair`'s charge `q`. -/
def cellC' (X a b c q : Nat) : Nat := X + (a + b + 70) + c + q

/-- Cell `k` of pass `j` from `X`. -/
def cellC (C X j k : Nat) : Nat := cellC' X (llA j k) (llB j k) (mR j k) (pc C j k)

/-- The first `k` cells of pass `j` from `D`. -/
def loopC (C D j : Nat) : Nat → Nat
  | 0 => D
  | k + 1 => cellC C (loopC C D j k) j k

/-- Pass `j`'s start from the loops' `D`. -/
def startC (C D j : Nat) : Nat := if j = 0 then D else loopC C D 0 13

/-- **The heap used before cell `k` of pass `j`**, `D` that before the loops. -/
def passC (C D j k : Nat) : Nat := loopC C (startC C D j) j k

theorem passC_succ (C D j k : Nat) : passC C D j (k + 1) = cellC C (passC C D j k) j k := rfl

theorem cellC_ge (X a b c q : Nat) : X ≤ cellC' X a b c q := by unfold cellC'; omega

theorem loopC_mono {C D j k k' : Nat} (h : k ≤ k') : loopC C D j k ≤ loopC C D j k' := by
  induction k' with
  | zero => rw [Nat.le_zero.1 h]
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le h) with h' | rfl
    · exact Nat.le_trans (ih (Nat.lt_succ_iff.1 h')) (cellC_ge _ _ _ _ _)
    · exact Nat.le_refl _

theorem startC_zero (C D : Nat) : startC C D 0 = D := by unfold startC; rw [ite_eq_left rfl]

theorem startC_one (C D : Nat) : startC C D 1 = loopC C D 0 13 := by unfold startC; rw [ite_eq_right (by decide)]

theorem passC_zero (C U : Nat) : passC C U 0 0 = U := by unfold passC; rw [startC_zero]; rfl

/-- **Pass `0`'s end is pass `1`'s start.** -/
theorem passC_one (C D : Nat) : passC C D 1 0 = passC C D 0 13 := by
  unfold passC; rw [startC_one, startC_zero]; rfl

theorem passC_le {C D j k : Nat} (hj : j ≤ 1) (hk : k ≤ 13) : passC C D j k ≤ passC C D 1 13 := by
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · have h1 : passC C D 0 k ≤ passC C D 0 13 := loopC_mono hk
    have h2 : passC C D 1 0 ≤ passC C D 1 13 := loopC_mono (Nat.zero_le _)
    rw [passC_one] at h2
    omega
  · exact loopC_mono hk

theorem passC_ge (C D j k : Nat) (hj : j ≤ 1) : D ≤ passC C D j k := by
  have h : D ≤ passC C D 0 0 := by unfold passC; rw [startC_zero]; exact Nat.le_refl _
  have h2 : passC C D 0 0 ≤ passC C D 1 13 := passC_le (by omega) (by omega)
  have h3 : passC C D j 0 ≤ passC C D j k := loopC_mono (Nat.zero_le _)
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · omega
  · have h4 : passC C D 1 0 = passC C D 0 13 := passC_one C D
    have h5 : passC C D 0 0 ≤ passC C D 0 13 := loopC_mono (Nat.zero_le _)
    omega

/-! ## A cell's calls -/

section Cell

variable {n0 n n' p X a b c q K E : Nat}

theorem fA' (hn : n ≤ n0 + X) (hK : cellC' X a b c q ≤ K) (hE : n0 + K ≤ E) : n + a ≤ E := by
  unfold cellC' at hK; omega

theorem fB' (hn : n ≤ n0 + (X + a)) (hK : cellC' X a b c q ≤ K) (hE : n0 + K ≤ E) : n + b ≤ E := by
  unfold cellC' at hK; omega

theorem fP' (hn : n ≤ n0 + (X + a + b)) (hK : cellC' X a b c q ≤ K) (hE : n0 + K ≤ E) : n + 70 ≤ E := by
  unfold cellC' at hK; omega

theorem fM' (hn : n ≤ n0 + (X + (a + b + 70))) (hp : p ≤ q) (hK : cellC' X a b c q ≤ K) (hE : n0 + K ≤ E) :
    n + (c + p) ≤ E := by
  unfold cellC' at hK; omega

theorem bM' (hn : n ≤ n0 + (X + (a + b + 70))) (hp : p ≤ q) (h : n' ≤ n + (c + p)) :
    n' ≤ n0 + cellC' X a b c q := by
  unfold cellC'; omega

end Cell

/-! ## The whole -/

/-- **The heap `flushes_keccak` may use, additively**, `bc` `bytecode`'s but for `pair`'s. -/
def kTC (bc : Nat) : Nat := passC (preT bc / 24) (preT bc) 1 13

theorem fitPreC {n0 n c x bc E : Nat} (hn : n ≤ n0 + c) (hx : c + x ≤ 3048) (hE : n0 + kTC bc ≤ E) :
    n + x ≤ E := by
  have h := passC_ge (preT bc / 24) (preT bc) 1 13 (Nat.le_refl _)
  unfold kTC at hE
  generalize passC (preT bc / 24) (preT bc) 1 13 = K at h hE
  unfold preT at h
  omega

theorem fitBCC {n0 n p bc E : Nat} (hn : n ≤ n0 + 3048) (hp : p + 6 * n0 ≤ 6 * n + 446) (hE : n0 + kTC bc ≤ E) :
    n + (bc + p) ≤ E := by
  have h := passC_ge (preT bc / 24) (preT bc) 1 13 (Nat.le_refl _)
  unfold kTC at hE
  generalize passC (preT bc / 24) (preT bc) 1 13 = K at h hE
  unfold preT Rv64mc.Proof.Layout.FlushesSetB.pb at h
  omega

end Rv64mc.Proof.Layout.FlushesKeccakBudC
