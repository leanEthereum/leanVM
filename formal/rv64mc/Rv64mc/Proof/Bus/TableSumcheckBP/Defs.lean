/-
  Rv64mc.Proof.Bus.TableSumcheckBP.Defs

  What `table_sumcheck`'s fourth no-abort contract (`TableSumcheckBP`) adds to `TableSumcheckB`'s invariants: the
  rows' points beside their values. Row `j`'s point (its first 24 bytes) is `point[..heights[j]].to_vec()`: its length
  the `j`-th height and its buffer `Placed` (`PtX`). `RowsXP` is the rows' values (`RowsX`) and points; its four keep
  lemmas mirror `RowsX`'s (`RowsX.keep`, `rowsX_keepR`, `RowsX.push`, and `rowsX_keep` as an instance of the first),
  so the restated parts carry `RowsXP` where `TableSumcheckB`'s carry `RowsX`.

  ## Main definitions

  * `PtX`, `RowsXP`
  * the invariants with the points: `L5P`, `S264P`, `S270P`, `S312P`, `S481P`, `L6P`, `S349P`, `S427P`, `MidOkP`

  ## Main results

  * `PtX.keep`, `ptX_keepR`, `PtX.push`, `RowsXP.zero`, `RowsXP.keep`, `rowsXP_keep`, `rowsXP_keepR`,
    `RowsXP.push`
-/

import Rv64mc.Proof.Bus.TableSumcheckBL

namespace Rv64mc.Proof.Bus.TableSumcheckB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Bus.TableSumcheckT
open Rv64mc.Gen.Verifier.Bus.TableSumcheck (Link tmpl)

/-! ### The rows' points -/

/-- **The first `n` rows' points** (the vector at `+ 0` of each 48-byte row at `RP`): the `j`-th height of them,
    their buffer `Placed`. -/
def PtX (env : Env) (regs : Reg → Word) (m M : MachineState) (RP : Word) (n : Nat) : Prop :=
  ∀ j, j < n →
    (vecLen M (RP + BitVec.ofNat 64 (48 * j))).toNat = hN regs m j ∧
      Placed env M (vecPtr M (RP + BitVec.ofNat 64 (48 * j))) (16 * hN regs m j)

/-- **The first `n` rows' values and points.** -/
def RowsXP (env : Env) (regs : Reg → Word) (m M : MachineState) (RP : Word) (n : Nat) : Prop :=
  RowsX env regs m M RP n ∧ PtX env regs m M RP n

variable {env : Env} {regs : Reg → Word} {m M : MachineState} {RP : Word} {n : Nat}

/-- The rows' values of `RowsXP`. -/
theorem RowsXP.rx (h : RowsXP env regs m M RP n) : RowsX env regs m M RP n := h.1

/-- No rows. -/
theorem RowsXP.zero : RowsXP env regs m M RP 0 :=
  ⟨fun _ hj => absurd hj (Nat.not_lt_zero _), fun _ hj => absurd hj (Nat.not_lt_zero _)⟩

/-- **`PtX` kept** by a memory agreeing below `NEXT`, `NEXT` no lower. -/
theorem PtX.keep {X : MachineState} {L : Word} (h : PtX env regs m M RP n) (hRo : RowsOk env m M RP L n)
    (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hk : ∀ b : Word, b.toNat < (env.next M).toNat → X.getMem b = M.getMem b) : PtX env regs m X RP n := by
  intro j hj
  obtain ⟨h1, h2⟩ := h j hj
  obtain ⟨hR1, -, hnL, -⟩ := hRo
  rcases hR1 with h0 | ⟨hw, -, -, hR⟩
  · omega
  have hlt := hw.lt
  have e0 : (RP + BitVec.ofNat 64 (48 * j)).toNat = RP.toNat + 48 * j := toNat_add_ofNat (by omega)
  have eL : vecLen X (RP + BitVec.ofNat 64 (48 * j)) = vecLen M (RP + BitVec.ofNat 64 (48 * j)) := by
    rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecLen_eq]
    exact hk _ (by rw [toNat_add_ofNat (by omega), e0]; omega)
  have eP : vecPtr X (RP + BitVec.ofNat 64 (48 * j)) = vecPtr M (RP + BitVec.ofNat 64 (48 * j)) := by
    rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecPtr_eq]
    exact hk _ (by rw [toNat_add_ofNat (by omega), e0]; omega)
  rw [eL, eP]
  exact ⟨h1, Or.imp (fun h => Nat.le_trans h hn) id h2⟩

/-- **`PtX` kept** by a memory agreeing on the rows' buffer, `NEXT` no lower. -/
theorem ptX_keepR {X : MachineState} (h : PtX env regs m M RP n) (hRo : RowsOk env m M RP (regs .x12) n)
    (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hk : (regs .x12).toNat ≠ 0 → ∀ b : Word, b.toNat < RP.toNat + 48 * (regs .x12).toNat →
      X.getMem b = M.getMem b) :
    PtX env regs m X RP n := fun j hj => by
  obtain ⟨h1, -, h3, -⟩ := hRo
  rcases h1 with h0 | ⟨hw, -, -, -⟩
  · omega
  have hlt := hw.lt
  have hk' := hk (by omega)
  have e : (RP + BitVec.ofNat 64 (48 * j)).toNat = RP.toNat + 48 * j := toNat_add_ofNat (by omega)
  have k8 := hk' (RP + BitVec.ofNat 64 (48 * j) + 8#64) (by rw [toNat_add_ofNat (by omega), e]; omega)
  have k16 := hk' (RP + BitVec.ofNat 64 (48 * j) + 16#64) (by rw [toNat_add_ofNat (by omega), e]; omega)
  obtain ⟨hl, hp⟩ := h j hj
  rw [Runtime.VecHdrT.vecLen_eq] at hl ⊢
  rw [Runtime.VecHdrT.vecPtr_eq] at hp ⊢
  rw [k16, k8]
  exact ⟨hl, hp.imp (fun h => by omega) id⟩

/-- **A row pushed** (`push6` at row `k`): its point's length `w2` the `k`-th height, its buffer `w1` `Placed`,
    give `PtX` of `k + 1` rows. -/
theorem PtX.push {X : MachineState} {L a w0 w1 w2 w3 w4 w5 : Word} {k : Nat} (h : PtX env regs m X RP k)
    (hRo : RowsOk env m X RP L k) (hnx : (env.next X).toNat ≤ env.heapEnd.toNat) (hk : k < L.toNat)
    (ha : a.toNat = RP.toNat + 48 * k) (hlen : w2.toNat = hN regs m k) (hpl : Placed env X w1 (16 * hN regs m k)) :
    PtX env regs m (push6 X a w0 w1 w2 w3 w4 w5) RP (k + 1) := by
  obtain ⟨hR1, -, -, -⟩ := hRo
  rcases hR1 with h0 | ⟨hw, -, -, hR⟩
  · omega
  have hlt := hw.lt
  have hn := push6_next (X := X) (w0 := w0) (w1 := w1) (w2 := w2) (w3 := w3) (w4 := w4) (w5 := w5) (a := a)
    (by omega) (by omega) hnx
  intro j hj
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
  · obtain ⟨h1, h2⟩ := h j hj
    have e0 : (RP + BitVec.ofNat 64 (48 * j)).toNat = RP.toNat + 48 * j := toNat_add_ofNat (by omega)
    have eL : vecLen (push6 X a w0 w1 w2 w3 w4 w5) (RP + BitVec.ofNat 64 (48 * j)) =
        vecLen X (RP + BitVec.ofNat 64 (48 * j)) := by
      rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecLen_eq]
      exact push6_ne (by omega) (.inl (by rw [toNat_add_ofNat (by omega), e0]; omega))
    have eP : vecPtr (push6 X a w0 w1 w2 w3 w4 w5) (RP + BitVec.ofNat 64 (48 * j)) =
        vecPtr X (RP + BitVec.ofNat 64 (48 * j)) := by
      rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecPtr_eq]
      exact push6_ne (by omega) (.inl (by rw [toNat_add_ofNat (by omega), e0]; omega))
    rw [eL, eP]
    refine ⟨h1, ?_⟩
    unfold Placed at h2 ⊢
    rw [hn]; exact h2
  · subst hj
    have ea : a = RP + BitVec.ofNat 64 (48 * j) :=
      BitVec.eq_of_toNat_eq (by rw [ha, toNat_add_ofNat (by omega)])
    obtain ⟨-, g8, g16, -, -, -⟩ := push6_get (X := X) (w0 := w0) (w1 := w1) (w2 := w2) (w3 := w3) (w4 := w4)
      (w5 := w5) (a := a) (by omega)
    rw [← ea, Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecPtr_eq, g8, g16]
    refine ⟨hlen, ?_⟩
    unfold Placed at hpl ⊢
    rw [hn]
    exact hpl

/-- **`RowsXP` kept** by a memory agreeing below `NEXT`, `NEXT` no lower. -/
theorem RowsXP.keep {X : MachineState} {L : Word} (h : RowsXP env regs m M RP n) (hRo : RowsOk env m M RP L n)
    (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hk : ∀ b : Word, b.toNat < (env.next M).toNat → X.getMem b = M.getMem b) : RowsXP env regs m X RP n :=
  ⟨h.1.keep hRo hn hk, h.2.keep hRo hn hk⟩

/-- **`RowsXP` kept** by a memory agreeing below `NEXT` (`rowsX_keep`'s form). -/
theorem rowsXP_keep {X : MachineState} (h : RowsXP env regs m M RP n) (hR : RowsOk env m M RP (regs .x12) n)
    (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hk : ∀ b : Word, b.toNat < (env.next M).toNat → X.getMem b = M.getMem b) : RowsXP env regs m X RP n :=
  h.keep hR hn hk

/-- **`RowsXP` kept** by a memory agreeing on the rows' buffer, `NEXT` no lower. -/
theorem rowsXP_keepR {X : MachineState} (h : RowsXP env regs m M RP n) (hRo : RowsOk env m M RP (regs .x12) n)
    (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hk : (regs .x12).toNat ≠ 0 → ∀ b : Word, b.toNat < RP.toNat + 48 * (regs .x12).toNat →
      X.getMem b = M.getMem b) :
    RowsXP env regs m X RP n :=
  ⟨rowsX_keepR h.1 hRo hn hk, ptX_keepR h.2 hRo hn hk⟩

/-- **A row pushed**: `RowsX.push` and `PtX.push`. -/
theorem RowsXP.push {X : MachineState} {L a w0 w1 w2 w3 w4 w5 : Word} {k : Nat} (h : RowsXP env regs m X RP k)
    (hRo : RowsOk env m X RP L k) (hnx : (env.next X).toNat ≤ env.heapEnd.toNat) (hk : k < L.toNat)
    (ha : a.toNat = RP.toNat + 48 * k) (hlen : w5.toNat = wOf (opN regs m k))
    (hpl : w4.toNat + 16 * w5.toNat ≤ (env.next X).toNat) (hplen : w2.toNat = hN regs m k)
    (hppl : Placed env X w1 (16 * hN regs m k)) :
    RowsXP env regs m (push6 X a w0 w1 w2 w3 w4 w5) RP (k + 1) :=
  ⟨h.1.push hRo hnx hk ha hlen hpl, h.2.push hRo hnx hk ha hplen hppl⟩

/-! ### The invariants with the points -/

/-- **The rows' loop head** (instruction 241), `j` rows collected: `L5B` with the rows' points. -/
def L5P (env : Env) (L : Link) (ret top : Word) (regs : Reg → Word) (m : MachineState) (P N W RP : Word) (j : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  L5 env L ret top regs m P N W RP j R M ∧
    TX env top m (c6 (eqN regs m) (nT regs) + j * pR (eqN regs m)) M ∧ NX regs m N.toNat ∧
    RowsXP env regs m M RP j

/-- Instruction 264 at the pair `j`: `S264B` with the rows' points, the height `x20` the `j`-th and the point's
    copy `Qp` `Placed`. -/
def S264P (env : Env) (L : Link) (ret top : Word) (regs : Reg → Word) (m : MachineState) (P N W RP Qp : Word)
    (j : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  S264 env L ret top regs m P N W RP Qp j R M ∧
    TX env top m (c6 (eqN regs m) (nT regs) + j * pR (eqN regs m) + (16 * eqN regs m + 7)) M ∧ NX regs m N.toNat ∧
    RowsXP env regs m M RP j ∧ (R .x20).toNat = hN regs m j ∧ Placed env M Qp (16 * hN regs m j)

/-- Instruction 270: `S270B` with `S264P`'s additions. -/
def S270P (env : Env) (L : Link) (ret top : Word) (regs : Reg → Word) (m : MachineState) (P N W RP Qp : Word)
    (j : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  S270 env L ret top regs m P N W RP Qp j R M ∧
    TX env top m (c6 (eqN regs m) (nT regs) + j * pR (eqN regs m) + (16 * eqN regs m + 7)) M ∧ NX regs m N.toNat ∧
    RowsXP env regs m M RP j ∧ (M.getMem (R .x10)).toNat = wOf (opN regs m j) ∧
    (R .x20).toNat = hN regs m j ∧ Placed env M Qp (16 * hN regs m j)

/-- **The rows collected, none** (instruction 312): `S312B` with the rows' points. -/
def S312P (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (P N W RP : Word) (n : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  S312 env ret top regs m P N W RP n R M ∧ TX env top m (c6 (eqN regs m) (nT regs) + n * pR (eqN regs m)) M ∧
    RowsXP env regs m M RP n ∧ n = min (nT regs) (nH regs)

/-- **The rows collected** (instruction 481): `S481B` with the rows' points. -/
def S481P (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (P N W RP : Word) (n : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  S481 env ret top regs m P N W RP n R M ∧ TX env top m (c6 (eqN regs m) (nT regs) + n * pR (eqN regs m)) M ∧
    RowsXP env regs m M RP n ∧ n = min (nT regs) (nH regs)

/-- **The terminal loop's head** (instruction 330), pass `t`: `L6B` with the rows' points. -/
def L6P (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (W RP : Word) (n Z t : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  L6 env ret top regs m W RP n Z t R M ∧
    TX env top m (cR (eqN regs m) (nT regs) + t * pT (nF regs)) M ∧ RowsXP env regs m M RP n ∧
    n = min (nT regs) (nH regs) ∧ Z = zN regs ∧ (R .x20).toNat = ncSum regs m t

/-- **A pass's constraint powers' range checked** (instruction 349): `S349B` with the rows' points. -/
def S349P (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (W RP : Word) (n Z t : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  S349 env ret top regs m W RP n Z t R M ∧
    TX env top m (cR (eqN regs m) (nT regs) + t * pT (nF regs)) M ∧ RowsXP env regs m M RP n ∧
    n = min (nT regs) (nH regs) ∧ Z = zN regs ∧ (R .x20).toNat = ncSum regs m t ∧
    (R .x21).toNat = ncOf (opN regs m t) ∧ (R .x25).toNat = opN regs m t

/-- **A pass's forms' values** (instruction 427): `S427B` with the rows' points. -/
def S427P (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (W RP : Word) (n Z t : Nat) (B : Word)
    (c : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  S427 env ret top regs m W RP n Z t B c R M ∧
    TX env top m (cR (eqN regs m) (nT regs) + t * pT (nF regs) + pT (nF regs)) M ∧ RowsXP env regs m M RP n ∧
    n = min (nT regs) (nH regs) ∧ Z = zN regs ∧ (R .x18).toNat = ncSum regs m (t + 1) ∧ c = nF regs

/-- **A pass's middle** (instructions 349 to 426): from `S349P` to `S427P`. -/
def MidOkP (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word)
    (rest : List Frame) (regs : Reg → Word) (m : MachineState) (W RP : Word) (n Z t : Nat) : Prop :=
  (∀ B c R M, S427P env ret top regs m W RP n Z t B c R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 854, ret, top⟩ :: rest, R, M⟩) →
    ∀ R M, S349P env ret top regs m W RP n Z t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 698, ret, top⟩ :: rest, R, M⟩

end Rv64mc.Proof.Bus.TableSumcheckB
