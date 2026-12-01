/-
  Rv64mc.Proof.Bus.TableSumcheckBF.Defs

  What `table_sumcheck`'s (54) fifth no-abort contract (`TableSumcheckBF`) adds to `TableSumcheckBP`'s invariants:
  each row's inner buffers fresh. Row `j`'s point (its header at `+ 0`, `point[..h].to_vec()`) and values (at
  `+ 24`, `next_scalars`' vector) are each empty or allocated since the entry `m` (`HF`: at or above `NEXT m`, below
  `NEXT` now), so apart from every object live at the entry and from every one allocated after the call. `FrX` is
  that of the first `n` rows; `RowsXP` here (namespace `BF`) is `TableSumcheckB.RowsXP` with `FrX`, and the
  invariants below are `TableSumcheckBP.Defs`' over it, `S264P` and `S270P` carrying the point's copy `Qp` fresh.
  Its four keep lemmas mirror `TableSumcheckBP`'s, so the restated parts carry it unchanged.

  ## Main definitions

  * `HF`, `FrX`, `RowsXP`
  * the invariants with the fresh rows: `L5P`, `S264P`, `S270P`, `S312P`, `S481P`, `L6P`, `S349P`, `S427P`,
    `MidOkP`

  ## Main results

  * `HF.of_eq`, `FrX.keep`, `frX_keepR`, `FrX.push`, `RowsXP.zero`, `RowsXP.rx`, `RowsXP.keep`, `rowsXP_keep`,
    `rowsXP_keepR`, `RowsXP.push`
-/

import Rv64mc.Proof.Bus.TableSumcheckBP.Defs

namespace Rv64mc.Proof.Bus.TableSumcheckB.BF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Bus.TableSumcheckT
open Rv64mc.Gen.Verifier.Bus.TableSumcheck (Link tmpl)

/-! ### The rows' inner buffers fresh -/

/-- **The `Vec<E>` header at `a` fresh since `m`**: empty, or its `16 len` bytes allocated between `m` and `M`. -/
def HF (env : Env) (m M : MachineState) (a : Word) : Prop :=
  (vecLen M a).toNat = 0 ∨ env.Fresh m M (vecPtr M a) (16 * (vecLen M a).toNat)

/-- **The first `n` rows' inner buffers fresh** (the rows at `RP`, 48 bytes each): point (`+ 0`) and values
    (`+ 24`). -/
def FrX (env : Env) (m M : MachineState) (RP : Word) (n : Nat) : Prop :=
  ∀ j, j < n → HF env m M (RP + BitVec.ofNat 64 (48 * j)) ∧ HF env m M (RP + BitVec.ofNat 64 (48 * j) + 24#64)

/-- **The first `n` rows' values and points, their inner buffers fresh.** -/
def RowsXP (env : Env) (regs : Reg → Word) (m M : MachineState) (RP : Word) (n : Nat) : Prop :=
  TableSumcheckB.RowsXP env regs m M RP n ∧ FrX env m M RP n

variable {env : Env} {regs : Reg → Word} {m M : MachineState} {RP : Word} {n : Nat}

/-- **`HF` carried** by the header's two words, `NEXT` no lower. -/
theorem HF.of_eq {X : MachineState} {a : Word} (h : HF env m M a) (h8 : X.getMem (a + 8#64) = M.getMem (a + 8#64))
    (h16 : X.getMem (a + 16#64) = M.getMem (a + 16#64)) (hn : (env.next M).toNat ≤ (env.next X).toNat) :
    HF env m X a := by
  unfold HF Env.Fresh at h ⊢
  rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecPtr_eq] at h ⊢
  rw [h8, h16]
  exact h.imp id fun ⟨h1, h2⟩ => ⟨h1, by omega⟩

/-- A row's two headers' words, as numbers. -/
private theorem row_words {RP : Word} {L j : Nat} (hlt : RP.toNat + 48 * L < 2 ^ 64) (hj : j < L) :
    (RP + BitVec.ofNat 64 (48 * j) + 8#64).toNat = RP.toNat + 48 * j + 8 ∧
      (RP + BitVec.ofNat 64 (48 * j) + 16#64).toNat = RP.toNat + 48 * j + 16 ∧
      (RP + BitVec.ofNat 64 (48 * j) + 24#64 + 8#64).toNat = RP.toNat + 48 * j + 32 ∧
      (RP + BitVec.ofNat 64 (48 * j) + 24#64 + 16#64).toNat = RP.toNat + 48 * j + 40 := by
  have e0 : (RP + BitVec.ofNat 64 (48 * j)).toNat = RP.toNat + 48 * j := toNat_add_ofNat (by omega)
  have e24 : (RP + BitVec.ofNat 64 (48 * j) + 24#64).toNat = RP.toNat + 48 * j + 24 := by
    rw [toNat_add_ofNat (by omega), e0]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [toNat_add_ofNat (by omega), e0]
  · rw [toNat_add_ofNat (by omega), e0]
  · rw [toNat_add_ofNat (by omega), e24]
  · rw [toNat_add_ofNat (by omega), e24]

/-- **`FrX` kept** by a memory agreeing below `NEXT`, `NEXT` no lower. -/
theorem FrX.keep {X : MachineState} {L : Word} (h : FrX env m M RP n) (hRo : RowsOk env m M RP L n)
    (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hk : ∀ b : Word, b.toNat < (env.next M).toNat → X.getMem b = M.getMem b) : FrX env m X RP n := by
  intro j hj
  obtain ⟨h1, h2⟩ := h j hj
  obtain ⟨hR1, -, hnL, -⟩ := hRo
  rcases hR1 with h0 | ⟨hw, -, -, hR⟩
  · omega
  have hlt := hw.lt
  obtain ⟨e8, e16, e32, e40⟩ := row_words (j := j) hlt (by omega)
  exact ⟨h1.of_eq (hk _ (by rw [e8]; omega)) (hk _ (by rw [e16]; omega)) hn,
    h2.of_eq (hk _ (by rw [e32]; omega)) (hk _ (by rw [e40]; omega)) hn⟩

/-- **`FrX` kept** by a memory agreeing on the rows' buffer, `NEXT` no lower. -/
theorem frX_keepR {X : MachineState} (h : FrX env m M RP n) (hRo : RowsOk env m M RP (regs .x12) n)
    (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hk : (regs .x12).toNat ≠ 0 → ∀ b : Word, b.toNat < RP.toNat + 48 * (regs .x12).toNat →
      X.getMem b = M.getMem b) :
    FrX env m X RP n := fun j hj => by
  obtain ⟨h1, -, h3, -⟩ := hRo
  rcases h1 with h0 | ⟨hw, -, -, -⟩
  · omega
  have hlt := hw.lt
  have hk' := hk (by omega)
  obtain ⟨e8, e16, e32, e40⟩ := row_words (j := j) hlt (by omega)
  obtain ⟨g1, g2⟩ := h j hj
  exact ⟨g1.of_eq (hk' _ (by rw [e8]; omega)) (hk' _ (by rw [e16]; omega)) hn,
    g2.of_eq (hk' _ (by rw [e32]; omega)) (hk' _ (by rw [e40]; omega)) hn⟩

/-- **A row pushed** (`push6` at row `k`): its point `(w0, w1, w2)` and values `(w3, w4, w5)` each empty or fresh
    give `FrX` of `k + 1` rows. -/
theorem FrX.push {X : MachineState} {L a w0 w1 w2 w3 w4 w5 : Word} {k : Nat} (h : FrX env m X RP k)
    (hRo : RowsOk env m X RP L k) (hnx : (env.next X).toNat ≤ env.heapEnd.toNat) (hk : k < L.toNat)
    (ha : a.toNat = RP.toNat + 48 * k) (hp : w2.toNat = 0 ∨ env.Fresh m X w1 (16 * w2.toNat))
    (hv : w5.toNat = 0 ∨ env.Fresh m X w4 (16 * w5.toNat)) :
    FrX env m (push6 X a w0 w1 w2 w3 w4 w5) RP (k + 1) := by
  obtain ⟨hR1, -, -, -⟩ := hRo
  rcases hR1 with h0 | ⟨hw, -, -, hR⟩
  · omega
  have hlt := hw.lt
  have hn := push6_next (X := X) (w0 := w0) (w1 := w1) (w2 := w2) (w3 := w3) (w4 := w4) (w5 := w5) (a := a)
    (by omega) (by omega) hnx
  intro j hj
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
  · obtain ⟨h1, h2⟩ := h j hj
    obtain ⟨e8, e16, e32, e40⟩ := row_words (j := j) (L := L.toNat) hlt (by omega)
    refine ⟨h1.of_eq ?_ ?_ (by rw [hn]), h2.of_eq ?_ ?_ (by rw [hn])⟩
    all_goals exact push6_ne (by omega) (.inl (by omega))
  · subst hj
    have ea : a = RP + BitVec.ofNat 64 (48 * j) :=
      BitVec.eq_of_toNat_eq (by rw [ha, toNat_add_ofNat (by omega)])
    obtain ⟨-, g8, g16, -, g32, g40⟩ := push6_get (X := X) (w0 := w0) (w1 := w1) (w2 := w2) (w3 := w3) (w4 := w4)
      (w5 := w5) (a := a) (by omega)
    have a32 : a + 24#64 + 8#64 = a + 32#64 := by rw [BitVec.add_assoc]; rfl
    have a40 : a + 24#64 + 16#64 = a + 40#64 := by rw [BitVec.add_assoc]; rfl
    unfold HF Env.Fresh
    rw [← ea, Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecLen_eq,
      Runtime.VecHdrT.vecPtr_eq, a32, a40, g8, g16, g32, g40, hn]
    exact ⟨hp, hv⟩

/-- The rows' values of `RowsXP`. -/
theorem RowsXP.rx (h : RowsXP env regs m M RP n) : RowsX env regs m M RP n := h.1.1

/-- No rows. -/
theorem RowsXP.zero : RowsXP env regs m M RP 0 :=
  ⟨TableSumcheckB.RowsXP.zero, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩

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
  ⟨TableSumcheckB.rowsXP_keepR h.1 hRo hn hk, frX_keepR h.2 hRo hn hk⟩

/-- **A row pushed**: `TableSumcheckB.RowsXP.push` and `FrX.push`. -/
theorem RowsXP.push {X : MachineState} {L a w0 w1 w2 w3 w4 w5 : Word} {k : Nat} (h : RowsXP env regs m X RP k)
    (hRo : RowsOk env m X RP L k) (hnx : (env.next X).toNat ≤ env.heapEnd.toNat) (hk : k < L.toNat)
    (ha : a.toNat = RP.toNat + 48 * k) (hlen : w5.toNat = wOf (opN regs m k))
    (hpl : w4.toNat + 16 * w5.toNat ≤ (env.next X).toNat) (hplen : w2.toNat = hN regs m k)
    (hppl : Placed env X w1 (16 * hN regs m k)) (hp : w2.toNat = 0 ∨ env.Fresh m X w1 (16 * w2.toNat))
    (hv : w5.toNat = 0 ∨ env.Fresh m X w4 (16 * w5.toNat)) :
    RowsXP env regs m (push6 X a w0 w1 w2 w3 w4 w5) RP (k + 1) :=
  ⟨TableSumcheckB.RowsXP.push h.1 hRo hnx hk ha hlen hpl hplen hppl, h.2.push hRo hnx hk ha hp hv⟩

/-! ### The invariants with the points -/

/-- **The rows' loop head** (instruction 241), `j` rows collected: `L5B` with the rows' points. -/
def L5P (env : Env) (L : Link) (ret top : Word) (regs : Reg → Word) (m : MachineState) (P N W RP : Word) (j : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  L5 env L ret top regs m P N W RP j R M ∧
    TX env top m (c6 (eqN regs m) (nT regs) + j * pR (eqN regs m)) M ∧ NX regs m N.toNat ∧
    RowsXP env regs m M RP j

/-- Instruction 264 at the pair `j`: `S264B` with the rows' points, the height `x20` the `j`-th and the point's
    copy `Qp` `Placed` and fresh unless empty. -/
def S264P (env : Env) (L : Link) (ret top : Word) (regs : Reg → Word) (m : MachineState) (P N W RP Qp : Word)
    (j : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  S264 env L ret top regs m P N W RP Qp j R M ∧
    TX env top m (c6 (eqN regs m) (nT regs) + j * pR (eqN regs m) + (16 * eqN regs m + 7)) M ∧ NX regs m N.toNat ∧
    RowsXP env regs m M RP j ∧ (R .x20).toNat = hN regs m j ∧ Placed env M Qp (16 * hN regs m j) ∧
    (hN regs m j = 0 ∨ env.Fresh m M Qp (16 * hN regs m j))

/-- Instruction 270: `S270B` with `S264P`'s additions. -/
def S270P (env : Env) (L : Link) (ret top : Word) (regs : Reg → Word) (m : MachineState) (P N W RP Qp : Word)
    (j : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  S270 env L ret top regs m P N W RP Qp j R M ∧
    TX env top m (c6 (eqN regs m) (nT regs) + j * pR (eqN regs m) + (16 * eqN regs m + 7)) M ∧ NX regs m N.toNat ∧
    RowsXP env regs m M RP j ∧ (M.getMem (R .x10)).toNat = wOf (opN regs m j) ∧
    (R .x20).toNat = hN regs m j ∧ Placed env M Qp (16 * hN regs m j) ∧
    (hN regs m j = 0 ∨ env.Fresh m M Qp (16 * hN regs m j))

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


end Rv64mc.Proof.Bus.TableSumcheckB.BF

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckB.BF.RowsXP.push' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckB.BF.RowsXP.push
