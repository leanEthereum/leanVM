/-
  Rv64mc.Proof.Bus.TableSumcheckT.RB

  The second half of a pass of `rows`' loop in `table_sumcheck` (instructions 264 to 301): the table's kind (aborting
  unless at most 5, `panic_bounds_check`) and its width's address in the static table `d_c48_a47cc263` (`rb1_ok`),
  `next_scalars(width)` into `sp + 0x90` (its `Err` to instruction 473), the push (`grow_one`'s branch refuted: the
  rows' length is below the capacity), to the loop's head (241) or past the last pair (481) (`rb2_ok`).

  ## Main definitions

  * `NsPre`, `NsPost`, `push6`, `E473`, `S481`, `S270`

  ## Main results

  * `push_ok`, `nspre_of`, `base_push6`, `Saved.keepOut`, `rb1_ok`, `rb2_ok`
-/

import Rv64mc.Proof.Bus.TableSumcheckT.RA

namespace Rv64mc.Proof.Bus.TableSumcheckT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Runtime.SavedT (Saved)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Gen.Verifier.Bus.TableSumcheck (Link tmpl d_c48_a47cc263_words)

set_option hygiene false in
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- The offsets of a `Saved` list outside `next_scalars`' slot, for literal offsets. -/
local macro "outs" : tactic =>
  `(tactic| (simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    BitVec.toNat_ofNat]; omega))

/-- `next_scalars`' precondition, sealed. -/
@[irreducible] def NsPre (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  Transcript.NextScalarsT.PreT env regs m

/-- `next_scalars`' postcondition, sealed. -/
@[irreducible] def NsPost (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  Transcript.NextScalarsT.PostT env regs m r' m'

theorem ns_seal {env : Env} {p : Lprog (Op Reg) Reg} {j n : Nat} (h : Transcript.NextScalarsT.specT env p j n) :
    HoldsT env p j n (NsPre env) (NsPost env) (NextScalar.Out Layouts.ResultVecE.byteSize) (Stop := AbortStop) := by
  unfold NsPre NsPost; exact h

/-- The six stores of a row (instructions 289 to 294) at `a`. -/
abbrev push6 (X : MachineState) (a w0 w1 w2 w3 w4 w5 : Word) : MachineState :=
  (((((X.setMem a w0).setMem (a + 8#64) w1).setMem (a + 16#64) w2).setMem (a + 24#64) w3).setMem
    (a + 32#64) w4).setMem (a + 40#64) w5

theorem push6_ne {X : MachineState} {a b w0 w1 w2 w3 w4 w5 : Word} (ha : a.toNat + 48 < 2 ^ 64)
    (hb : b.toNat < a.toNat ∨ a.toNat + 48 ≤ b.toNat) : (push6 X a w0 w1 w2 w3 w4 w5).getMem b = X.getMem b := by
  have e8 : (a + 8#64).toNat = a.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (a + 16#64).toNat = a.toNat + 16 := toNat_add_ofNat (by omega)
  have e24 : (a + 24#64).toNat = a.toNat + 24 := toNat_add_ofNat (by omega)
  have e32 : (a + 32#64).toNat = a.toNat + 32 := toNat_add_ofNat (by omega)
  have e40 : (a + 40#64).toNat = a.toNat + 40 := toNat_add_ofNat (by omega)
  simp only [push6]
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]

theorem push6_get {X : MachineState} {a w0 w1 w2 w3 w4 w5 : Word} (ha : a.toNat + 48 < 2 ^ 64) :
    (push6 X a w0 w1 w2 w3 w4 w5).getMem a = w0 ∧ (push6 X a w0 w1 w2 w3 w4 w5).getMem (a + 8#64) = w1 ∧
      (push6 X a w0 w1 w2 w3 w4 w5).getMem (a + 16#64) = w2 ∧
      (push6 X a w0 w1 w2 w3 w4 w5).getMem (a + 24#64) = w3 ∧
      (push6 X a w0 w1 w2 w3 w4 w5).getMem (a + 32#64) = w4 ∧
      (push6 X a w0 w1 w2 w3 w4 w5).getMem (a + 40#64) = w5 := by
  have e8 : (a + 8#64).toNat = a.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (a + 16#64).toNat = a.toNat + 16 := toNat_add_ofNat (by omega)
  have e24 : (a + 24#64).toNat = a.toNat + 24 := toNat_add_ofNat (by omega)
  have e32 : (a + 32#64).toNat = a.toNat + 32 := toNat_add_ofNat (by omega)
  have e40 : (a + 40#64).toNat = a.toNat + 40 := toNat_add_ofNat (by omega)
  simp only [push6]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (disch := (apply Tactic.ne_of_toNat; omega)) only [MachineState.getMem_setMem_ne,
      MachineState.getMem_setMem_eq]

theorem push6_next {env : Env} {X : MachineState} {a w0 w1 w2 w3 w4 w5 : Word} (ha : a.toNat + 48 < 2 ^ 64)
    (hb : a.toNat + 48 ≤ (env.next X).toNat) (hnx : (env.next X).toNat ≤ env.heapEnd.toNat) :
    env.next (push6 X a w0 w1 w2 w3 w4 w5) = env.next X := by
  have hl := env.layout
  exact push6_ne ha (.inr (by omega))

/-- **A row pushed** (instructions 289 to 294): the point `(h, Q, h)` and the values' header copied from `s`, at row
    `k` below the capacity, give `k + 1` rows. -/
theorem push_ok {env : Env} {m X : MachineState} {RP L Q h s : Word} {k : Nat} (hRo : RowsOk env m X RP L k)
    (hnx : (env.next X).toNat ≤ env.heapEnd.toNat) (hk : k < L.toNat) (h16 : 16 * h.toNat < 2 ^ 63)
    (hPQ : PQ env X RP L Q h) (hV : VecT env X s 16) :
    RowsOk env m (push6 X (RP + BitVec.ofNat 64 (48 * k)) h Q h (X.getMem s) (X.getMem (s + 8#64))
      (X.getMem (s + 16#64))) RP L (k + 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := hRo
  rcases h1 with h0 | ⟨hw, hal, hlo, hhi⟩
  · omega
  have hlt := hw.lt
  have ea : (RP + BitVec.ofNat 64 (48 * k)).toNat = RP.toNat + 48 * k := toNat_add_ofNat (by omega)
  have ha : (RP + BitVec.ofNat 64 (48 * k)).toNat + 48 < 2 ^ 64 := by omega
  obtain ⟨g0, g8, g16, g24, g32, g40⟩ := push6_get (X := X) (w0 := h) (w1 := Q) (w2 := h) (w3 := X.getMem s)
    (w4 := X.getMem (s + 8#64)) (w5 := X.getMem (s + 16#64)) ha
  have hn := push6_next (w0 := h) (w1 := Q) (w2 := h) (w3 := X.getMem s) (w4 := X.getMem (s + 8#64))
    (w5 := X.getMem (s + 16#64)) ha (by omega) hnx
  refine ⟨.inr ⟨hw, hal, hlo, by rw [hn]; exact hhi⟩, h2, by omega, fun j hj => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
  · have e : (RP + BitVec.ofNat 64 (48 * j)).toNat = RP.toNat + 48 * j := toNat_add_ofNat (by omega)
    have e24 : (RP + BitVec.ofNat 64 (48 * j) + 24#64).toNat = RP.toNat + 48 * j + 24 := by
      rw [toNat_add_ofNat (by omega), e]
    obtain ⟨v1, v2⟩ := h4 j hj
    exact ⟨Layout.FormReprT.vecT_keep v1 (by rw [hn]) fun b _ hb => push6_ne ha (.inl (by omega)),
      Layout.FormReprT.vecT_keep v2 (by rw [hn]) fun b _ hb => push6_ne ha (.inl (by omega))⟩
  · rw [hj]
    have e24 : (RP + BitVec.ofNat 64 (48 * k) + 24#64).toNat = RP.toNat + 48 * k + 24 := by
      rw [toNat_add_ofNat (by omega), ea]
    obtain ⟨-, ⟨-, -, hb, hc⟩, hlc⟩ := hV
    rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq] at hb
    rw [Runtime.GrowOne.rvCapAt_eq] at hc
    rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecCap_eq] at hlc
    have w24 : InWin env (RP + BitVec.ofNat 64 (48 * k) + 24#64) 24 := by unfold InWin at hw ⊢; omega
    have w0 : InWin env (RP + BitVec.ofNat 64 (48 * k)) 24 := by unfold InWin at hw ⊢; omega
    have a32 : RP + BitVec.ofNat 64 (48 * k) + 24#64 + 8#64 = RP + BitVec.ofNat 64 (48 * k) + 32#64 := by
      rw [BitVec.add_assoc]; rfl
    have a40 : RP + BitVec.ofNat 64 (48 * k) + 24#64 + 16#64 = RP + BitVec.ofNat 64 (48 * k) + 40#64 := by
      rw [BitVec.add_assoc]; rfl
    have b24 : InWin env (RP + BitVec.ofNat 64 (48 * k)) Layouts.RawVecInner.byteSize ∧
        InWin env (RP + BitVec.ofNat 64 (48 * k) + 24#64) Layouts.RawVecInner.byteSize := by
      simp only [Layouts.RawVecInner.byteSize]; unfold InWin at hw ⊢; omega
    refine ⟨⟨w0, ⟨b24.1, by omega, ?_, ?_⟩, ?_⟩, ⟨w24, ⟨b24.2, by omega, ?_, ?_⟩, ?_⟩⟩
    · rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, g0, g8]
      rcases hPQ with h0 | ⟨q1, q2, -, q4⟩
      · exact .inl h0
      · exact .inr ⟨q1, by unfold Env.Live; rw [hn]; omega, q2⟩
    · rw [Runtime.GrowOne.rvCapAt_eq, g0]; omega
    · rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecCap_eq, g16, g0]
    · rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, a32, g24, g32]
      exact hb.mono (by rw [hn])
    · rw [Runtime.GrowOne.rvCapAt_eq, g24]; exact hc
    · rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecCap_eq, a40, g40, g24]
      exact hlc

/-- **`next_scalars`' precondition** at the call (`sp + 0x90` the result, the transcript `tr m top`), from `BaseM`. -/
theorem nspre_of {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} (hC : Ctx env top regs m)
    (hB : BaseM env ret top regs m M) (hlim : env.stackLimit.toNat + 336 ≤ top.toNat) (hW : Windows env top m)
    (h16 : top.toNat % 16 = 0)
    {r : Reg → Word} (h2 : r .x2 = top + 18446744073709551280#64) (h10 : r .x10 = top + 18446744073709551424#64)
    (h11 : r .x11 = tr m top) : Transcript.NextScalarsT.PreT env r M := by
  have e : (top + 18446744073709551424#64).toNat = top.toNat - 192 := by tn
  have hsp : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by tn
  have htop := hW.top_le
  obtain ⟨a1, a2⟩ := slot_apart (a := top + 18446744073709551424#64) (n := 24) hC hB hlim (by omega) (by omega)
  unfold Transcript.NextScalarsT.PreT Transcript.NextScalarT.PreT Transcript.NextSafeT.PreT
  rw [h2, h10, h11]
  simp only [Layouts.ResultE.byteSize]
  exact ⟨⟨hB.2.1, owned_sp hC hB hlim, Or.inr ⟨by omega, by omega⟩, by omega, a1, a2⟩, Or.inr (by omega),
    by omega⟩

/-- **`BaseM` across a row's six stores** into what the function allocated. -/
theorem base_push6 {env : Env} {ret top : Word} {regs : Reg → Word} {m X : MachineState} {a w0 w1 w2 w3 w4 w5 : Word}
    (hC : Ctx env top regs m) (hB : BaseM env ret top regs m X) (hlim : env.stackLimit.toNat + 336 ≤ top.toNat)
    (hlo : (env.next m).toNat ≤ a.toNat) (hhi : a.toNat + 48 ≤ (env.next X).toNat) :
    BaseM env ret top regs m (push6 X a w0 w1 w2 w3 w4 w5) := by
  have hl := env.layout
  have hnX := hB.1.1.2.1
  have e8 : (a + 8#64).toNat = a.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (a + 16#64).toNat = a.toNat + 16 := toNat_add_ofNat (by omega)
  have e24 : (a + 24#64).toNat = a.toNat + 24 := toNat_add_ofNat (by omega)
  have e32 : (a + 32#64).toNat = a.toNat + 32 := toNat_add_ofNat (by omega)
  have e40 : (a + 40#64).toNat = a.toNat + 40 := toNat_add_ofNat (by omega)
  obtain ⟨b1, n1⟩ := base_fresh (a := a) (v := w0) hC hB hlim hlo (by omega)
  obtain ⟨b2, n2⟩ := base_fresh (a := a + 8#64) (v := w1) hC b1 hlim (by omega) (by rw [n1]; omega)
  obtain ⟨b3, n3⟩ := base_fresh (a := a + 16#64) (v := w2) hC b2 hlim (by omega) (by rw [n2, n1]; omega)
  obtain ⟨b4, n4⟩ := base_fresh (a := a + 24#64) (v := w3) hC b3 hlim (by omega) (by rw [n3, n2, n1]; omega)
  obtain ⟨b5, n5⟩ := base_fresh (a := a + 32#64) (v := w4) hC b4 hlim (by omega) (by rw [n4, n3, n2, n1]; omega)
  exact (base_fresh (a := a + 40#64) (v := w5) hC b5 hlim (by omega) (by rw [n5, n4, n3, n2, n1]; omega)).1

/-- Instruction 473 (`next_scalars` returned `Err`): the stack pointer, `BaseM`, `sret` at `sp + 0x38`. -/
def E473 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709551280#64 ∧ BaseM env ret top regs m M ∧
    M.getMem (top + 18446744073709551336#64) = regs .x10

/-- Instruction 481 (after the last pair): `S312`'s facts with `n` rows, `tables.len()` in `x27`, `n` in `x23`, the
    tables' pointer in `x12`. -/
def S481 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (P N W RP : Word) (n : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  S312 env ret top regs m P N W RP n R M ∧ R .x27 = regs .x12 ∧ (R .x23).toNat = n ∧ R .x12 = regs .x11

/-- **`Saved` kept** by a memory agreeing on the frame's words outside `next_scalars`' slot `[top - 192, top - 168)`,
    the offsets all outside it. -/
theorem Saved.keepOut {top : Word} {M X : MachineState} (hK : 336 ≤ top.toNat)
    (hk : ∀ a : Word, top.toNat - 336 ≤ a.toNat → a.toNat < top.toNat →
      (a.toNat + 8 ≤ top.toNat - 192 ∨ top.toNat - 168 ≤ a.toNat) → X.getMem a = M.getMem a) :
    ∀ {cs vs : List Word},
      (∀ c ∈ cs, 2 ^ 64 - 336 ≤ c.toNat ∧ (c.toNat + 8 ≤ 2 ^ 64 - 192 ∨ 2 ^ 64 - 168 ≤ c.toNat)) →
      Saved top cs vs M → Saved top cs vs X
  | [], _, _, _ => trivial
  | _ :: _, [], _, _ => trivial
  | c :: _, _ :: _, hs, ⟨h1, h2⟩ => by
    have hc := hs c (List.mem_cons_self ..)
    have e := Runtime.SavedT.slot_toNat (K := 336) hK hc.1
    have := c.isLt
    exact ⟨(hk _ (by omega) (by omega) (by omega)).trans h1,
      Saved.keepOut hK hk (fun d hd => hs d (List.mem_cons_of_mem _ hd)) h2⟩

/-- `push_ok` at the words as the code computes them. -/
theorem push_ok' {env : Env} {m X : MachineState} {RP L Q h s s8 s16 a w0 w2 : Word} {k : Nat}
    (hRo : RowsOk env m X RP L k) (hnx : (env.next X).toNat ≤ env.heapEnd.toNat) (hk : k < L.toNat)
    (h16 : 16 * h.toNat < 2 ^ 63) (hPQ : PQ env X RP L Q h) (hV : VecT env X s 16)
    (ha : a.toNat = RP.toNat + 48 * k) (hw0 : w0 = h) (hw2 : w2 = h) (e8 : s8 = s + 8#64) (e16 : s16 = s + 16#64) :
    RowsOk env m (push6 X a w0 Q w2 (X.getMem s) (X.getMem s8) (X.getMem s16)) RP L (k + 1) := by
  subst hw0 hw2 e8 e16
  have hlt := hRo.1
  have : a = RP + BitVec.ofNat 64 (48 * k) := by
    apply BitVec.eq_of_toNat_eq
    rcases hlt with h0 | ⟨hw, -⟩
    · omega
    · have := hw.lt; rw [ha, toNat_add_ofNat (by omega)]
  subst this
  exact push_ok hRo hnx hk h16 hPQ hV

/-- Instruction 270: `S264`, and the width's address `x10` in the static data's window, aligned. -/
def S270 (env : Env) (L : Link) (ret top : Word) (regs : Reg → Word) (m : MachineState) (P N W RP Qp : Word)
    (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  S264 env L ret top regs m P N W RP Qp k R M ∧ inWindow (R .x10) 8 = true ∧ (R .x10).toNat % 8 = 0

/-- A kind at most 5, shifted by 3. -/
theorem shl3 {x : Word} (h : x ≤ 5#64) : x <<< 3 = BitVec.ofNat 64 (8 * x.toNat) ∧ x.toNat ≤ 5 := by
  rw [BitVec.le_def, BitVec.toNat_ofNat] at h
  refine ⟨BitVec.eq_of_toNat_eq ?_, by omega⟩
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

set_option rv_sym.heap true in
/-- **The table's kind and its width's address** (instructions 264 to 270). -/
theorem rb1_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hdata : DataRef.InData env [(L.d_c48_a47cc263, d_c48_a47cc263_words)])
    {need needP : Nat} (hnP : 336 + needP ≤ need)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) {P N W RP Qp : Word} {k : Nat}
    (hok : ∀ R M, S270 env L ret top regs m P N W RP Qp k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 540, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S264 env L ret top regs m P N W RP Qp k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 528, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hS
  have hX := PLift.up hS
  obtain ⟨hR, -, -, -, -, h18, hk, -, -, hB, -⟩ := hS
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  clear hB
  obtain h0 | ⟨hTw, hTa⟩ := hC.tab
  · have := congrArg BitVec.toNat h0
    simp only [BitVec.toNat_ofNat] at this
    omega
  have hlT := hTw.lt
  rv_introT hR
  rv_symT hp stop [540] with [hL, hlim] using [hpb]
  have hD := hX.down.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨e, hk5⟩ := shl3 hc
  have hl : d_c48_a47cc263_words.length = 6 := rfl
  have hd := hW.data_ok _ (hdata _ (List.mem_singleton_self _) (M.getMem (R .x18)).toNat (by rw [hl]; omega))
  refine hok _ _ ⟨?_, ?_, ?_⟩
  · obtain ⟨-, h⟩ := hX.down
    exact ⟨⟨rfl, rfl, rfl, rfl⟩, h⟩
  · simp only [Tactic.rf]; rw [hD, e]; exact hd.1
  · simp only [Tactic.rf]; rw [hD, e]; exact hd.2

set_option rv_sym.heap true in
/-- **`next_scalars(width)` and the push** (instructions 270 to 301): to the loop's head with `k + 1` rows, past the
    last pair, or with `next_scalars`' `Err` to instruction 473. -/
theorem rb2_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN : Nat} (hnN : 336 + needN ≤ need)
    (hns : Transcript.NextScalarsT.specT env p L.nextScalars.idx needN)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hx2 : regs .x2 = top) {P N W RP Qp : Word} {k : Nat}
    (hnext : ∀ R M, L5 env L ret top regs m P N W RP (k + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 482, ret, top⟩ :: rest, R, M⟩)
    (hend : ∀ R M, S481 env ret top regs m P N W RP (k + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 962, ret, top⟩ :: rest, R, M⟩)
    (herr : ∀ R M, E473 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 946, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S270 env L ret top regs m P N W RP Qp k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 540, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, h22, h23, h25, h8, h18, hk, hhN, h16h, hB, hF, hPt, hWt, hRH, hRo, hD, h80, hPQ⟩, hdw, hda⟩
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hl := env.layout
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hns' := ns_seal hns
  have htop := (hC.lts (by omega)).2.2
  have hX := PLift.up
    (And.intro hB (And.intro hF (And.intro hPt (And.intro hWt (And.intro hRH (And.intro hRo (And.intro hD hPQ)))))))
  clear hB hF hPt hWt hRH hRo hD hPQ
  rv_introT hR
  rv_symT hp stop [482, 962, 946] with [hL, hlim] using [hns']
  · exact hdw
  · obtain ⟨hB, -⟩ := hX.down
    unfold NsPre
    exact nspre_of hC hB hlim hW h16 (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
          exact (keep_args4 hC (by omega) hx2 hB).2.2.2)
  all_goals
    obtain ⟨hB, hF, hPt, hWt, hRH, hRo, hD, hPQ⟩ := hX.down
    have hRo1 := hRo.1
    have hLk : k < (regs .x12).toNat := by omega
  all_goals try (
    rcases hRo1 with h0 | ⟨hw, hal, -, -⟩
    · omega
    have := hW.nextAddr_ge
    have := hW.heapEnd_le
    unfold InWin at hw
    first
      | (rw [inWindow_iff]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      | (simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
  all_goals
    unfold NsPost Transcript.NextScalarsT.PostT at hret1_16
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hret1_16
    obtain ⟨hT1, -, hP1, hV1⟩ := hret1_16
    have hT : top.toNat + 32 ≤ (m.getMem (top + 24#64)).toNat := hC.hT
    have hlt : (m.getMem (top + 24#64)).toNat + 360 ≤ 0xc0000000 := (hC.lts (by omega)).2.1
    have e192 : (top + 18446744073709551424#64).toNat = top.toNat - 192 := by tn
    rw [(keep_args4 hC (by omega) hx2 hB).2.2.2] at hT1 hP1
    obtain ⟨hB1, rd1⟩ := base_call hC hB hlim hret1_14 hret1_17 hret1_15 (fun a ha => by
      simp only [NextScalar.Out, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
        Layouts.ResultVecE.byteSize] at ha
      rcases ha with h | h | h
      · rw [e192] at h
        exact .inl ⟨by omega, by omega⟩
      · rw [(keep_args4 hC (by omega) hx2 hB).2.2.2] at h; exact .inr (.inr (.inl h))
      · rw [(keep_args4 hC (by omega) hx2 hB).2.2.2] at h; exact .inr (.inr (.inr h))) keep1_1 hT1 hP1 hx2
    have hsp : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by tn
    have rdk : ∀ a : Word, top.toNat - 336 ≤ a.toNat → a.toNat < top.toNat →
        (a.toNat + 8 ≤ top.toNat - 192 ∨ top.toNat - 168 ≤ a.toNat) → m1.getMem a = M.getMem a :=
      fun a h1 h2 h3 => rd1 a h1 fun ha => by
        simp only [NextScalar.Out, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
          Layouts.ResultVecE.byteSize, Layouts.Sponge.byteSize] at ha
        rw [(keep_args4 hC (by omega) hx2 hB).2.2.2] at ha
        rcases ha with h | h | h
        · rw [e192] at h; omega
        · omega
        · have e := congrArg BitVec.toNat h
          rw [toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)] at e
          simp only [Layouts.Transcript.stream_offset] at e; omega
    have F1 : FR top regs P N W m1 := Saved.keepOut (by omega) rdk (by outs) hF
    have R1 : RH top RP (regs .x12) k m1 := Saved.keepOut (by omega) rdk (by outs) hRH
    have D1 : m1.getMem (top + 18446744073709551416#64) = L.d_c48_a47cc263.hi + L.d_c48_a47cc263.lo :=
      (rdk _ (by tn) (by tn) (by left; tn)).trans hD
  · exact herr _ _ ⟨rfl, hB1, (rdk _ (by tn) (by tn) (by left; tn)).trans hF.2.2.2.2.1⟩
  rotate_right
  · have := (rdk _ (by tn) (by tn) (by right; tn)).trans hRH.1
    rw [this] at hc
    have := congrArg BitVec.toNat hc
    omega
  all_goals
    have hV := hV1 hc_1
    have h80' : m1.getMem (top + 18446744073709551408#64) = R .x20 := (rdk _ (by tn) (by tn) (by left; tn)).trans h80
    have hnx1 := hB1.1.1.2.1
    have hn1 := hret1_14.1
    have hkM : ∀ b : Word, b.toNat < (env.next M).toNat → m1.getMem b = M.getMem b := fun b hb =>
      keep1_2 b (.inl hb) fun ha => by
        simp only [NextScalar.Out, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
          Layouts.ResultVecE.byteSize, Layouts.Sponge.byteSize] at ha
        rw [(keep_args4 hC (by omega) hx2 hB).2.2.2] at ha
        have := hB.1.1.2.1
        have := env.layout
        rcases ha with h | h | h
        · rw [e192] at h; omega
        · omega
        · have e := congrArg BitVec.toNat h
          rw [toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)] at e
          simp only [Layouts.Transcript.stream_offset] at e; omega
    have hRo1' := hRo.keep hn1 hkM
    obtain h0 | ⟨hw, hal, hlo, hhi⟩ := hRo1
    · omega
    have hlw := hw.lt
    have ea : (RP + R .x25).toNat = RP.toNat + 48 * k := by rw [BitVec.toNat_add, h25]; omega
    have hRo2 := push_ok' (s := top + 18446744073709551424#64) (s8 := top + 18446744073709551432#64)
      (s16 := top + 18446744073709551440#64) (Q := Qp) (w0 := m1.getMem (top + 18446744073709551408#64))
      (w2 := R .x20) hRo1' hnx1 hLk h16h (hPQ.imp id fun ⟨a, b, c, d⟩ => ⟨a, b, c, by omega⟩) hV ea h80' rfl
      (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl)
    have bP := base_push6 (w0 := m1.getMem (top + 18446744073709551408#64)) (w1 := Qp) (w2 := R .x20)
      (w3 := m1.getMem (top + 18446744073709551424#64)) (w4 := m1.getMem (top + 18446744073709551432#64))
      (w5 := m1.getMem (top + 18446744073709551440#64)) (a := RP + R .x25) hC hB1 hlim (by omega) (by omega)
    have nP := push6_next (X := m1) (w0 := m1.getMem (top + 18446744073709551408#64)) (w1 := Qp) (w2 := R .x20)
      (w3 := m1.getMem (top + 18446744073709551424#64)) (w4 := m1.getMem (top + 18446744073709551432#64))
      (w5 := m1.getMem (top + 18446744073709551440#64)) (a := RP + R .x25) (by omega) (by omega) hnx1
    have hl := env.layout
    generalize hY : ((((((m1.setMem (RP + R .x25) (m1.getMem (top + 18446744073709551408#64))).setMem
      (RP + R .x25 + 8#64) Qp).setMem (RP + R .x25 + 16#64) (R .x20)).setMem (RP + R .x25 + 24#64)
      (m1.getMem (top + 18446744073709551424#64))).setMem (RP + R .x25 + 32#64)
      (m1.getMem (top + 18446744073709551432#64))).setMem (RP + R .x25 + 40#64)
      (m1.getMem (top + 18446744073709551440#64))) = Y
    have hYY : push6 m1 (RP + R .x25) (m1.getMem (top + 18446744073709551408#64)) Qp (R .x20)
        (m1.getMem (top + 18446744073709551424#64)) (m1.getMem (top + 18446744073709551432#64))
        (m1.getMem (top + 18446744073709551440#64)) = Y := hY
    rw [hYY] at hRo2 bP nP
    have pk : ∀ a : Word, top.toNat - 336 ≤ a.toNat → a.toNat < top.toNat → Y.getMem a = m1.getMem a :=
      fun a h1 _ => hYY ▸ push6_ne (by omega) (.inr (by omega))
    clear hY hYY
    obtain ⟨bY, nY⟩ := base_slot (a := top + 18446744073709551504#64) (v := R .x23 + 1#64) hC bP hlim
      (by tn) (by tn)
    have ex23 : R .x23 + 1#64 = BitVec.ofNat 64 (k + 1) :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, h23, BitVec.toNat_ofNat, BitVec.toNat_ofNat])
    have FY := Saved.store (c := 18446744073709551504#64) (v := R .x23 + 1#64) (F1.keep (by omega) pk) (by decide)
    have RY : RH top RP (regs .x12) (k + 1) (Y.setMem (top + 18446744073709551504#64) (R .x23 + 1#64)) := by
      obtain ⟨c1, c2, -⟩ := R1
      refine ⟨?_, ?_, ?_, trivial⟩
      · rw [Transcript.getMem_setMem_off (by decide), pk _ (by tn) (by tn)]; exact c1
      · rw [Transcript.getMem_setMem_off (by decide), pk _ (by tn) (by tn)]; exact c2
      · rw [MachineState.getMem_setMem_eq, ex23]
    have DY : (Y.setMem (top + 18446744073709551504#64) (R .x23 + 1#64)).getMem (top + 18446744073709551416#64) =
        L.d_c48_a47cc263.hi + L.d_c48_a47cc263.lo := by
      rw [Transcript.getMem_setMem_off (by decide), pk _ (by tn) (by tn)]; exact D1
    have e112 : (top + 18446744073709551504#64).toNat = top.toNat - 112 := by tn
    have hRoY : RowsOk env m (Y.setMem (top + 18446744073709551504#64) (R .x23 + 1#64)) RP (regs .x12) (k + 1) :=
      hRo2.keep (by rw [nY]) fun b hb => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [nP] at hb; omega))
    have hnY : (env.next M).toNat ≤ (env.next (Y.setMem (top + 18446744073709551504#64) (R .x23 + 1#64))).toNat := by
      rw [nY, nP]; omega
    have h56 : Y.getMem (top + 18446744073709551360#64) = regs .x12 :=
      (pk _ (by tn) (by tn)).trans F1.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h48 : Y.getMem (top + 18446744073709551352#64) = regs .x11 := (pk _ (by tn) (by tn)).trans F1.2.2.2.1
  · have h1x : k + 1 < min (regs .x12).toNat (regs .x14).toNat := by
      refine Nat.lt_of_le_of_ne (by omega) fun h => hc (BitVec.eq_of_toNat_eq ?_)
      rw [h22, toNat_add_ofNat (a := R .x23) (k := 1) (by omega), h23]; omega
    obtain h0 | ⟨hHw, -⟩ := hC.log
    · have := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat] at this; omega
    have hlH := hHw.lt
    obtain h0 | ⟨hTw, -⟩ := hC.tab
    · have := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat] at this; omega
    have hlT := hTw.lt
    refine hnext _ _ ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, h1x, bY, FY, hPt.mono hnY, hWt.mono hnY, RY, hRoY, DY⟩
    all_goals simp only [Tactic.rf]
    · exact h22
    · rw [toNat_add_ofNat (a := R .x23) (k := 1) (by omega), h23]
    · rw [toNat_add_ofNat (a := R .x25) (k := 48) (by omega), h25]; omega
    · rw [toNat_add_ofNat (a := R .x8) (k := 8) (by omega), h8]; omega
    · rw [toNat_add_ofNat (a := R .x18) (k := 80) (by omega), h18]; omega
  · refine hend _ _ ⟨⟨rfl, bY, FY, hPt.mono hnY, hWt.mono hnY, RY, hRoY⟩, ?_, ?_, ?_⟩
    -- `simp only [Tactic.rf]` on these goals runs away (memory); `rf_get_x27` does not.
    · rw [Tactic.rf_get_x27]; exact h56
    · rw [Tactic.rf_get_x23, toNat_add_ofNat (a := R .x23) (k := 1) (by omega), h23]
    · rw [Tactic.rf_get_x12]; exact h48

end Rv64mc.Proof.Bus.TableSumcheckT
