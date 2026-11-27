/-
  Rv64mc.Proof.Bus.TableSumcheckT.RA

  The first half of a pass of `rows`' loop in `table_sumcheck` (instructions 241 to 263): the height `h` (aborting
  unless `h ≤ N`, `slice_index_fail`), the size check, `point[..h].to_vec()` (`alloc(16 h)` and `memcpy` from the
  point, or dangling), to instruction 264 (`S264`).

  ## Main definitions

  * `PQ`, `S264`

  ## Main results

  * `ovf16`, `RowsOk.keep`, `ra_ok`
-/

import Rv64mc.Proof.Bus.TableSumcheckT.R
import Rv64mc.Proof.Runtime.MemcpyT
import Rv64mc.Proof.Runtime.CloneT

namespace Rv64mc.Proof.Bus.TableSumcheckT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Runtime.SavedT (Saved)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Gen.Verifier.Bus.TableSumcheck (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- The size check of `16 h` bytes passed. -/
theorem ovf16 {x : Word}
    (h : BinOp.ult.eval 0#64 (x >>> 60) ||| BinOp.ult.eval 9223372036854775800#64 (x <<< 4) = 0#64) :
    (x <<< 4).toNat = 16 * x.toNat ∧ 16 * x.toNat < 2 ^ 63 := by
  by_cases h1 : BitVec.ult 0#64 (x >>> 60) <;> by_cases h2 : BitVec.ult 9223372036854775800#64 (x <<< 4) <;>
    simp [BinOp.eval, h1, h2] at h
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.not_lt] at h1 h2
  have := x.isLt
  have hx : x.toNat < 2 ^ 60 := by simp at h1; omega
  have e : (x.toNat * 2 ^ 4) % 2 ^ 64 = 16 * x.toNat := by rw [Nat.mod_eq_of_lt (by omega)]; omega
  rw [e] at h2
  exact ⟨by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, e], by simp at h2; omega⟩

/-- **`RowsOk` kept** by a memory agreeing below `NEXT`, `NEXT` no lower. -/
theorem RowsOk.keep {env : Env} {m M X : MachineState} {RP L : Word} {n : Nat} (h : RowsOk env m M RP L n)
    (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hk : ∀ b : Word, b.toNat < (env.next M).toNat → X.getMem b = M.getMem b) : RowsOk env m X RP L n := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1.imp id fun ⟨a, b, c, d⟩ => ⟨a, b, c, by omega⟩, h2, h3, fun j hj => ?_⟩
  rcases h1 with h0 | ⟨hw, -, -, hR⟩
  · omega
  have hlt := hw.lt
  have e : (RP + BitVec.ofNat 64 (48 * j)).toNat = RP.toNat + 48 * j := toNat_add_ofNat (by omega)
  have e24 : (RP + BitVec.ofNat 64 (48 * j) + 24#64).toNat = RP.toNat + 48 * j + 24 := by
    rw [toNat_add_ofNat (by omega), e]
  obtain ⟨v1, v2⟩ := h4 j hj
  exact ⟨Layout.FormReprT.vecT_keep v1 hn fun b _ hb => hk b (by omega),
    Layout.FormReprT.vecT_keep v2 hn fun b _ hb => hk b (by omega)⟩

/-- The point's copy at `Q`, of `h` `E`s: none, or aligned, in the heap after the rows' buffer and below `NEXT`. -/
def PQ (env : Env) (M : MachineState) (RP L Q h : Word) : Prop :=
  h.toNat = 0 ∨ 0x10000000 ≤ Q.toNat ∧ Q.toNat % 8 = 0 ∧
    (L.toNat = 0 ∨ RP.toNat + 48 * L.toNat ≤ Q.toNat) ∧
    Q.toNat + 16 * h.toNat ≤ (env.next M).toNat

/-- Instruction 264, at the pair `k` with the height `h` (`x20`, at most `N`, also at `sp + 0x80`) and the point's
    copy `Q` (`x19`): `L5`'s facts, the height's cursor now in `x8`. -/
def S264 (env : Env) (L : Link) (ret top : Word) (regs : Reg → Word) (m : MachineState) (P N W RP Q : Word) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  (R .x2 = top + 18446744073709551280#64 ∧ R .x9 = RP ∧ R .x24 = 9223372036854775800#64 ∧ R .x19 = Q) ∧
    (R .x22).toNat = min (regs .x12).toNat (regs .x14).toNat ∧ (R .x23).toNat = k ∧ (R .x25).toNat = 48 * k ∧
    (R .x8).toNat = (regs .x13).toNat + 8 * k ∧ (R .x18).toNat = (regs .x11).toNat + 80 * k + 72 ∧
    k < min (regs .x12).toNat (regs .x14).toNat ∧ (R .x20).toNat ≤ N.toNat ∧ 16 * (R .x20).toNat < 2 ^ 63 ∧
    BaseM env ret top regs m M ∧ FR top regs P N W M ∧ PointOk env m M P N ∧ PointOk env m M W (regs .x12) ∧
    RH top RP (regs .x12) k M ∧ RowsOk env m M RP (regs .x12) k ∧
    M.getMem (top + 18446744073709551416#64) = L.d_c48_a47cc263.hi + L.d_c48_a47cc263.lo ∧
    M.getMem (top + 18446744073709551408#64) = R .x20 ∧ PQ env M RP (regs .x12) Q (R .x20)

/-- **The frame's words kept** (`FR`, `RH`, the widths' address) by a memory agreeing on the frame. -/
theorem fk {top : Word} {regs : Reg → Word} {P N W RP d : Word} {k : Nat} {M X : MachineState}
    (ht : 336 ≤ top.toNat)
    (h : ∀ a : Word, top.toNat - 336 ≤ a.toNat → a.toNat < top.toNat → X.getMem a = M.getMem a)
    (hF : FR top regs P N W M) (hR : RH top RP (regs .x12) k M)
    (hD : M.getMem (top + 18446744073709551416#64) = d) :
    FR top regs P N W X ∧ RH top RP (regs .x12) k X ∧ X.getMem (top + 18446744073709551416#64) = d :=
  ⟨hF.keep ht h, Saved.keep ht h Runtime.SavedT.slots_le hR, (h _ (by tn) (by tn)).trans hD⟩

set_option rv_sym.heap true in
/-- **The height and the point's copy** (instructions 241 to 263). -/
theorem ra_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needH needC needS : Nat} (hnA : 336 + needA ≤ need) (hnH : 336 + needH ≤ need)
    (hnC : 336 + needC ≤ need) (hnS : 336 + needS ≤ need)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hhe : Runtime.Aborts env p L.handleError.idx needH)
    (hcp : Runtime.MemcpyT.MemcpySpecT env p L.memcpy.idx needC)
    (hsf : Runtime.Aborts env p L.sliceIndexFail.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hx2 : regs .x2 = top) {P N W RP : Word} {k : Nat}
    (hok : ∀ Qp R M, S264 env L ret top regs m P N W RP Qp k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 528, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, L5 env L ret top regs m P N W RP k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 482, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, h22, h23, h25, h11, h18, hk, hB, hF, hPt, hWt, hRH, hRo, hD⟩
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hl := env.layout
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  obtain h0 | ⟨hHw, hHa⟩ := hC.log
  · have := congrArg BitVec.toNat h0
    simp only [BitVec.toNat_ofNat] at this
    omega
  have hlH := hHw.lt
  have hX := PLift.up
    (And.intro hB (And.intro hF (And.intro hPt (And.intro hWt (And.intro hRH (And.intro hRo hD))))))
  clear hB hF hPt hWt hRH hRo hD
  rv_introT hR
  rv_symT hp stop [528] through [520] with [hL, hlim] using [hal', hhe, hcp, hsf]
  all_goals
    obtain ⟨hB, hF, hPt, hWt, hRH, hRo, hD⟩ := hX.down
    have hP : M.getMem (top + 18446744073709551344#64) = P := hF.2.2.2.2.2.2.2.2.2.2.1
    have hN : M.getMem (top + 18446744073709551376#64) = N := hF.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨hs, h16h⟩ := ovf16 hc_2
    have hhN : (M.getMem (R .x11)).toNat ≤ N.toNat := by rw [BitVec.le_def, hN] at hc_1; exact hc_1
    have hsp : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by tn
    have hRo1 := hRo.1
  · have h0 : (M.getMem (R .x11)).toNat = 0 := by
      have := congrArg BitVec.toNat hc_3; rw [hs] at this; simp only [BitVec.toNat_ofNat] at this; omega
    exact absurd (BitVec.eq_of_toNat_eq h0) hc
  · have h0 : (M.getMem (R .x11)).toNat = 0 := by
      have := congrArg BitVec.toNat hc_3; rw [hs] at this; simp only [BitVec.toNat_ofNat] at this; omega
    exact absurd (BitVec.eq_of_toNat_eq h0) hc
  · obtain ⟨b1, n1⟩ := base_slot (a := top + 18446744073709551408#64) (v := 0#64) hC hB hlim (by tn) (by tn)
    have := hB.1.1.2.1
    have e208 : (top + 18446744073709551408#64).toNat = top.toNat - 208 := by tn
    refine hok 8#64 _ _ ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, hk, ?_, ?_, b1, Saved.store hF (by decide),
      hPt.mono (by rw [n1]), hWt.mono (by rw [n1]), Saved.store hRH (by decide),
      hRo.keep (by rw [n1]) fun b hb => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      by rw [Transcript.getMem_setMem_off (by decide)]; exact hD, ?_, .inl ?_⟩
    all_goals simp only [Tactic.rf]
    · exact h22
    · exact h23
    · exact h25
    · exact h11
    · exact h18
    · exact hhN
    · exact h16h
    · rw [MachineState.getMem_setMem_eq]; exact hc.symm
    · rw [hc]; rfl
  · rw [hs]; omega
  · exact absurd (by rw [hc]; rfl) hc_3
  · rw [hP, hs]
    rcases hPt with h0 | ⟨h, -⟩
    · have : (M.getMem (R .x11)).toNat ≠ 0 := fun h' => hc (BitVec.eq_of_toNat_eq h')
      omega
    · have := h.lt; omega
  · intro _ b h1 h2
    rw [hP, hs] at h2
    rw [hs] at h1
    unfold InRange at h1 h2
    rcases hPt with h0 | ⟨-, -, -, h⟩
    · have : (M.getMem (R .x11)).toNat ≠ 0 := fun h' => hc (BitVec.eq_of_toNat_eq h')
      omega
    · omega
  · have := hB.1.1.2.1
    have := hret4_14.2.1
    have := hW.next_ge
    have := hW.heapEnd_le
    have hn0' := hB.1.1.1
    rw [hs] at hret4_18 ⊢
    rw [hP]
    rcases hPt with h0 | ⟨hPw, -, hP1, hP2⟩
    · have : (M.getMem (R .x11)).toNat ≠ 0 := fun h' => hc (BitVec.eq_of_toNat_eq h')
      omega
    right
    refine ⟨.inl ⟨by omega, by omega⟩, .inl (by omega), ?_, .inl (by omega)⟩
    rw [inWindow_iff]; omega
  · have hnM := hB.1.1.2.1
    have hn0' := hB.1.1.1
    have := hW.next_ge
    rw [hs] at hret4_18
    have hn4 := hret4_14.1
    obtain ⟨hB4, -⟩ := base_callF hC hB hlim hret4_14 hret4_19 hret4_15 (fun _ h => h.elim)
      (fun a h _ => keep4_1 a h) hx2
    have hnx4 := hret4_14.2.1
    have e208 : (top + 18446744073709551408#64).toNat = top.toNat - 208 := by tn
    obtain ⟨b5, n5⟩ := base_slot (a := top + 18446744073709551408#64) (v := M.getMem (R .x11)) hC hB4 hlim
      (by tn) (by tn)
    have hQ : (r4 .x10).toNat + 16 * (M.getMem (R .x11)).toNat ≤ (env.next m4).toNat := by omega
    obtain ⟨hB6, rd6⟩ := base_callF hC b5 hlim hret6_14 hret6_19 hret6_15 (fun a ha => by
      simp only [CopyOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, DwordsOf, InRange] at ha
      rw [toNat_alignToDword, hs] at ha
      have := hret6_14.1
      rw [n5] at this
      exact .inr ⟨by omega, by omega⟩) keep6_1 hx2
    have nd : ∀ a : Word,
        (a.toNat < (r4 .x10).toNat ∨ (r4 .x10).toNat + 16 * (M.getMem (R .x11)).toNat ≤ a.toNat) →
        ¬ CopyOut (updReg (Tactic.rf (r4 .x0) L.s10.hi (top + 18446744073709551280#64) (r4 .x3) (r4 .x4) (r4 .x5)
          (r4 .x6) (r4 .x7) (R .x11) RP (r4 .x10) (M.getMem (top + 18446744073709551344#64))
          (M.getMem (R .x11) <<< 4) (r4 .x13) (r4 .x14) (r4 .x15) (r4 .x16) (r4 .x17) (R .x18) (r4 .x10)
          (M.getMem (R .x11)) (M.getMem (R .x11) <<< 4) (R .x22) (R .x23) 9223372036854775800#64 (R .x25) (R .x26)
          (R .x27) (r4 .x28) (r4 .x29) (r4 .x30) (r4 .x31)) .x1 (L.base + 1056#64))
          (m4.setMem (top + 18446744073709551408#64) (M.getMem (R .x11))) a := fun a ha => by
      simp only [CopyOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
      unfold DwordsOf InRange
      rw [hs, toNat_alignToDword]
      omega
    have hst := hW.heapEnd_le
    have hlay := env.layout
    have r4k : ∀ a : Word, top.toNat - 336 ≤ a.toNat → a.toNat < top.toNat → m4.getMem a = M.getMem a :=
      fun a h1 _ => keep4_1 a (Tactic.le_of_toNat (by omega))
    have r6k : ∀ a : Word, top.toNat - 336 ≤ a.toNat → a.toNat < top.toNat →
        m6.getMem a = (m4.setMem (top + 18446744073709551408#64) (M.getMem (R .x11))).getMem a :=
      fun a h1 _ => rd6 a h1 (nd a (.inr (by omega)))
    obtain ⟨F4, R4, D4⟩ := fk (by omega) r4k hF hRH hD
    obtain ⟨F6, R6, D6⟩ := fk (d := L.d_c48_a47cc263.hi + L.d_c48_a47cc263.lo) (by omega) r6k
      (Saved.store F4 (by decide)) (Saved.store R4 (by decide))
      (by rw [Transcript.getMem_setMem_off (by decide)]; exact D4)
    have hn6 := hret6_14.1
    rw [n5] at hn6
    have hRo6 : RowsOk env m m6 RP (regs .x12) k := hRo.keep (by omega) fun b hb => by
      rw [keep6_2 b (.inl (by rw [n5]; omega)) (nd b (.inl (by omega))),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), keep4_2 b (.inl hb)]
    have q1 : 0x10000000 ≤ (r4 .x10).toNat := by omega
    have q2 : (r4 .x10).toNat + 16 * (M.getMem (R .x11)).toNat ≤ (env.next m6).toNat := by omega
    refine hok (r4 .x10) _ _ ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, hk, ?_, ?_, hB6, F6,
      hPt.mono (by omega), hWt.mono (by omega), R6, hRo6, D6, ?_, .inr ⟨q1, hret4_17, ?_, q2⟩⟩
    all_goals try simp only [Tactic.rf]
    · exact h22
    · exact h23
    · exact h25
    · exact h11
    · exact h18
    · exact hhN
    · exact h16h
    · rw [r6k _ (by omega) (by omega), MachineState.getMem_setMem_eq]
    · exact hRo1.imp id fun ⟨_, _, _, h⟩ => by omega

end Rv64mc.Proof.Bus.TableSumcheckT
