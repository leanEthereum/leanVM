/-
  Rv64mc.Proof.Whir.VerifyWhirT.FinC

  `verify_whir::<verify_stacked_opening::{closure#1}>`, part 7a3, the final level after its `grind_check` (template
  steps 669 to 692, program counters 1338 to 1386): the `Err` branch to the exit, the level's query count read from
  the queries' slice (a panic past its end), `sample_queries` into the slot `sp + 0x1e8`.

  ## Main definitions

  * `F3Inv`

  ## Main results

  * `shl3_eq`, `q_ld`, `f3_ok`
-/

import Rv64mc.Proof.Whir.VerifyWhirT.FinB
import Rv64mc.Proof.Whir.SampleQueriesT

namespace Rv64mc.Proof.Whir.VerifyWhirT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT RawVecT)
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Multilinear.MultilinearEvalET (SliceE)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- A word of the slot `sp + 0x1e8` lies in `[top - 248, top - 104)`. -/
theorem slot_in {t s a : Nat} (e : s + 216 = t) (h1 : s ≤ a) (h2 : a < s + 40) : t - 248 ≤ a ∧ a + 104 < t := by
  omega

/-- `j << 3` is `8 j` modulo `2^64`. -/
theorem shl3_eq (j : Nat) : (BitVec.ofNat 64 j <<< 3 : Word) = BitVec.ofNat 64 (8 * j) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  rw [Nat.mod_mul_mod, Nat.mul_comm]

/-- **A word of the queries' slice**, below its length, in a window and 8-byte aligned (static data). -/
theorem q_ld {env : Env} {top : Word} {m : MachineState} {a b : Nat} {qp ql : Word} {j : Nat}
    (hW : Windows env top m) (hq : DeriveConfigT.QueriesOk env a b qp ql) (hj : j < ql.toNat) :
    inWindow (qp + BitVec.ofNat 64 j <<< 3) 8 = true ∧ (qp + BitVec.ofNat 64 j <<< 3).toNat % 8 = 0 := by
  obtain ⟨qs, -, hl, hd⟩ := hq
  have hjl : j < qs.length := by
    rw [hl, BitVec.toNat_ofNat] at hj; exact lt_of_lt_of_le hj (Nat.mod_le _ _)
  have h := hd j (by rw [List.length_map]; exact hjl)
  rw [shl3_eq]
  exact hW.data_ok _ h

/-- **What a transcript call into the slot `sp + 0x1e8` writes** (`NextScalar.Out`, a result of at most `40`
    bytes): frame words of `[top - 248, top - 104)` or the transcript. -/
theorem slot_out {top tr a : Word} {r : Reg → Word} {M : MachineState} {n : Nat} (hn : n ≤ 40)
    (hlim : 704 ≤ top.toNat) (h10 : r .x10 = top + 18446744073709551400#64) (h11 : r .x11 = tr)
    (htr : tr.toNat + Layouts.Transcript.byteSize < 2 ^ 64) (ha : NextScalar.Out n r M a) :
    (top.toNat - 248 ≤ a.toNat ∧ a.toNat + 104 < top.toNat) ∨ InRange tr Layouts.Transcript.byteSize a := by
  unfold NextScalar.Out at ha
  rw [h10, h11] at ha
  have e : (top + 18446744073709551400#64).toNat + 216 = top.toNat := by tn
  simp only [InRange, Layouts.Sponge.byteSize, Layouts.Transcript.byteSize,
    Layouts.Transcript.stream_offset] at ha htr ⊢
  rcases ha with h | h | h
  · exact .inl (slot_in e h.1 (by omega))
  · exact .inr ⟨by omega, by omega⟩
  · subst h; rw [toNat_add_ofNat (by omega)]; exact .inr ⟨by omega, by omega⟩

/-- **What `grind_check` writes** (`GrindCheck.Out`): the transcript. -/
theorem grind_out {tr a : Word} {r : Reg → Word} {M : MachineState} (h10 : r .x10 = tr)
    (htr : tr.toNat + Layouts.Transcript.byteSize < 2 ^ 64) (ha : GrindCheck.Out r M a) :
    InRange tr Layouts.Transcript.byteSize a := by
  unfold GrindCheck.Out at ha
  rw [h10] at ha
  simp only [InRange, Layouts.Sponge.byteSize, Layouts.Transcript.byteSize,
    Layouts.Transcript.stream_offset] at ha htr ⊢
  rcases ha with h | h
  · exact ⟨by omega, by omega⟩
  · subst h; rw [toNat_add_ofNat (by omega)]; exact ⟨by omega, by omega⟩

/-- A word below `top - 248` is neither a frame word of `[top - 248, top - 104)` nor in a transcript at or above
    `top`. -/
theorem not_low {t tr a : Nat} {T : Word} (hT : T.toNat = tr) (ht : t ≤ tr) (ha : a < t - 248)
    (H : (t - 248 ≤ a ∧ a + 104 < t) ∨ (T.toNat ≤ a ∧ a < T.toNat + Layouts.Transcript.byteSize)) : False := by
  rcases H with h | h
  · exact absurd h.1 (Nat.not_le.2 ha)
  · rw [hT] at h; exact absurd (h.1.trans_lt ha) (Nat.not_lt.2 (ht.trans' (Nat.sub_le _ _)))

/-- **After the final level's `sample_queries`** (step 694): the stack pointer, the transcript `x20`, `alphas`'
    length `x27`, the rounds' pointer `x26` and length `x22`, the folded scalars `SliceE`; `FinM`; the slot
    `sp + 0x1e8` a vector of words unless `Err`. -/
def F3Inv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709550912#64 ∧ R .x20 = regs .x10 ∧
    R .x27 = vecLen M (top + 18446744073709551296#64) ∧ R .x26 = vecPtr M (top + 18446744073709551344#64) ∧
    R .x22 = vecLen M (top + 18446744073709551344#64) ∧
    SliceE env (R .x23) (M.getMem (top + 18446744073709551192#64)) ∧ FinM env ret top regs m lv M ∧
    (M.getMem (top + 18446744073709551400#64) ≠ 18446744073709551615#64 →
      VecT env M (top + 18446744073709551400#64) 8)

set_option rv_sym.heap true in
/-- **The final level's queries sampled** (steps 669 to 692): `grind_check`'s `Err` to the exit, the level's query
    count (a panic past the queries' slice), `sample_queries` into `sp + 0x1e8`, to `F3Inv`. -/
theorem f3_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS needP : Nat} (hnS : 704 + needS ≤ need) (hnP : 704 + needP ≤ need)
    (hsq : SampleQueriesT.specT env p L.sampleQueries.idx needS)
    (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : PreT env regs m) {lv : Nat}
    (hexit : ∀ R M, R .x2 = top + 18446744073709550912#64 ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, F3Inv env ret top regs m lv R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1388, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, F2Inv env ret top regs m lv R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1338, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h19, h20, h18, h27, h26, h22, hS, hF⟩
  have hB := hF.1.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hP := PLift.up hpre
  clear hpre
  have hx8 := hF.1.w.2.2.2.2.2.2.2.2.2.2.2.1
  have hQ := hF.1.w.2.2.2.2.2.2.2.1
  have hlv := hF.1.w.2.1
  have hR := And.intro h2 (And.intro h19 (And.intro h20 h18))
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hF (And.intro hS (And.intro h27 (And.intro h26 h22))))
  clear hF hS h27 h26 h22
  obtain ⟨-, ⟨⟨t1, t2, t3, t4⟩, t5, t6, t7, t8, t9⟩, ⟨⟨o1, o2⟩, ⟨o3, o4⟩⟩, -⟩ := hB
  have htr' := htr
  rw [← hx8] at t1 t2 t3 t4 t5 t6 t7 t8 t9 o1 o2 o3 o4 htr'
  rv_symT hp stop [1250, 1388] with [hL, hlim] using [hsq, hpb]
  all_goals
    obtain ⟨hF, hS, h27, h26, h22⟩ := hX.down
    have hB := hF.1.base
    have hlay := env.layout
    have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  all_goals try (apply hexit; exact ⟨rfl, hB⟩)
  all_goals try
    have hj : lv < (M.getMem (top + 18446744073709551112#64)).toNat := by
      have := BitVec.lt_def.1 hc
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hlv.trans (BitVec.isLt _))] at this
    have hq := q_ld hW hQ hj
    first | exact hq.1 | exact hq.2
  · rw [hx8] at hret2_14 hret2_16 hret2_17 hret2_18 hret2_19 hret2_20 hret2_21 hret2_22 hret2_23
    rw [hx8] at hret2_24 hret2_26 hret2_29 keep2_1
    have hT1 : TranscriptAtT env m2 (regs .x10) :=
      ⟨⟨hret2_16, hret2_17, hret2_18, hret2_19⟩, hret2_20, hret2_21, hret2_22, hret2_23, hret2_24⟩
    obtain ⟨hF1, -, rd⟩ := fin_call hF hO0 hlim htr hro hret2_14 hret2_31 hret2_15
      (fun a ha => slot_out (top := top) (by decide) (by omega) rfl rfl hret2_26 ha) keep2_1 hT1 hret2_29
    have hk : ∀ a : Word, top.toNat - 600 ≤ a.toNat → a.toNat < top.toNat - 248 →
        ¬ (top.toNat - 432 ≤ a.toNat ∧ a.toNat < top.toNat - 416) →
        ¬ (top.toNat - 408 ≤ a.toNat ∧ a.toNat < top.toNat - 384) → m2.getMem a = M.getMem a := fun a h1 h2 _ _ =>
      rd a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2
    obtain ⟨-, -, lA⟩ := hdrs_keep (top := top) (M := M) (X := m2) (by omega) hk _ (.inl rfl)
    obtain ⟨-, pR, lR⟩ := hdrs_keep (top := top) (M := M) (X := m2) (by omega) hk _ (.inr (.inr rfl))
    have e1192 : (top + 18446744073709551192#64).toNat + 424 = top.toNat := by tn
    have k1192 : m2.getMem (top + 18446744073709551192#64) = M.getMem (top + 18446744073709551192#64) :=
      rd _ (by omega) (by omega)
    apply hok
    exact ⟨rfl, hx8, h27.trans lA.symm, h26.trans pR.symm, h22.trans lR.symm, by rw [k1192]; exact hS, hF1,
      fun h => (hret2_30 h).1⟩

end Rv64mc.Proof.Whir.VerifyWhirT
