/-
  Rv64mc.Proof.Whir.SubspaceRootsW.Rem

  `subspace_roots`' pass end with values (`remW`): the rewritten layer's first word `f` read, the rest moved down one
  word by `memmove` (its byte-copy postcondition read through `WBufW.of_copy`, from the memory before the call, so
  the overlap is harmless), `roots` kept apart from the layer, or copied into the grown block by `grow_one`
  (`WBufW.of_grown`); then the push, the loop one pass further (`loop_succ`).

  ## Main results

  * `mv_vals`, `grow_vals`, `remW`
-/

import Rv64mc.Proof.Whir.SubspaceRootsW.Inv

namespace Rv64mc.Proof.Whir.SubspaceRootsW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Whir LeanVM.Parameters
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.VecReprT (BufT)
open Rv64mc.Proof.Runtime.GrowOneT (GrowOneSpecT)
open Rv64mc.Proof.Runtime.MemmoveT (MemmoveSpecT)
open Rv64mc.Proof.Whir.SubspaceRootsT
open Rv64mc.Proof.Whir.NovelBasisW (kWords_length kWords_append)
open Rv64mc.Gen.Verifier.Whir.SubspaceRoots (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **The values across `memmove`** of the layer's words after the first down one word (`m1`): the rest at `lp`,
    `roots` and `Sep` kept. -/
theorem mv_vals {env : Env} {ret top lp : Word} {regs : Reg → Word} {m M m1 : MachineState} {rs rst : List K}
    {out : Word → Prop} {n : Nat} (hlim : env.stackLimit.toNat + 192 ≤ top.toNat) (hM : MemOk env ret top regs m M)
    (hB : RV env m top M) (hL : Lay env m n lp M) (hR : Rts top rs M) (hS : Sep top lp n M)
    (htl : WordsAt M (lp + 8#64) (kWords rst)) (hrl : rst.length + 1 ≤ n)
    (hf : env.Frame (top + 18446744073709551424#64) out M m1)
    (hout : ∀ a, out a → lp.toNat ≤ a.toNat ∧ a.toNat < lp.toNat + 8 * rst.length)
    (hcp : ∀ k, k < 8 * rst.length → m1.getByte (lp + BitVec.ofNat 64 k) = M.getByte (lp + 8#64 + BitVec.ofNat 64 k))
    (hrd : ∀ c : Word, top.toNat - 192 ≤ (top + c).toNat → m1.getMem (top + c) = M.getMem (top + c)) :
    WordsAt m1 lp (kWords rst) ∧ Rts top rs m1 ∧ Sep top lp n m1 := by
  have hlay := env.layout
  have hnM := hM.1.2.1
  obtain ⟨hl1, hl2, hl3, hl4⟩ := hL
  have hrv := rts_live hR hB
  have e8 : (lp + 8#64).toNat = lp.toNat + 8 := toNat_add_ofNat (by omega)
  have h144 := hrd 18446744073709551472#64 (by tn)
  have h152 := hrd 18446744073709551464#64 (by tn)
  have h136 := hrd 18446744073709551480#64 (by tn)
  unfold Sep at hS
  refine ⟨Runtime.WBufW.of_copy htl hl4 (by rw [e8]; omega) (by rw [kWords_length]; omega) fun k hk => ?_,
    Rts.keep hR h144 h136 (hf.keeps_live hnM (by unfold Env.Live; omega) fun b hb ho => ?_),
    Sep.keep (by unfold Sep; exact hS) h152 h144⟩
  · exact hcp k (by rw [kWords_length] at hk; omega)
  · have := hout b ho
    unfold InRange at hb
    omega

/-- **The values across `grow_one` of `roots`** (`m2`): `roots`' words copied into the grown block, which lies above
    the layer's, whose words are kept. -/
theorem grow_vals {env : Env} {top lp : Word} {m m1 m2 : MachineState} {r : Reg → Word} {rs rst : List K} {n : Nat}
    (hlim : env.stackLimit.toNat + 192 ≤ top.toNat) (hnx : (env.next m1).toNat ≤ env.heapEnd.toNat)
    (hR : Rts top rs m1) (hB : RV env m top m1) (hL : Lay env m n lp m1) (hW : WordsAt m1 lp (kWords rst))
    (hrl : rst.length ≤ n) (hr : r .x10 = top + 18446744073709551464#64)
    (hf : env.Frame (top + 18446744073709551424#64) (GrowOut r m1) m1 m2)
    (hk : ∀ a : Word, top + 18446744073709551424#64 ≤ a → ¬ GrowOut r m1 a → m2.getMem a = m1.getMem a)
    (hg : Grown env m1 m2 (top + 18446744073709551464#64)
      ((m1.getMem (rvCapAt (top + 18446744073709551464#64))).toNat + 1) 8)
    (hb' : BufT env m2 (m2.getMem (rvCapAt (top + 18446744073709551464#64)))
      (m2.getMem (rvPtrAt (top + 18446744073709551464#64))) 8) :
    Rts top rs m2 ∧ Sep top lp n m2 ∧ WordsAt m2 lp (kWords rst) := by
  have hlay := env.layout
  obtain ⟨c0, p0⟩ := hdr top
  have e424 : (top + 18446744073709551424#64).toNat = top.toNat - 192 := by tn
  have e464 : (top + 18446744073709551464#64).toNat = top.toNat - 152 := by tn
  have e472 : (top + 18446744073709551472#64).toNat = top.toNat - 144 := by tn
  have ho : ∀ a, GrowOut r m1 a → a.toNat = top.toNat - 152 ∨ a.toNat = top.toNat - 144 := fun a ha => by
    simp only [GrowOut, hr, c0, p0] at ha
    rcases ha with rfl | rfl
    · exact .inl e464
    · exact .inr e472
  have e136 : (top + 18446744073709551480#64).toNat = top.toNat - 136 := by tn
  have h136 : m2.getMem (top + 18446744073709551480#64) = m1.getMem (top + 18446744073709551480#64) :=
    hk _ (Tactic.le_of_toNat (by rw [e424, e136]; omega)) fun h => by rcases ho _ h with h | h <;> omega
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ := hB
  obtain ⟨hl1, hl2, hl3, hl4⟩ := hL
  have hrl' := hR.2
  have hw := hR.1
  rw [← p0] at hw
  have hw2 := Runtime.WBufW.of_grown (env := env) hw (by rw [kWords_length, c0]; omega)
    (by rw [c0, p0]; exact .inr ⟨hb5, by unfold Env.Live; omega, hb7⟩) hb' hg
  rw [p0] at hw2
  have hg2 := hg.2.1.1
  rw [p0] at hg2
  refine ⟨⟨hw2, by rw [h136]; exact hrl'⟩, .inr (by omega), words_call hW hf hnx
    (by rw [kWords_length]; omega) fun b hb hgo => ?_⟩
  unfold InRange at hb
  rw [kWords_length] at hb
  rcases ho b hgo with h | h <;> omega

set_option rv_sym.heap true in
/-- **A pass's end with values**: the layer's first word read, the rest moved down one word (`memmove`), `roots`
    grown if full (`grow_one`); then the push. -/
theorem remW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM needG : Nat} (hnM : 192 + needM ≤ need) (hnG : 192 + needG ≤ need)
    (hmm : MemmoveSpecT env p L.memmove.idx needM) (hgo : GrowOneSpecT env 8 8 p L.growOne.idx needG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    {lp : Word} {k : Nat}
    (hpush : ∀ R M, PInvW env ret top regs m lp k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 168, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, RInvW env ret top regs m lp k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 240, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hI, rs, ly, hR, hS, hlk', he, hLy⟩
  have hlay := env.layout
  obtain ⟨-, -, -, -, h26, h27, h8, hlk, hk1, h456, h448, h440, h432, h424, hn63, hLay, hM, hB⟩ := id hI
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ := id hB
  obtain ⟨hl1, hl2, hl3, hl4⟩ := id hLay
  have hnM := hM.1.2.1
  have hlim : env.stackLimit.toNat + 192 ≤ top.toNat := by omega
  have hhe := hW.heapEnd_le
  have hn8 : (M.getMem (top + 18446744073709551440#64) + 18446744073709551608#64).toNat = 8 * k - 8 := by
    rw [BitVec.toNat_add, h440, BitVec.toNat_ofNat]; omega
  have e8 : (lp + 8#64).toNat = lp.toNat + 8 := toNat_add_ofNat (by omega)
  -- the values: the rewritten layer `f :: rst`, the loop one pass on
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨f, rst, hmap⟩ : ∃ f rst, ly.map (SubspaceAtW.step (rs.getLastD 0)) = f :: rst := by
    cases h : ly.map (SubspaceAtW.step (rs.getLastD 0)) with
    | nil => have := congrArg List.length h; rw [List.length_map, hlk'] at this; simp at this
    | cons f rst => exact ⟨f, rst, rfl⟩
  have hrl : rst.length = k' := by
    have := congrArg List.length hmap; rw [List.length_map, hlk', List.length_cons] at this; omega
  have he' := he.trans (loop_succ k' rs ly f rst hmap)
  rw [hmap] at hLy
  have hLy' : WordsAt M lp (f.toBitVec :: kWords rst) := hLy
  have h0 := words_head hLy'
  have htl := words_tail hLy'
  have hX : True → _ := fun _ => And.intro hR (And.intro hS (And.intro h0 (And.intro htl (And.intro hrl he'))))
  clear hR hS h0 htl hrl he' hLy hLy' he hmap hlk'
  rv_introT hI
  rv_symT hp stop [168] with [hL, hlim] using [hmm, hgo]
  -- `memmove`'s precondition: the layer's words after the first, down one word
  · intro h; exact absurd h (by decide)
  · rw [hn8, h432]
    refine .inr ⟨.inl ⟨hl2, by omega⟩, .inl (by omega), ?_, .inl (by rw [e8]; omega)⟩
    rw [inWindow_iff, e8]; exact .inl ⟨by omega, by omega⟩
  all_goals
    obtain ⟨hM1, hB1, hL1, rd1⟩ := mv_ok (n := (regs .x11).toNat) hlim hM hB hLay hret1_14 (fun a ha => by
      simp only [CopyOut, DwordsOf, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at ha
      rw [toNat_alignToDword, hn8] at ha
      omega) keep1_1 hret1_19 hret1_15
    obtain ⟨hR, hS, h0, htl, hrl, he'⟩ := hX trivial
    obtain ⟨hW1, hR1, hS1⟩ := mv_vals hlim hM hB hLay hR hS htl (by omega) hret1_14 (fun a ha => by
      simp only [CopyOut, DwordsOf, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at ha
      rw [toNat_alignToDword, hn8] at ha
      omega) (fun j hj => by
        have := hret1_17 j (by rw [hn8]; omega)
        rwa [h432] at this) rd1
  -- room
  · have r : ∀ c : Word, ∀ q, c.toNat + q = 2 ^ 64 → q ≤ 192 → m1.getMem (top + c) = M.getMem (top + c) :=
      fun c q hc' hq => rd1 c (by rw [BitVec.toNat_add]; omega)
    refine hpush _ _ ⟨⟨rfl, rfl, ?_, rfl, ?_, h26, h27, ?_, ?_, hk1, ?_, ?_, ?_, ?_, hn63, hL1, hM1, hB1⟩,
      rs, f, rst, hR1, hS1, ?_, hW1, by omega, he'⟩
    all_goals try simp only [Tactic.rf]
    · rw [r 18446744073709551472#64 144 rfl (by omega)]; exact h456
    · rw [r 18446744073709551480#64 136 rfl (by omega)]
    · rw [r 18446744073709551480#64 136 rfl (by omega)]; exact h8
    · rw [r 18446744073709551480#64 136 rfl (by omega)]; exact hlk
    · rw [r 18446744073709551480#64 136 rfl (by omega), r 18446744073709551464#64 152 rfl (by omega)]
      exact Nat.lt_of_le_of_ne hb2 fun h => hc (BitVec.eq_of_toNat_eq h)
    · rw [r 18446744073709551448#64 168 rfl (by omega)]; exact h448
    · rw [r 18446744073709551432#64 184 rfl (by omega)]; exact h432
    · rw [r 18446744073709551424#64 192 rfl (by omega)]; exact h424
    · exact h0
  -- full: `grow_one`'s precondition
  all_goals try simp only [(hdr top).1, (hdr top).2]
  · obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hB1
    exact .inr (by unfold Env.Live; omega)
  · exact hB1.2.2.1
  · obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hB1
    exact .inr ⟨c5, by unfold Env.Live; omega, c7⟩
  · exact hB1.2.2.1
  -- grown
  · obtain ⟨hM2, hB2, hlt2, hn12, rd2⟩ := grow_ok hlim hM1 hB1 rfl hret2_14 keep2_1 hret2_23 hret2_15 hret2_16
      hret2_17 hret2_21 hret2_22
    obtain ⟨hR2, hS2, hW2⟩ := grow_vals hlim hM1.1.2.1 hR1 hB1 hL1 hW1 (by omega) rfl hret2_14 keep2_1
      ⟨hret2_16, hret2_17, hret2_18⟩ hret2_21
    have r : ∀ c : Word, ∀ q, c.toNat + q = 2 ^ 64 → q ≤ 192 → q ≠ 152 → q ≠ 144 →
        m2.getMem (top + c) = M.getMem (top + c) := fun c q hc' hq h1 h2 => by
      have e : (top + c).toNat = top.toNat - q := by rw [BitVec.toNat_add]; omega
      rw [rd2 c (by omega) (by omega) (by omega), rd1 c (by omega)]
    refine hpush _ _ ⟨⟨rfl, rfl, rfl, rfl, ?_, h26, h27, ?_, ?_, hk1, hlt2, ?_, ?_, ?_, hn63, hL1.mono hn12, hM2,
      hB2⟩, rs, f, rst, hR2, hS2, ?_, hW2, by omega, he'⟩
    all_goals try simp only [Tactic.rf]
    · rw [r 18446744073709551480#64 136 rfl (by omega) (by omega) (by omega)]
    · rw [r 18446744073709551480#64 136 rfl (by omega) (by omega) (by omega)]; exact h8
    · rw [r 18446744073709551480#64 136 rfl (by omega) (by omega) (by omega)]; exact hlk
    · rw [r 18446744073709551448#64 168 rfl (by omega) (by omega) (by omega)]; exact h448
    · rw [r 18446744073709551432#64 184 rfl (by omega) (by omega) (by omega)]; exact h432
    · rw [r 18446744073709551424#64 192 rfl (by omega) (by omega) (by omega)]; exact h424
    · exact h0

end Rv64mc.Proof.Whir.SubspaceRootsW
