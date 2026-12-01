/-
  Rv64mc.Proof.Whir.SubspaceAtW.Loop

  `Subspace::at`'s loop with values (`loopW`): `SubspaceAtT.loop` with the basis after `j` steps in `s1` (`bas`), the
  result's buffer holding the first `j` elements' words, and `roots` and `inverses` kept (`BufV`): each pass reads
  `roots[j]` and `inverses[j]`, pushes `base_mul(basis, inverse)` (`WBufW.push`) and advances the basis by
  `base_mul(root, basis) ^ reduce(spread(basis))` (`step_bits`), through the callees' total contracts, whose
  postconditions are the values.

  ## Main definitions

  * `BufV`, `LInvW`, `FinInvW`

  ## Main results

  * `BufV.call`, `BufV.push`, `loopW`
-/

import Rv64mc.Proof.Whir.SubspaceAtT
import Rv64mc.Proof.Whir.SubspaceAtW.Model
import Rv64mc.Proof.Runtime.WBufW
import Rv64mc.Proof.Field.U128

namespace Rv64mc.Proof.Whir.SubspaceAtW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Whir LeanVM.Parameters
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Whir.SubspaceAtT (Inv LInv FinInv rd_push)
open Rv64mc.Gen.Verifier.Whir.Subspace.At (Link tmpl)

/-- The buffers the loop reads and fills: the result's words `ws` at the header's pointer (the frame's slot
    `top - 112`), `roots` at `rp` and `inverses` at `ip`. -/
def BufV (top rp ip : Word) (rs is : List K) (ws : List Word) (M : MachineState) : Prop :=
  WordsAt M (M.getMem (top + 18446744073709551504#64)) ws ∧ WordsAt M rp (kWords rs) ∧ WordsAt M ip (kWords is)

/-- **`BufV` across a call that writes nothing outside its stack and its allocations**: all three buffers allocated
    before it, the header's pointer kept. -/
theorem BufV.call {env : Env} {top t rp ip : Word} {rs is : List K} {ws : List Word} {M m1 : MachineState}
    (h : BufV top rp ip rs is ws M) (hf : env.Frame t Tactic.F M m1) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hb : (M.getMem (top + 18446744073709551504#64)).toNat + 8 * ws.length ≤ (env.next M).toNat)
    (hr : rp.toNat + 8 * rs.length ≤ (env.next M).toNat) (hi : ip.toNat + 8 * is.length ≤ (env.next M).toNat)
    (hs : m1.getMem (top + 18446744073709551504#64) = M.getMem (top + 18446744073709551504#64)) :
    BufV top rp ip rs is ws m1 := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, h2.keep (hf.keeps_live hnx ?_ fun _ _ h => h), h3.keep (hf.keeps_live hnx ?_ fun _ _ h => h)⟩
  · rw [hs]; exact h1.keep (hf.keeps_live hnx hb fun _ _ h => h)
  · unfold Env.Live; simpa [kWords] using hr
  · unfold Env.Live; simpa [kWords] using hi

/-- **`BufV` after one element pushed**: a word stored just past the result's words (the buffer at `q`, above both
    sources, below the heap's end), then the length's slot. -/
theorem BufV.push {env : Env} {top rp ip q off v w : Word} {rs is : List K} {ws : List Word} {M : MachineState}
    (h : BufV top rp ip rs is ws M) (hlim : env.stackLimit.toNat + 128 ≤ top.toNat)
    (hq : M.getMem (top + 18446744073709551504#64) = q) (hoff : off.toNat = 8 * ws.length)
    (hb : q.toNat + 8 * (ws.length + 1) ≤ env.heapEnd.toNat)
    (hr : rp.toNat + 8 * rs.length ≤ q.toNat) (hi : ip.toNat + 8 * is.length ≤ q.toNat) :
    BufV top rp ip rs is (ws ++ [v]) ((M.setMem (q + off) v).setMem (top + 18446744073709551512#64) w) := by
  subst hq
  obtain ⟨h1, h2, h3⟩ := h
  have hlay := env.layout
  have hA : (M.getMem (top + 18446744073709551504#64) + off).toNat =
      (M.getMem (top + 18446744073709551504#64)).toNat + 8 * ws.length := by
    rw [BitVec.toNat_add, hoff]; omega
  have hs : (top + 18446744073709551512#64).toNat = top.toNat - 104 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hs' : (top + 18446744073709551504#64).toNat = top.toNat - 112 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have k2 : ∀ (X : MachineState) (a : Word) (n : Nat), a.toNat + n ≤ env.heapEnd.toNat →
      Keeps X (X.setMem (top + 18446744073709551512#64) w) a n := fun X a n ha =>
    Keeps.setMem fun hc => by unfold InRange at hc; omega
  have e : ((M.setMem (M.getMem (top + 18446744073709551504#64) + off) v).setMem
      (top + 18446744073709551512#64) w).getMem (top + 18446744073709551504#64) =
      M.getMem (top + 18446744073709551504#64) := by
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  refine ⟨?_, ?_, ?_⟩
  · rw [e]
    exact (Runtime.WBufW.push h1 v hA (by omega)).keep (k2 _ _ _ (by simp; omega))
  · refine (h2.keep (Keeps.setMem fun hc => ?_)).keep (k2 _ _ _ (by simp [kWords]; omega))
    unfold InRange at hc; simp only [kWords, List.length_map] at hc; omega
  · refine (h3.keep (Keeps.setMem fun hc => ?_)).keep (k2 _ _ _ (by simp [kWords]; omega))
    unfold InRange at hc; simp only [kWords, List.length_map] at hc; omega

/-- The loop's head with values: `LInv`, the basis after the `j = x23` elements pushed in `s1`, `BufV` with the
    first `j` elements' words. -/
def LInvW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (n : Nat) (rp ip : Word)
    (rs is : List K) (x : K) (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  LInv env ret top regs m n rp ip k R M ∧ R .x9 = (bas rs x (R .x23).toNat).toBitVec ∧
    BufV top rp ip rs is (kWords ((Model.subspaceAtLoop rs is x).take (R .x23).toNat)) M

/-- The exit with values: `FinInv`, and the buffer holding every element's words. -/
def FinInvW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (n : Nat) (rs is : List K) (x : K)
    (R : Reg → Word) (M : MachineState) : Prop :=
  FinInv env ret top regs m n R M ∧
    WordsAt M (M.getMem (top + 18446744073709551504#64)) (kWords (Model.subspaceAtLoop rs is x))

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- The bounds `Inv` gives with `n` positive: `NEXT` below the heap's end and past the entry's, the buffer's `n`
    words below it. -/
theorem inv_bounds {env : Env} {ret top : Word} {regs : Reg → Word} {m P : MachineState} {n : Nat} {len : Word}
    (h : Inv env ret top regs m n len P) (hn : 0 < n) :
    (env.next P).toNat ≤ env.heapEnd.toNat ∧ (env.next m).toNat ≤ (env.next P).toNat ∧
      (P.getMem (top + 18446744073709551504#64)).toNat + 8 * n ≤ (env.next P).toNat := by
  obtain ⟨hF, -, -, -, hb, -, hn', -, -⟩ := h
  obtain ⟨-, hl, -⟩ := hb.resolve_left (by omega)
  unfold Env.Live at hl
  exact ⟨hF.2.1, hF.1, by omega⟩

set_option rv_sym.heap true in
/-- **The loop with values**, from its head. -/
theorem loopW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needB needS needR : Nat} (hnB : 128 + needB ≤ need) (hnS : 128 + needS ≤ need)
    (hnR : 128 + needR ≤ need) (hbm : Field.BaseMulT.specT env p L.baseMul.idx needB)
    (hsp : Field.SpreadT.specT env p L.spread.idx needS) (hrd : Field.ReduceT.specT env p L.reduce.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    {n : Nat} {rp ip : Word} {rs is : List K} {x : K} (hn : n < 2 ^ 61) (hnm : n = min rs.length is.length)
    (hrl : rp.toNat + 8 * rs.length ≤ (env.next m).toNat) (hil : ip.toNat + 8 * is.length ≤ (env.next m).toNat)
    (hfin : ∀ R M, FinInvW env ret top regs m n rs is x R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 152, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, LInvW env ret top regs m n rp ip rs is x k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 122, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (LInvW env ret top regs m n rp ip rs is x) fun k R M hIW ih => ?_
  obtain ⟨hI, h9, hV⟩ := hIW
  obtain ⟨-, -, -, -, -, -, -, h22, h26, hlk, hk1, hInv, r0, ra, rl, i0, ia, il⟩ := id hI
  have hnM := hInv.1.1
  have hA : (rp + R .x22).toNat = rp.toNat + 8 * (R .x23).toNat := by rw [BitVec.toNat_add, h22]; omega
  have hB : (ip + R .x22).toNat = ip.toNat + 8 * (R .x23).toNat := by rw [BitVec.toNat_add, h22]; omega
  obtain ⟨-, -, -, -, hb, hcap, hncap, hfr, -⟩ := id hInv
  have hcap0 : (M.getMem (top + 18446744073709551496#64)).toNat ≠ 0 := by omega
  have hfr' : (env.next m).toNat ≤ (M.getMem (top + 18446744073709551504#64)).toNat :=
    hfr.resolve_left fun h0 => hcap0 (by rw [h0]; rfl)
  obtain ⟨hp0, hpl, hpa⟩ := hb.resolve_left hcap0
  unfold Env.Live at hpl
  have hP : (M.getMem (top + 18446744073709551504#64) + R .x22).toNat =
      (M.getMem (top + 18446744073709551504#64)).toNat + 8 * (R .x23).toNat := by rw [BitVec.toNat_add, h22]; omega
  -- the values the pass reads, hidden from the executor's `omega` calls
  have hjr : (R .x23).toNat < rs.length := by omega
  have hji : (R .x23).toNat < is.length := by omega
  have hroot : M.getMem (rp + R .x22) = rs[(R .x23).toNat].toBitVec := by
    have := Runtime.WBufW.get hV.2.1 (k := (R .x23).toNat) (by simpa [kWords] using hjr) hA
    simpa [kWords] using this
  have hinv : M.getMem (ip + R .x22) = is[(R .x23).toNat].toBitVec := by
    have := Runtime.WBufW.get hV.2.2 (k := (R .x23).toNat) (by simpa [kWords] using hji) hB
    simpa [kWords] using this
  have hX : True → _ := fun _ => And.intro hV (And.intro hroot (And.intro hinv h9))
  clear hV hroot hinv h9
  rv_introT hI
  clear hI_27 hI_30
  rv_symT hp stop [122, 140, 152] through [88] with [hL, (by omega : env.stackLimit.toNat + 128 ≤ top.toNat)]
    using [hbm, hsp, hrd]
  all_goals
    have hlay := env.layout
    have hlim : env.stackLimit.toNat + 128 ≤ top.toNat := by omega
    have hsp : (top + 18446744073709551488#64).toNat = top.toNat - 128 := by tn
    have le : ∀ c : Word, top.toNat - 128 ≤ (top + c).toNat → top + 18446744073709551488#64 ≤ top + c :=
      fun c h => BitVec.le_def.2 (by rw [hsp]; exact h)
    have hnMe := hInv.1.2.1
  -- `grow_one`, never reached: the length is below `n`, at most the capacity
  on_goal 3 => exfalso; have := congrArg BitVec.toNat hc; omega
  -- the buffers after the pass, and the basis
  all_goals
    obtain ⟨hV, hroot, hinv, h9⟩ := hX trivial
    have hj1 : (R .x23 + 1#64).toNat = (R .x23).toNat + 1 := by rw [toNat_add_ofNat (by omega)]
    have hwl : ∀ j, (kWords ((Model.subspaceAtLoop rs is x).take j)).length = min j n := fun j => by
      simp [kWords, length_at, hnm]
    have hb1 : (M.getMem (top + 18446744073709551504#64)).toNat + 8 * (R .x23).toNat ≤ (env.next M).toNat := by
      omega
    have hV1 := hV.call hret1_14 hnMe (by rw [hwl]; omega) (by omega) (by omega) (keep1_1 _ (le _ (by tn)))
    have hV2 := hV1.push (v := Model.baseMul (R .x9) (M.getMem (ip + R .x22))) (w := R .x23 + 1#64) hlim
      (keep1_1 _ (le _ (by tn))) (by rw [hwl, h22]; omega) (by rw [hwl]; omega) (by omega) (by omega)
    have hI1 := hInv.call (by rw [hsp]; omega) (by rw [hsp]; omega) hret1_14 hret1_17 hret1_15
    have hI2 := hI1.push (v := Model.baseMul (R .x9) (M.getMem (ip + R .x22))) hlim (keep1_1 _ (le _ (by tn)))
      (by omega) h22
    have hI3 := hI2.call (by rw [hsp]; omega) (by rw [hsp]; omega) hret2_14 hret2_18 hret2_15
    have hI3' := hI3.call (by rw [hsp]; omega) (by rw [hsp]; omega) hret3_14 hret3_17 hret3_15
    have hI4 := hI3'.call (by rw [hsp]; omega) (by rw [hsp]; omega) hret4_14 hret4_17 hret4_15
    have hl2 : ∀ v, (kWords ((Model.subspaceAtLoop rs is x).take (R .x23).toNat) ++ [v]).length ≤ n := fun v => by
      rw [List.length_append, hwl, List.length_singleton]; omega
    have bd2 := inv_bounds hI2 (by omega)
    have bd3 := inv_bounds hI3 (by omega)
    have bd3' := inv_bounds hI3' (by omega)
    have hV3 := hV2.call hret2_14 bd2.1 (by have := hl2 (Model.baseMul (R .x9) (M.getMem (ip + R .x22))); omega)
      (by omega) (by omega) (keep2_1 _ (le _ (by tn)))
    have hV4 := hV3.call hret3_14 bd3.1 (by have := hl2 (Model.baseMul (R .x9) (M.getMem (ip + R .x22))); omega)
      (by omega) (by omega) (keep3_1 _ (le _ (by tn)))
    have hV5 := hV4.call hret4_14 bd3'.1 (by have := hl2 (Model.baseMul (R .x9) (M.getMem (ip + R .x22))); omega)
      (by omega) (by omega) (keep4_1 _ (le _ (by tn)))
    rw [h9, hinv, push_bits, ← take_succ rs is x _ hjr hji] at hV5
    have hx9 : Model.baseMul (MachineState.getMem M (rp + R .x22)) (R .x9) ^^^
        Model.reduce (Spec.Field.hi128 (Model.spread (R .x9)) ++ Spec.Field.lo128 (Model.spread (R .x9))) =
        (bas rs x ((R .x23).toNat + 1)).toBitVec := by
      rw [Spec.Field.append_hi_lo, hroot, h9, step_bits, bas_succ rs x _ hjr]
    clear hV hV1 hV2 hV3 hV4 hI1 hI2 hI3 hI3' bd2 bd3 bd3'
  -- the exit: `n` elements pushed
  · have hn' : R .x23 + 1#64 = BitVec.ofNat 64 n := by
      have := congrArg BitVec.toNat hc
      rw [h26, BitVec.toNat_add, h22] at this
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp at this ⊢; omega
    refine hfin _ _ ⟨⟨by rv_closeT, by rv_closeT, by rv_closeT, by omega, hn' ▸ hI4⟩, ?_⟩
    have hjn : (R .x23).toNat + 1 = n := by rw [← hj1, hn', BitVec.toNat_ofNat]; omega
    rw [hjn, List.take_of_length_le (by rw [length_at, hnm])] at hV5
    exact hV5.1
  -- back to the head
  · have hb1 : (M.getMem (top + 18446744073709551504#64) + R .x22).toNat < env.heapEnd.toNat := by omega
    have ek : ∀ c : Word, top.toNat - 128 ≤ (top + c).toNat → c ≠ 18446744073709551512#64 →
        m4.getMem (top + c) = M.getMem (top + c) := fun c h1 h2 =>
      (keep4_1 _ (le c h1)).trans ((keep3_1 _ (le c h1)).trans ((keep2_1 _ (le c h1)).trans
        ((rd_push hb1 (by omega) fun he => h2 ((BitVec.add_right_inj top).1 he)).trans (keep1_1 _ (le c h1)))))
    have hk2 : 2 ≤ k := by
      refine Nat.le_of_not_lt fun h => hc (BitVec.eq_of_toNat_eq ?_)
      rw [h26, toNat_add_ofNat (by omega), h22]; omega
    refine ih (k - 1) _ _ (by omega) ⟨⟨by rv_closeT, by rv_closeT, ?_, ?_, by rv_closeT, by rv_closeT, by rv_closeT,
      ?_, ?_, ?_, by omega, hI4, r0, ra, rl, i0, ia, il⟩, ?_, ?_⟩
    all_goals simp only [Tactic.rf]
    · exact (ek _ (by tn) (by decide)).symm
    · exact (ek _ (by tn) (by decide)).symm
    · rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega), h22]; omega
    · exact h26
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [hj1]; exact hx9
    · rw [hj1]; exact hV5

end Rv64mc.Proof.Whir.SubspaceAtW
