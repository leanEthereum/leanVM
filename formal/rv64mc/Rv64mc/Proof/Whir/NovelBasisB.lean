/-
  Rv64mc.Proof.Whir.NovelBasisB

  `verifier::whir::novel_basis(what, count)` never aborts where `count ≤ 2^len(what)` and the heap at entry holds
  its budget (`specB`): `NovelBasisT`'s contract with no stopping set under `PreB`. The basis doubles once per value
  of `what` until it has `count` elements, so it ends with at least `count` (the `assert!`); each pass allocates
  the products' buffer of `n` words and `reserve`s room in it and in the basis, at most `176 n + 149` bytes with the
  basis's capacity at most `8 n`, so the passes take less than `352 count + 149 len(what)` bytes after the first
  block's `15` (`nbBudget`, rounded up).

  The proof is `NovelBasisT`'s, its lemmas about memory reused and its parts restated with the invariant `Ext`
  (the basis's length `2^passes`, below `2 count` once doubled, its capacity at most `8` times its length, `NEXT`
  at most the passes' bytes above the entry's), each callee through its contract with its heap use
  (`HoldsT.within`'s postcondition): `alloc` (`AllocB`), `reserve` (`ReserveB.ReserveSpecBW`, stated), `base_mul`
  and `memcpy` with `NEXT` kept. The paths to `handle_error`, `panic_nounwind_fmt` (`alloc` never returns null)
  and the `assert!`'s `panic_fmt` are closed against them.

  ## Main definitions

  * `nbBudget`, `PreB`, `specB`, `Ext`, `OInvB`, `IInvB`, `AInvB`, `FinInvB`

  ## Main results

  * `preB_lower`, `fin_ok`, `inner`, `app`, `outer`, `total`
-/

import Rv64mc.Proof.Whir.NovelBasisT
import Rv64mc.Proof.Runtime.AllocB
import Rv64mc.Proof.Runtime.ReserveB
import Rv64mc.Proof.Runtime.WinB

namespace Rv64mc.Proof.Whir.NovelBasisB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Whir
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Whir.VecWordT (vecT_stores shl3)
open Rv64mc.Proof.Whir.NovelBasisT
open Rv64mc.Proof.Runtime.AllocB (allocBudget)
open Rv64mc.Proof.Runtime.ReserveB (reserveBudget ReserveSpecBW)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Gen.Verifier.Whir.NovelBasis (Link tmpl)

/-- `novel_basis`'s budget, from `count` (`a3`) and `what`'s length (`a2`). -/
def nbBudget (regs : Reg → Word) (_m : MachineState) : Nat := 400 * (regs .x13).toNat + 160 * (regs .x12).toNat + 16

/-- The precondition with no abort: `PreT`, `count ≤ 2^len(what)`, `Fits`, and `what`, unless empty, allocated
    before the entry or on the stack (`Placed`, for `HoldsT.within`). -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ (regs .x13).toNat ≤ 2 ^ (regs .x12).toNat ∧ Fits env nbBudget regs m ∧
    ((regs .x12).toNat = 0 ∨ Placed env m (regs .x11) (8 * (regs .x12).toNat))

/-- `PreB` at the heap end `hE ≥ NEXT + nbBudget`: the slot `Owned` (below `NEXT` or above the stack pointer),
    `what` `Placed`. -/
theorem preB_lower {env : Env} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m) (hle : (env.next m).toNat + nbBudget regs m = hE.toNat) :
    PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨hw, ha, ho, hk⟩, hp, hf, hpl⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  refine ⟨⟨Runtime.WinB.InWin.lower hw ?_ hn hge, ha, ho, ?_⟩, hp, ?_, hpl⟩
  · rcases ho.1 with h1 | h1
    · exact .inl h1
    · rw [ht] at h1
      exact .inr (show env.stackLimit.toNat ≤ (regs .x10).toNat by omega)
  · rcases hk with h0 | ⟨hw', ha'⟩
    · exact .inl h0
    rcases hpl with h0 | hp'
    · exact .inl h0
    · exact .inr ⟨Runtime.WinB.InWin.lower hw' hp' hn hge, ha'⟩
  · unfold Fits
    rw [Env.lowerHeap_heapEnd hhE]
    exact Nat.le_of_eq hle

/-- **`novel_basis` with no abort.** -/
def specB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostT env) (SretOut Layouts.Vec.byteSize)

/-- The passes' invariant at `k` values of `what` left: the basis's length `2^(len(what) - k)`, `1` or below
    `2 count`, its capacity at most `8` times it, `NEXT` at most `15 + 176 (len - 1) + 149 passes` above the
    entry's. -/
def Ext (env : Env) (top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (M : MachineState) : Prop :=
  (M.getMem (top + 18446744073709551496#64)).toNat = 2 ^ ((regs .x12).toNat - k) ∧
    ((M.getMem (top + 18446744073709551496#64)).toNat = 1 ∨
      (M.getMem (top + 18446744073709551496#64)).toNat < 2 * (regs .x13).toNat) ∧
    (M.getMem (top + 18446744073709551480#64)).toNat ≤ 8 * (M.getMem (top + 18446744073709551496#64)).toNat ∧
    (env.next M).toNat ≤ (env.next m).toNat + 15 + 176 * ((M.getMem (top + 18446744073709551496#64)).toNat - 1) +
      149 * ((regs .x12).toNat - k)

/-- The outer loop's head: `OInv` and `Ext`. -/
def OInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  OInv env ret top regs m k R M ∧ Ext env top regs m k M

/-- Within a pass of a basis of `n < count` elements, capacity `c`, `NEXT` at most `X`: the header's two words and
    the bound. -/
def Pass (env : Env) (top : Word) (n c X : Nat) (M : MachineState) : Prop :=
  (M.getMem (top + 18446744073709551496#64)).toNat = n ∧ (M.getMem (top + 18446744073709551480#64)).toNat = c ∧
    (env.next M).toNat ≤ X

/-- After the products: `AInv` and `Pass`. -/
def AInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k n c X : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  AInv env ret top regs m k R M ∧ Pass env top n c X M

/-- The products' loop head: `IInv` and `Pass`. -/
def IInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k n c X j : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  IInv env ret top regs m k j R M ∧ Pass env top n c X M

/-- The exit: `FinInv`, and the basis at least `count` long. -/
def FinInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  FinInv env ret top regs m R M ∧ (regs .x13).toNat ≤ (M.getMem (top + 18446744073709551496#64)).toNat

set_option rv_sym.heap true in
/-- **The exit**: the `assert!` holds, the basis's header copied into the slot, the return. -/
theorem fin_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needQ : Nat} (hnQ : 144 + needQ ≤ need) (hpf : Aborts env p L.panicFmt.idx needQ)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', False → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' m', HoldsT.post env (PostT env) (SretOut Layouts.Vec.byteSize) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) (hwS : InWin env (regs .x10) 24) (haS : (regs .x10).toNat % 8 = 0)
    (hoS : env.Owned m top (regs .x10) 24) :
    ∀ R M, FinInvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 162, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hinv
  obtain ⟨⟨-, -, -, -, -, -, ⟨hF, -, -, -⟩, hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩, hcnt⟩ := id hinv
  have hlS := hwS.lt
  rv_introT hinv
  rv_symT hp with [hL, (by omega : env.stackLimit.toNat + 144 ≤ top.toNat)] using [hpf]
  · have o : ∀ k : Nat, k < 24 → SretOut Layouts.Vec.byteSize regs m (regs .x10 + BitVec.ofNat 64 k) := fun k hk =>
      ⟨by rw [toNat_add_ofNat (by omega)]; omega,
        by rw [toNat_add_ofNat (by omega)]; simp only [Layouts.Vec.byteSize]; omega⟩
    exact Tactic.frame_out (Tactic.frame_out (Tactic.frame_out hF (by simpa using o 0 (by omega))
      (hwS.ne_next (Nat.le_refl _) (by omega))) (o 8 (by omega)) (hwS.ne_next_add (o := 8) (by omega)))
      (o 16 (by omega)) (hwS.ne_next_add (o := 16) (by omega))
  all_goals
    have hB : BufT env M (M.getMem (top + 18446744073709551480#64)) (M.getMem (top + 18446744073709551488#64)) 8 :=
      .inr ⟨hb5, by unfold Env.Live; omega, hb7⟩
    have hl : (regs .x13).toNat ≤ (M.getMem (top + 18446744073709551480#64)).toNat := by
      have := BitVec.le_def.1 hc; omega
  · exact (vecT_stores hwS haS hB hb3 hl).1.2.1.2.2.1
  · exact (vecT_stores hwS haS hB hb3 hl).1.2.1.2.2.2
  · exact .inr hb4

set_option rv_sym.heap true in
/-- **The products' loop** of a pass, `NEXT` kept (`base_mul`'s heap use, `0`): `NovelBasisT.inner` with `Pass`. -/
theorem inner (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needB : Nat} (hnB : 144 + needB ≤ need)
    (hbm : HoldsT env p L.baseMul.idx needB (fun _ _ => True)
      (fun regs m r' m' => Spec.Field.BaseMul.Post regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    {k n c X : Nat}
    (happ : ∀ R M, AInvB env ret top regs m k n c X R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 134, ret, top⟩ :: rest, R, M⟩) :
    ∀ j R M, IInvB env ret top regs m k n c X j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 118, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (IInvB env ret top regs m k n c X) fun j R M hI ih => ?_
  have hlay := env.layout
  obtain ⟨⟨⟨hBase, h21, hT⟩, hj1, hjn, h25, h23, h19⟩, hPn, hPc, hPx⟩ := id hI
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hM, hB⟩ := id hBase
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ := id hB
  obtain ⟨ht1, ht2, ht3⟩ := id hT
  have hnM := hM.1.2.1
  have hlim : env.stackLimit.toNat + 144 ≤ top.toNat := by omega
  rv_introT hI
  obtain ⟨-, -, -, h18, h24, hk1, hkw, hw, hwa, -, -, -, -⟩ := id hBase
  rv_symT hp stop [118, 134] with [hL, hlim] using [hbm]
  all_goals
    obtain ⟨hM1, hB1, hT1, g496, g488⟩ := prod_step (a := R .x19)
      (v := Model.baseMul (M.getMem (R .x25)) (R .x20)) hlim hM hB hT hret1_14 keep1_1 hret1_18 hret1_15
      (by omega) (by omega)
    have g480 : (m1.setMem (R .x19) (Model.baseMul (M.getMem (R .x25)) (R .x20))).getMem
        (top + 18446744073709551480#64) = M.getMem (top + 18446744073709551480#64) := by
      have e : (top + 18446744073709551480#64).toNat = top.toNat - 136 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
      exact keep1_1 _ (Tactic.le_of_toNat (by rw [e, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
    have gnx : (env.next (m1.setMem (R .x19) (Model.baseMul (M.getMem (R .x25)) (R .x20)))).toNat ≤ X := by
      rw [Tactic.next_setMem (Tactic.ne_of_toNat (by have := hret1_14.2.1; omega))]
      have := hret1_17; omega
  -- back to the head
  · have hj2 : 2 ≤ j := by
      refine Nat.le_of_not_lt fun h => hc (BitVec.eq_of_toNat_eq ?_)
      rw [toNat_add_ofNat (by omega)]; omega
    refine ih (j - 1) _ _ (by omega) ⟨⟨⟨⟨rfl, rfl, rfl, h18, h24, hk1, hkw, hw, hwa, rfl, rfl, hM1, hB1⟩, ?_, hT1⟩,
      by omega, by rw [g496]; omega, ?_, ?_, ?_⟩, by rw [g496]; exact hPn, by rw [g480]; exact hPc, gnx⟩
    all_goals simp only [Tactic.rf]
    · exact g496.symm
    · rw [g496, g488, toNat_add_ofNat (by omega)]; omega
    · rw [g496, g488]; exact h23
    · rw [g496, toNat_add_ofNat (by omega)]; omega
  -- the last product: on to `app`
  · exact happ _ _ ⟨⟨⟨rfl, rfl, rfl, h18, h24, hk1, hkw, hw, hwa, rfl, rfl, hM1, hB1⟩, g496.symm, hT1⟩,
      by rw [g496]; exact hPn, by rw [g480]; exact hPc, gnx⟩

set_option hygiene false in
/-- A length of at least `1` that a branch says is `0`. -/
local macro "zlen" h:ident : tactic =>
  `(tactic| (have h0 := congrArg BitVec.toNat $h; rw [BitVec.toNat_ofNat] at h0; omega))

/-- The basis's `reserve` fits: the pass's bytes so far and its `reserve`'s budget, within `nbBudget`. -/
theorem lin_reserve {a X nm c n w k cnt hE : Nat} (ha : a ≤ X)
    (hX : X ≤ nm + 15 + 176 * (n - 1) + 149 * (w - k) + 32 * n + 78) (hc : c ≤ 8 * n) (hn : n < cnt)
    (hk1 : 1 ≤ k) (hkw : k ≤ w) (hf : nm + (400 * cnt + 160 * w + 16) ≤ hE) :
    a + ((2 * c + n + n + 8) * 8 + 7) ≤ hE := by
  omega

/-- `NEXT` after a pass: its bytes so far, the basis's `reserve`, `memcpy` keeping `NEXT`. -/
theorem lin_next {a b X nm c n w k : Nat} (h2 : a ≤ b + 0) (h1 : b ≤ X + ((2 * c + n + n + 8) * 8 + 7))
    {Y : Nat} (hY : X ≤ Y) (hX : Y ≤ nm + 15 + 176 * (n - 1) + 149 * (w - k) + 32 * n + 78) (hc : c ≤ 8 * n)
    (hn : 1 ≤ n) : a ≤ nm + 15 + 176 * (2 * n - 1) + 149 * (w - k + 1) := by
  omega

/-- The products' buffer fits: the passes' bytes so far and its block, within `nbBudget`. -/
theorem lin_alloc {a nm n w k cnt hE : Nat} (ha : a ≤ nm + 15 + 176 * (n - 1) + 149 * (w - k)) (hn : n < cnt)
    (hk1 : 1 ≤ k) (hkw : k ≤ w) (hf : nm + (400 * cnt + 160 * w + 16) ≤ hE) : a + (8 * n + 7) ≤ hE := by
  omega

/-- The products' `reserve` fits, after its block. -/
theorem lin_tmp {a b nm n w k cnt hE : Nat} (ha : a ≤ b + (8 * n + 7))
    (hb : b ≤ nm + 15 + 176 * (n - 1) + 149 * (w - k)) (hn : n < cnt) (hk1 : 1 ≤ k) (hkw : k ≤ w)
    (hf : nm + (400 * cnt + 160 * w + 16) ≤ hE) : a + ((2 * n + 0 + n + 8) * 8 + 7) ≤ hE := by
  omega

/-- `NEXT` after the products' block and its `reserve`. -/
theorem lin_X {a b c nm n w k : Nat} (h3 : a ≤ b + ((2 * n + 0 + n + 8) * 8 + 7)) (h2 : b ≤ c + (8 * n + 7))
    (hc : c ≤ nm + 15 + 176 * (n - 1) + 149 * (w - k)) :
    a ≤ nm + 15 + 176 * (n - 1) + 149 * (w - k) + 32 * n + 78 := by
  omega

theorem pow_step {w k : Nat} (h1 : 1 ≤ k) (h2 : k ≤ w) : 2 * 2 ^ (w - k) = 2 ^ (w - (k - 1)) := by
  rw [show w - (k - 1) = w - k + 1 by omega, Nat.pow_succ, Nat.mul_comm]

set_option rv_sym.heap true in
/-- **The products appended**, a pass of `n < count` elements of capacity `c ≤ 8 n`: the basis `reserve`d under
    `Fits`, `memcpy`, the length `2 n`; then the outer loop's head with `Ext`, or the exit with `2 n = 2^len(what)`,
    at least `count`. -/
theorem app (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needR needM : Nat} (hnR : 144 + needR ≤ need) (hnM : 144 + needM ≤ need)
    (hres : ReserveSpecBW env 8 8 p L.reserve.idx needR)
    (hcp : HoldsT env p L.memcpy.idx needM (CopyPreT false env)
      (fun regs m r' m' => CopyPostT env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) CopyOut)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hfit : Fits env nbBudget regs m) (hpow : (regs .x13).toNat ≤ 2 ^ (regs .x12).toNat) {k n c X : Nat}
    (hn2 : n = 2 ^ ((regs .x12).toNat - k)) (hnc : n < (regs .x13).toNat) (hcn : c ≤ 8 * n)
    (hX : X ≤ (env.next m).toNat + 15 + 176 * (n - 1) + 149 * ((regs .x12).toNat - k) + 32 * n + 78)
    (hfin : ∀ R M, FinInvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 162, ret, top⟩ :: rest, R, M⟩)
    (hloop : ∀ R M, 2 ≤ k → OInvB env ret top regs m (k - 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 68, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, AInvB env ret top regs m k n c X R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 134, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hlay := env.layout
  obtain ⟨⟨hBase, h21, hT⟩, hPn, hPc, hPx⟩ := id hI
  obtain ⟨-, -, -, h18, h24, hk1, hkw, hw, hwa, -, -, hM, hB⟩ := id hBase
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ := id hB
  obtain ⟨ht1, ht2, ht3⟩ := id hT
  have hnM := hM.1.2.1
  have hlim : env.stackLimit.toNat + 144 ≤ top.toNat := by omega
  rv_introT hI
  have hwl := hw.lt
  have hhe := hW.heapEnd_le
  unfold Fits nbBudget at hfit
  obtain ⟨-, -, -, -, -, bc, bp, bC, -, bL⟩ := hdr_eq top M
  rv_symT hp stop [68, 162] through [60] with [hL, hlim] using [hres, hcp]
  -- `reserve`'s precondition
  · rw [bc, bp]; exact .inr (by unfold Env.Live; omega)
  · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; rw [bc]; exact hb3
  · rw [bc, bp]; exact .inr ⟨hb5, by unfold Env.Live; omega, hb7⟩
  · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; rw [bc]; exact hb3
  · unfold Fits reserveBudget
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    rw [bC, bL, hPn, hPc]
    exact lin_reserve hPx hX hcn hnc hk1 hkw hfit
  -- no products: never, the basis has an element
  · exfalso; zlen hc_1
  · exfalso; zlen hc_1
  all_goals
    obtain ⟨hM1, g496, gc1, gc2, gp1, gp2, gp3, gp4, gdis, gq⟩ := after_basis hlim hM hB hT hret1_14
      (fun a ha => by
        simp only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, bc, bp] at ha
        exact ha) keep1_1 hret1_27 hret1_15 hret1_16 hret1_17 hret1_18 hret1_22 hret1_23
    have hs3 : (M.getMem (top + 18446744073709551496#64) <<< 3).toNat =
        8 * (M.getMem (top + 18446744073709551496#64)).toNat := shl3 (by omega)
    have hd : (m1.getMem (top + 18446744073709551488#64) + m1.getMem (top + 18446744073709551496#64) <<< 3).toNat =
        (m1.getMem (top + 18446744073709551488#64)).toNat + 8 * (M.getMem (top + 18446744073709551496#64)).toNat := by
      rw [g496, BitVec.toNat_add, hs3]; omega
    have hn1 := hM1.1.2.1
  -- `memcpy`'s precondition
  · rw [hd, hs3]; omega
  · rw [hs3]; omega
  · intro _ b h1 h2
    unfold InRange at h1 h2
    rw [hd, hs3] at h1
    rw [hs3] at h2
    omega
  · rw [hs3, hd]
    refine .inr ⟨.inl ⟨by omega, by omega⟩, .inl (by omega), ?_, .inl (by omega)⟩
    rw [inWindow_iff]; exact .inl ⟨by omega, by omega⟩
  all_goals
    have hcopy := copy_ok (n := (M.getMem (top + 18446744073709551496#64)).toNat)
      (v := m1.getMem (top + 18446744073709551496#64) + M.getMem (top + 18446744073709551496#64)) hlim hM1 hb1 gc1
      gc2 gp1 gp2 gp3 gp4 hret2_14 (fun a ha => by
        simp only [CopyOut, DwordsOf, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at ha
        rw [toNat_alignToDword, hd, hs3] at ha
        omega) keep2_1 hret2_20 hret2_15 (by rw [g496, BitVec.toNat_add]; omega)
    have e480 : (top + 18446744073709551480#64).toNat = top.toNat - 136 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have e496 : (top + 18446744073709551496#64).toNat = top.toNat - 120 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have fcap : (m2.setMem (top + 18446744073709551496#64) (m1.getMem (top + 18446744073709551496#64) +
        M.getMem (top + 18446744073709551496#64))).getMem (top + 18446744073709551480#64) =
        m1.getMem (top + 18446744073709551480#64) := by
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
      refine keep2_1 _ (Tactic.le_of_toNat (by rw [e480, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)) fun ha => ?_
      simp only [CopyOut, DwordsOf, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at ha
      rw [toNat_alignToDword, hd, hs3, e480] at ha
      omega
    have flen : (m2.setMem (top + 18446744073709551496#64) (m1.getMem (top + 18446744073709551496#64) +
        M.getMem (top + 18446744073709551496#64))).getMem (top + 18446744073709551496#64) =
        m1.getMem (top + 18446744073709551496#64) + M.getMem (top + 18446744073709551496#64) :=
      MachineState.getMem_setMem_eq
    have flen' : (m1.getMem (top + 18446744073709551496#64) + M.getMem (top + 18446744073709551496#64)).toNat =
        2 * n := by rw [g496, BitVec.toNat_add]; omega
    have fnx : env.next (m2.setMem (top + 18446744073709551496#64) (m1.getMem (top + 18446744073709551496#64) +
        M.getMem (top + 18446744073709551496#64))) = env.next m2 :=
      Tactic.next_setMem (Tactic.ne_of_toNat (by omega))
    obtain ⟨-, -, -, -, -, -, -, bC1, -, bL1⟩ := hdr_eq top m1
    have hcb := hret1_25
    have hwb := hret1_26
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, reserveBudget] at hcb hwb
    rw [bC1, bC, bL] at hcb
    rw [bC, bL] at hwb
    have hps := pow_step hk1 hkw
  -- the last value: the exit, `2 n = 2^len(what)`
  · refine hfin _ _ ⟨⟨rfl, rfl, rfl, MachineState.getMem_setMem_eq.symm, rfl, rfl, hcopy.1, hcopy.2⟩, ?_⟩
    rw [flen, flen']
    have hk0 : k = 1 := by
      have := congrArg BitVec.toNat hc
      rw [toNat_add_ofNat (by omega)] at this
      omega
    subst hk0
    rw [hn2, hps]
    simpa using hpow
  -- the outer loop's head
  · have hk2 : 2 ≤ k := by
      refine Nat.le_of_not_lt fun h => hc (BitVec.eq_of_toNat_eq ?_)
      rw [toNat_add_ofNat (by omega)]; omega
    refine hloop _ _ hk2 ⟨⟨⟨rfl, rfl, rfl, ?_, h24, by omega, by omega, hw, hwa, rfl, rfl, hcopy.1, hcopy.2⟩,
      MachineState.getMem_setMem_eq.symm⟩, ?_, .inr ?_, ?_, ?_⟩
    · simp only [Tactic.rf]
      rw [toNat_add_ofNat (by omega)]; omega
    · rw [flen, flen', hn2, hps]
    · rw [flen, flen']; omega
    · rw [fcap, flen, flen']; omega
    · have e : (regs .x12).toNat - (k - 1) = (regs .x12).toNat - k + 1 := by clear * - hk1 hkw; omega
      rw [fnx, flen, flen', e]
      rw [hPn, hPc] at hwb
      exact lin_next hret2_19 hwb hPx hX hcn (hPn ▸ hb1)

set_option rv_sym.heap true in
/-- **The outer loop**, from its head with `Ext`: the exit when the basis is long enough, else the products' buffer
    allocated and `reserve`d under `Fits`, then the products' loop with `Pass`. -/
theorem outer (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needR needA needH : Nat} (hnR : 144 + needR ≤ need) (hnA : 144 + needA ≤ need)
    (hnH : 144 + needH ≤ need) (hres : ReserveSpecBW env 8 8 p L.reserve.idx needR)
    (hac : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hhe : Aborts env p L.handleError.idx needH)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', False → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hfit : Fits env nbBudget regs m)
    (hfin : ∀ R M, FinInvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 162, ret, top⟩ :: rest, R, M⟩)
    (hin : ∀ k n c X, n = 2 ^ ((regs .x12).toNat - k) → n < (regs .x13).toNat → c ≤ 8 * n →
      X ≤ (env.next m).toNat + 15 + 176 * (n - 1) + 149 * ((regs .x12).toNat - k) + 32 * n + 78 →
      (∀ R M, 2 ≤ k → OInvB env ret top regs m (k - 1) R M →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 68, ret, top⟩ :: rest, R, M⟩) →
      ∀ j R M, IInvB env ret top regs m k n c X j R M →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 118, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, OInvB env ret top regs m k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 68, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (OInvB env ret top regs m) fun k R M hI ih => ?_
  have hlay := env.layout
  obtain ⟨⟨⟨-, -, -, h18, h24, hk1, hkw, hw, hwa, -, -, hM, hB⟩, -⟩, hE1, hE2, hE3, hE4⟩ := id hI
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ := id hB
  have hwl := hw.lt
  have hnM := hM.1.2.1
  have hhe' := hW.heapEnd_le
  have hlim : env.stackLimit.toNat + 144 ≤ top.toNat := by omega
  unfold Fits nbBudget at hfit
  rv_introT hI
  rv_symT hp stop [118, 134, 162] with [hL, (by omega : env.stackLimit.toNat + 144 ≤ top.toNat)]
    using [hac, hhe, hres]
  -- the basis long enough: the exit
  · exact hfin _ _ ⟨⟨by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, hM, hB⟩,
      by have := BitVec.le_def.1 hc; omega⟩
  -- the basis empty: never
  · exfalso; zlen hc
  · exfalso; zlen hc
  · exfalso; zlen hc
  · exfalso; zlen hc_2
  · rw [shl3 (by omega)]; omega
  all_goals have hlt := BitVec.lt_def.1 hc_1
  -- `alloc`'s `Fits`
  · unfold Fits allocBudget
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    rw [shl3 (by omega)]
    exact lin_alloc hE4 hlt hk1 hkw hfit
  all_goals
    have hq : (r2 .x10).toNat + 8 * (M.getMem (top + 18446744073709551496#64)).toNat = (env.next m2).toNat := by
      have := hret2_18; rw [shl3 (by omega)] at this; exact this
    have hn2 := hret2_14.1
    have hge := hW.next_ge
    have hnm := hM.1.1
    obtain ⟨tc, tp, tnx⟩ := tmp_reads (top := top) (c := M.getMem (top + 18446744073709551496#64)) (q := r2 .x10)
      (X := m2) hlim
  all_goals try simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
  · rw [tc, tp]; exact .inr (by unfold Env.Live; rw [tnx]; omega)
  · rw [tc]; omega
  · rw [tc, tp]; exact .inr ⟨by omega, by unfold Env.Live; rw [tnx]; omega, hret2_17⟩
  · rw [tc]; omega
  -- the products' `reserve`: `Fits`
  · unfold reserveBudget
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    have hab := hret2_19
    simp only [allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hab
    rw [shl3 (by omega)] at hab
    obtain ⟨c504, -, l504, -⟩ := (hdr_eq top (((m2.setMem (top + 18446744073709551504#64)
      (M.getMem (top + 18446744073709551496#64))).setMem (top + 18446744073709551512#64) (r2 .x10)).setMem
        (top + 18446744073709551520#64) 0#64)).2.2
    rw [(hdr_eq top m2).1] at tc
    rw [c504, l504, tc, MachineState.getMem_setMem_eq, show (0#64 : Word).toNat = 0 from rfl]
    exact lin_tmp hab hE4 hlt hk1 hkw hfit
  · exfalso; zlen hc
  · obtain ⟨hM3, hB3, g496, g488, g512, g520, hT3⟩ := after_tmp (q := r2 .x10) hlim hM hB hret2_14 keep2_1
      hret2_20 hret2_15 hret2_16 hret2_17 hq hret3_14 (fun a ha => by
        simp only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, (hdr_eq top m3).1,
          (hdr_eq top m3).2.1] at ha
        exact ha) keep3_1 hret3_27 hret3_15 hret3_16 hret3_17
    have e480 : (top + 18446744073709551480#64).toNat = top.toNat - 136 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hlay := env.layout
    have t480 : ∀ c : Word, ∀ q, c.toNat + q = 2 ^ 64 → 96 ≤ q → q ≤ 112 →
        (top + 18446744073709551480#64) ≠ top + c := fun c q hc hq1 hq2 h => by
      have := congrArg BitVec.toNat h
      rw [e480, BitVec.toNat_add] at this
      omega
    have nout : ¬ GrowOut (updReg (Tactic.rf (r2 .x0) L.s2.hi (top + 18446744073709551472#64) (r2 .x3) (r2 .x4)
        (r2 .x5) (r2 .x6) (r2 .x7) (regs .x13) (regs .x10) (top + 18446744073709551504#64)
        (M.getMem (top + 18446744073709551496#64)) (r2 .x12) (r2 .x13) (r2 .x14) (r2 .x15) (r2 .x16) (r2 .x17)
        (R .x18) (M.getMem (top + 18446744073709551496#64)) (M.getMem (R .x18)) (R .x21) (R .x22)
        (M.getMem (top + 18446744073709551496#64) <<< 3) (R .x24) (M.getMem (top + 18446744073709551488#64))
        (regs .x26) (regs .x27) (r2 .x28) (r2 .x29) (r2 .x30) (r2 .x31)) .x1 (L.base + 208#64)) M
        (top + 18446744073709551480#64) := by
      simp only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, (hdr_eq top m3).1,
        (hdr_eq top m3).2.1]
      exact fun h => h.elim (t480 _ 112 rfl (by omega) (by omega)) (t480 _ 104 rfl (by omega) (by omega))
    have g480 : m3.getMem (top + 18446744073709551480#64) = M.getMem (top + 18446744073709551480#64) := by
      rw [keep3_1 _ (Tactic.le_of_toNat (by rw [e480, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)) nout,
        MachineState.getMem_setMem_ne (t480 _ 96 rfl (by omega) (by omega)),
        MachineState.getMem_setMem_ne (t480 _ 104 rfl (by omega) (by omega)),
        MachineState.getMem_setMem_ne (t480 _ 112 rfl (by omega) (by omega))]
      exact keep2_1 _ (Tactic.le_of_toNat (by rw [e480, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
    have hX : (env.next m3).toNat ≤ (env.next m).toNat + 15 + 176 * ((M.getMem (top + 18446744073709551496#64)).toNat
        - 1) + 149 * ((regs .x12).toNat - k) + 32 * (M.getMem (top + 18446744073709551496#64)).toNat + 78 := by
      have hab := hret2_19
      simp only [allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hab
      rw [shl3 (by omega)] at hab
      have hrb := hret3_26
      simp only [reserveBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hrb
      obtain ⟨c504, -, l504, -⟩ := (hdr_eq top (((m2.setMem (top + 18446744073709551504#64)
        (M.getMem (top + 18446744073709551496#64))).setMem (top + 18446744073709551512#64) (r2 .x10)).setMem
          (top + 18446744073709551520#64) 0#64)).2.2
      rw [(hdr_eq top m2).1] at tc
      rw [c504, l504, tc, MachineState.getMem_setMem_eq, show (0#64 : Word).toNat = 0 from rfl] at hrb
      exact lin_X hrb hab hE4
    refine hin k _ _ _ hE1 hlt hE3 hX (fun R' M' h2 h' => ih (k - 1) R' M' (by omega) h')
      (m3.getMem (top + 18446744073709551496#64)).toNat _ _ ⟨⟨⟨⟨rfl, rfl, rfl, h18, h24, hk1, hkw, hw, hwa, rfl, rfl,
        hM3, hB3⟩, ?_, ?_⟩, by rw [g496]; exact hB.1, Nat.le_refl _, ?_, ?_, ?_⟩, by rw [g496], by rw [g480],
        Nat.le_refl _⟩
    all_goals simp only [Tactic.rf]
    · rw [g520, g496, BitVec.add_zero]
    · rw [g512]; exact hT3
    · rw [g488]
    · rw [g488, g496, BitVec.toNat_add, shl3 (by omega)]; omega
    · rw [g520, g512]; simp

set_option rv_sym.heap true in
/-- **`novel_basis` never aborts** where `count ≤ 2^len(what)` and the heap holds `nbBudget`: the basis `[1]`
    allocated under `Fits`, then the outer loop with `Ext` or the exit. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needR needA needH needB needM needP needQ : Nat} (hnR : 144 + needR ≤ need) (hnA : 144 + needA ≤ need)
    (hnH : 144 + needH ≤ need) (hnB : 144 + needB ≤ need) (hnM : 144 + needM ≤ need) (hnP : 144 + needP ≤ need)
    (hnQ : 144 + needQ ≤ need)
    (hres : ReserveSpecBW env 8 8 p L.reserve.idx needR)
    (hac : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hhe : Aborts env p L.handleError.idx needH)
    (hbm : HoldsT env p L.baseMul.idx needB (fun _ _ => True)
      (fun regs m r' m' => Spec.Field.BaseMul.Post regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0))
    (hcp : HoldsT env p L.memcpy.idx needM (CopyPreT false env)
      (fun regs m r' m' => CopyPostT env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) CopyOut)
    (hpn : Aborts env p L.panicNounwindFmt.idx needP) (hpf : Aborts env p L.panicFmt.idx needQ) :
    specB env p i need := by
  rv_autoT hp stop [2] with [hL, (by omega : env.stackLimit.toNat + 144 ≤ top.toNat)]
  have hfin := fin_ok env p i L hp hL hnQ hpf hstop hk hpre_3 hpre_14 hpre_15 hpre_6 hpre_7
    (hpre_2 ▸ ⟨hpre_8, hpre_9⟩)
  have hout := outer env p i L hp hL hnR hnA hnH hres hac hhe hstop hpre_3 hpre_14 hpre_15 hpre_12 hfin
    fun k n c X hn2 hnc hcn hX hl => inner env p i L hp hL hnB hbm hpre_3 hpre_14 hpre_15
      (app env p i L hp hL hnR hnM hres hcp hpre_3 hpre_14 hpre_15 hpre_12 hpre_11 hn2 hnc hcn hX hfin hl)
  rv_symT hp stop [68, 162] with [hL, (by omega : env.stackLimit.toNat + 144 ≤ top.toNat)] using [hac, hpn]
  · -- `alloc`'s `Fits`: the first block
    have := hpre_12
    unfold nbBudget at this
    simp only [allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
      show (8#64 : Word).toNat = 8 from rfl]
    omega
  all_goals
    have hlay := env.layout
    have hn1 := hret1_14.2.1
    have hn0 := hret1_14.1
    have hab := hret1_19
    simp only [allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
      show (8#64 : Word).toNat = 8 from rfl] at hab
  all_goals
    have hB := entry_bv (by omega) hret1_16 (by have := hpre_15.next_ge; omega) hret1_17 hret1_18 hn1
  · refine hfin _ _ ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩, hB⟩,
      Nat.le_trans (by rw [hc] at hpre_11; simpa using hpre_11) hB.1⟩
    all_goals rv_closeT
  · have hw0 : (regs .x12).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq (by simpa using h))
    obtain ⟨hw, ha⟩ := hpre_10.resolve_left hw0
    have hwl := hw.lt
    refine hout (regs .x12).toNat _ _ ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_⟩⟩, hB⟩, ?_⟩, ?_, ?_, ?_, ?_⟩
    all_goals rv_closeT
    · rw [BitVec.toNat_add, shl3 (by omega)]; omega
    · rw [Nat.sub_self]; rfl

end Rv64mc.Proof.Whir.NovelBasisB

/-- info: 'Rv64mc.Proof.Whir.NovelBasisB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.NovelBasisB.total
