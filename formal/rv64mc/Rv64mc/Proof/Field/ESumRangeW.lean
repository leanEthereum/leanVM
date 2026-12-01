/-
  Rv64mc.Proof.Field.ESumRangeW

  `E::sum` over `(lo..hi).map(|c| E::sum(RMFE_PROJECT's filter at c) * product[c])` (`verify_layer`'s projected
  term, index 32, called with `lo = 0`, `hi = PRODUCT_BITS = 47`) computes its sum: a total contract with the sum in
  its postcondition (`SumFnT`), from which the windowed partial contract follows (`specW`). Beside `ESumRangeT`'s
  safety precondition it asks the range's ends `lo ≤ hi ≤ 64`, the claim's `mu` to be `mu` and `product` to be
  `prod` (`EListAt`, their length words, each owned by the caller so that the calls keep them). The sum is `fsum` of
  `E::mul` of the inner sum (`ESumProjectW.psum c mu 0 16`) and `product[c]`; an index past `product` panics. The
  loop is `ESumRangeT.loop_ok`'s, its invariant carrying the sum so far in `s3`, `s2`; the inner sum through
  `ESumProjectW`'s functional contract, `E::mul` through its total contract, whose postcondition is the product.

  ## Main definitions

  * `rsum`, `PreF`, `PostF`, `SumFnT`, `specW`

  ## Main results

  * `loop_ok`, `entry_ok`, `total`, `ofT`
-/

import Rv64mc.Proof.Field.ESumRangeT
import Rv64mc.Proof.Field.ESumProjectW
import Rv64mc.Proof.Field.ESumNovelW

namespace Rv64mc.Proof.Field.ESumRangeW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Field.ESumWinT (TabW succ_shl8)
open Rv64mc.Proof.Field.ESumFilterW
open Rv64mc.Proof.Field.ESumFormT (kept)
open Rv64mc.Proof.Field.ESumNovelW (owned_keeps)
open Rv64mc.Proof.Field.ESumRangeT (SumPreT Mem slots call_back iter_ok rd5 rd5_ref succ_shl24)
open Rv64mc.Gen.Verifier.Field.E.SumMapRangeUsizeVerifyLayerClosure0 (Link tmpl)

/-- The sum over `[lo, z)`: each index's inner sum times its `product` element. -/
abbrev rsum (mu prod : List Model.Limbs) (lo z : Nat) : Model.Limbs :=
  fsum (fun _ => true) (fun c => Model.eMul (ESumProjectW.psum c mu 0 16) (prod.getD c Model.eZero)) lo z

/-- The functional precondition: `ESumRangeT`'s, the range `[lo, hi)`, the claim's `mu` and `product`, each owned
    by the caller. -/
def PreF (env : Env) (mu prod : List Model.Limbs) (lo hi : Nat) (regs : Reg → Word) (m : MachineState) : Prop :=
  SumPreT env regs m ∧ m.getMem (regs .x10 + 16#64) = BitVec.ofNat 64 lo ∧
    m.getMem (regs .x10 + 24#64) = BitVec.ofNat 64 hi ∧ lo ≤ hi ∧ hi ≤ 64 ∧
    EListAt m (m.getMem (m.getMem (regs .x10) + 8#64)) mu ∧
    m.getMem (m.getMem (regs .x10) + 16#64) = BitVec.ofNat 64 mu.length ∧
    env.Owned m (regs .x2) (m.getMem (m.getMem (regs .x10) + 8#64)) (16 * mu.length) ∧
    EListAt m (m.getMem (m.getMem (regs .x10 + 8#64) + 8#64)) prod ∧
    m.getMem (m.getMem (regs .x10 + 8#64) + 16#64) = BitVec.ofNat 64 prod.length ∧
    env.Owned m (regs .x2) (m.getMem (m.getMem (regs .x10 + 8#64) + 8#64)) (16 * prod.length)

/-- The sum's limbs in `a0`, `a1`. -/
def PostF (mu prod : List Model.Limbs) (lo hi : Nat) (_regs : Reg → Word) (_m : MachineState) (r' : Reg → Word)
    (_m' : MachineState) : Prop :=
  r' .x10 = (rsum mu prod lo hi).1 ∧ r' .x11 = (rsum mu prod lo hi).2

/-- **The functional total contract.** -/
def SumFnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ mu prod lo hi, HoldsT env p i need (PreF env mu prod lo hi) (PostF mu prod lo hi) (Stop := AbortStop)

/-- **The windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ mu prod lo hi, HoldsW env p i need (PreF env mu prod lo hi) (PostF mu prod lo hi) (fun _ _ _ => False)

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SumFnT env p i need) : specW env p i need :=
  fun mu prod lo hi => (h mu prod lo hi).holds_abort_code

/-- What the loop knows of the data at its head: `mu` and `product` owned by the caller at the entry. -/
structure Data (env : Env) (top : Word) (m : MachineState) (mu prod : List Model.Limbs) (qm qp : Word) : Prop where
  hmu : EListAt m qm mu
  hmuo : env.Owned m top qm (16 * mu.length)
  hprod : EListAt m qp prod
  hprodo : env.Owned m top qp (16 * prod.length)

/-- **The data, read in any memory the loop reaches.** -/
theorem Data.keep {env : Env} {top ret : Word} {regs : Reg → Word} {m M : MachineState} {mu prod : List Model.Limbs}
    {qm qp : Word} (hd : Data env top m mu prod qm qp) (hM : Mem env ret top regs m M)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hlim : env.stackLimit.toNat ≤ top.toNat) :
    EListAt M qm mu ∧ EListAt M qp prod :=
  ⟨hd.hmu.keep (owned_keeps hM.1 hnx hlim hd.hmuo), hd.hprod.keep (owned_keeps hM.1 hnx hlim hd.hprodo)⟩

/-- The five stores of the inner sum's iterator. -/
abbrev st5 (M : MachineState) (top v0 v1 v2 v3 v4 : Word) : MachineState :=
  ((((M.setMem (top + 18446744073709551488#64) v0).setMem (top + 18446744073709551496#64) v1).setMem
    (top + 18446744073709551504#64) v2).setMem (top + 18446744073709551512#64) v3).setMem
    (top + 18446744073709551520#64) v4

/-- The inner sum's captured index, read back through its reference. -/
theorem rd5_c {M : MachineState} {top v0 v2 v3 v4 : Word} (htop : 128 ≤ top.toNat) :
    (st5 M top v0 (top + 18446744073709551488#64) v2 v3 v4).getMem
      ((st5 M top v0 (top + 18446744073709551488#64) v2 v3 v4).getMem (top + 18446744073709551496#64)) = v0 := by
  have e0 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e1 : (top + 18446744073709551496#64).toNat = top.toNat - 120 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e2 : (top + 18446744073709551504#64).toNat = top.toNat - 112 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e3 : (top + 18446744073709551512#64).toNat = top.toNat - 104 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e4 : (top + 18446744073709551520#64).toNat = top.toNat - 96 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h1 : (st5 M top v0 (top + 18446744073709551488#64) v2 v3 v4).getMem (top + 18446744073709551496#64) =
      top + 18446744073709551488#64 := by
    simp only [st5]
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
  rw [h1]
  simp only [st5]
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]

/-- Owned bytes apart from the five stores, which a caller's frame keeps. -/
theorem keeps5 {env : Env} {M : MachineState} {top a v0 v1 v2 v3 v4 : Word} {n : Nat}
    (hlim : env.stackLimit.toNat + 128 ≤ top.toNat) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (ho : env.Owned M top a n) : Keeps M (st5 M top v0 v1 v2 v3 v4) a n := by
  have hl := env.layout
  intro b hb
  unfold InRange at hb
  exact rd5 (by omega) (by rcases ho.1 with h | h <;> omega)

/-- The loop's head: `ESumRangeT.LInv`, the index at least `lo`, the sum below it in `s3`, `s2`. -/
def LInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (mu prod : List Model.Limbs)
    (lo : Nat) (P q lw e b : Word) (d : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  ESumRangeT.LInv env ret top regs m P q lw e b d R M ∧ lo ≤ (R .x8).toNat ∧
    R .x19 = (rsum mu prod lo (R .x8).toNat).1 ∧ R .x18 = (rsum mu prod lo (R .x8).toNat).2

set_option rv_sym.heap true in
/-- **The loop**, from its head: the inner sum's iterator stored and the inner sum called, the index checked, its
    `product` entry times the sum (`E::mul`), added, then back to the head (one index fewer) or the return. -/
theorem loop_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS needM needP : Nat} (hnS : 128 + needS ≤ need) (hnM : 128 + needM ≤ need)
    (hnP : 128 + needP ≤ need)
    (hsum : ESumProjectW.SumFnT env p L.sumMapFilterRangeUsizeVeHf05a01b5.idx needS)
    (hmul : EMulT.specT env p L.mul.idx needM) (hpanic : Aborts env p L.panicBoundsCheck.idx needP)
    {mu prod : List Model.Limbs} {lo hi : Nat}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostF mu prod lo hi) (fun _ _ _ => False) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hhi : hi ≤ 64)
    {P q b : Word} (haP : P.toNat % 8 = 0) (hwP : InWin env P 24) (hoP : env.Owned m top P 24)
    (htP : TabW env (m.getMem (P + 8#64)) (m.getMem (P + 16#64))) (htq : TabW env q (BitVec.ofNat 64 prod.length))
    (hd : Data env top m mu prod (m.getMem (P + 8#64)) q)
    (hml : m.getMem (P + 16#64) = BitVec.ofNat 64 mu.length) :
    ∀ d R M, LInv env ret top regs m mu prod lo P q (BitVec.ofNat 64 prod.length) (BitVec.ofNat 64 hi) b d R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 58, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa)
    (LInv env ret top regs m mu prod lo P q (BitVec.ofNat 64 prod.length) (BitVec.ofNat 64 hi) b) fun d R M hI ih => ?_
  have hlay := env.layout
  obtain ⟨⟨-, -, -, h20, h21, h22, -, -, hlt, hd', hb, hb16, h23, hM⟩, hlo, h19, h18⟩ := id hI
  have hlim : env.stackLimit.toNat + 128 ≤ top.toNat := by omega
  have hhi' : (BitVec.ofNat 64 hi).toNat = hi := by rw [BitVec.toNat_ofNat]; omega
  have h8 := kept hM (by omega) (a := P + 8#64)
    (by have := hwP.lt; rw [toNat_add_ofNat (by omega)]; rcases hoP.1 with h | h <;> omega)
  have h16 := kept hM (by omega) (a := P + 16#64)
    (by have := hwP.lt; rw [toNat_add_ofNat (by omega)]; rcases hoP.1 with h | h <;> omega)
  have hcl : ∀ (hc : ¬b = R .x8), R .x8 < BitVec.ofNat 64 prod.length := fun hc => by
    have hne : (R .x8).toNat ≠ b.toNat := fun h => hc (BitVec.eq_of_toNat_eq h).symm
    rcases hb16 with h | h
    · exact BitVec.lt_def.mpr (by omega)
    · exact absurd h.symm hc
  have hph : (P + 8#64).toNat + 8 ≤ top.toNat - 128 ∨ top.toNat - 88 ≤ (P + 8#64).toNat := by
    have := hM.1.1; have := hM.1.2.1; have := hwP.lt
    rw [toNat_add_ofNat (by omega)]; rcases hoP.1 with hh | hh <;> omega
  have hph' : (P + 16#64).toNat + 8 ≤ top.toNat - 128 ∨ top.toNat - 88 ≤ (P + 16#64).toNat := by
    have := hM.1.1; have := hM.1.2.1; have := hwP.lt
    rw [toNat_add_ofNat (by omega)]; rcases hoP.1 with hh | hh <;> omega
  have hdM := hd.keep hM hnx (by omega)
  have hoM := hd.hmuo.frame hM.1 le_rfl
  rv_introT hI
  rv_symT hp stop [58] with [hL, hlim] using [hsum (R .x8).toNat 0 16 mu, hmul, hpanic]
  -- the inner sum's precondition, read through the five stores
  · tnorm; simp only [Tactic.rf]
    rw [rd5_ref, rd5 (by omega) hph, rd5 (by omega) hph', h8, h16]
    exact htP
  · tnorm; simp only [Tactic.rf]
    rw [rd5_c (by omega)]; simp
  · rw [rd5_ref, rd5 (by omega) hph, h8]
    exact hdM.1.keep (keeps5 hlim hM.1.2.1 hoM)
  · tnorm; simp only [Tactic.rf]
    rw [rd5_ref, rd5 (by omega) hph', h16, hml]
  -- `product`'s entry, below its length
  · exact (htq.entry' hW (hcl hc)).1.1
  · exact (htq.entry' hW (hcl hc)).1.2
  · exact (htq.entry' hW (hcl hc)).2.1
  · exact (htq.entry' hW (hcl hc)).2.2
  all_goals
    have hM1 := call_back hret1_14 keep1_1 (by assumption) hret1_15 hlim (iter_ok hlim hM _ _ _ _ _)
    have hM2 := call_back hret3_14 keep3_1 (by assumption) hret3_15 hlim hM1
    have hv := ESumRcBitsW.entry_val (hd.keep hM1 hnx (by omega)).2 (hcl hc_1)
    have hs := fsum_succ_pos (f := fun _ => true)
      (g := fun c => Model.eMul (ESumProjectW.psum c mu 0 16) (prod.getD c Model.eZero)) hlo rfl
  -- back to the head, one index fewer
  · have hx : (R .x8 + 1#64).toNat = (R .x8).toNat + 1 := toNat_add_ofNat (by omega)
    have hne : (R .x8 + 1#64).toNat ≠ (BitVec.ofNat 64 hi).toNat := fun h =>
      hc (BitVec.eq_of_toNat_eq h).symm
    have hcb := hcl hc_1
    rw [BitVec.lt_def] at hcb
    refine ih (d - 1) _ _ (by omega) ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, hM2⟩, ?_, ?_, ?_⟩
    all_goals simp only [Tactic.rf]
    · omega
    · omega
    · have hne' : (R .x8).toNat ≠ b.toNat := fun h => hc_1 (BitVec.eq_of_toNat_eq h).symm
      omega
    · exact .inl (hb16.resolve_right fun h => hc_1 h.symm)
    · exact succ_shl24 _ _
    · omega
    · rw [hx]; simp only [rsum]; rw [hs, hv.1, hv.2]; simp only [Prod.mk.eta, Model.eAdd]; exact BitVec.xor_comm _ _
    · rw [hx]; simp only [rsum]; rw [hs, hv.1, hv.2]; simp only [Prod.mk.eta, Model.eAdd]; exact BitVec.xor_comm _ _
  -- the return
  all_goals
    have hz : (R .x8).toNat + 1 = hi := by
      have := congrArg BitVec.toNat hc; rw [hhi', toNat_add_ofNat (by omega)] at this; omega
    rw [← hz]; simp only [rsum]; rw [hs, hv.1, hv.2]; simp only [Prod.mk.eta, Model.eAdd]; exact BitVec.xor_comm _ _

set_option rv_sym.heap true in
/-- The empty range: the return from instruction 100. -/
theorem ret_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {mu prod : List Model.Limbs} {lo hi : Nat}
    (hk : ∀ r' m', HoldsT.post env (PostF mu prod lo hi) (fun _ _ _ => False) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hlim : env.stackLimit.toNat + 128 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m) :
    ∀ R M, R .x2 = top + 18446744073709551488#64 → R .x26 = regs .x26 → R .x27 = regs .x27 →
      R .x19 = (rsum mu prod lo hi).1 → R .x18 = (rsum mu prod lo hi).2 →
      Mem env ret top regs m M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 100, ret, top⟩ :: rest, R, M⟩ := by
  intro R M h2 h26 h27 h19 h18 hM
  have hI : R .x2 = top + 18446744073709551488#64 ∧ R .x26 = regs .x26 ∧ R .x27 = regs .x27 ∧
    R .x19 = (rsum mu prod lo hi).1 ∧ R .x18 = (rsum mu prod lo hi).2 ∧ Mem env ret top regs m M :=
    ⟨h2, h26, h27, h19, h18, hM⟩
  rv_introT hI
  rv_symT hp with [hlim]

set_option rv_sym.heap true in
/-- **After the prologue** (instruction 24): the iterator's words and `product`'s header read, then the empty range's
    return or the loop from the start (the bound `max(start, len)` either way). -/
theorem entry_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS needM needP : Nat} (hnS : 128 + needS ≤ need) (hnM : 128 + needM ≤ need)
    (hnP : 128 + needP ≤ need)
    (hsum : ESumProjectW.SumFnT env p L.sumMapFilterRangeUsizeVeHf05a01b5.idx needS)
    (hmul : EMulT.specT env p L.mul.idx needM) (hpanic : Aborts env p L.panicBoundsCheck.idx needP)
    {mu prod : List Model.Limbs} {lo hi : Nat}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostF mu prod lo hi) (fun _ _ _ => False) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    {a : Word} (haa : a.toNat % 8 = 0) (hwa : InWin env a 32) (hoa : env.Owned m top a 32)
    (haP : (m.getMem a).toNat % 8 = 0) (hwP : InWin env (m.getMem a) 24) (hoP : env.Owned m top (m.getMem a) 24)
    (htP : TabW env (m.getMem (m.getMem a + 8#64)) (m.getMem (m.getMem a + 16#64)))
    (haQ : (m.getMem (a + 8#64)).toNat % 8 = 0) (hwQ : InWin env (m.getMem (a + 8#64)) 24)
    (hoQ : env.Owned m top (m.getMem (a + 8#64)) 24)
    (htQ : TabW env (m.getMem (m.getMem (a + 8#64) + 8#64)) (m.getMem (m.getMem (a + 8#64) + 16#64)))
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hlo : m.getMem (a + 16#64) = BitVec.ofNat 64 lo)
    (hhi : m.getMem (a + 24#64) = BitVec.ofNat 64 hi) (hlh : lo ≤ hi) (hh64 : hi ≤ 64)
    (hd : Data env top m mu prod (m.getMem (m.getMem a + 8#64)) (m.getMem (m.getMem (a + 8#64) + 8#64)))
    (hml : m.getMem (m.getMem a + 16#64) = BitVec.ofNat 64 mu.length)
    (hpl : m.getMem (m.getMem (a + 8#64) + 16#64) = BitVec.ofNat 64 prod.length) :
    ∀ R M, R .x2 = top + 18446744073709551488#64 → R .x10 = a → R .x26 = regs .x26 → R .x27 = regs .x27 →
      Mem env ret top regs m M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 24, ret, top⟩ :: rest, R, M⟩ := by
  intro R M h2 h10 h26 h27 hM
  have hlim : env.stackLimit.toNat + 128 ≤ top.toNat := by omega
  have hI : R .x2 = top + 18446744073709551488#64 ∧ R .x10 = a ∧ R .x26 = regs .x26 ∧ R .x27 = regs .x27 :=
    ⟨h2, h10, h26, h27⟩
  have hpack : PLift (Mem env ret top regs m M ∧ env.Owned m top a 32 ∧ env.Owned m top (m.getMem a) 24 ∧
      env.Owned m top (m.getMem (a + 8#64)) 24 ∧ InWin env (m.getMem a) 24 ∧ InWin env (m.getMem (a + 8#64)) 24 ∧
      TabW env (m.getMem (m.getMem a + 8#64)) (m.getMem (m.getMem a + 16#64)) ∧
      TabW env (m.getMem (m.getMem (a + 8#64) + 8#64)) (m.getMem (m.getMem (a + 8#64) + 16#64))) :=
    ⟨⟨hM, hoa, hoP, hoQ, hwP, hwQ, htP, htQ⟩⟩
  clear hM hoa hoP hoQ hwP hwQ htP htQ
  rv_introT hI
  rv_symT hp stop [58, 100] with [hL, hlim]
  all_goals
    obtain ⟨hM, hoa, hoP, hoQ, hwP, hwQ, htP, htQ⟩ := hpack.down
    have hwl := hwa.lt
    have ko : ∀ o : Word, o.toNat + 8 ≤ 32 → M.getMem (a + o) = m.getMem (a + o) := fun o ho =>
      kept hM (by omega) (by rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; rcases hoa.1 with h | h <;> omega)
    have k0 : M.getMem a = m.getMem a := by simpa using ko 0#64 (by decide)
    have kQ : ∀ o : Word, o.toNat + 8 ≤ 24 →
        M.getMem (m.getMem (a + 8#64) + o) = m.getMem (m.getMem (a + 8#64) + o) := fun o ho =>
      kept hM (by omega) (by
        have := hwQ.lt
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; rcases hoQ.1 with h | h <;> omega)
  all_goals
    have hlo' : (BitVec.ofNat 64 lo).toNat = lo := by rw [BitVec.toNat_ofNat]; omega
    have hhi' : (BitVec.ofNat 64 hi).toNat = hi := by rw [BitVec.toNat_ofNat]; omega
  -- the empty range
  · rw [ko 16#64 (by decide), ko 24#64 (by decide), hlo, hhi, BitVec.le_def, hlo', hhi'] at hc
    have hz : rsum mu prod lo hi = Model.eZero := by rw [show hi = lo by omega, rsum, fsum_self]
    exact ret_ok env p i L hp hk hlim hal hW _ _ rfl rfl rfl (by rw [hz]; rfl) (by rw [hz]; rfl) hM
  -- `product`'s header
  all_goals try (rw [ko 8#64 (by decide)]; first
    | exact (hwQ.dword_add (x := m.getMem (a + 8#64)) (o := 0) (k := 8) hW haQ (by omega) (by omega) (by omega)).1
    | exact (hwQ.dword_add (x := m.getMem (a + 8#64)) (o := 0) (k := 8) hW haQ (by omega) (by omega) (by omega)).2
    | exact (hwQ.dword_add (x := m.getMem (a + 8#64)) (o := 0) (k := 16) hW haQ (by omega) (by omega) (by omega)).1
    | exact (hwQ.dword_add (x := m.getMem (a + 8#64)) (o := 0) (k := 16) hW haQ (by omega) (by omega) (by omega)).2)
  -- the loop from the start
  all_goals
    rw [ko 8#64 (by decide), kQ 8#64 (by decide), kQ 16#64 (by decide), ko 16#64 (by decide),
      ko 24#64 (by decide), k0, hlo, hhi, hpl] at *
    rw [BitVec.lt_def] at hc_1
    have hz : rsum mu prod lo (BitVec.ofNat 64 lo).toNat = Model.eZero := by rw [hlo', rsum, fsum_self]
  · refine loop_ok env p i L hp hL hnS hnM hnP hsum hmul hpanic hk hstop hstk hal hW hnx hh64 haP hwP hoP htP htQ
      hd hml _ _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hc_1, rfl, le_rfl, .inr rfl, rfl, hM⟩,
        by simp only [Tactic.rf]; omega, by simp only [Tactic.rf]; rw [hz]; rfl, by simp only [Tactic.rf]; rw [hz]; rfl⟩
  · refine loop_ok env p i L hp hL hnS hnM hnP hsum hmul hpanic hk hstop hstk hal hW hnx hh64 haP hwP hoP htP htQ
      hd hml _ _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hc_1, rfl, BitVec.le_def.mp hc, .inl rfl, rfl, hM⟩,
        by simp only [Tactic.rf]; omega, by simp only [Tactic.rf]; rw [hz]; rfl, by simp only [Tactic.rf]; rw [hz]; rfl⟩

set_option rv_sym.heap true in
/-- **`verify_layer`'s projected term computes its sum**: the prologue, then `entry_ok`. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needS needM needP : Nat} (hnS : 128 + needS ≤ need) (hnM : 128 + needM ≤ need)
    (hnP : 128 + needP ≤ need)
    (hsum : ESumProjectW.SumFnT env p L.sumMapFilterRangeUsizeVeHf05a01b5.idx needS)
    (hmul : EMulT.specT env p L.mul.idx needM) (hpanic : Aborts env p L.panicBoundsCheck.idx needP) :
    SumFnT env p i need := by
  intro mu prod lo hi
  rv_autoT hp stop [24] with [hL]
  rw [hpre_2] at hpre_8 hpre_12 hpre_17 hpre_26 hpre_30
  refine entry_ok env p i L hp hL hnS hnM hnP hsum hmul hpanic hk hstop hpre_3 hpre_32 hpre_33 hpre_6 hpre_7
    ⟨hpre_8, hpre_9⟩ hpre_10 hpre_11 ⟨hpre_12, hpre_13⟩ hpre_14 hpre_15 hpre_16 ⟨hpre_17, hpre_18⟩ hpre_19 hpre_5
    hpre_20 hpre_21 hpre_22 hpre_23 ⟨hpre_24, ⟨hpre_26, hpre_27⟩, hpre_28, ⟨hpre_30, hpre_31⟩⟩ hpre_25 hpre_29 _ _
    rfl rfl rfl rfl ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> rv_closeT

end Rv64mc.Proof.Field.ESumRangeW
