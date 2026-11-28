/-
  Rv64mc.Proof.Field.SumChainW

  `<E>::sum::<Chain<vec::IntoIter<E>, vec::IntoIter<E>>>` (`verify_bus_balance`'s ones padding, index 34) computes its
  sum: a total contract with the sum in its postcondition (`SumFnT`), from which the windowed partial contract follows
  (`specW`). Beside `SumChainT`'s safety precondition it asks each optional iterator to hold its elements
  (`ItAt`: `None`, a null buffer, with none; or the elements between its pointer and end). The sum is `Model.eSum` of
  the first iterator's elements then the second's. The two loops are `SumChainT`'s, their invariants carrying the
  sum so far.

  ## Main definitions

  * `ItAt`, `PreF`, `PostF`, `SumFnT`, `specW`

  ## Main results

  * `loopA_ok`, `second_ok`, `loopB_ok`, `total`, `ofT`
-/

import Rv64mc.Proof.Field.SumChainT
import Rv64mc.Core.HoldsOfHoldsTStop
import Rv64mc.Spec.Field.Basic

namespace Rv64mc.Proof.Field.SumChainW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.Proof.Field.SumChainT (Win IterOk SumPreT)
open Rv64mc.Gen.Verifier.Field.E.SumChainIntoIterEIntoIterE (Link tmpl)

/-- An optional `vec::IntoIter<E>` with buffer `tag`, pointer `q` and end `e` holds `es`: `None` with none, or the
    elements from `q` to `e`. -/
def ItAt (m : MachineState) (tag q e : Word) (es : List Model.Limbs) : Prop :=
  (tag = 0#64 ∧ es = []) ∨ (tag ≠ 0#64 ∧ EListAt m q es ∧ e = q + BitVec.ofNat 64 (16 * es.length))

/-- The functional precondition: `SumChainT`'s, the first iterator holding `xs`, the second `ys`. -/
def PreF (xs ys : List Model.Limbs) (regs : Reg → Word) (m : MachineState) : Prop :=
  SumPreT regs m ∧ ItAt m (m.getMem (regs .x10)) (m.getMem (regs .x10 + 8#64)) (m.getMem (regs .x10 + 24#64)) xs ∧
    ItAt m (m.getMem (regs .x10 + 32#64)) (m.getMem (regs .x10 + 40#64)) (m.getMem (regs .x10 + 56#64)) ys

/-- The sum's limbs in `a0`, `a1`. -/
def PostF (xs ys : List Model.Limbs) (_regs : Reg → Word) (_m : MachineState) (r' : Reg → Word)
    (_m' : MachineState) : Prop :=
  r' .x10 = (Model.eSum (xs ++ ys)).1 ∧ r' .x11 = (Model.eSum (xs ++ ys)).2

/-- **The functional total contract.** -/
def SumFnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ xs ys, HoldsT env p i need (PreF xs ys) (PostF xs ys)

/-- **The windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ xs ys, HoldsW env p i need (PreF xs ys) (PostF xs ys) (fun _ _ _ => False)

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SumFnT env p i need) : specW env p i need :=
  fun xs ys => (h xs ys).holds_stop_code fun _ _ _ _ _ h => h.elim

/-- The fold of the first `j` elements from `a`. -/
def accL (a : Model.Limbs) (es : List Model.Limbs) (j : Nat) : Model.Limbs := (es.take j).foldl Model.eAdd a

theorem accL_succ {a : Model.Limbs} {es : List Model.Limbs} {j : Nat} (hj : j < es.length) :
    accL a es (j + 1) = Model.eAdd (accL a es j) es[j] := by
  rw [accL, List.take_add_one, List.foldl_append, List.getElem?_eq_getElem hj]; rfl

/-- One element read from the list the loop walks, both limbs, the loop's pointer `16 j` past the first. -/
theorem elem_val {m : MachineState} {q : Word} {es : List Model.Limbs} {j : Nat} (he : EListAt m q es)
    (hj : j < es.length) :
    m.getMem (q + BitVec.ofNat 64 (16 * j)) = es[j].1 ∧ m.getMem (q + BitVec.ofNat 64 (16 * j) + 8#64) = es[j].2 := by
  have h' := he.2 j hj
  simpa [EAt, Layouts.E.c0, Layouts.E.c1, Layouts.E.byteSize] using h'

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {regs : Reg → Word} {m : MachineState}

/-- `AbiRegs` through writes of registers it does not read. -/
local macro "abi_ok " h:term : tactic =>
  `(tactic| ((repeat rw [AbiRegs.updReg_iff (by decide)]) <;> exact $h))

/-- The continuation, with the sum. -/
abbrev ContF (env : Env) (p : Lprog (Op Reg) Reg) (Q : State rvIsa → Prop) (xs ys : List Model.Limbs)
    (ret top : Word) (rest : List Frame) (regs : Reg → Word) (m : MachineState) : Prop :=
  ∀ r' m', HoldsT.post env (PostF xs ys) (fun _ _ _ => False) ret top regs m r' m' →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩

/-- The return. -/
theorem ret_ok (hp : p[i]? = some (tmpl L)) {xs ys : List Model.Limbs} (hk : ContF env p Q xs ys ret top rest regs m)
    (hst : env.Static m) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) {r : Reg → Word} (h1 : r .x1 = ret)
    (ha : AbiRegs top regs r) (h10 : r .x10 = (Model.eSum (xs ++ ys)).1) (h11 : r .x11 = (Model.eSum (xs ++ ys)).2) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 54, ret, top⟩ :: rest, r, m⟩ := by
  have hx2 := ha.1
  rv_symT hp with [h1, hx2]
  exact hk _ _ ⟨⟨ha, Env.Frame.refl hnx, hst, h10, h11⟩, rfl⟩

/-- The whole sum, as the second fold from the first's. -/
theorem eSum_append (xs ys : List Model.Limbs) : Model.eSum (xs ++ ys) = accL (Model.eSum xs) ys ys.length := by
  rw [accL, List.take_length, Model.eSum, Model.eSum, List.foldl_append]

/-- The second iterator's loop, `k` bytes left from `x13` to `x12`. -/
theorem loopB_ok (hp : p[i]? = some (tmpl L)) {xs ys : List Model.Limbs} (hk : ContF env p Q xs ys ret top rest regs m)
    (hst : env.Static m) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) {q : Word} (he : EListAt m q ys) :
    ∀ k r M, (M = m ∧ r .x1 = ret ∧ AbiRegs top regs r ∧ (r .x13).toNat + k = (r .x12).toNat ∧ k % 16 = 0 ∧
      0 < k ∧ (r .x13).toNat % 8 = 0 ∧ Win (r .x13) k ∧ k ≤ 16 * ys.length ∧
      r .x13 = q + BitVec.ofNat 64 (16 * (ys.length - k / 16)) ∧
      r .x10 = (accL (Model.eSum xs) ys (ys.length - k / 16)).1 ∧
      r .x11 = (accL (Model.eSum xs) ys (ys.length - k / 16)).2) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 42, ret, top⟩ :: rest, r, M⟩ := by
  refine Total.loop (I := rvIsa) _ fun k r M ⟨hM, h1, ha, h13, hk16, hk0, ha13, hw, hkb, hq, h10, h11⟩ ih => ?_
  subst hM
  unfold Win at hw
  have h' : (r .x13 + 16#64).toNat = (r .x13).toNat + 16 := toNat_add_ofNat (by omega)
  have hv := elem_val he (j := ys.length - k / 16) (by omega)
  rw [← hq] at hv
  have hs := accL_succ (a := Model.eSum xs) (es := ys) (j := ys.length - k / 16) (by omega)
  rv_symT hp stop [54]
  · refine ih (k - 16) _ _ (by omega) ⟨rfl, ?_, ?_, ?_, by omega, ?_, ?_, ?_, by omega, ?_, ?_, ?_⟩
    · tnorm; exact h1
    · abi_ok ha
    · tnorm; omega
    · have : (r .x13 + 16#64).toNat ≠ (r .x12).toNat := fun h => hc (BitVec.eq_of_toNat_eq h)
      omega
    · tnorm; omega
    · unfold Win; tnorm; omega
    · tnorm; rw [hq, BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · tnorm; rw [show ys.length - (k - 16) / 16 = ys.length - k / 16 + 1 by omega, hs, hv.1, h10]
      exact BitVec.xor_comm _ _
    · tnorm; rw [show ys.length - (k - 16) / 16 = ys.length - k / 16 + 1 by omega, hs, hv.2, h11]
      exact BitVec.xor_comm _ _
  · have hk' : k = 16 := by
      have := congrArg BitVec.toNat hc; rw [h'] at this; omega
    subst hk'
    refine ret_ok hp hk hst hnx (by tnorm; exact h1) (by abi_ok ha) ?_ ?_
    · tnorm; rw [eSum_append, show ys.length = ys.length - 16 / 16 + 1 by omega, hs, hv.1, h10]
      exact BitVec.xor_comm _ _
    · tnorm; rw [eSum_append, show ys.length = ys.length - 16 / 16 + 1 by omega, hs, hv.2, h11]
      exact BitVec.xor_comm _ _

/-- An iterator present with its pointer at its end holds nothing. -/
theorem nil_of_eq {m : MachineState} {tag q e : Word} {es : List Model.Limbs} (h : ItAt m tag q e es)
    (ht : tag ≠ 0#64) (he : q = e) : es = [] := by
  obtain ⟨-, hl, hq⟩ := h.resolve_left fun h => ht h.1
  have hb := hl.1
  simp only [Layouts.E.byteSize] at hb
  apply List.eq_nil_of_length_eq_zero
  have := congrArg BitVec.toNat (he.trans hq)
  rw [toNat_add_ofNat (by omega)] at this; omega

/-- The second iterator, present, after the first's sum: its pointer and end, then its loop unless it is empty. -/
theorem second_ok (hp : p[i]? = some (tmpl L)) {xs ys : List Model.Limbs}
    (hk : ContF env p Q xs ys ret top rest regs m) (hst : env.Static m)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hal : (regs .x10).toNat % 8 = 0) (hw : Win (regs .x10) 64)
    (hb : IterOk (m.getMem (regs .x10 + 32#64)) (m.getMem (regs .x10 + 40#64)) (m.getMem (regs .x10 + 56#64)))
    (hy : ItAt m (m.getMem (regs .x10 + 32#64)) (m.getMem (regs .x10 + 40#64)) (m.getMem (regs .x10 + 56#64)) ys)
    {r : Reg → Word} (h1 : r .x1 = ret) (ha : AbiRegs top regs r) (h12 : r .x12 = regs .x10)
    (htag : m.getMem (regs .x10 + 32#64) ≠ 0#64) (h10 : r .x10 = (Model.eSum xs).1)
    (h11 : r .x11 = (Model.eSum xs).2) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 36, ret, top⟩ :: rest, r, m⟩ := by
  obtain ⟨hle, h16, hq8, hwq⟩ := hb.resolve_left htag
  obtain ⟨-, hl, hq⟩ := hy.resolve_left fun h => htag h.1
  have hbd := hl.1
  simp only [Layouts.E.byteSize] at hbd
  have hqn := congrArg BitVec.toNat hq
  rw [toNat_add_ofNat (by omega)] at hqn
  unfold Win at hw
  rv_symT hp stop [42, 54] with [h12]
  · obtain rfl := nil_of_eq hy htag (by simpa [h12] using hc)
    exact ret_ok hp hk hst hnx (by tnorm; exact h1) (by abi_ok ha) (by tnorm; rw [List.append_nil]; exact h10)
      (by tnorm; rw [List.append_nil]; exact h11)
  · simp only [h12] at hc ⊢
    have hne : (m.getMem (regs .x10 + 40#64)).toNat ≠ (m.getMem (regs .x10 + 56#64)).toNat :=
      fun h => hc (BitVec.eq_of_toNat_eq h)
    refine loopB_ok hp hk hst hnx hl ((m.getMem (regs .x10 + 56#64)).toNat - (m.getMem (regs .x10 + 40#64)).toNat)
      _ _ ⟨rfl, by tnorm; exact h1, by abi_ok ha, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try tnorm
    · omega
    · omega
    · omega
    · exact hq8
    · exact hwq.resolve_left (Ne.symm hne)
    · omega
    · rw [show ys.length - ((m.getMem (regs .x10 + 56#64)).toNat - (m.getMem (regs .x10 + 40#64)).toNat) / 16 = 0 by
        omega]; simp
    · rw [show ys.length - ((m.getMem (regs .x10 + 56#64)).toNat - (m.getMem (regs .x10 + 40#64)).toNat) / 16 = 0 by
        omega]; exact h10
    · rw [show ys.length - ((m.getMem (regs .x10 + 56#64)).toNat - (m.getMem (regs .x10 + 40#64)).toNat) / 16 = 0 by
        omega]; exact h11

/-- The first iterator's loop, `k` bytes left from `x14` to `x15`, then the second iterator. -/
theorem loopA_ok (hp : p[i]? = some (tmpl L)) {xs ys : List Model.Limbs}
    (hk : ContF env p Q xs ys ret top rest regs m) (hst : env.Static m)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hal : (regs .x10).toNat % 8 = 0) (hw : Win (regs .x10) 64)
    (hb : IterOk (m.getMem (regs .x10 + 32#64)) (m.getMem (regs .x10 + 40#64)) (m.getMem (regs .x10 + 56#64)))
    (hy : ItAt m (m.getMem (regs .x10 + 32#64)) (m.getMem (regs .x10 + 40#64)) (m.getMem (regs .x10 + 56#64)) ys)
    {q : Word} (he : EListAt m q xs) :
    ∀ k r M, (M = m ∧ r .x1 = ret ∧ AbiRegs top regs r ∧ r .x12 = regs .x10 ∧
      r .x13 = m.getMem (regs .x10 + 32#64) ∧ (r .x14).toNat + k = (r .x15).toNat ∧ k % 16 = 0 ∧
      0 < k ∧ (r .x14).toNat % 8 = 0 ∧ Win (r .x14) k ∧ k ≤ 16 * xs.length ∧
      r .x14 = q + BitVec.ofNat 64 (16 * (xs.length - k / 16)) ∧ (r .x15).toNat = q.toNat + 16 * xs.length ∧
      r .x10 = (accL Model.eZero xs (xs.length - k / 16)).1 ∧
      r .x11 = (accL Model.eZero xs (xs.length - k / 16)).2) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 18, ret, top⟩ :: rest, r, M⟩ := by
  refine Total.loop (I := rvIsa) _
    fun k r M ⟨hM, h1, ha, h12, h13, h14, hk16, hk0, ha14, hwk, hkb, hq, h15, h10, h11⟩ ih => ?_
  subst hM
  unfold Win at hwk
  have h' : (r .x14 + 16#64).toNat = (r .x14).toNat + 16 := toNat_add_ofNat (by omega)
  have hv := elem_val he (j := xs.length - k / 16) (by omega)
  rw [← hq] at hv
  have hs := accL_succ (a := Model.eZero) (es := xs) (j := xs.length - k / 16) (by omega)
  have hlast : r .x14 + 16#64 = r .x15 → xs.length - k / 16 + 1 = xs.length := fun hc => by
    have := congrArg BitVec.toNat hc; rw [h'] at this; omega
  have hsum : accL Model.eZero xs xs.length = Model.eSum xs := by rw [accL, List.take_length]; rfl
  rv_symT hp stop [36, 54] with [h13]
  · refine ih (k - 16) _ _ (by omega) ⟨rfl, ?_, ?_, ?_, ?_, ?_, by omega, ?_, ?_, ?_, by omega, ?_, ?_, ?_, ?_⟩
    · tnorm; exact h1
    · abi_ok ha
    · tnorm; exact h12
    · tnorm; exact h13
    · tnorm; omega
    · have : (r .x14 + 16#64).toNat ≠ (r .x15).toNat := fun h => hc (BitVec.eq_of_toNat_eq h)
      omega
    · tnorm; omega
    · unfold Win; tnorm; omega
    · tnorm; rw [hq, BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · tnorm; exact h15
    · tnorm; rw [show xs.length - (k - 16) / 16 = xs.length - k / 16 + 1 by omega, hs, hv.1, h10]
      exact BitVec.xor_comm _ _
    · tnorm; rw [show xs.length - (k - 16) / 16 = xs.length - k / 16 + 1 by omega, hs, hv.2, h11]
      exact BitVec.xor_comm _ _
  · obtain rfl : ys = [] := (hy.resolve_right fun h => h.1 (h13 ▸ hc)).2
    refine ret_ok hp hk hst hnx (by tnorm; exact h1) (by abi_ok ha) ?_ ?_
    · tnorm; rw [List.append_nil, ← hsum, ← hlast hc_1, hs, hv.1, h10]; exact BitVec.xor_comm _ _
    · tnorm; rw [List.append_nil, ← hsum, ← hlast hc_1, hs, hv.2, h11]; exact BitVec.xor_comm _ _
  · refine second_ok hp hk hst hnx hal hw hb hy (by tnorm; exact h1) (by abi_ok ha) (by tnorm; exact h12) (h13 ▸ hc)
      ?_ ?_
    · tnorm; rw [← hsum, ← hlast hc_1, hs, hv.1, h10]; exact BitVec.xor_comm _ _
    · tnorm; rw [← hsum, ← hlast hc_1, hs, hv.2, h11]; exact BitVec.xor_comm _ _

end Rv64mc.Proof.Field.SumChainW

namespace Rv64mc.Proof.Field.SumChainW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.Gen.Verifier.Field.E.SumChainIntoIterEIntoIterE (Link tmpl)

set_option rv_sym.heap true in
/-- **`E::sum::<Chain<…>>` computes its sum**, with no stack. -/
theorem total {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) :
    SumFnT env p i 0 := by
  intro xs ys
  rv_autoT hp
  · obtain rfl : xs = [] := (hpre_10.resolve_right fun h => h.1 hc_1).2
    obtain rfl : ys = [] := (hpre_11.resolve_right fun h => h.1 hc).2
    exact ret_ok hp hk hpre_4 hpre_5 rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hc_1 rfl
  · obtain rfl : xs = [] := (hpre_10.resolve_right fun h => h.1 hc_1).2
    exact second_ok hp hk hpre_4 hpre_5 hpre_6 hpre_7 hpre_9 hpre_11 rfl
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl hc hc_1 rfl
  · obtain rfl := nil_of_eq hpre_10 hc_1 hc_2
    exact second_ok hp hk hpre_4 hpre_5 hpre_6 hpre_7 hpre_9 hpre_11 rfl
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl hc rfl rfl
  · obtain rfl := nil_of_eq hpre_10 hc_1 hc_2
    obtain rfl : ys = [] := (hpre_11.resolve_right fun h => h.1 hc).2
    exact ret_ok hp hk hpre_4 hpre_5 rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl
  · obtain ⟨hle, h16, hq8, hwq⟩ := hpre_8.resolve_left hc_1
    obtain ⟨-, hl, hq⟩ := hpre_10.resolve_left fun h => hc_1 h.1
    have hbd := hl.1
    simp only [Layouts.E.byteSize] at hbd
    have hqn := congrArg BitVec.toNat hq
    rw [toNat_add_ofNat (by omega)] at hqn
    have hne : (m.getMem (regs .x10 + 8#64)).toNat ≠ (m.getMem (regs .x10 + 24#64)).toNat :=
      fun h => hc (BitVec.eq_of_toNat_eq h)
    refine loopA_ok hp hk hpre_4 hpre_5 hpre_6 hpre_7 hpre_9 hpre_11 hl
      ((m.getMem (regs .x10 + 24#64)).toNat - (m.getMem (regs .x10 + 8#64)).toNat) _ _
      ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, ?_, ?_, ?_, hq8,
        hwq.resolve_left (Ne.symm hne), ?_, ?_, ?_, ?_, ?_⟩
    all_goals try dsimp only [Tactic.rf]
    all_goals try omega
    all_goals rw [show xs.length - ((m.getMem (regs .x10 + 24#64)).toNat - (m.getMem (regs .x10 + 8#64)).toNat) / 16
      = 0 by omega]
    all_goals first | simp | rfl

end Rv64mc.Proof.Field.SumChainW
