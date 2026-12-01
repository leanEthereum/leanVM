/-
  Rv64mc.Proof.Whir.RingWeightW.Inner

  `ring_weight`'s inner loop with values (`inner`): `RingWeightT.inner` with the pass's product in `s5`, `s4`, the total
  so far in `s3`, `s2`, and the copy holding its first `t` elements squared (`LInvW`); each pass reads an element of
  `r_prime` (kept since the entry: allocated before, and every frame since has no `out`) and of the copy, calls
  `E::mul` and `E::square` (through their total contracts, whose postconditions are the values), and stores the square
  over the element (`EBufW.store`); the copy, allocated since the entry, is kept by both callees' frames.

  ## Main definitions

  * `OInvAW`, `LInvW`

  ## Main results

  * `pair_reads`, `inner`
-/

import Rv64mc.Proof.Whir.RingWeightT
import Rv64mc.Proof.Whir.RingWeightW.Model
import Rv64mc.Proof.Runtime.EBufW

namespace Rv64mc.Proof.Whir.RingWeightW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Whir.RingWeightT (Ctx BufF OInvA LInv shl4)
open Rv64mc.Gen.Verifier.RingSwitch.RingWeight (Link tmpl)

/-- The step to the next coefficient with `k` left after it (pass `j = nc - (k + 1)` done): its product in `s5`,
    `s4`, the total before it in `s3`, `s2`, the copy squared. -/
def OInvAW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r rp cs : List E) (b : Word)
    (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  OInvA env ret top regs m b k R M ∧
    (R .x21, R .x20) = Model.limbs (prod r.length (cs.getD ((regs .x15).toNat - (k + 1)) 0)
      (st rp cs r ((regs .x15).toNat - (k + 1))).2 rp) ∧
    (R .x19, R .x18) = Model.limbs (st rp cs r ((regs .x15).toNat - (k + 1))).1 ∧
    EListAt M b ((sqList r.length (st rp cs r ((regs .x15).toNat - (k + 1))).2).map Model.limbs)

/-- The inner loop's head in pass `j = nc - k`, element `t = n - (kk + 1)` next: the product of the first `t`, the
    total before the pass, the copy with its first `t` elements squared. -/
def LInvW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r rp cs : List E) (b : Word)
    (k kk : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  LInv env ret top regs m b k kk R M ∧
    (R .x21, R .x20) = Model.limbs (prod (r.length - (kk + 1)) (cs.getD ((regs .x15).toNat - k) 0)
      (st rp cs r ((regs .x15).toNat - k)).2 rp) ∧
    (R .x19, R .x18) = Model.limbs (st rp cs r ((regs .x15).toNat - k)).1 ∧
    EListAt M b ((sqList (r.length - (kk + 1)) (st rp cs r ((regs .x15).toNat - k)).2).map Model.limbs)

/-- An element's two limbs from a cursor one doubleword into it. -/
theorem pair_reads {M : MachineState} {P x : Word} {ws : List E} {t : Nat}
    (hE : EListAt M P (ws.map Model.limbs)) (ht : t < ws.length) (hx : x.toNat = P.toNat + 16 * t + 8) :
    M.getMem (x + 18446744073709551608#64) = (Model.limbs ws[t]).1 ∧ M.getMem x = (Model.limbs ws[t]).2 := by
  have hEl := hE.1
  simp only [List.length_map, Layouts.E.byteSize] at hEl
  refine ⟨?_, ?_⟩
  · have := Runtime.EBufW.get0 hE (k := t) (by simp; omega) (b := x + 18446744073709551608#64)
      (by rw [BitVec.toNat_add, hx, BitVec.toNat_ofNat]; omega)
    simpa using this
  · have := Runtime.EBufW.get1 hE (k := t) (by simp; omega) (b := x) hx
    simpa using this

/-- A pass's store after `E::mul`'s and `E::square`'s frames: element `t` of the copy squared. -/
theorem sq_store {env : Env} {t' P x26 u0 u1 : Word} {M X1 X2 : MachineState} {vs : List E} {t : Nat}
    (hE : EListAt M P ((sqList t vs).map Model.limbs)) (h1 : env.Frame t' Tactic.F M X1)
    (h2 : env.Frame t' Tactic.F X1 X2) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hlim : env.stackLimit.toNat ≤ t'.toNat) (hlv : P.toNat + 16 * (sqList t vs).length ≤ (env.next M).toNat)
    (ht : t < vs.length) (h26 : x26.toNat = P.toNat + 16 * t + 8)
    (hu0 : u0 = (Model.eSquare (Model.limbs vs[t])).1) (hu1 : u1 = (Model.eSquare (Model.limbs vs[t])).2) :
    EListAt ((X2.setMem (x26 + 18446744073709551608#64) u0).setMem x26 u1) P
      ((sqList (t + 1) vs).map Model.limbs) := by
  have hEl := hE.1
  simp only [List.length_map, Layouts.E.byteSize] at hEl
  have hn1 := h1.1
  have hx1 := h1.2.1
  have hE1 := Runtime.EBufW.frame hE h1 hnx hlim
    ⟨.inl (by simp only [List.length_map, Layouts.E.byteSize]; omega), by simp; omega⟩ fun _ _ h => h
  have hE2 := Runtime.EBufW.frame hE1 h2 hx1 hlim
    ⟨.inl (by simp only [List.length_map, Layouts.E.byteSize]; omega), by simp; omega⟩ fun _ _ h => h
  have ht' : t < ((sqList t vs).map Model.limbs).length := by simp [sqList_length]; exact ht
  have hs := Runtime.EBufW.store hE2 ht' (u0, u1) (b0 := x26 + 18446744073709551608#64)
    (by rw [BitVec.toNat_add, h26, BitVec.toNat_ofNat]; omega) h26
  subst hu0 hu1
  rw [← sqList_set ht, List.map_set, limbs_squareE]
  exact hs

/- `RingWeightT.inner`'s budget, for the same reason: each pass goes through `E::mul` and `E::square`, whose results
   stay in the register file. -/
set_option maxHeartbeats 400000 in
set_option rv_sym.heap true in
/-- **The inner loop**, from its head: an element's factor multiplied into the product and the element squared in
    place; back to the head, or to the next coefficient. -/
theorem inner (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM needS : Nat} (hnM : 144 + needM ≤ need) (hnS : 144 + needS ≤ need)
    (hmu : Field.EMulT.specT env p L.mul.idx needM) (hsq : Field.ESquareT.specT env p L.square.idx needS)
    {r rp cs : List E}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hC : Ctx env top regs m) {b : Word} {k : Nat}
    (hn : r.length = (regs .x11).toNat) (hnr : rp.length = r.length)
    (hrp : EListAt m (regs .x12) (rp.map Model.limbs)) (hrl : env.Live m (regs .x12) (16 * rp.length))
    (hout : ∀ R M, OInvAW env ret top regs m r rp cs b (k - 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 84, ret, top⟩ :: rest, R, M⟩) :
    ∀ kk R M, LInvW env ret top regs m r rp cs b k kk R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 106, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (LInvW env ret top regs m r rp cs b k) fun kk R M hIW ih => ?_
  obtain ⟨hI, hpr, htot, hE⟩ := hIW
  obtain ⟨hstk', hal, hW, hnx0, hn16, hrpw, -⟩ := hC
  have hlay := env.layout
  have := hW.top_le
  have hge := hW.next_ge
  have hhe := hW.heapEnd_le
  obtain ⟨-, -, -, -, -, -, -, h25, h26, hkn, hF, -, -, hB, -⟩ := id hI
  obtain ⟨hrw, hra⟩ := hrpw.resolve_left (by omega)
  obtain ⟨hb0, hbn, hba⟩ := hB.resolve_left (by omega)
  have hrl' := hrw.lt
  unfold InWin at hrw
  have hnm := hF.1
  have hnx := hF.2.1
  -- the values the pass reads, hidden from the executor's `omega` calls
  have hvl := st_len (cs := cs) (j := (regs .x15).toNat - k) hnr.symm
  have ht : r.length - (kk + 1) < (st rp cs r ((regs .x15).toNat - k)).2.length := by rw [hvl]; omega
  have ht' : r.length - (kk + 1) < (sqList (r.length - (kk + 1)) (st rp cs r ((regs .x15).toNat - k)).2).length := by
    rw [sqList_length]; exact ht
  have htr : r.length - (kk + 1) < rp.length := by omega
  have hrpM := Runtime.EBufW.frame hrp hF hnx0 (by omega)
    ⟨.inl (by simp only [List.length_map, Layouts.E.byteSize]; unfold Env.Live at hrl; omega),
      by simp only [List.length_map, Layouts.E.byteSize]; omega⟩ fun _ _ h => h
  obtain ⟨c0, c1⟩ := pair_reads hrpM htr (x := R .x25) (by rw [h25]; omega)
  obtain ⟨v0, v1⟩ := pair_reads hE ht' (x := R .x26) (by rw [h26, hn]; omega)
  rw [sqList_get ht] at v0 v1
  have hlv : b.toNat + 16 * (sqList (r.length - (kk + 1)) (st rp cs r ((regs .x15).toNat - k)).2).length ≤
      (env.next M).toNat := by rw [sqList_length, hvl, hn]; exact hbn
  have hV : True → _ := fun _ => And.intro hE (And.intro hlv (And.intro c0 (And.intro c1 (And.intro v0 v1))))
  clear hE hlv c0 c1 v0 v1 hrpM hrp
  rv_introT hI
  have hsp : (top + 18446744073709551472#64).toNat = top.toNat - 144 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hx26 : (R .x26 + 18446744073709551608#64).toNat = (R .x26).toNat - 8 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hend : (regs .x12 + 8#64 + regs .x11 <<< 4).toNat = (regs .x12).toNat + 8 + 16 * (regs .x11).toNat := by
    rw [shl4, toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  have hF2 : ∀ (X1 X2 : MachineState) (v0 v8 : Word), env.Frame (top + 18446744073709551472#64) Tactic.F M X1 →
      env.Frame (top + 18446744073709551472#64) Tactic.F X1 X2 →
      env.Frame top Tactic.F m ((X2.setMem (R .x26 + 18446744073709551608#64) v0).setMem (R .x26) v8) ∧
        BufF env m ((X2.setMem (R .x26 + 18446744073709551608#64) v0).setMem (R .x26) v8) (regs .x11) b := by
    intro X1 X2 v0 v8 h1 h2
    have hFX := Tactic.frame_callF (Tactic.frame_callF hI_11 h1 (by omega)) h2 (by omega)
    have hn1 := h1.1
    have hn2 := h2.1
    have hN0 := Multilinear.next_store_heap (env := env) (N := X2) (a := R .x26 + 18446744073709551608#64) (v := v0)
      (by rw [hx26]; omega)
    have hN1 := Multilinear.next_store_heap (env := env) (N := X2.setMem (R .x26 + 18446744073709551608#64) v0)
      (a := R .x26) (v := v8) (by omega)
    refine ⟨Multilinear.frame_store_heap (Multilinear.frame_store_heap hFX ?_ ?_) ?_ ?_, Or.inr ⟨hb0, ?_, hba⟩⟩
    · rw [hx26]; omega
    · rw [hx26]; omega
    · omega
    · rw [hN0]; omega
    · rw [hN1, hN0]; omega
  rv_symT hp stop [84, 106] with [hL, (by omega : env.stackLimit.toNat + 144 ≤ top.toNat)] using [hmu, hsq]
  all_goals obtain ⟨hE, hlv, c0, c1, v0, v1⟩ := hV trivial
  · -- back to the head
    have hk0 : kk ≠ 0 := by
      intro h0
      apply hc
      apply BitVec.eq_of_toNat_eq
      rw [hend, toNat_add_ofNat (by omega)]
      omega
    clear hc
    obtain ⟨hF', hB'⟩ := hF2 _ _ _ _ hret1_14 hret2_14
    have et : r.length - (kk - 1 + 1) = r.length - (kk + 1) + 1 := by omega
    refine ih (kk - 1) _ _ (by omega) ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hF', ?_, ?_, hB', ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    case refine_28 =>
      simp only [Tactic.rf]
      rw [et, prod_succ ht htr, limbs_prodStep, ← hpr, c0, c1, v0, v1]
    case refine_29 => simp only [Tactic.rf]; exact htot
    case refine_30 =>
      rw [et]
      exact sq_store hE hret1_14 hret2_14 hnx (by omega) hlv ht (by rw [h26, hn]; omega) (by rw [v0, v1])
        (by rw [v0, v1])
    all_goals clear hE hlv c0 c1 v0 v1 hV hpr htot ih hout
    all_goals try simp only [Tactic.rf]
    case refine_8 => rw [toNat_add_ofNat (by omega)]; omega
    case refine_9 => rw [toNat_add_ofNat (by omega)]; omega
    case refine_3 => omega
    case refine_4 => omega
    case refine_10 => omega
    all_goals rv_closeT
  · -- the last element: to the next coefficient
    have hkk : kk = 0 := by
      have := congrArg BitVec.toNat hc
      rw [hend, toNat_add_ofNat (by omega)] at this
      omega
    subst hkk
    clear hc
    obtain ⟨hF', hB'⟩ := hF2 _ _ _ _ hret1_14 hret2_14
    have et : r.length = r.length - (0 + 1) + 1 := by omega
    have ek : (regs .x15).toNat - (k - 1 + 1) = (regs .x15).toNat - k := by omega
    refine hout _ _ ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, hF', ?_, ?_, hB', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_⟩, ?_, ?_, ?_⟩
    case refine_24 =>
      simp only [Tactic.rf]
      rw [ek, et, prod_succ ht htr, limbs_prodStep, ← hpr, c0, c1, v0, v1]
    case refine_25 => simp only [Tactic.rf]; rw [ek]; exact htot
    case refine_26 =>
      rw [ek, et]
      exact sq_store hE hret1_14 hret2_14 hnx (by omega) hlv ht (by rw [h26, hn]; omega) (by rw [v0, v1])
        (by rw [v0, v1])
    all_goals clear hE hlv c0 c1 v0 v1 hV hpr htot ih hout
    all_goals try simp only [Tactic.rf]
    case refine_2 => rw [show (regs .x15).toNat - (k - 1 + 1) = (regs .x15).toNat - k by omega]
    case refine_3 => omega
    all_goals rv_closeT

end Rv64mc.Proof.Whir.RingWeightW
