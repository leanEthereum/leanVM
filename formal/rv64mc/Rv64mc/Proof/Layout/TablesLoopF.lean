/-
  Rv64mc.Proof.Layout.TablesLoopF

  The loop of `tables` (function 175, labels 47 to 54) with values: pass `j = 25 - k` stores lane `j` of the copied
  state (`outW`, at `top - 616`) and `0` as the element `40 + j` of the `KECCAK` table's padding, so the buffer holds
  `padW j` at the head (`LInvF`) and `padW 25` at the exit. The `Table`'s `Vec<E>` at `top - 920` points at that
  buffer, and `flushes_keccak`'s value at `top - 896` (`FlIn`, below `N0`) is kept: every store is at or above it.

  ## Main definitions

  * `KV`, `LInvF`

  ## Main results

  * `loopF`
-/

import Rv64mc.Proof.Layout.TablesT.Loop
import Rv64mc.Proof.Layout.TablesVals
import Rv64mc.Proof.Layout.FlushesInBuild
import Rv64mc.Proof.Multilinear.EqKernelW.Vals
import Rv64mc.Proof.Hash.KeccakHashP.Defs

namespace Rv64mc.Proof.Layout.TablesT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecHdrT (vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub)
open Rv64mc.Proof.Layout.FlushesInBuild (FlIn)
open Rv64mc.Proof.Layout.TablesVals (outW padW padW_succ padW_length)
open Rv64mc.Proof.Layout.TablesBaseT
open Rv64mc.Gen.Verifier.Layout.Tables (Link tmpl)

variable {env : Env}

/-- **The `KECCAK` `Table`'s values in the frame** with `j` lanes stored: its `Vec<E>` at `top - 920` of length `92`
    pointing at the buffer of the one at `top - 64`, the buffer holding `padW j`, its `Flushes` at `top - 896`
    holding `flushesKeccakRust` as of `NEXT = N0`, below the buffer. -/
def KV (env : Env) (top : Word) (N0 : Nat) (j : Nat) (M : MachineState) : Prop :=
  vecPtr M (top + 18446744073709550696#64) = vecPtr M (top + 18446744073709551552#64) ∧
    vecLen M (top + 18446744073709550696#64) = 92#64 ∧
    EListAt M (vecPtr M (top + 18446744073709550696#64)) (padW j) ∧
    FlIn env N0 M (top + 18446744073709550720#64) Model.flushesKeccakRust ∧
    N0 ≤ (vecPtr M (top + 18446744073709550696#64)).toNat

/-- **The loop's head with values**: `LInv`, the copied state at `top - 616`, `KV` with `25 - k` lanes stored, the
    end of the buffer in `x10`. -/
def LInvF (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (N0 : Nat) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  LInv env top ret regs m k R M ∧ WordsAt M (top + 18446744073709551000#64) outW ∧ KV env top N0 (25 - k) M ∧
    R .x10 = vecPtr M (top + 18446744073709551552#64) + 1472#64

theorem outW_length : outW.length = 25 :=
  Hash.KeccakHashP.length_keccakFRust (List.length_replicate ..)

/-- **One pass's stores** keep `KV` with one more lane, given the cursors. -/
theorem kv_step {M : MachineState} {top P a : Word} {N0 j : Nat} (h : KV env top N0 j M) (hj : j < 25)
    (hP : vecPtr M (top + 18446744073709551552#64) = P) (ha : a.toNat = P.toNat + 640 + 16 * j)
    (hal : P.toNat + 1472 < 2 ^ 64) (htl : 928 ≤ top.toNat) (hPt : P.toNat + 1472 ≤ top.toNat - 928)
    (v : Word) (hv : v = outW.getD j 0#64) :
    KV env top N0 (j + 1) ((M.setMem a v).setMem (a + 8#64) 0#64) := by
  obtain ⟨hp, hl, hE, hF, hN⟩ := h
  have q920 := top_sub (top := top) (c := 18446744073709550696#64) (k := 920) rfl (by omega)
  have q896 := top_sub (top := top) (c := 18446744073709550720#64) (k := 896) rfl (by omega)
  have q64 := top_sub (top := top) (c := 18446744073709551552#64) (k := 64) rfl (by omega)
  have e8 : (a + 8#64).toNat = a.toNat + 8 := toNat_add_ofNat (by omega)
  have kS : ∀ x : Word, top.toNat ≤ x.toNat + 928 → ((M.setMem a v).setMem (a + 8#64) 0#64).getMem x = M.getMem x :=
    fun x hx => by rw [get_ne (by omega), get_ne (by omega)]
  have ep : ∀ c : Word, c = top + 18446744073709550696#64 ∨ c = top + 18446744073709551552#64 →
      vecPtr ((M.setMem a v).setMem (a + 8#64) 0#64) c = vecPtr M c := fun c hc => by
    rcases hc with rfl | rfl
    · rw [vecPtr_eq, vecPtr_eq, kS _ (by rw [toNat_add_ofNat (by omega)]; omega)]
    · rw [vecPtr_eq, vecPtr_eq, kS _ (by rw [toNat_add_ofNat (by omega)]; omega)]
  rw [hp] at hE hN
  rw [hP] at hE hN
  refine ⟨by rw [ep _ (.inl rfl), ep _ (.inr rfl), hp], by rw [vecLen_eq, kS _ (by
    rw [toNat_add_ofNat (by omega)]; omega), ← vecLen_eq, hl], ?_, ?_, ?_⟩
  · rw [ep _ (.inl rfl), hp, hP, padW_succ, hv]
    exact Multilinear.EqKernelW.elist_set hE (by rw [padW_length]; omega) (by omega) e8 _ _
  · exact hF.keep (fun x hx => by rw [get_ne (by omega), get_ne (by omega)])
      (fun b l1 l2 => kS b (by omega))
  · rw [ep _ (.inl rfl), hp, hP]; exact hN

/-- The load cursor at pass `j` as an address. -/
theorem cur9 {top x : Word} {j : Nat} (htl : 928 ≤ top.toNat) (h : x.toNat + 616 = top.toNat + 8 * j) :
    x = top + 18446744073709551000#64 + BitVec.ofNat 64 (8 * j) := by
  have q616 := top_sub (top := top) (c := 18446744073709551000#64) (k := 616) rfl (by omega)
  have hx := x.isLt
  exact BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega), q616]; omega)

/-- `top - 64`'s pointer word lies below the stores. -/
theorem p56 {top : Word} (htl : 928 ≤ top.toNat) :
    (top + 18446744073709551552#64 + 8#64).toNat = top.toNat - 56 := by
  have q64 := top_sub (top := top) (c := 18446744073709551552#64) (k := 64) rfl (by omega)
  rw [toNat_add_ofNat (by omega), q64]; omega

set_option rv_sym.heap true in
/-- **The loop with values**, from its head to label 55. -/
theorem loopF {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState} {N0 : Nat}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 928 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (h55 : ∀ R M N, R .x2 = top + 18446744073709550688#64 → R .x8 = regs .x10 → Hi regs R →
      H29 env top ret regs m N M → KV env top N0 25 M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 111, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, LInvF env top ret regs m N0 k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 94, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (LInvF env top ret regs m N0) fun k R M hI ih => ?_
  obtain ⟨⟨N, P, r2, r8, hH, hI, hk, r12, r10, r11, r9, hNP, hPn, hP8⟩, hWs, hKV, r10'⟩ := hI
  have hlay := env.layout
  have htl := hW.top_le
  have hmN := hI.2.2.2.2.2.2
  have hN := hI.2.1.2.2
  have hx := hI.1.1.2.1
  have hge := hW.next_ge
  have hhe := hW.heapEnd_le
  have hPv : vecPtr M (top + 18446744073709551552#64) = P := by
    have h := r10.symm.trans r10'
    rw [← BitVec.add_sub_cancel P 1472#64, h, BitVec.add_sub_cancel]
  have b1 : 0x10000000 ≤ (R .x11).toNat := by omega
  have b2 : (R .x11).toNat + 16 ≤ 0x78000000 := by omega
  have b3 : (R .x11).toNat % 8 = 0 := by omega
  have hWM : Windows env top M := hW.after (hI.1.2.1) hI.1.1.1
  have q616 := top_sub (top := top) (c := 18446744073709551000#64) (k := 616) rfl (by omega)
  replace hI : True → H29 env top ret regs m N M := fun _ => hI
  replace hH : True → Hi regs R := fun _ => hH
  replace hKV : True → KV env top N0 (25 - k) M := fun _ => hKV
  replace hWs : True → WordsAt M (top + 18446744073709551000#64) outW := fun _ => hWs
  rv_introT r2
  rv_symT hp stop [94, 111]
  all_goals
    obtain ⟨k20, k21, k22, k23, k24, k25, k26, k27⟩ := hH trivial
    have hH' : ∀ (a1 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a28 a29 a30 a31 : Word),
        Hi regs (Tactic.rf (R .x0) a1 (top + 18446744073709550688#64) a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
          a16 a17 a18 a19 (R .x20) (R .x21) (R .x22) (R .x23) (R .x24) (R .x25) (R .x26) (R .x27) a28 a29 a30 a31) :=
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        ⟨by rw [Tactic.rf_get_x20]; exact k20, by rw [Tactic.rf_get_x21]; exact k21,
        by rw [Tactic.rf_get_x22]; exact k22, by rw [Tactic.rf_get_x23]; exact k23,
        by rw [Tactic.rf_get_x24]; exact k24, by rw [Tactic.rf_get_x25]; exact k25,
        by rw [Tactic.rf_get_x26]; exact k26, by rw [Tactic.rf_get_x27]; exact k27⟩
  · have hk0 : k = 0 := by
      have he := congrArg BitVec.toNat hc
      rw [r12, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at he
      omega
    subst hk0
    refine h55 _ _ N ?_ ?_ (hH' ..) (hI trivial) (hKV trivial)
    · rw [Tactic.rf_get_x2]
    · rw [Tactic.rf_get_x8]; exact r8
  all_goals
    have e1 : env.next (M.setMem (R .x11) (M.getMem (R .x9))) = env.next M :=
      Tactic.next_setMem (Tactic.ne_of_toNat (by omega))
    have H1 := fs_ok (a := R .x11) (v := M.getMem (R .x9)) hW hlim h16 (hI trivial) (by omega) (by omega)
    have e8 : (R .x11 + 8#64).toNat = (R .x11).toNat + 8 := toNat_add_ofNat (by omega)
    have H2 := fs_ok (a := R .x11 + 8#64) (v := 0#64) hW hlim h16 H1 (by omega) (by rw [e1]; omega)
    have hk0 : k ≠ 0 := fun h0 => hc_1 (by rw [r12, h0]; rfl)
    have hv : M.getMem (R .x9) = outW.getD (25 - k) 0#64 := by
      have hw := (hWs trivial).2 (25 - k) (by rw [outW_length]; omega)
      rw [List.getD_eq_getElem _ _ (by rw [outW_length]; omega), ← hw]
      rw [cur9 (by omega) (by omega : (R .x9).toNat + 616 = top.toNat + 8 * (25 - k))]
    have K2 := kv_step (hKV trivial) (by omega) hPv r11 (by omega) (by omega) (by omega) _ hv
    have hWs2 : WordsAt ((M.setMem (R .x11) (M.getMem (R .x9))).setMem (R .x11 + 8#64) 0#64)
        (top + 18446744073709551000#64) outW :=
      (hWs trivial).keep fun b hb => by
        unfold InRange at hb; rw [q616, outW_length] at hb; rw [get_ne (by omega), get_ne (by omega)]
  · have e2 : env.next ((M.setMem (R .x11) (M.getMem (R .x9))).setMem (R .x11 + 8#64) 0#64) = env.next M := by
      rw [Tactic.next_setMem (Tactic.ne_of_toNat (by omega)), e1]
    have ep : vecPtr ((M.setMem (R .x11) (M.getMem (R .x9))).setMem (R .x11 + 8#64) 0#64)
        (top + 18446744073709551552#64) = P := by
      have q56 := p56 (top := top) (by omega)
      rw [vecPtr_eq, get_ne (by omega), get_ne (by omega), ← vecPtr_eq, hPv]
    refine ih (k - 1) _ _ (by omega) ⟨?_, hWs2, by rw [show 25 - (k - 1) = 25 - k + 1 by omega]; exact K2, ?_⟩
    · refine ⟨N, P, ?_, ?_, hH' .., H2, by omega, ?_, ?_, ?_, ?_, hNP, by rw [e2]; exact hPn, hP8⟩
      · rw [Tactic.rf_get_x2]
      · rw [Tactic.rf_get_x8]; exact r8
      · rw [Tactic.rf_get_x12, r12, ← BitVec.ofNat_add_ofNat, BitVec.add_assoc,
          show (BitVec.ofNat 64 1 + 18446744073709551615#64 : Word) = 0#64 from rfl, BitVec.add_zero,
          show k - 1 + 1 = k by omega]
      · rw [Tactic.rf_get_x10]; exact r10
      · rw [Tactic.rf_get_x11, toNat_add_ofNat (by omega), r11]; omega
      · rw [Tactic.rf_get_x9, toNat_add_ofNat (by omega)]; omega
    · rw [Tactic.rf_get_x10, ep]; exact r10
  · exfalso
    have he := congrArg BitVec.toNat hc
    rw [r10, toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)] at he
    omega

end Rv64mc.Proof.Layout.TablesT
