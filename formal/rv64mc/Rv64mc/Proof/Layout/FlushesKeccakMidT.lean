/-
  Rv64mc.Proof.Layout.FlushesKeccakMidT

  The parts of `flushes_keccak` (function 187) around its pushes. After `alloc` (`AMem`: the block `B` of 288 bytes
  at `NEXT`), the header `(12, B, 0)` is stored at `top - 128` (`hdr`) and `reserve` called on it; its capacity
  suffices, so the header is unchanged (`res_pre`, `res_post`) and the pushes start from `PMem 0` (`pRes`).

  ## Main definitions

  * `RPre`, `RPost`, `AMem`, `hdr`

  ## Main results

  * `hdr_ok`, `res_pre`, `res_post`, `pRes`
-/

import Rv64mc.Proof.Layout.FlushesKeccakPushT
import Rv64mc.Proof.Runtime.ReserveT

namespace Rv64mc.Proof.Layout.FlushesKeccakMidT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Runtime.SavedT (MemOk Saved)
open Rv64mc.Proof.Layout.FormReprT (FormT)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub fkeep)
open Rv64mc.Proof.Layout.FlushesKeccakBaseT
open Rv64mc.Proof.Layout.FlushesKeccakPushT
open Rv64mc.Gen.Verifier.Layout.FlushesKeccak (Link tmpl)

variable {env : Env}

/-- `reserve`'s precondition, sealed so that the executor leaves it as one goal. -/
@[irreducible] def RPre (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  ReservePre env 8 24 regs m ∧ VecT env m (regs .x10) 24

/-- `reserve`'s postcondition, sealed so that the executor keeps it as one hypothesis. -/
@[irreducible] def RPost (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  ReservePost env 24 regs m r' m' ∧ VecT env m' (regs .x10) 24

/-- **After `alloc`** (label 29): the saved words, `sret` saved, the `Flushes` with its footprint below `N ≤ B`, the
    block `B` of 288 bytes ending at `NEXT`, allocated since the entry. -/
def AMem (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (B : Word) (N : Nat)
    (M : MachineState) : Prop :=
  MemOk env top Tactic.F cs (vs ret regs) m M ∧ M.getMem (top + 18446744073709550384#64) = regs .x10 ∧
    KInv env m (top + 18446744073709550416#64) N M ∧ N ≤ B.toNat ∧ (env.next m).toNat ≤ B.toNat ∧
    B.toNat % 8 = 0 ∧ B.toNat + 288 = (env.next M).toNat

/-- The header `(12, B, 0)` at `top - 128` (instructions 30 to 32). -/
def hdr (M : MachineState) (top B : Word) : MachineState :=
  ((M.setMem (top + 18446744073709551488#64) 12#64).setMem (top + 18446744073709551496#64) B).setMem
    (top + 18446744073709551504#64) 0#64

/-- The header's stores keep every other word, and `AMem` but for the stored words. -/
theorem hdr_ok {m M : MachineState} {top ret B : Word} {regs : Reg → Word} {N : Nat} (hW : Windows env top m)
    (hlim : env.stackLimit.toNat + 1248 ≤ top.toNat) (hA : AMem env top ret regs m B N M) :
    (∀ x : Word, (x.toNat < top.toNat - 128 ∨ top.toNat - 104 ≤ x.toNat) →
      (hdr M top B).getMem x = M.getMem x) ∧
      MemOk env top Tactic.F cs (vs ret regs) m (hdr M top B) ∧ env.next (hdr M top B) = env.next M ∧
      (hdr M top B).getMem (top + 18446744073709551488#64) = 12#64 ∧
      (hdr M top B).getMem (top + 18446744073709551496#64) = B ∧
      (hdr M top B).getMem (top + 18446744073709551504#64) = 0#64 := by
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨-, -, -, t128, t120, t112, -⟩ := pnat (top := top) (by omega)
  have kh : ∀ x : Word, (x.toNat < top.toNat - 128 ∨ top.toNat - 104 ≤ x.toNat) →
      (hdr M top B).getMem x = M.getMem x :=
    fun x hx => by unfold hdr; rw [get_ne (by omega), get_ne (by omega), get_ne (by omega)]
  obtain ⟨A1, n1⟩ := hA.1.slot (K := 104) (F := 1248) (a := top + 18446744073709551488#64) (v := 12#64)
    Runtime.SavedT.slots_le hlim (by omega) (by omega)
  obtain ⟨A2, n2⟩ := A1.slot (K := 104) (F := 1248) (a := top + 18446744073709551496#64) (v := B)
    Runtime.SavedT.slots_le hlim (by omega) (by omega)
  obtain ⟨A3, n3⟩ := A2.slot (K := 104) (F := 1248) (a := top + 18446744073709551504#64) (v := 0#64)
    Runtime.SavedT.slots_le hlim (by omega) (by omega)
  refine ⟨kh, A3, by unfold hdr; rw [n3, n2, n1], ?_, ?_, ?_⟩
  · unfold hdr; rw [get_ne (by omega), get_ne (by omega), MachineState.getMem_setMem_eq]
  · unfold hdr; rw [get_ne (by omega), MachineState.getMem_setMem_eq]
  · unfold hdr; rw [MachineState.getMem_setMem_eq]

/-- **`reserve`'s precondition** on the header `(12, B, 0)`. -/
theorem res_pre {m M : MachineState} {top ret B : Word} {regs R' : Reg → Word} {N : Nat} (hW : Windows env top m)
    (hlim : env.stackLimit.toNat + 1248 ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hA : AMem env top ret regs m B N M)
    (r2 : R' .x2 = top + 18446744073709550368#64) (r10 : R' .x10 = top + 18446744073709551488#64) :
    RPre env R' (hdr M top B) := by
  have hlay := env.layout
  have htl := hW.top_le
  have hge := hW.next_ge
  obtain ⟨-, -, -, t128, t120, t112, -, -, t1248⟩ := pnat (top := top) (by omega)
  obtain ⟨-, A3, n3, w0, w8, w16⟩ := hdr_ok hW hlim hA
  have hx := A3.1.2.1
  have hBn := hA.2.2.2.2.2.2
  have hmB := hA.2.2.2.2.1
  obtain ⟨c0, c8, v0, v8, v16⟩ := Runtime.SavedT.hdr_at top 18446744073709551488#64 (hdr M top B)
  have e8 : (18446744073709551488#64 : Word) + 8#64 = 18446744073709551496#64 := rfl
  have e16 : (18446744073709551488#64 : Word) + 16#64 = 18446744073709551504#64 := rfl
  rw [e8] at c8 v8
  rw [e16] at v16
  unfold RPre ReservePre GrowPre
  rw [r2, r10, c0, c8, v0, v16, w0, w8, w16]
  have hbuf : BufT env (hdr M top B) 12#64 B 24 :=
    .inr ⟨by omega, by unfold Env.Live; rw [n3]; simp only [BitVec.toNat_ofNat]; omega, hA.2.2.2.2.2.1⟩
  refine ⟨⟨⟨.inr (by omega), by simp only [Layouts.Vec.byteSize]; omega⟩,
    ⟨⟨.inr (by omega), by simp only [Layouts.RawVecInner.byteSize]; omega⟩, by omega,
      by omega, by omega, .inr (by unfold Env.Live; rw [n3]; simp only [BitVec.toNat_ofNat]; omega), by decide⟩,
    by decide⟩, ⟨.inr ⟨by omega, by simp only [Layouts.Vec.byteSize]; omega⟩,
    ⟨.inr ⟨by omega, by simp only [Layouts.RawVecInner.byteSize]; omega⟩, by omega,
      by rw [c0, c8, w0, w8]; exact hbuf, by rw [c0, w0]; decide⟩, by rw [v0, v16, w0, w16]; decide⟩⟩

/-- **After `reserve`**: the header unchanged (its capacity sufficed), so `PMem 0`, and the pointer and length it
    reads. -/
theorem res_post {m M m1 : MachineState} {top ret B : Word} {regs R' r1 : Reg → Word} {N : Nat}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 1248 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hA : AMem env top ret regs m B N M) (r10 : R' .x10 = top + 18446744073709551488#64) (r11 : R' .x11 = 12#64)
    (hf : env.Frame (top + 18446744073709550368#64) (GrowOut R' (hdr M top B)) (hdr M top B) m1)
    (hst : env.Static m1) (hpost : RPost env R' (hdr M top B) r1 m1) (hc : m1.code = (hdr M top B).code) :
    PMem env top ret regs m B N 0 m1 ∧ m1.getMem (top + 18446744073709551496#64) = B ∧
      m1.getMem (top + 18446744073709551504#64) = 0#64 := by
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨-, -, -, t128, t120, t112, t1232, t1200, t1248⟩ := pnat (top := top) (by omega)
  obtain ⟨kh, A3, n3, w0, w8, w16⟩ := hdr_ok hW hlim hA
  obtain ⟨hM, hsr, hK, hNB, hmB, hB8, hBn⟩ := hA
  have hx := A3.1.2.1
  have hxM : (env.next M).toNat ≤ env.heapEnd.toNat := by rw [← n3]; exact hx
  have n1 := hf.1
  have x1 := hf.2.1
  have hKN := hK.2.2
  have n1' : (env.next M).toNat ≤ (env.next m1).toNat := by rw [← n3]; exact n1
  have ho : ∀ x : Word, GrowOut R' (hdr M top B) x → top.toNat - 128 ≤ x.toNat ∧ x.toNat < top.toNat - 104 :=
    fun x hx' => by
      have := Multilinear.SelectorPoint.grow_in r10 (by omega) hx'; unfold InRange at this; omega
  have kp : ∀ x : Word, (x.toNat < top.toNat - 128 ∨ top.toNat - 104 ≤ x.toNat) →
      (top.toNat - 1248 ≤ x.toNat ∨ x.toNat < (env.next M).toNat) → m1.getMem x = M.getMem x := fun x l1 l2 => by
    rw [← kh x l1]
    exact fkeep hf (by rcases l2 with h | h <;> omega) (by rw [n3]; rcases l2 with h | h <;> omega)
      (fun h => by rw [h] at l2; omega) fun h => by have := ho x h; omega
  obtain ⟨c0, c8, v0, v8, v16⟩ := Runtime.SavedT.hdr_at top 18446744073709551488#64 (hdr M top B)
  obtain ⟨-, -, u0, u8, u16⟩ := Runtime.SavedT.hdr_at top 18446744073709551488#64 m1
  have e8 : (18446744073709551488#64 : Word) + 8#64 = 18446744073709551496#64 := rfl
  have e16 : (18446744073709551488#64 : Word) + 16#64 = 18446744073709551504#64 := rfl
  rw [e8] at v8 u8
  rw [e16] at v16 u16
  unfold RPost ReservePost at hpost
  rw [r10, r11] at hpost
  obtain ⟨⟨hl, hcp, -⟩, -⟩ := hpost
  obtain ⟨hc12, hp8⟩ := hcp (by rw [v0, v16, w0, w16]; decide)
  rw [u0, v0, w0] at hc12
  rw [u8, v8, w8] at hp8
  rw [u16, v16, w16] at hl
  have hM1 : MemOk env top Tactic.F cs (vs ret regs) m m1 :=
    A3.call (K := 104) (Runtime.SavedT.slots_le) (by omega) (by omega) hf hc hst
      (fun x hx' => by have := ho x hx'; exact Tactic.mw_stack ⟨by omega, by omega⟩)
      (fun x l1 l2 => fkeep hf (.inr (by omega)) (.inr (by omega)) (fun h => by rw [h] at l1; omega)
          fun h => by have := ho x h; omega)
  refine ⟨⟨hM1, by rw [kp (top + 18446744073709550384#64) (.inl (by omega)) (.inl (by omega))]; exact hsr, ?_, hNB,
    hmB, hB8, by omega, ?_, hp8, hl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩, hp8, hl⟩
  · exact hK.keep (.inr ⟨by omega, by omega⟩) (by omega) (by omega)
      (fun x l1 l2 => kp x (.inl (by omega)) (.inl (by omega)))
      (fun x l1 => kp x (.inl (by omega)) (.inr (by omega)))
  · exact hc12

set_option rv_sym.heap true in
/-- **From label 29** (pc 59): the header `(12, B, 0)`, `reserve`, the pointer and length read, then `push0`. -/
theorem pRes {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needR : Nat} (hnR : 1248 + needR ≤ need)
    (hres : HoldsT env p L.reserve.idx needR (RPre env) (RPost env) GrowOut AbortStop)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {B : Word} {N : Nat} (hk : PCont env p i Q ret top rest regs m B N 0 0#64 79 (fun _ => True)) :
    ∀ R M, R .x2 = top + 18446744073709550368#64 → R .x10 = B → AMem env top ret regs m B N M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 59, ret, top⟩ :: rest, R, M⟩ := by
  intro R M r2 r10 hA
  subst r10
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hA.1.2.1 hA.1.1.1
  obtain ⟨-, A3, -⟩ := hdr_ok hW hlim hA
  replace hA : True → AMem env top ret regs m (R .x10) N M := fun _ => hA
  replace A3 : True → MemOk env top Tactic.F cs (vs ret regs) m (hdr M top (R .x10)) := fun _ => A3
  rv_introT r2
  rv_symT hp stop [79] with [hL, hnR] using [hres]
  · exact (A3 trivial).2.2.1
  · exact (hA trivial).1.1.2.1
  · exact res_pre hW hlim h16 (hA trivial) rfl rfl
  obtain ⟨hP, e9, e8⟩ := res_post hW hlim h16 (hA trivial) rfl rfl hret1_14 hret1_15 hret1_16 hret1_17
  exact hk _ _ (by rw [Tactic.rf_get_x2]) (by rw [Tactic.rf_get_x9]; exact e9) (by rw [Tactic.rf_get_x8]; exact e8)
    trivial hP

end Rv64mc.Proof.Layout.FlushesKeccakMidT
