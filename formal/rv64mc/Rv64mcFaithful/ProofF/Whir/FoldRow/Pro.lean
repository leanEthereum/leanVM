/-
  Rv64mcFaithful.ProofF.Whir.FoldRow.Pro

  **`fold_row`'s prologue** (labels 0 to 67, and 920 to 921 with no round): the thirteen saves, `x` and the header's
  address spilled, the masks of the inlined carry-less product built (the class mask `0x8888…` loaded from the
  image's static data, `d_c8_d07a1b83`), the rounds' end, the length and the buffer's pointer plus `8` and `16`
  spilled: the outer loop's head at round `0`; with no round, the length spilled and on to the assert.

  ## Main results

  * `pro`
-/

import Rv64mcFaithful.ProofF.Whir.FoldRow.Defs

namespace Rv64mc.ProofF.Whir.FoldRow

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Proof.Whir.FoldRowW (cur)
open Rv64mc.GenF.Verifier.Whir.FoldRow (Link tmpl)

/-- A word below the frame is none of the frame's slots `top + c`, `c` the word `-k` for `k ≤ 0x200`. -/
theorem top_slot_ne {top a c : Word} (hc : 2 ^ 64 - 0x200 ≤ c.toNat) (ht : 0x200 ≤ top.toNat)
    (ha : a.toNat + 0x200 < top.toNat) : a ≠ top + c := fun h => by
  have e : (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := by
    rw [BitVec.toNat_add]; have := c.isLt; omega
  have := congrArg BitVec.toNat h
  omega

theorem shl5 (n : Nat) : BitVec.ofNat 64 n <<< 5 = BitVec.ofNat 64 (32 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

-- one executor run of 70 instructions with four namings, and the frame's 28 slots read back on both paths
set_option maxHeartbeats 450000 in
set_option rv_sym.heap true in
theorem pro {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hd : (L.d_c8_d07a1b83.addr, 0x8888888888888888#64) ∈ env.data) {Q : State rvIsa → Prop}
    {ret top P : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState} {n0 : Nat} {values : List E}
    {rs : List FoldRound} (hlim : env.stackLimit.toNat + 0x200 ≤ top.toNat) (hal : top.toNat % 16 = 0)
    (hW : WindowsH env top m) (hS : env.Static m) (h1 : regs .x1 = ret) (h2 : regs .x2 = top)
    (h13 : regs .x13 = BitVec.ofNat 64 rs.length) (hrl : 32 * rs.length < 2 ^ 64)
    (hhd : top.toNat ≤ (regs .x10).toNat) (hh24 : (regs .x10).toNat + 24 ≤ 0xc0000000) (hh8 : (regs .x10).toNat % 8 = 0)
    (hptr : m.getMem (regs .x10 + 8#64) = P) (hlen : m.getMem (regs .x10 + 16#64) = BitVec.ofNat 64 values.length)
    (hPt : 0 < values.length → P.toNat + 16 * values.length ≤ env.alloc.top) (hB : BufE m P values)
    (hout : ∀ R M, OutI env top ret P regs m n0 values rs 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 144, ret, top⟩ :: rest, R, M⟩)
    (hex : ∀ R M, ExI env top ret P regs m n0 (rs.foldl (Model.foldRowRound (BF64.ofBitVec (regs .x11))) values)
      R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1844, ret, top⟩ :: rest, R, M⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 0, ret, top⟩ :: rest, regs, m⟩ := by
  rw [← hL.d_c8_d07a1b83] at hd
  have hsl := hW.stackLimit_ge
  have hht := hW.heapEnd_le
  have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
  have hR := And.intro h1 (And.intro h2 h13)
  rv_introT hR
  rv_symTH hp stop [42, 1844] with [hL, hlim]
  have hF0 : FrameW (BW env top P n0) m m := fun _ _ => rfl
  · have hz : rs = [] := List.eq_nil_of_length_eq_zero (by
      have := congrArg BitVec.toNat hc
      simp only [BitVec.toNat_ofNat] at this
      omega)
    subst hz
    refine hex _ _ ⟨rfl, ?_, ?_, by simp only [MachineState.code_setMem], by rv_staticTH, by rv_frameTH⟩
    · show BufE _ P values
      refine BufE.frame hB (W := fun a => env.stackLimit.toNat ≤ a.toNat) (fun a ha => ?_) fun t ht => ?_
      · simp only at ha
        simp (disch := exact top_slot_ne (by decide) (by omega) (by omega)) only
          [MachineState.getMem_setMem_ne]
      · simp only [GenF.Layouts.E.c0, GenF.Layouts.E.c1, BitVec.add_zero]
        have hPt' := hPt (by omega)
        have pk : (P + BitVec.ofNat 64 (16 * t)).toNat = P.toNat + 16 * t := toNat_add_ofNat (by omega)
        have pk8 : (P + BitVec.ofNat 64 (16 * t) + 8#64).toNat = P.toNat + 16 * t + 8 := by
          rw [toNat_add_ofNat (by rw [pk]; omega), pk]
        exact ⟨fun h => by omega, fun h => by omega⟩
    · refine FrameAt.of ?_
      simp only [saves, List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil,
        IsEmpty.forall_iff, implies_true, and_true, List.foldl_nil]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals (rv_mem; try rfl)
      exact hlen
  refine total_upd .x13 (v := regs .x12 + BitVec.ofNat 64 (32 * rs.length)) ?_ ?_
  · rv_mem
    rw [shl5]
  rv_symTH hp stop [48] with [hL, hlim]
  all_goals try first | exact (hW.data_ok _ hd).1 | exact (hW.data_ok _ hd).2
  refine total_upd .x19 (v := 0x8888888888888888#64) ?_ ?_
  · rv_mem
    rw [getMem_data hd]
    rv_staticTH
  rv_symTH hp stop [58] with [hL, hlim]
  refine total_upd .x14 (v := P) ?_ ?_
  · rv_mem
    exact hptr
  rv_symTH hp stop [72] with [hL, hlim]
  refine total_upd .x10 (v := BitVec.ofNat 64 values.length) ?_ ?_
  · rv_mem
    exact hlen
  rv_symTH hp stop [144] with [hL, hlim]
  refine hout _ _ ⟨?r2, ?r12, ⟨?m1, ?m2, ?m3, ?m4, ?m5, ?m6, ?m7⟩, ?hk, ?buf, ?fr,
    by simp only [MachineState.code_setMem], by rv_staticTH, by rv_frameTH⟩
  case hk =>
    by_contra hn
    exact hc (by rw [show rs.length = 0 by omega])
  case buf =>
    show BufE _ P values
    refine BufE.frame hB (W := fun a => env.stackLimit.toNat ≤ a.toNat) (fun a ha => ?_) fun t ht => ?_
    · simp only at ha
      simp (disch := exact top_slot_ne (by decide) (by omega) (by omega)) only
        [MachineState.getMem_setMem_ne]
    · simp only [GenF.Layouts.E.c0, GenF.Layouts.E.c1, BitVec.add_zero]
      have hPt' := hPt (by omega)
      have pk : (P + BitVec.ofNat 64 (16 * t)).toNat = P.toNat + 16 * t := toNat_add_ofNat (by omega)
      have pk8 : (P + BitVec.ofNat 64 (16 * t) + 8#64).toNat = P.toNat + 16 * t + 8 := by
        rw [toNat_add_ofNat (by rw [pk]; omega), pk]
      exact ⟨fun h => by omega, fun h => by omega⟩
  case fr =>
    refine FrameAt.of ?_
    simp only [outL, saves, base, List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (rv_mem; rfl)
  case r12 => rv_mem; simp
  all_goals (rv_mem; rfl)

end Rv64mc.ProofF.Whir.FoldRow
