/-
  Rv64mcFaithful.ProofF.Mem.Memmove.Bwd

  `memmove`'s backward copy, taken when `dst - src` (wrapping) is below `n`, so the destination starts inside the
  source (`bwd_ok`, from program counter 8): below 16 bytes a byte at a time from the end (`Bwd/Tail.lean`'s
  `sfx_ok`); else the bytes after the destination's last 8-byte boundary from the end (`loopE_ok`, at its head 30),
  then the doublewords as the source's alignment says (`mid_ok`, at 42: `alB_ok` for an aligned source, `Bwd/Mis.lean`'s
  `misB_ok` for a misaligned one), then the bytes before them. The legacy proof's parts
  (`Proof/Runtime/MemmoveBwdT.lean`) at the faithful template's program counters.

  ## Main definitions

  * `EInv`

  ## Main results

  * `mid_ok`, `loopE_ok`, `bwd_ok`
-/

import Rv64mcFaithful.ProofF.Mem.Memmove.Bwd.Mis

namespace Rv64mc.ProofF.Mem.Memmove

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.ProofF.Shared
open Rv64mc.Proof.Runtime.CopyT (bat toNat_and_not7)
open Rv64mc.Proof.Runtime.MoveT (Regs Regs.upd toNat_dec extractByte_zext_getByte)
open scoped Rv64mc.Proof.Runtime.MoveT
open Rv64mc.GenF.CompilerBuiltins.Mem.Memmove (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {regs : Reg → Word} {m : MachineState}

/-! ## The prefix and the entry -/

/-- After the prefix, the bytes from `jw = n - nt` on copied, the destination's end `jw` 8-byte aligned: the
    doublewords, by the source's alignment. -/
theorem mid_ok (hp : p[i]? = some (tmpl L)) (F : FxB env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : CopyCont env p Q ret top rest regs m) (hsp : regs .x2 = top) {jw nt : Nat} {r : Reg → Word}
    {M : MachineState} (hR : Regs ret top regs r)
    (hI : BInv env top (regs .x10) (regs .x11) (regs .x12).toNat (regs .x8) m M jw)
    (hn : jw + nt = (regs .x12).toNat) (hnt : nt < 8) (h16n : 16 ≤ (regs .x12).toNat)
    (hd8 : ((regs .x10).toNat + jw) % 8 = 0) (h13 : (r .x13).toNat = (regs .x10).toNat + jw)
    (h14 : (r .x14).toNat = (regs .x11).toNat + (regs .x12).toNat) (h15 : (r .x15).toNat = nt)
    (h5 : r .x5 = 0#64 - BitVec.ofNat 64 nt) (h11 : (r .x11).toNat = (regs .x11).toNat)
    (h12 : (r .x12).toNat = (regs .x12).toNat) (h17 : (r .x17).toNat = (regs .x10).toNat + (regs .x12).toNat) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 42, ret, top⟩ :: rest, r, M⟩ := by
  copy_facts F hI.1.1
  have hx2 := hR.2.1
  have hnt' : (BitVec.ofNat 64 nt).toNat = nt := by rw [BitVec.toNat_ofNat]; omega
  have hA : (r .x14 + r .x5).toNat = (regs .x11).toNat + jw := by
    rw [h5, toNat_add_neg (by omega), hnt']; omega
  have hB : (r .x12 - r .x15).toNat = jw := by rw [BitVec.toNat_sub]; omega
  have hW8 := toNat_and_not7 (r .x12 - r .x15)
  rw [hB] at hW8
  have hW8' : (r .x12 - r .x15 &&& 18446744073709551608#64) = BitVec.ofNat 64 (jw - jw % 8) :=
    BitVec.eq_of_toNat_eq (by rw [hW8, BitVec.toNat_ofNat]; omega)
  have hC : (r .x13 - (r .x12 - r .x15 &&& 18446744073709551608#64)).toNat = (regs .x10).toNat + jw % 8 := by
    rw [BitVec.toNat_sub, hW8]; omega
  have ho := Proof.Runtime.Alloc.and7 (r .x14 + r .x5)
  rw [hA] at ho
  have hM : Mid regs (updReg (updReg (updReg (updReg (updReg (updReg r .x14 (r .x14 + r .x5)) .x15
      (r .x12 - r .x15)) .x7 (r .x12 - r .x15 &&& 18446744073709551608#64)) .x6 (r .x14 + r .x5 &&& 7#64)) .x16
      (0#64 - (r .x12 - r .x15 &&& 18446744073709551608#64))) .x7
      (r .x13 - (r .x12 - r .x15 &&& 18446744073709551608#64))) jw := by
    refine ⟨?_, ?_, ?_, ?_, hd8, by omega, by omega⟩ <;> tnorm
    · exact h13
    · exact hA
    · exact hB
    · rw [hW8']
  have hR' : True → Regs ret top regs r := fun _ => hR
  have hM' : True → _ := fun _ => hM
  clear hR hM
  rv_symTH hp stop [56, 204] with [hx2]
  · have hc' : ((regs .x11).toNat + jw) % 8 = 0 := by rw [← ho, hc]; rfl
    have hR := hR' trivial
    refine alB_ok hp F hk hsp (jw := jw) (by regs_ok hR) (hM' trivial) hI ?_ ?_ hc'
    all_goals tnorm
    exacts [hC, h11]
  · have hc' : ¬ ((regs .x11).toNat + jw) % 8 = 0 := fun h => hc (BitVec.eq_of_toNat_eq (by rw [ho, h]; rfl))
    have hR := hR' trivial
    refine misB_ok hp F hk hsp (jw := jw) (o := ((regs .x11).toNat + jw) % 8) (nt := nt) (by regs_ok hR)
      (hM' trivial) hI (by omega) (by omega) rfl ?_ ?_ ?_ ?_ ?_ h5 hnt hn
    all_goals tnorm
    exacts [hC, ho, h11, h12, by omega]

/-- The prefix's loop at its head, the bytes from `j` on copied: `x6` one past the next destination byte, `x16` the
    next source byte, `x13` the destination's last 8-byte boundary, `jw` bytes on. -/
def EInv (env : EnvH) (ret top : Word) (regs : Reg → Word) (m : MachineState) (jw nt j : Nat) (r : Reg → Word)
    (M : MachineState) : Prop :=
  Regs ret top regs r ∧ BInv env top (regs .x10) (regs .x11) (regs .x12).toNat (regs .x8) m M j ∧
    (r .x6).toNat = (regs .x10).toNat + j ∧ (r .x16).toNat + 1 = (regs .x11).toNat + j ∧
    (r .x13).toNat = (regs .x10).toNat + jw ∧ jw < j ∧ j ≤ (regs .x12).toNat ∧
    jw + nt = (regs .x12).toNat ∧ nt < 8 ∧ 16 ≤ (regs .x12).toNat ∧ ((regs .x10).toNat + jw) % 8 = 0 ∧
    (r .x14).toNat = (regs .x11).toNat + (regs .x12).toNat ∧ (r .x15).toNat = nt ∧
    r .x5 = 0#64 - BitVec.ofNat 64 nt ∧ (r .x11).toNat = (regs .x11).toNat ∧ (r .x12).toNat = (regs .x12).toNat ∧
    (r .x17).toNat = (regs .x10).toNat + (regs .x12).toNat

/-- The prefix, a byte at a time from its end. -/
theorem loopE_ok (hp : p[i]? = some (tmpl L)) (F : FxB env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : CopyCont env p Q ret top rest regs m) (hsp : regs .x2 = top) (jw nt : Nat) :
    ∀ j r M, EInv env ret top regs m jw nt j r M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 30, ret, top⟩ :: rest, r, M⟩ := by
  refine Total.loop (I := rvIsa) (EInv env ret top regs m jw nt) fun j r M hE ih => ?_
  obtain ⟨hR, hI, h6, h16, h13, hjw, hjn, hn, hnt, h16n, hd8, h14, h15, -, h11, h12, h17⟩ := id hE
  copy_facts F hI.1.1
  have hx2 := hR.2.1
  have hv : extractByte ((M.getByte (r .x16)).zeroExtend 64) 0 = bat m ((regs .x11).toNat + (j - 1)) := by
    rw [extractByte_zext_getByte, show (r .x16).toNat = (regs .x11).toNat + (j - 1) by omega]
    exact F.read hI (by omega) (by omega) (by omega)
  have h6' : (r .x6 + 0xffffffffffffffff#64).toNat = (regs .x10).toNat + (j - 1) := by
    rw [toNat_dec (by omega)]; omega
  have hI0 : BInv env top (regs .x10) (regs .x11) (regs .x12).toNat (regs .x8) m M (j - 1 + 1) := by
    rwa [Nat.sub_add_cancel (by omega)]
  have hI' := hI0.byte F.toCopyFx h6' (by omega) hv
  have h5 := hE.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h5' : True → _ := fun _ => h5
  have hR' : True → Regs ret top regs r := fun _ => hR
  clear hE hI0 hR h5
  rv_symTH hp stop [42] with [hx2]
  · have hc' := BitVec.lt_def.1 hc
    rw [h6'] at hc'
    clear hc
    have hR := hR' trivial
    refine ih (j - 1) _ _ (by omega) ⟨by regs_ok hR, hI', ?_, ?_, ?_, by omega, by omega, hn, hnt, h16n, hd8,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals tnorm
    · exact h6'
    · rw [toNat_dec (by omega)]; omega
    · exact h13
    · exact h14
    · exact h15
    · exact h5' trivial
    · exact h11
    · exact h12
    · exact h17
  · have hc' := BitVec.le_def.1 hc
    rw [h6'] at hc'
    clear hc
    have hR := hR' trivial
    have e : j - 1 = jw := by clear * - hc' h13 hjw; omega
    rw [e] at hI'
    refine mid_ok hp F hk hsp (jw := jw) (nt := nt) (by regs_ok hR) hI' hn hnt h16n hd8 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals tnorm
    exacts [h13, h14, h15, h5' trivial, h11, h12, h17]

/-- **The backward copy**, from its first instruction after `memmove`'s choice of direction, nothing copied yet. -/
theorem bwd_ok (hp : p[i]? = some (tmpl L)) (F : FxB env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : CopyCont env p Q ret top rest regs m) (hsp : regs .x2 = top) {r : Reg → Word} {M : MachineState}
    (hR : Regs ret top regs r)
    (hI : BInv env top (regs .x10) (regs .x11) (regs .x12).toNat (regs .x8) m M (regs .x12).toNat)
    (h11 : r .x11 = regs .x11) (h12 : r .x12 = regs .x12) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 8, ret, top⟩ :: rest, r, M⟩ := by
  copy_facts F hI.1.1
  have hx2 := hR.2.1
  have h10 := hR.2.2.2
  have e10 := congrArg BitVec.toNat h10
  have e11 := congrArg BitVec.toNat h11
  have e12 := congrArg BitVec.toNat h12
  have hdn := F.dn
  have hD : (r .x10 + r .x12).toNat = (regs .x10).toNat + (regs .x12).toNat := by rw [BitVec.toNat_add]; omega
  have hS : (r .x11 + r .x12).toNat = (regs .x11).toNat + (regs .x12).toNat := by rw [BitVec.toNat_add]; omega
  have hN7 := Proof.Runtime.Alloc.and7 (r .x10 + r .x12)
  have hNw := toNat_and_not7 (r .x10 + r .x12)
  rw [hD] at hN7 hNw
  have h16 : (16#64 : Word).toNat = 16 := rfl
  have hR' : True → Regs ret top regs r := fun _ => hR
  clear hR
  rv_symTH hp stop [30, 42, 344] with [hx2]
  · have hc' := BitVec.lt_def.1 hc
    clear hc
    have hR := hR' trivial
    refine sfx_ok hp F hk hsp (c := (regs .x12).toNat) (by regs_ok hR) hI ?_ ?_ ?_ le_rfl
    all_goals tnorm
    exacts [hD, hS, e12]
  · have hc' := BitVec.le_def.1 hc
    have hc1 := BitVec.le_def.1 hc_1
    rw [hNw, hD] at hc'
    clear hc hc_1
    have hR := hR' trivial
    have h0 : ((regs .x10).toNat + (regs .x12).toNat) % 8 = 0 := by omega
    have hx15 : (r .x10 + r .x12 &&& 7#64) = BitVec.ofNat 64 0 :=
      BitVec.eq_of_toNat_eq (by rw [hN7, h0]; rfl)
    refine mid_ok hp F hk hsp (jw := (regs .x12).toNat) (nt := 0) (by regs_ok hR) hI (by omega) (by omega)
      (by rw [e12] at hc1; exact hc1) h0 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals tnorm
    · rw [hNw]; omega
    · exact hS
    · rw [hN7]; omega
    · rw [hx15]
    · exact e11
    · exact e12
    · exact hD
  · have hc' := BitVec.lt_def.1 hc
    have hc1 := BitVec.le_def.1 hc_1
    rw [hNw, hD] at hc'
    clear hc hc_1
    have hR := hR' trivial
    have hI0 : BInv env top (regs .x10) (regs .x11) (regs .x12).toNat (regs .x8) m M
        ((regs .x12).toNat - ((regs .x10).toNat + (regs .x12).toNat) % 8 + ((regs .x10).toNat +
          (regs .x12).toNat) % 8) := by rwa [Nat.sub_add_cancel (by omega)]
    refine loopE_ok hp F hk hsp ((regs .x12).toNat - ((regs .x10).toNat + (regs .x12).toNat) % 8)
      (((regs .x10).toNat + (regs .x12).toNat) % 8) (regs .x12).toNat _ _ ⟨by regs_ok hR, hI, ?_, ?_, ?_,
      by omega, le_rfl, by omega, by omega, by rw [e12] at hc1; exact hc1, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals tnorm
    · exact hD
    · rw [toNat_dec (by omega), hS]; omega
    · rw [hNw]; omega
    · exact hS
    · exact hN7
    · rw [show (r .x10 + r .x12 &&& 7#64) = BitVec.ofNat 64 (((regs .x10).toNat + (regs .x12).toNat) % 8) from
        BitVec.eq_of_toNat_eq (by rw [hN7, BitVec.toNat_ofNat]; omega)]
    · exact e11
    · exact e12
    · exact hD

end Rv64mc.ProofF.Mem.Memmove
