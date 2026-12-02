/-
  Rv64mcFaithful.ProofF.Mem.Memmove.Fwd

  `memmove`'s forward copy, taken when `dst - src` (wrapping) is at least `n` (`fwd_ok`, from program counter 118):
  below 16 bytes a byte at a time (`Fwd/Tail.lean`'s `loopD_ok`); else the bytes up to the destination's first
  8-byte boundary (`loopA_ok`, at its head 136), then the doublewords as the source's alignment says (`words_ok`, at
  148: `loopC_ok` for an aligned source, `Fwd/Mis.lean`'s `endPartial_ok` for a misaligned one), then the last
  bytes. The legacy proof's parts (`Proof/Runtime/MemmoveFwdT.lean`) at the faithful template's program counters.

  ## Main definitions

  * `AInv`

  ## Main results

  * `words_ok`, `loopA_ok`, `fwd_ok`
-/

import Rv64mcFaithful.ProofF.Mem.Memmove.Fwd.Mis

namespace Rv64mc.ProofF.Mem.Memmove

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.ProofF.Shared
open Rv64mc.Proof.Runtime.CopyT (bat toNat_and_not7 toNat_neg_and7)
open Rv64mc.Proof.Runtime.MoveT (Regs Regs.upd toNat_dec extractByte_zext_getByte)
open scoped Rv64mc.Proof.Runtime.MoveT
open Rv64mc.GenF.CompilerBuiltins.Mem.Memmove (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {regs : Reg → Word} {m : MachineState}

/-- With the destination aligned after `j` bytes: the doublewords, by the source's alignment. -/
theorem words_ok (hp : p[i]? = some (tmpl L)) (F : FxF env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : CopyCont env p Q ret top rest regs m) (hsp : regs .x2 = top) {j : Nat} {r : Reg → Word} {M : MachineState}
    (hR : Regs ret top regs r) (hI : FInv env top (regs .x10) (regs .x11) (regs .x12).toNat (regs .x8) m M j)
    (h13 : (r .x13).toNat = j) (h14 : (r .x14).toNat = (regs .x10).toNat + j) (ha14 : (r .x14).toNat % 8 = 0)
    (hj : j ≤ 7) (hn : 16 ≤ (regs .x12).toNat) (h11 : r .x11 = regs .x11) (h12 : r .x12 = regs .x12) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 148, ret, top⟩ :: rest, r, M⟩ := by
  have hsw := F.swin
  have hdw := F.dwin
  have hx2 := hR.2.1
  have hA : (r .x11 + r .x13).toNat = (regs .x11).toNat + j := by rw [BitVec.toNat_add, h11]; omega
  have hB : (r .x12 - r .x13).toNat = (regs .x12).toNat - j := by rw [BitVec.toNat_sub, h12]; omega
  have hN := toNat_and_not7 (r .x12 - r .x13)
  rw [hB] at hN
  have ho := Proof.Runtime.Alloc.and7 (r .x11 + r .x13)
  rw [hA] at ho
  have hE : (r .x14 + (r .x12 - r .x13 &&& 18446744073709551608#64)).toNat =
      (regs .x10).toNat + j + ((regs .x12).toNat - j - ((regs .x12).toNat - j) % 8) := by
    rw [BitVec.toNat_add, hN]; omega
  rv_symTH hp stop [160, 230, 472] with [hx2]
  · have := BitVec.le_def.1 hc
    rw [hE, h14] at this
    omega
  · have hc' : ((regs .x11).toNat + j) % 8 = 0 := by rw [← ho, hc_1]; rfl
    refine loopC_ok hp F hk hsp ((regs .x12).toNat - j - ((regs .x12).toNat - j) % 8) _ _ ⟨j, by regs_ok hR, hI, ?_,
      ?_, ?_, by omega, by omega, ?_, ?_, ?_, ?_, by omega⟩
    all_goals (tnorm; omega)
  · have hc' : ¬ ((regs .x11).toNat + j) % 8 = 0 := fun h => hc (BitVec.eq_of_toNat_eq (by rw [ho, h]; rfl))
    refine endPartial_ok hp F hk hsp (j := j) (o := ((regs .x11).toNat + j) % 8)
      (N := (regs .x12).toNat - j - ((regs .x12).toNat - j) % 8) (by regs_ok hR) hI (by omega) (by omega) ?_ ?_ ?_
      (by omega) (by omega) (by omega) ?_ ?_ rfl ?_ ?_
    all_goals (tnorm; omega)

/-- The bytes up to the destination's first 8-byte boundary, `mis` of them, at the loop's head with `c` left. -/
def AInv (env : EnvH) (ret top : Word) (regs : Reg → Word) (m : MachineState) (mis c : Nat) (r : Reg → Word)
    (M : MachineState) : Prop :=
  Regs ret top regs r ∧ FInv env top (regs .x10) (regs .x11) (regs .x12).toNat (regs .x8) m M (mis - c) ∧
    (r .x15).toNat = c ∧
    0 < c ∧ c ≤ mis ∧ (r .x16).toNat = (regs .x10).toNat + (mis - c) ∧
    (r .x17).toNat = (regs .x11).toNat + (mis - c) ∧ (r .x13).toNat = mis ∧
    (r .x14).toNat = (regs .x10).toNat + mis ∧
    (r .x14).toNat % 8 = 0 ∧ mis ≤ 7 ∧ 16 ≤ (regs .x12).toNat ∧ r .x11 = regs .x11 ∧ r .x12 = regs .x12

/-- The bytes up to the destination's first 8-byte boundary. -/
theorem loopA_ok (hp : p[i]? = some (tmpl L)) (F : FxF env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : CopyCont env p Q ret top rest regs m) (hsp : regs .x2 = top) (mis : Nat) :
    ∀ c r M, AInv env ret top regs m mis c r M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 136, ret, top⟩ :: rest, r, M⟩ := by
  refine Total.loop (I := rvIsa) (AInv env ret top regs m mis)
    fun c r M ⟨hR, hI, h15, hc0, hcm, h16, h17, h13, h14, ha14, hm7, hn, h11, h12⟩ ih => ?_
  copy_facts F hI.1.1
  have hx2 := hR.2.1
  have hv : extractByte ((M.getByte (r .x17)).zeroExtend 64) 0 =
      bat m ((regs .x11).toNat + (mis - c)) := by
    rw [extractByte_zext_getByte, h17]; exact F.read hI (by omega) (by omega)
  have hI' := hI.byte F.toCopyFx (x := r .x16) h16 (by omega) hv
  have h15' := toNat_dec (a := r .x15) (by omega)
  rv_symTH hp stop [148] with [hx2]
  · have : (r .x15 + 0xffffffffffffffff#64).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
    refine ih (c - 1) _ _ (by omega) ⟨by regs_ok hR, ?_, ?_, by omega, by omega, ?_, ?_, ?_, ?_, ?_, hm7, hn, ?_,
      ?_⟩
    · rwa [show mis - c + 1 = mis - (c - 1) by omega] at hI'
    · tnorm; omega
    · tnorm; rw [toNat_add_ofNat (by omega)]; omega
    · tnorm; rw [toNat_add_ofNat (by omega)]; omega
    · tnorm; exact h13
    · tnorm; exact h14
    · tnorm; exact ha14
    · tnorm; exact h11
    · tnorm; exact h12
  · have : (r .x15 + 0xffffffffffffffff#64).toNat = 0 := by rw [hc]; rfl
    refine words_ok hp F hk hsp (j := mis) (by regs_ok hR) ?_ ?_ ?_ ?_ hm7 hn ?_ ?_
    · rwa [show mis - c + 1 = mis by omega] at hI'
    · tnorm; exact h13
    · tnorm; exact h14
    · tnorm; exact ha14
    · tnorm; exact h11
    · tnorm; exact h12

/-- **The forward copy**, from its first instruction, nothing copied yet. -/
theorem fwd_ok (hp : p[i]? = some (tmpl L)) (F : FxF env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : CopyCont env p Q ret top rest regs m) (hsp : regs .x2 = top) {r : Reg → Word} {M : MachineState}
    (hR : Regs ret top regs r) (hI : FInv env top (regs .x10) (regs .x11) (regs .x12).toNat (regs .x8) m M 0)
    (h11 : r .x11 = regs .x11) (h12 : r .x12 = regs .x12) (hn0 : (regs .x12).toNat ≠ 0) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 118, ret, top⟩ :: rest, r, M⟩ := by
  have hwin := F.win
  have h16 : (16#64 : Word).toNat = 16 := rfl
  have h10 := hR.2.2.2
  have hx2 := hR.2.1
  have hmis := toNat_neg_and7 (regs .x10)
  have hE : (regs .x10 + (0#64 - regs .x10 &&& 7#64)).toNat =
      (regs .x10).toNat + (8 - (regs .x10).toNat % 8) % 8 := by
    have hdw := F.dwin
    rw [BitVec.toNat_add, hmis]; omega
  have hN : (regs .x10 + regs .x12).toNat = (regs .x10).toNat + (regs .x12).toNat := by
    have := F.dn
    rw [BitVec.toNat_add]; omega
  have e10 := congrArg BitVec.toNat h10
  have e11 := congrArg BitVec.toNat h11
  have e12 := congrArg BitVec.toNat h12
  have hE' := hE
  have hmis' := hmis
  rw [← h10] at hE' hmis'
  rv_symTH hp stop [136, 148, 480, 492] with [h10, h11, h12, hx2]
  · rw [h10, h12] at hc
    refine loopD_ok hp F hk hsp (regs .x12).toNat _ _ ⟨by regs_ok hR, ?_, ?_, ?_, ?_, by omega, by omega⟩
    · simpa only [Nat.sub_self] using hI
    all_goals tomega
  · rw [h10, h12] at hc
    have := BitVec.le_def.1 hc
    rw [hN] at this
    omega
  · rw [h10] at hc
    rw [h12] at hc_1
    have := BitVec.le_def.1 hc
    rw [hE] at this
    have h16' := BitVec.le_def.1 hc_1
    refine words_ok hp F hk hsp (j := 0) (by regs_ok hR) hI ?_ ?_ ?_ (by omega) (by rw [h16] at h16'; exact h16')
      ?_ ?_
    all_goals tomega
  · rw [h10] at hc
    rw [h12] at hc_1
    have := BitVec.lt_def.1 hc
    rw [hE] at this
    have h16' := BitVec.le_def.1 hc_1
    refine loopA_ok hp F hk hsp ((8 - (regs .x10).toNat % 8) % 8) _ _ _ ⟨by regs_ok hR, ?_, ?_, by omega, le_rfl,
      ?_, ?_, ?_, ?_, ?_, by omega, by rw [h16] at h16'; exact h16', ?_, ?_⟩
    · simpa only [Nat.sub_self] using hI
    all_goals tomega


end Rv64mc.ProofF.Mem.Memmove
