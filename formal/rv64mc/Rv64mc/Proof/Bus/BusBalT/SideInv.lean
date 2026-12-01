/-
  Rv64mc.Proof.Bus.BusBalT.SideInv

  What the side loop's body parts share. The body never writes the frame words `LInv` reads but the totals' (`BKeep`:
  four ranges of the frame agree with the iteration's start), so `LInv`'s frame facts (`LFrame`) at the iteration's
  start hold at every later memory with `NEXT` no lower (`lframe_keep`). `LInv` splits into its registers, `BaseM`,
  `LFrame` and its heap facts (`linv_lframe`, `linv_of`), so a part carries `LInv` at the iteration's start sealed and
  rebuilds it, or `OInv`, at the end.

  ## Main definitions

  * `BKeep`, `LFrame`

  ## Main results

  * `FR.sub`, `BKeep.refl`, `BKeep.trans`, `lframe_keep`, `linv_lframe`, `linv_of`
-/

import Rv64mc.Proof.Bus.BusBalT.SideK

namespace Rv64mc.Proof.Bus.BusBalT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Bus.GkrT (HKeep VecOk)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- `FR` on a smaller range. -/
theorem FR.sub {a b a' b' : Nat} {M X : MachineState} (h : FR a b M X) (ha : a ≤ a') (hb : b' ≤ b) :
    FR a' b' M X := fun x h1 h2 => h x (by omega) (by omega)

/-- **The frame words the side loop's body never writes** agree between the iteration's start `M1` and `M`: the
    values' length (`sp + 0xa0`), `[sp + 0xb8, sp + 0xf8)` (the tables' and forms' copies, the point, the values'
    pointer), `[sp + 0x120, sp + 0x280)` (the bus layouts, the claims' header, the bytecode point) and
    `[sp + 0x298, sp + 0x3c8)` (the forms, the sides). -/
def BKeep (top : Word) (M1 M : MachineState) : Prop :=
  FR (top.toNat - 992) (top.toNat - 984) M1 M ∧ FR (top.toNat - 968) (top.toNat - 904) M1 M ∧
    FR (top.toNat - 864) (top.toNat - 512) M1 M ∧ FR (top.toNat - 488) (top.toNat - 184) M1 M

theorem BKeep.refl {M : MachineState} : BKeep top M M := ⟨FR.refl, FR.refl, FR.refl, FR.refl⟩

theorem BKeep.trans {M1 M X : MachineState} (h1 : BKeep top M1 M) (h2 : BKeep top M X) : BKeep top M1 X :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩

/-- **`LInv`'s frame facts**: `BL3`, `PtOk`, the values, the bytecode point, the sides, the tables' copies, the
    forms' header and copies, the claims' buffer at or above `NEXT` at the entry. -/
def LFrame (env : Env) (top : Word) (regs : Reg → Word) (m M : MachineState) : Prop :=
  BL3 env top m M (regs .x11) ∧ PtOk env top m M (regs .x11) ∧
    SlOk env M (M.getMem (top + 18446744073709550688#64)) (M.getMem (top + 18446744073709550624#64)) ∧
    VecT env M (top + 18446744073709551040#64) 16 ∧
    (∀ j, j < 3 → SideOk env top m M (regs .x11) (top + 18446744073709551192#64) j) ∧
    M.getMem (top + 18446744073709550648#64) = m.getMem (regs .x11 + 8#64) ∧
    M.getMem (top + 18446744073709550656#64) = m.getMem (regs .x11 + 16#64) ∧
    VecT env M (top + 18446744073709551128#64) 24 ∧
    vecLen M (top + 18446744073709551128#64) = m.getMem (regs .x11 + 16#64) ∧
    M.getMem (top + 18446744073709550664#64) = vecPtr M (top + 18446744073709551128#64) ∧
    M.getMem (top + 18446744073709550672#64) = vecLen M (top + 18446744073709551128#64) ∧
    (env.next m).toNat ≤ (vecPtr M (top + 18446744073709550968#64)).toNat

/-- **`LFrame` kept** by `BKeep`, `NEXT` no lower. -/
theorem lframe_keep {M1 M : MachineState} (h : LFrame env top regs m M1) (hk : BKeep top M1 M)
    (hn : (env.next M1).toNat ≤ (env.next M).toNat) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) :
    LFrame env top regs m M := by
  have hlay := env.layout
  obtain ⟨k1, k2, k3, k4⟩ := hk
  obtain ⟨hL3, ⟨hPv, hP1, hP2⟩, ⟨c, hSl⟩, hBp, hSd, t1, t2, hFv, hFl, f1, f2, hCp⟩ := h
  have w1 : M.getMem (top + 18446744073709550680#64) = M1.getMem (top + 18446744073709550680#64) := k2 _ (by tn) (by tn)
  have w2 : M.getMem (top + 18446744073709550704#64) = M1.getMem (top + 18446744073709550704#64) := k2 _ (by tn) (by tn)
  have w3 : M.getMem (top + 18446744073709550696#64) = M1.getMem (top + 18446744073709550696#64) := k2 _ (by tn) (by tn)
  have w4 : M.getMem (top + 18446744073709550688#64) = M1.getMem (top + 18446744073709550688#64) := k2 _ (by tn) (by tn)
  have w5 : M.getMem (top + 18446744073709550624#64) = M1.getMem (top + 18446744073709550624#64) := k1 _ (by tn) (by tn)
  have w6 : M.getMem (top + 18446744073709550648#64) = M1.getMem (top + 18446744073709550648#64) := k2 _ (by tn) (by tn)
  have w7 : M.getMem (top + 18446744073709550656#64) = M1.getMem (top + 18446744073709550656#64) := k2 _ (by tn) (by tn)
  have w8 : M.getMem (top + 18446744073709550664#64) = M1.getMem (top + 18446744073709550664#64) := k2 _ (by tn) (by tn)
  have w9 : M.getMem (top + 18446744073709550672#64) = M1.getMem (top + 18446744073709550672#64) := k2 _ (by tn) (by tn)
  have eF : (top + 18446744073709551128#64).toNat = top.toNat - 488 := by tn
  have eS : (top + 18446744073709551192#64).toNat = top.toNat - 424 := by tn
  have hFp : vecPtr M (top + 18446744073709551128#64) = vecPtr M1 (top + 18446744073709551128#64) := by
    rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecPtr_eq]; exact k4 _ (by tn) (by tn)
  have hFl' := FR.len k4 (S := top + 18446744073709551128#64) (by omega) (by omega) (by omega)
  refine ⟨bl3_keep hL3 (k3.sub (by omega) (by omega)) hn hlim, ⟨?_, ?_, ?_⟩, ⟨c, ?_⟩,
    FR.vecT k3 hBp hn (by tn) (by tn), fun j hj => ?_, by rw [w6]; exact t1, by rw [w7]; exact t2,
    FR.vecT k4 hFv hn (by omega) (by omega), by rw [hFl']; exact hFl, by rw [w8, hFp]; exact f1,
    by rw [w9, hFl']; exact f2, ?_⟩
  · rw [w1, w2, w3]; exact hPv.mono hn
  · rw [w3]; exact hP1
  · rw [w3]; exact hP2
  · rw [w4, w5]; exact hSl.mono hn
  · obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hSd j hj
    have e : ∀ c, c ≤ 64 → (top + 18446744073709551192#64 + BitVec.ofNat 64 (80 * j + c)).toNat =
        top.toNat - 424 + 80 * j + c := fun c hc => by
      rw [toNat_add_ofNat (by omega), eS]; omega
    have r : ∀ c, c ≤ 56 → M.getMem (top + 18446744073709551192#64 + BitVec.ofNat 64 (80 * j + c)) =
        M1.getMem (top + 18446744073709551192#64 + BitVec.ofNat 64 (80 * j + c)) := fun c hc =>
      k4 _ (by rw [e c (by omega)]; omega) (by rw [e c (by omega)]; omega)
    have e0 : (top + 18446744073709551192#64 + BitVec.ofNat 64 (80 * j)).toNat = top.toNat - 424 + 80 * j := by
      rw [toNat_add_ofNat (by omega), eS]
    refine ⟨FR.vecT k4 s1 hn (by omega) (by omega), by rw [r 24 (by omega)]; exact s2,
      by rw [r 32 (by omega)]; exact s3, by rw [r 40 (by omega)]; exact s4, ?_, ?_⟩
    · rw [r 48 (by omega), r 56 (by omega)]; exact s5
    · rw [r 48 (by omega)]; exact s6
  · have eC : (top + 18446744073709550968#64 + 8#64).toNat = top.toNat - 640 := by tn
    rw [Runtime.VecHdrT.vecPtr_eq, k3 _ (by rw [eC]; omega) (by rw [eC]; omega), ← Runtime.VecHdrT.vecPtr_eq]
    exact hCp

/-- **`LInv`'s frame facts.** -/
theorem linv_lframe {k : Nat} {R : Reg → Word} {M : MachineState} (h : LInv env ret top regs m k R M) :
    LFrame env top regs m M :=
  have ⟨_, _, _, _, _, _, _, a1, a2, a3, a4, a5, a6, a7, a8, a9, _, a11, a12, _, a13, _⟩ := h
  ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a11, a12, a13⟩

/-- **`LInv` from its parts**: the registers, `BaseM`, `LFrame`, `k` at most the values' length, and the
    claims, the forms and the totals at a snapshot `M0`. -/
theorem linv_of {k : Nat} {R : Reg → Word} {M : MachineState} (h2 : R .x2 = top + 18446744073709550464#64)
    (h8 : R .x8 = regs .x10) (h9 : R .x9 = top + 18446744073709551192#64) (h23 : R .x23 = BitVec.ofNat 64 k)
    (h24 : R .x24 = 9223372036854775800#64) (hk : k < 3) (hB : BaseM env ret top regs m M)
    (hF : LFrame env top regs m M) (hv : k ≤ (M.getMem (top + 18446744073709550624#64)).toNat)
    (hH : ∃ M0, (env.next m).toNat ≤ (env.next M0).toNat ∧ Since env m M0 M ∧
      ClaimsT env M0 (top + 18446744073709550968#64) ∧ FR (top.toNat - 648) (top.toNat - 624) M0 M ∧
      Pieces env top (env.next M0) M (vecPtr M (top + 18446744073709551128#64))
        (vecLen M (top + 18446744073709551128#64)).toNat k) :
    LInv env ret top regs m k R M := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a11, a12, a13⟩ := hF
  obtain ⟨M0, s0, s1, s2, s3, p1, p2, p3⟩ := hH
  exact ⟨h2, h8, h9, h23, h24, hk, hB, a1, a2, a3, a4, a5, a6, a7, a8, a9, p2, a11, a12, hv, a13, M0, s0, s1, s2, s3,
    p1, p3⟩

end Rv64mc.Proof.Bus.BusBalT

/-- info: 'Rv64mc.Proof.Bus.BusBalT.lframe_keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalT.lframe_keep
