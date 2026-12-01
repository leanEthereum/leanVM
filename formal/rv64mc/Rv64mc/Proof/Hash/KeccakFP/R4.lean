/-
  Rv64mc.Proof.Hash.KeccakFP.R4

  `keccak_f`'s round test and epilogue (instructions 751 to 781) in the windows-free partial proof, from
  `PostChiFP`: the back edge with one round fewer left (`HeadFP`), or, after the 24th round, the saved registers
  restored and the return, with the state `Model.keccakFRust`'s (`KeccakF.stAt_0`). `KeccakF/R4.lean`'s proof, by
  `rv_sym`.

  ## Main results

  * `r4_ok`
-/

import Rv64mc.Proof.Hash.KeccakFP.Defs
import Rv64mc.Tactic.Sym

namespace Rv64mc.Proof.Hash.KeccakFP

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Hash.KeccakF
open Rv64mc.Proof.Hash.KeccakFT (saves saves_get)
open Rv64mc.Proof.Hash.KeccakF (stAt stAt_0 length_stAt)
open Rv64mc.Gen.Verifier.Hash.KeccakF

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needC : Nat} {G : State rvIsa → Prop}
  {bud : Nat} {Q : State rvIsa → Prop} {ws : List Word} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
  {m : MachineState}

set_option rv_sym.heap true in
/-- The round test: the back edge to `HeadFP`, or the epilogue and the return. -/
theorem r4_ok (C : CtxFP env p i L needC G bud Q ws ret top rest regs m) {k : Nat}
    (hb : ∀ r M, HeadFP env ret top regs m ws (k - 1) r M →
      rvIsa.SafeN p sp1Ctx G bud Q ⟨⟨i, 116, ret, top⟩ :: rest, r, M⟩)
    {r : Reg → Word} {M : MachineState} (hB : PostChiFP env ret top regs m ws k r M) :
    rvIsa.SafeN p sp1Ctx G bud Q ⟨⟨i, 751, ret, top⟩ :: rest, r, M⟩ := by
  obtain ⟨⟨h2, h8, hM⟩, h23, h13, h10, hk0, hl, hrc, hst⟩ := hB
  have hp := C.hp; have hk := C.hk; have hsv := hM.2.2.1
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩ := saves_get (m := m) (top := top) (ret := ret)
    (regs := regs)
  have hR := And.intro h2 (And.intro h8 (And.intro h23 h10))
  rv_intro hR
  rv_sym hp
  · have hc' : (r .x13).toNat ≠ 24 := fun h => hc (BitVec.eq_of_toNat_eq h)
    refine hb _ _ ⟨⟨⟨?_, ?_, hM⟩, ?_, ?_, by omega⟩, ?_, hrc⟩
    · rv_close
    · rv_close
    · rv_close
    · rv_mem; omega
    · obtain ⟨l0, l4, l5, l7, l9, l10, l13, l14, l15, l17, l18, l19, l20, l23, l24, l1, l2, l3, l6, l8, l11, l12,
        l16, l21, l22⟩ := hl
      exact ⟨l0, l4, l5, l7, l9, l10, l13, l14, l15, l17, l18, l19, l20, l23, l24, l1, l2, l3, l6, l8, l11, l12,
        l16, l21, l22⟩
  · have hk1 : k = 1 := by have := congrArg BitVec.toNat hc; simp only [BitVec.toNat_ofNat] at this; omega
    subst hk1
    have hlen := length_stAt C.hws 0
    have hown := C.F.own
    open Tactic in
    exact hk _ _ ⟨⟨rf_get_x2 .., (rf_get_x8 ..).trans s2, (rf_get_x9 ..).trans s3, (rf_get_x18 ..).trans s4,
      (rf_get_x19 ..).trans s5, (rf_get_x20 ..).trans s6, (rf_get_x21 ..).trans s7, (rf_get_x22 ..).trans s8,
      (rf_get_x23 ..).trans s9, (rf_get_x24 ..).trans s10, (rf_get_x25 ..).trans s11, (rf_get_x26 ..).trans s12,
      (rf_get_x27 ..).trans s13⟩, hM.1, hM.2.1,
      ⟨⟨by rw [stAt_0] at hlen; rw [hlen]; exact hown.2, fun j hj => by
        rw [← List.getD_eq_getElem _ 0, ← stAt_0]; exact hst j (by rw [stAt_0] at hlen; omega)⟩, hM.2.2.2⟩⟩

end Rv64mc.Proof.Hash.KeccakFP
