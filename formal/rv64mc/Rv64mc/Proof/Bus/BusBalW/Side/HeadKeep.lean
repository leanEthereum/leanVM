/-
  Rv64mc.Proof.Bus.BusBalW.Side.HeadKeep

  What side `k`'s body before its block loop (template labels 477 to 674) carries from the iteration's start `M1`
  to a later memory `M` that agrees with it below `NEXT` at `M1` (`BusBalT.bodyK_low`), on `BKeep`'s frame ranges and
  at or above `top`, `NEXT` no lower: `VLowP`, the forms and the totals (`keepG`). The body writes only its frame
  slots, the tables it allocates (at or above `NEXT` at `M1`) and nothing at or above `top`, so each of its parts
  keeps these three relations.

  ## Main results

  * `keepG`
-/

import Rv64mc.Proof.Bus.BusBalW.Side.TV

namespace Rv64mc.Proof.Bus.BusBalW.Side

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
  Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT (BKeep FR FPiece Pieces fsep_congr forms_hdr)
open Rv64mc.Spec.Bus

/-- **`VLowP`, the forms and the totals at a later memory** agreeing with `M1` below `NEXT` at `M1`, on `BKeep`'s
    ranges, at or above `top` and on the totals' header (`sp + 0x280`), `NEXT` no lower. -/
theorem keepG {env : Env} {a : Arg} {regs : Reg → Word} {top W W0 : Word} {k : Nat} {M1 M : MachineState} {v : V1}
    {bcp : List E} {ps : List SideP} {tc : Model.TState} {forms : List (List Form)} {totals : List E}
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (hV : VLowP env a regs top W M1 v bcp ps tc)
    (hP : Pieces env top W0 M1 (vecPtr M1 (top + 18446744073709551128#64))
      (vecLen M1 (top + 18446744073709551128#64)).toNat k)
    (hF : LiveVecAt env Layouts.Vec.byteSize (ArrayAt Layouts.Vec.byteSize (FormsAt env)) M1
      (top + 18446744073709551128#64) forms)
    (hT : EVecAt env M1 (top + 18446744073709551104#64) totals)
    (hn : (env.next M1).toNat ≤ (env.next M).toNat)
    (hlo : ∀ c : Word, c.toNat < (env.next M1).toNat → M.getMem c = M1.getMem c) (hk : BKeep top M1 M)
    (hhi : ∀ c : Word, top.toNat ≤ c.toNat → M.getMem c = M1.getMem c)
    (hth : FR (top.toNat - 512) (top.toNat - 488) M1 M) :
    VLowP env a regs top W M v bcp ps tc ∧
      LiveVecAt env Layouts.Vec.byteSize (ArrayAt Layouts.Vec.byteSize (FormsAt env)) M
        (top + 18446744073709551128#64) forms ∧
      EVecAt env M (top + 18446744073709551104#64) totals := by
  obtain ⟨hVL, hWn, hPc, hTc⟩ := hV
  have hlay := env.layout
  obtain ⟨eP, eL⟩ := forms_hdr (env := env) hk hlim
  have hpk : ∀ c, FPiece M1 (vecPtr M1 (top + 18446744073709551128#64))
      (vecLen M1 (top + 18446744073709551128#64)).toNat c → M.getMem c = M1.getMem c := fun c hc =>
    hlo c (by have := (hP.1.1 c hc).2; omega)
  have hc := (fsep_congr hP.1 hP.2.1 hn hpk).2.2
  have eF : (top + 18446744073709551128#64).toNat = top.toNat - 488 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have eT : (top + 18446744073709551104#64).toNat = top.toNat - 512 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hT8 : ∀ c : Word, (top + 18446744073709551104#64).toNat ≤ c.toNat →
      c.toNat < (top + 18446744073709551104#64).toNat + 24 → M.getMem c = M1.getMem c := fun c h1 h2 =>
    hth c (by omega) (by omega)
  have hcap : vecCap M (top + 18446744073709551104#64) = vecCap M1 (top + 18446744073709551104#64) := by
    rw [Runtime.VecHdrT.vecCap_eq, Runtime.VecHdrT.vecCap_eq]
    exact hT8 _ (le_refl _) (by omega)
  have hptr : vecPtr M (top + 18446744073709551104#64) = vecPtr M1 (top + 18446744073709551104#64) := by
    rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecPtr_eq]
    have e8 : (top + 18446744073709551104#64 + 8#64).toNat = top.toNat - 504 := by
      rw [BitVec.toNat_add, eT]; simp only [BitVec.toNat_ofNat]; omega
    exact hT8 _ (by rw [e8, eT]; omega) (by rw [e8, eT]; omega)
  refine ⟨⟨hVL.mono hn (fun c h => hlo c (by omega)) hk hhi, by omega, fun b hb => hPc b ?_,
    by rw [hcap, hptr]; exact hTc⟩, formsV_congr hF (by omega) ?_ hn hpk, ?_⟩
  · rw [eP, eL] at hb; exact (hc b).1 hb
  · intro b hb
    unfold InRange at hb
    rw [eF] at hb
    exact hk.2.2.2 b (by omega) (by omega)
  · exact LiveVecAt.keep' ⟨hn, hlo⟩ hT (by simp only [Layouts.Vec.byteSize]; omega)
      (fun b hb => by unfold InRange at hb; simp only [Layouts.Vec.byteSize] at hb; exact hT8 b hb.1 hb.2)
      fun ptr hl he => keepEList ⟨hn, hlo⟩ he hl

end Rv64mc.Proof.Bus.BusBalW.Side

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Side.keepG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Side.keepG
