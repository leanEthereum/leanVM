/-
  Rv64mc.Proof.Keccak.OpenW

  `verifier::keccak::open` computes `Model.openRust` (`total`, the functional total contract `OpenW.FnT`: from
  `OpenT.PreT` and `Open.Pre`, `OpenT.PostT` and `Open.Post`; where the mirror's run fails the result holds `Err`,
  where it returns, `Ok` of its slot, row and value and the transcript after it). The parts compose as in
  `OpenT.total`, each with values: `OpenW.Head`, `OpenW.Head2` (to the row's `memset`), `OpenW.Loop`,
  `OpenW.Inner`, `OpenW.Outer` (the three loops), `OpenW.Fin` (the copy and the return). The prologue computes
  `slot_bits` from `depth` by comparisons (`sb_lt`, `sb_le2`, against `Model.KeccakShape.slotBits`).

  ## Main results

  * `sb_lt`, `sb_le2`, `pro_keep`, `total`
-/

import Rv64mc.Proof.Keccak.OpenW.Head2
import Rv64mc.Proof.Keccak.OpenW.Outer
import Rv64mc.Proof.Keccak.OpenW.Fin

namespace Rv64mc.Proof.Keccak.OpenW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Keccak.OpenT
open Rv64mc.Gen.Verifier.Keccak.Open (Link tmpl)

/-- `slot_bits` on a branch of the code's comparisons, `lo < depth ≤ hi`. -/
theorem sb_lt {l : Nat} {d : Word} {lo hi k : Nat} (hd : d.toNat ≤ 24) (h1 : lo < d.toNat) (h2 : d.toNat ≤ hi)
    (ht : ∀ n < 25, lo < n → n ≤ hi → slotBitsT.getD n 0 = k) :
    BitVec.ofNat 64 k = BitVec.ofNat 64 (Model.KeccakShape.slotBits ⟨l, d.toNat⟩) := by
  rw [slotBits_table l _ hd, ht _ (by omega) h1 h2]

/-- `slot_bits` on the code's last branch, `depth ≤ 2`. -/
theorem sb_le2 {l : Nat} {d : Word} (hd : d.toNat ≤ 2) :
    BinOp.ult.eval (0#64) (d + 18446744073709551614#64) + 9#64 =
      BitVec.ofNat 64 (Model.KeccakShape.slotBits ⟨l, d.toNat⟩) := by
  rw [slotBits_table l _ (by omega)]
  have e : d = BitVec.ofNat 64 d.toNat := by simp
  have h : ∀ n < 3, BinOp.ult.eval (0#64) (BitVec.ofNat 64 n + 18446744073709551614#64) + 9#64 =
      BitVec.ofNat 64 (slotBitsT.getD n 0) := by decide
  conv_lhs => rw [e]
  exact h _ (by omega)

/-- **The prologue's stores keep the heap and the caller's words**: every word below `top - 1296` or from `top` on
    reads as at the entry. -/
theorem pro_keep (m : MachineState) (top ret : Word) (regs : Reg → Word) (b : Word) (htop : 1296 ≤ top.toNat)
    (hx : b.toNat + 1296 < top.toNat ∨ top.toNat ≤ b.toNat) :
    MachineState.getMem ((((((((((((((((m.setMem (top + 18446744073709551608#64) ret).setMem
      (top + 18446744073709551600#64) (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).setMem
      (top + 18446744073709551584#64) (regs .x18)).setMem (top + 18446744073709551576#64) (regs .x19)).setMem
      (top + 18446744073709551568#64)
      (regs .x20)).setMem (top + 18446744073709551560#64) (regs .x21)).setMem (top + 18446744073709551552#64)
      (regs .x22)).setMem (top + 18446744073709551544#64) (regs .x23)).setMem (top + 18446744073709551536#64)
      (regs .x24)).setMem (top + 18446744073709551528#64) (regs .x25)).setMem (top + 18446744073709551520#64)
      (regs .x26)).setMem (top + 18446744073709551512#64) (regs .x27)).setMem (top + 18446744073709550424#64)
      (regs .x16)).setMem (top + 18446744073709550416#64) (regs .x15)).setMem (top + 18446744073709550464#64) 0#64) b =
      m.getMem b := by
  simp (disch := first | exact hx | omega | decide) only [getMem_setMem_frame]

set_option rv_sym.heap true in
/-- **`keccak::open` computes `Model.openRust`**: the prologue, then the parts with values. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needE needC needF needK needS needP needM needY : Nat}
    (hnE : 1296 + needE ≤ need) (hnC : 1296 + needC ≤ need) (hnF : 1296 + needF ≤ need)
    (hnK : 1296 + needK ≤ need) (hnS : 1296 + needS ≤ need) (hnP : 1296 + needP ≤ need)
    (hnM : 1296 + needM ≤ need) (hnY : 1296 + needY ≤ need)
    (hfe : Runtime.FromElemOptW.FnT env p L.fromElemGlobal.idx needE)
    (hsc : Transcript.SumcheckW.FnT env p L.sumcheck.idx needC)
    (hsf : Aborts env p L.sliceIndexFail.idx needF)
    (hek : Multilinear.EqKernelW.FnT env p L.eqKernel.idx needK)
    (hms : Runtime.MemsetT.MemsetSafeT env p L.memset.idx needS) (hmsP : MemsetSpecO env p L.memset.idx needS)
    (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    (hmul : Field.EMulT.specT env p L.mul.idx needM)
    (hmc : Runtime.MemcpyT.MemcpySpecT env p L.memcpy.idx needY) (hmcP : MemcpySpec env p L.memcpy.idx needY) :
    FnT env p i need := by
  intro t c v
  rv_autoT hp stop [90] with [hL, (by omega : env.stackLimit.toNat + 1296 ≤ top.toNat)]
  all_goals
    have hC : Ctx env top regs m := hpre_2 ▸ ⟨⟨⟨hpre_6, hpre_7, hpre_8, hpre_9⟩, hpre_10, hpre_11, hpre_12, hpre_13,
      hpre_14⟩, ⟨⟨hpre_15, hpre_16⟩, ⟨hpre_17, hpre_18⟩⟩, hpre_19, hpre_20, ⟨hpre_21, hpre_22⟩, hpre_23, hpre_24,
      ⟨hpre_25, hpre_26, ⟨hpre_27, ⟨hpre_28, hpre_29, hpre_30, hpre_31⟩, hpre_32⟩,
        ⟨hpre_33, ⟨hpre_34, hpre_35, hpre_36, hpre_37⟩, hpre_38⟩,
        ⟨hpre_39, ⟨hpre_40, hpre_41, hpre_42, hpre_43⟩, hpre_44⟩⟩,
      ⟨hpre_45, hpre_46⟩, hpre_47, hpre_48⟩
    have hCA : Spec.Keccak.VerifyLayer.ClaimAt env m (regs .x14) c := ⟨hpre_57, hpre_58, hpre_59, hpre_60⟩
    have hT : top.toNat ≤ (regs .x11).toNat := hpre_2 ▸ hpre_50
    have hS : top.toNat ≤ (regs .x10).toNat := hpre_2 ▸ hpre_52
    have hq : ProofSafe env m top (regs .x11) := hpre_2 ▸ hpre_54
    have hn : 1296 ≤ need := by omega
    have hlim : env.stackLimit.toNat + 1296 ≤ top.toNat := by omega
    have hret := ret_okW env p i L hp hk hpre_3 hn hpre_69 hpre_70 hpre_2
    have hok : ∀ slot v' t', (Model.TM.sumcheck v 3 (List.replicate (sbOf regs) none)).run t =
        some ((slot, v'), t') → ∀ R M, S126W env ret top regs m slot v' t' R M →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 126, ret, top⟩ :: rest, R, M⟩ := fun slot v' t' hrun => by
      have hfin := p326W env p i L hp hL hnY hmc hmcP hpre_3 hpre_69 hpre_70 hC hS hT
        (p338W env p i L hp hlim hpre_69 hpre_70 hC hS hT hrun hret)
      have hout := outerW env p i L hp hL hnM hnP hmul hpb hstop hpre_3 hpre_69 hpre_70 hC hT hpre_68 hfin
      exact p126W env p i L hp hL hnF hsf hstop hpre_3 hpre_69 hpre_70 hC hT
        (p136W env p i L hp hL hnK hek hstop hpre_3 hpre_69 hpre_70 hC hCA hS hT
          (p158W env p i L hp hL hnK hek hstop hpre_3 hpre_69 hpre_70 hC hT
            (p172W env p i L hp hL hnS hms hmsP hpre_3 hpre_69 hpre_70 hC hT
              (p182W env p i L hp hlim hpre_69 hpre_70 hC hCA hS hT hfin
                (p194W env p i L hp hlim hpre_69 hpre_70 hC hCA hS hT
                  fun R M h => hout _ R M ⟨_, h, rfl⟩)))))
    have h90 := p90W env p i L hp hL hnE hfe hstop hpre_3 hpre_69 hpre_70 hC hT hpre_67
      (p98W env p i L hp hL hnC hsc hstop hpre_3 hpre_69 hpre_70 hC hT hpre_67 hpre_65 hpre_66
        (e360W env p i L hp hlim hpre_70 hC hret) hok)
    have hlay := env.layout
    have hfk : ∀ b : Word, b.toNat < (env.next m).toNat ∨ top.toNat ≤ b.toNat → b.toNat + 1296 < top.toNat ∨
        top.toNat ≤ b.toNat := fun b hb => by omega
    refine h90 _ _ ⟨⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
    iterate 10 · rv_closeT
    · simp only [Runtime.SavedT.Saved]
      simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq, and_true]
    · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).1
    · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.1
    · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.2
    · simp (disch := decide) only [CntW, Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
    · refine tr_hi hpre_49 hpre_51 hT hq ?_ fun b hb => ?_
      · have hx : env.nextAddr.toNat + 1296 < top.toNat ∨ top.toNat ≤ env.nextAddr.toNat := by omega
        exact le_of_eq (congrArg BitVec.toNat (pro_keep m top ret regs env.nextAddr (by omega) hx).symm)
      · exact pro_keep m top ret regs b (by omega) (hfk b hb)
    · simp (disch := decide) only [FstW, Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
    · first
      | exact absurd hpre_67 (by
          have := BitVec.lt_def.1 hc; simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at this; omega)
      | exact sb_lt (lo := 12) (hi := 24) hpre_67 (by
          have := BitVec.lt_def.1 hc; simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at this; omega)
          hpre_67 (by decide)
      | exact sb_lt (lo := 8) (hi := 12) hpre_67 (by
          have := BitVec.lt_def.1 hc; simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at this; omega)
          (by have := BitVec.le_def.1 hc_2; simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at this
              omega) (by decide)
      | exact sb_lt (lo := 4) (hi := 8) hpre_67 (by
          have := BitVec.lt_def.1 hc; simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at this; omega)
          (by have := BitVec.le_def.1 hc_3; simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at this
              omega) (by decide)
      | exact sb_lt (lo := 2) (hi := 4) hpre_67 (by
          have := BitVec.lt_def.1 hc; simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at this; omega)
          (by have := BitVec.le_def.1 hc_4; simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at this
              omega) (by decide)
      | exact sb_le2 (by
          have := BitVec.le_def.1 hc; simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at this; omega)
    · exact MachineState.getMem_setMem_eq

end Rv64mc.Proof.Keccak.OpenW

/-- info: 'Rv64mc.Proof.Keccak.OpenW.sb_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.sb_lt

/-- info: 'Rv64mc.Proof.Keccak.OpenW.sb_le2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.sb_le2

/-- info: 'Rv64mc.Proof.Keccak.OpenW.pro_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.pro_keep

/-- info: 'Rv64mc.Proof.Keccak.OpenW.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.total
