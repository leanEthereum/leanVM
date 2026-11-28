/-
  Rv64mc.Proof.Field.ScaledNewB

  `Scaled::new` never aborts on a heap holding its budget (`specB`): `ScaledNewT`'s total contract with no stopping
  set, under `PreB`, `ScaledNewT.PreT` and `Fits env scaledBudget`. Its only abort is `from_elem`'s, for the `1408`
  entries, which `FromElemStatedB.FromElemSpecB` rules out under `Fits` of `fromElemBudget` at `1408`: `scaledBudget`.
  The proof is `ScaledNewT.total`'s, `from_elem` taken with its second contract; the parts after it are
  `ScaledNewT`'s (no callee, no abort).

  ## Main definitions

  * `scaledBudget`, `PreB`, `specB`

  ## Main results

  * `total`, `preB_lower`
-/

import Rv64mc.Proof.Field.ScaledNewT
import Rv64mc.Proof.Runtime.FromElemStatedB
import Rv64mc.Proof.Multilinear.OwnSliceB

namespace Rv64mc.Proof.Field.ScaledNewB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Field.ScaledNewT
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Gen.Verifier.Field.Scaled.New (Link tmpl d_c8_a4f5b9af_words)

/-- `from_elem`'s budget for the `1408` entries. -/
def scaledBudget : Nat := 64 * 1408 + 160

/-- The precondition with no abort: `ScaledNewT.PreT` and `Fits` of `scaledBudget`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Fits env (fun _ _ => scaledBudget) regs m

/-- **`Scaled::new` with no abort**: `ScaledNewT.PostT`, writing at most the slot. -/
def specB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostT env) Spec.Field.Scaled.NewOut

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option rv_sym.heap true in
/-- **`Scaled::new` never aborts under `Fits` of `scaledBudget`.** -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hd : DataRef.InData env [(L.d_c8_a4f5b9af, d_c8_a4f5b9af_words)])
    {need needF : Nat} (hnF : 176 + needF ≤ need)
    (hfe : Runtime.FromElemStatedB.FromElemSpecB env p L.fromElemGlobal.idx needF) :
    specB env p i need := by
  rv_autoT hp stop [2] with [hL, (by omega : env.stackLimit.toNat + 176 ≤ top.toNat)]
  have hW := hpre_12
  have hfin := fun cp q => fin_ok env p i L hp (by omega : 176 ≤ need) hk hpre_3 hpre_11 hpre_12 hpre_6 hpre_7
    (hpre_2 ▸ ⟨hpre_8, hpre_9⟩) (cp := cp) (q := q)
  have hch := fun cp q => chunk env p i L hp hpre_3 (by omega) hpre_11 hpre_12 (cp := cp) (q := q)
    fun c hc => middle env p i L hp hpre_3 (by omega) hpre_11 hpre_12 fun k hk =>
      inner1 env p i L hp hpre_3 (by omega) hpre_11 hpre_12
        (inner2 env p i L hp hpre_3 (by omega) hpre_11 hpre_12 (hfin cp q) hc hk)
  clear hfin
  rv_symT hp stop [78, 400] with [hL, (by omega : env.stackLimit.toNat + 176 ≤ top.toNat)] using [hfe]
  all_goals
    have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
    have hlay := env.layout
    obtain ⟨bc, bp, -, -, bL⟩ := hdr top m1
    have h112 : m1.getMem (top + 18446744073709551504#64) = 1408#64 := by rw [← bL]; exact hret1_22
  -- never fewer than `704` entries
  · rw [h112] at hc
    exact absurd hc (by decide : ¬ (1408#64 < 704#64))
  all_goals
    have hD0 := hW.data_ok _ (hd _ (List.mem_singleton_self _) 0 Nat.zero_lt_one)
    simp only [Nat.mul_zero, BitVec.add_zero] at hD0
  · exact hD0.1
  · exact hD0.2
  · have hDv : m1.getMem (L.d_c8_a4f5b9af.hi + L.d_c8_a4f5b9af.lo) = 0x2e8ba2e8ba2e8ba3#64 := by
      simpa [d_c8_a4f5b9af_words] using (hd.words (List.mem_singleton_self _)).get0 hret1_15 Nat.zero_lt_one
    have hend : (BinOp.mulhu.eval 1408#64 0x2e8ba2e8ba2e8ba3#64 >>> 7 * 11264#64 : Word) = 22528#64 := by decide
    have hM0 := (call_mem (m := m) (regs := regs) (ret := ret) hlim
        (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> rv_closeT)
        hret1_14 (fun a ha => by
          simp only [SretVecOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at ha
          exact ha) keep1_1 hret1_24 hret1_15)
    obtain ⟨hM1, hn0, rd1⟩ := hM0
    obtain ⟨-, -, bC, bP, -⟩ := hdr top m1
    have hhe := hW.heapEnd_le
    have hn1 := hret1_14.1
    have hn1' := hret1_14.2.1
    have h19 := hret1_19
    rw [bc, bp] at h19
    have h20 := hret1_20
    rw [bc] at h20
    have h21 := hret1_21
    rw [bL, bC, h112] at h21
    simp only [BitVec.toNat_ofNat] at h21
    obtain ⟨hq0, hqL, hq8⟩ := h19.resolve_left (by omega)
    unfold Env.Live at hqL
    obtain ⟨hf1, -⟩ := hret1_23.resolve_left (by decide)
    rw [bP] at hf1
    have e160 : (top + 18446744073709551456#64).toNat = top.toNat - 160 := by tn
    have hns : ∀ v, env.next (m1.setMem (top + 18446744073709551456#64) v) = env.next m1 := fun _ =>
      Tactic.next_setMem (Tactic.next_ne_of_stack (by omega))
    have h168 : m1.getMem (top + 18446744073709551448#64) = regs .x10 := by
      rw [rd1 _ (slot_off (by omega)).1 (slot_off (by omega)).2]
      exact MachineState.getMem_setMem_eq
    refine hch (m1.getMem (top + 18446744073709551488#64)) (m1.getMem (top + 18446744073709551496#64)) 2 _ _
      ⟨rfl, rfl, rfl, rfl, ?_, ?_, by omega, Nat.le_refl _, _, ⟨?_, ?_, ?_, ?_, ?_, by omega, h20, hq0, hq8, ?_,
        by omega⟩, (hM1.slot slots (F := 176) hlim (by omega) (by omega)).1, rfl⟩
    · simp only [Tactic.rf]; omega
    · simp only [Tactic.rf]; rw [toNat_add_ofNat (by omega)]
    · rv_closeT
    · rw [MachineState.getMem_setMem_eq, h112, hDv, hend, toNat_add_ofNat (by omega)]
    · rv_closeT
    · rv_closeT
    · rv_closeT
    · rw [hns]; omega


/-- `PreB` at the heap end `NEXT + scaledBudget`: the slot is the caller's, so `Placed`. -/
theorem preB_lower {env : Env} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m)
    (hE' : (env.next m).toNat + scaledBudget = hE.toNat) : PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨hw, ha, ho⟩, hf⟩, -⟩, -⟩ := h
  have hpl : Placed env m (regs .x10) 24 :=
    Multilinear.OwnSliceB.placed_of_owned ho (by rw [ht]; omega)
  change (env.next m).toNat + scaledBudget ≤ env.heapEnd.toNat at hf
  refine ⟨⟨Runtime.WinB.InWin.lower hw hpl hn (by omega), ha, ho⟩, ?_⟩
  show (env.next m).toNat + scaledBudget ≤ _
  rw [Env.lowerHeap_heapEnd (by omega)]
  omega

end Rv64mc.Proof.Field.ScaledNewB

/-- info: 'Rv64mc.Proof.Field.ScaledNewB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Field.ScaledNewB.total
