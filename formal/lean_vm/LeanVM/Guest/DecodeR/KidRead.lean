/-
  LeanVM.Guest.DecodeR.KidRead

  What a child's `verify_sub` frame read, off the sites at the replay's dictionary, is small.
-/

module

public import LeanVM.Guest.DecodeR.DecodeSites
public import LeanVM.Guest.EndFinal
import LeanVM.Guest.DecodeBounds
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main
import LeanVM.Guest.Fast.DiscreteLog
import LeanVM.Guest.Bytecode

/-!
# A child's read at the replay's dictionary

On a valid execution of the guest, the readers off the sites at the replay's dictionary read the
replayed frame map (`framesR_replay`), so what `vsPiR` reads of child `c` is what
`End.kid_scalars_le` and `End.vsPiOfN_openings` bound: **`kidRead_valid`**.
-/

namespace LeanVM.Guest.DecodeR

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Fast LeanVM.Guest.Sites
open LeanVM.Ram LeanVM.Guest.B1 LeanVM.Guest.B1.Main LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Guest.Located LeanVM.Node LeanVM.Protocol.Compile LeanVM.Extraction
open LeanVM.Extraction.Fast
open LeanVM.Guest.Check (rdG)

@[expose] public section

/-- A child's read off the sites, at a dictionary whose lane table holds the powers and whose
frame map is the replayed one. -/
theorem kidRead_valid_of {d' : Dict} {dl₀ : K → Option ℕ} (hdl : DiscreteLogSpec dl₀)
    {P : End.DecoderPcs} (hD : End.DecoderObligations P) {input : PublicInput}
    {t : Execution guestProgram} (hv : ValidExecution guestProgram input t)
    (hd : PowsOK d' tagLanes (2 ^ max t.logMemorySize guestProgram.logSize))
    (hframes : framesR d' t.memory =
      frameVFastN (preTest (End.rowsReader (readTable (powTable t.logMemorySize) t.memory) t.keccakRows))
        (statesTable (powTable t.logMemorySize) (powTable guestProgram.logSize) guestProgram
          t.memory replayFuel ⟨addressOfIndex 0, 1⟩)
        (End.rowsReader (readTable (powTable t.logMemorySize) t.memory) t.keccakRows)) {c : ℕ}
    (hc : c < gLogR d' dl₀ (mw cellTabs d' t.memory (val% «main» "meta[6]"))) {r : Read}
    (hr : r = vsPiR cellTabs whirTabs d' t.memory dl₀
      (frR d' (fn_idx% verify_sub) (subArgsR cellTabs d' t.memory c) [])) :
    r.scalars.length ≤ 8192 ∧ (r.openings.map List.length).sum ≤ 362 ∧
      ∀ phase ∈ r.openings, ∀ o ∈ phase, o.leaf.length ≤ 128 ∧ o.leafIndex < 2 ^ 64 := by
  have hκ30 : t.logMemorySize ≤ 30 := hv.1.2.1
  have hℓ : guestProgram.logSize = 19 := guest_logSize
  have hN : 2 ^ max t.logMemorySize guestProgram.logSize ≤ 2 ^ 64 - 1 :=
    (Nat.pow_le_pow_right (by omega) (show max t.logMemorySize guestProgram.logSize ≤ 63 by
      omega)).trans (by norm_num)
  have hκN : 2 ^ t.logMemorySize ≤ 2 ^ max t.logMemorySize guestProgram.logSize :=
    Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h256 : 256 ≤ 2 ^ max t.logMemorySize guestProgram.logSize :=
    Nat.pow_le_pow_right (show 0 < 2 by omega)
      (show 8 ≤ max t.logMemorySize guestProgram.logSize by omega)
  have hκ64 : t.logMemorySize < 64 := by omega
  have hls : Lanes256 d' := ⟨_, hd, hN, h256⟩
  have hdl' := dlR_spec hd hN hdl
  have hrd := rdR_eq hd hN hκN t.memory
  have hσ : End.mainValWith (rdG t.memory t.keccakRows) = Check.valG t.memory 1 (certOf 1) := by
    funext v
    unfold End.mainValWith Check.valG
    generalize (certOf 1).locs.getD v.idx 0 = o
    rfl
  have hV : framesR d' t.memory = fun k ↦ replayFrameV t.memory (canonIndex k) := by
    rw [hframes, readTable_powTable hκ64, statesTable_eq hκ64, End.rowsReader_read]
    funext k
    rw [frameVFastN_eq, replayFrameV, readIn_powIndex hκ64]
    exact congrFun (frameVWith_eq_frameVFast _ (rdG t.memory t.keccakRows)).symm _
  have hrN : r = vsPiOfN (rdG t.memory t.keccakRows) (framesR d' t.memory (fn_idx% verify_sub)
      (subArgs (rdG t.memory t.keccakRows) (End.mainValWith (rdG t.memory t.keccakRows)) c) [])
      (framesR d' t.memory) (cursorLenWith (dlR d' dl₀)) := by
    rw [hr, subArgsR_eq (R := t.keccakRows), vsPiR_eq d' hls (R := t.keccakRows), hrd,
      End.rowsReader_read]
  have hcK : c < nKids (Check.valG t.memory 1 (certOf 1)) := by
    rw [mw_eq d' t.memory t.keccakRows, gLogR_eq hdl', hrd, End.rowsReader_read, hσ] at hc
    exact hc
  have h1 := End.kid_scalars_le hD hv hcK
  unfold kidFrame at h1
  have h2 := End.vsPiOfN_openings_count (rdG t.memory t.keccakRows) (framesR d' t.memory
    (fn_idx% verify_sub) (subArgs (rdG t.memory t.keccakRows)
      (End.mainValWith (rdG t.memory t.keccakRows)) c) []) (framesR d' t.memory)
    (cursorLenWith (dlR d' dl₀))
  have h3 := (End.vsPiOfN_openings (rdG t.memory t.keccakRows) (framesR d' t.memory
    (fn_idx% verify_sub) (subArgs (rdG t.memory t.keccakRows)
      (End.mainValWith (rdG t.memory t.keccakRows)) c) []) (framesR d' t.memory)
    (cursorLenWith (dlR d' dl₀))).2
  rw [← hrN] at h2 h3
  refine ⟨?_, h2.1, fun phase hp o ho ↦ ⟨h3 phase hp o ho, h2.2 phase hp o ho⟩⟩
  rw [hrN, hV, cursorLenWith_eq hdl']
  dsimp only
  rw [canon_verify_sub, vsPiOfN_eq, hσ]
  exact h1

/-- **On a valid execution, what a child's `verify_sub` frame read is small**, off the sites at
the replay's dictionary: at most `8192` scalars and `362` openings, each leaf of at most `128`
words at a position below `2^64`. -/
theorem kidRead_valid {d : Dict} (hl : Fresh d tagLanes) (he : Fresh d tagEntries)
    {dl₀ : K → Option ℕ} (hdl : DiscreteLogSpec dl₀) {P : End.DecoderPcs}
    (hD : End.DecoderObligations P) {input : PublicInput} {t : Execution guestProgram}
    (hv : ValidExecution guestProgram input t) {c : ℕ} :
    let d' := replayR dl₀ guestProgram t.memory genPows t.stepCount
      (tablesR d t.logMemorySize guestProgram) Registers.initial
    c < gLogR d' dl₀ (mw cellTabs d' t.memory (val% «main» "meta[6]")) →
    let r := vsPiR cellTabs whirTabs d' t.memory dl₀
      (frR d' (fn_idx% verify_sub) (subArgsR cellTabs d' t.memory c) [])
    r.scalars.length ≤ 8192 ∧ (r.openings.map List.length).sum ≤ 362 ∧
      ∀ phase ∈ r.openings, ∀ o ∈ phase, o.leaf.length ≤ 128 ∧ o.leafIndex < 2 ^ 64 := by
  intro d' hc r
  obtain ⟨hd, -, hframes⟩ := framesR_replay hl he hdl hv t.keccakRows
  exact kidRead_valid_of hdl hD hv hd hframes hc rfl

end

end LeanVM.Guest.DecodeR
