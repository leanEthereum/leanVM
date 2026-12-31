/-
  LeanVM.Guest.B1.Tables.VtC.ZTail

  `verify_tables`' statements from the last permutation to the return, completely: the
  last permutation and its challenge, the `frameAddr` of the last run and the returns.
-/

module

public import LeanVM.Guest.B1.Tables.VtC.ZSetup
public import LeanVM.Guest.B1.Tables.VtC.Hon
import LeanVM.Guest.B1.Tables.VtC.BGlue
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_tables
import LeanVM.Guest.B1.Tables.Vt.Pi
public import LeanVM.Guest.B1.Tables.InterfaceP
import LeanVM.Guest.B1.Bits.Templates
public import LeanVM.Guest.B1.Tables.Vt.EvalsT
import LeanVM.Core.Value.Tower
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The squeeze and the return, completely

`vtZt_complete`: when the memory holds the last permutation's run at its address (`hfa`) and the
permutation's state cells are `KECCAK` cells (`hst`), the statements hold; the function returns the
run's address, the cursor `N_COL_EVALS` words past the rounds', `g^n`, the bytecode value, the
challenge and the rounds' cursor (`ZtOut`).
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Fwd

@[expose] public section

/-- The tail: the last permutation to the return. -/
abbrev vtZtLo : ℕ := vtLastAt
abbrev vtZtHi : ℕ := pos% «verify_tables» "s73#0[5]" + 1

/-- The tail's statements evaluation alone does not settle. -/
noncomputable def zTRest : List Stmt := [
    vtLastT,
    .atom (.frameAddr (.n vtPtr) (vRun vtLastOut 13))]

theorem zTail_rest : stmtsEqb (((vtAt vtZtLo).take (vtZtHi - vtZtLo)).filter (fun s ↦ !autoB s)) zTRest = true := by
  decide +kernel

/-- What the tail gives: the returned values, the run's address, the cursor past the evaluations,
`g^n`, the bytecode value, the challenge and the rounds' cursor. -/
def ZtOut (σ : Val) : Prop :=
  σ (.n (val% «verify_tables» "s73#0")) = σ (.n vtPtr) ∧ σ (.n (val% «verify_tables» "s73#0[1]")) = σ (.n
  (val% «verify_tables» "cursor@2")) * gen ^ vtNEv ∧ σ (.n (val% «verify_tables» "s73#0[2]")) = σ (.n
  (val% «verify_tables» "g_zc_n")) ∧
    σ (.n (val% «verify_tables» "s73#0[3]")) = σ (.n (val% «verify_tables» "x@6")) ∧ σ (.n
    (val% «verify_tables» "s73#0[4]")) = σ (.n (val% «verify_tables» "challenge@2")) ∧ σ (.n
    (val% «verify_tables» "s73#0[5]")) = σ (.n (val% «verify_tables» "cursor@2"))

section
variable {rd : Reader} {w : ℕ → E} {args : List E}

local notation "σv" => vtσ rd w args

/-- **The last permutation holds** by evaluation, the state cells it reads `KECCAK` cells. -/
theorem vtZt_perm (hl : args.length = 16) (hst : ∀ v ∈ vtStateIn vtNPerm, (σv v).limb 2 = 0) :
    VSH (coreProgram.Rel rd) rd σv vtLastT := by
  have hzs := vt_zeros (rd := rd) (w := w) (args := args) hl
  refine vtB_keccakAt (rd := rd) (wo := w)
    (ins := rateIns vtNLast (vtRate (4 * vtNPerm) vtNLast) vtZ ++ vtStateIn vtNPerm)
    (outs := vRun vtLastOut 13) (z := vtZ) hl vtLastAt vtLast_check (length_vtIns (by decide) _)
    (by simp) ⟨hzs 0 (by norm_num), hzs 1 (by norm_num)⟩ fun v hv ↦ ?_
  rcases List.mem_append.mp hv with h | h
  · rcases mem_rateIns h with h | ⟨i, hi, rfl⟩
    · exact vtc_rateTop hl (by decide) v h
    · rw [hzs i hi]; rfl
  · exact hst v h

/-- **The tail's statements, completely.** -/
theorem vtZt_complete (hl : args.length = 16)
    (hfa : ∀ k < 13, LoadHolds rd (σv (.n vtPtr)) k (σv (.n (vtLastOut + k))))
    (hst : ∀ v ∈ vtStateIn vtNPerm, (σv v).limb 2 = 0) :
    (∀ s ∈ (vtPre.drop vtZtLo).take (vtZtHi - vtZtLo), VSH (coreProgram.Rel rd) rd σv s) ∧ ZtOut σv := by
  have cp : ∀ (p d x : ℕ), stmtsEqb [.atom (.copy (.n d) (.n x))] ((vtAt p).take 1) = true →
      σv (.n d) = σv (.n x) := fun p d x heq ↦ vt_goodAt (rd := rd) (w := w) hl p _ heq
  have kk := vtZt_perm hl hst
  have hfa' : VSH (coreProgram.Rel rd) rd σv (.atom (.frameAddr (.n vtPtr) (vRun vtLastOut 13))) := by
    refine ⟨(hfa 0 (by norm_num)).1, fun k hk v hv ↦ ?_⟩
    simp only [length_vRun] at hk
    rw [(hfa k hk).2] at hv
    simp only [Option.some.injEq] at hv
    simp [vRun, ← hv]
  refine ⟨vt_blockR hl vtZtLo (vtZtHi - vtZtLo) zTRest zTail_rest fun s hs _ ↦ ?_,
    cp (pos% «verify_tables» "s73#0") (val% «verify_tables» "s73#0") vtPtr (by decide +kernel), ?_,
    cp (pos% «verify_tables» "s73#0[2]") (val% «verify_tables» "s73#0[2]") (val% «verify_tables» "g_zc_n")
    (by decide +kernel),
    cp (pos% «verify_tables» "s73#0[3]") (val% «verify_tables» "s73#0[3]") (val% «verify_tables» "x@6")
    (by decide +kernel),
    cp (pos% «verify_tables» "s73#0[4]") (val% «verify_tables» "s73#0[4]") (val% «verify_tables» "challenge@2")
    (by decide +kernel),
    cp (pos% «verify_tables» "s73#0[5]") (val% «verify_tables» "s73#0[5]") (val% «verify_tables» "cursor@2")
    (by decide +kernel)⟩
  · simp only [zTRest, List.mem_cons, List.not_mem_nil, or_false] at hs
    obtain rfl | rfl := hs
    · exact kk
    · exact hfa'
  · rw [cp (pos% «verify_tables» "s73#0[1]") (val% «verify_tables» "s73#0[1]") (val% «verify_tables» "s73#3")
  (by decide +kernel),
      zM hl (pos% «verify_tables» "s73#3") (val% «verify_tables» "s73#3") (val% «verify_tables» "cursor@2")
      (val% «verify_tables» "s73#2") (by omega) (by omega) (by decide +kernel),
      zK hl (pos% «verify_tables» "s73#2") (val% «verify_tables» "s73#2") (word vtGNEv 0) (by decide +kernel), vtWNEv]

end

end
end LeanVM.Guest.B1.Tables
