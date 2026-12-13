/-
  Guest.Functions.Tables.VerifyTablesComplete.ZTail

  `verify_tables`' statements `nxt[0]@51 ..< ret` (positions `5714 ..< 5742`), completely: the
  last permutation, the public input's binding, the `frameAddr` of the last run and the returns.
-/

module

public import Guest.Functions.Tables.VerifyTablesComplete.ZSetup
public import Guest.Functions.Tables.VerifyTablesComplete.Hon
import Guest.Functions.Tables.VerifyTablesComplete.BGlue
import Guest.ValRef
import Guest.Data.ValNames.verify_tables
import Guest.Functions.Tables.VerifyTables.Pi
public import Guest.Functions.Tables.VerifyTables.EvalsT
import Guest.Value.Tower
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The public input's binding, completely

`vtZt_complete`: when the memory holds the last permutation's run at its address (`hfa`) and the
pool holds the two binding claims at `193`, `194` (the public words' limbs at the challenge
`rm`, the last permutation's cell `6261`), the statements hold; the function returns the run's
address, the cursor `N_COL_EVALS` words past the rounds', `g^n`, the bytecode value, `rm` and the
rounds' cursor (`ZtOut`).
-/

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value Common.Parameters
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Iop
  Common.Parameters
open LeanVM.Guest.Functions.ForwardEval

@[expose] public section

/-- The tail's statements evaluation alone does not settle. -/
noncomputable def zTRest : List Stmt := [
    .atom (.keccak ([.n 4671, .n 4672, .n 1543, .n 1543, .n 1543, .n 1544, .n 1545, .n 1546, .n 4665, .n 4666,
      .n 4667, .n 4668, .n 4669] ++ zeroSlots 1543) (vRun 6261 13) fsFlags),
    .atom (.assertInK (.n 6274) (.n 6277)),
    .atom (.assertInK (.n 6278) (.n 6281)),
    .atom (.load (.n 6284) (.n 11) 193),
    .atom (.load (.n 6287) (.n 11) 194),
    .atom (.frameAddr (.n 6288) (vRun 6261 13))]

theorem zTail_rest : stmtsEqb (((vtAt 5714).take 28).filter (fun s ↦ !autoB s)) zTRest = true := by
  decide +kernel

/-- What the tail gives: the returned values `6289, 6292 .. 6296`, the run's address, the cursor
past the evaluations, `g^n`, the bytecode value, `rm` and the rounds' cursor. -/
def ZtOut (σ : Val) : Prop :=
  σ (.n 6289) = σ (.n 6288) ∧ σ (.n 6292) = σ (.n 2367) * gen ^ vtNEv ∧ σ (.n 6293) = σ (.n 2277) ∧
    σ (.n 6294) = σ (.n 1610) ∧ σ (.n 6295) = σ (.n 6261) ∧ σ (.n 6296) = σ (.n 2367)

section
variable {rd : Reader} {w : ℕ → E} {args : List E}

local notation "σv" => vtσ rd w args

/-- **Statements `5714 ..< 5742`, completely.** -/
theorem vtZt_complete (hl : args.length = 18)
    (hfa : ∀ k < 13, LoadHolds rd (σv (.n 6288)) k (σv (.n (6261 + k))))
    (hp0 : LoadHolds rd (σv (.n 11)) 193 (multilinearEval
      [ofK ((σv (.n 2)).limb 0), ofK ((σv (.n 3)).limb 0)] [σv (.n 6261)]))
    (hp1 : LoadHolds rd (σv (.n 11)) 194 (multilinearEval
      [ofK ((σv (.n 2)).limb 1), ofK ((σv (.n 3)).limb 1)] [σv (.n 6261)])) :
    (∀ s ∈ (vtPre.drop 5714).take 28, VSH (coreProgram.Rel rd) rd σv s) ∧ ZtOut σv := by
  -- the public words' limbs
  have limb : ∀ (p v d : ℕ), stmtsEqb [.atom (.hint (.limbs (.n v) [.n d]))] ((vtAt p).take 1) = true →
      σv (.n d) = ofK ((σv (.n v)).limb 0) := fun p v d heq ↦ by
    have h := vt_goodAt (rd := rd) (w := w) hl p _ heq
    simp only [GoodS, fixNe, Good] at h
    simpa [limbAt] using h 0 (by simp)
  have l1 := limb 5715 2 6274 (by decide +kernel)
  have l2 := limb 5720 3 6278 (by decide +kernel)
  have h1 : σv (.n 6277) = ofK ((σv (.n 2)).limb 1) := by
    rw [zM hl 5718 6277 6275 6276 (by omega) (by omega) (by decide +kernel),
      zA hl 5716 6275 2 6274 (by decide +kernel), zK hl 5717 6276 (word 2 1) (by decide +kernel), word_y_inv, l1]
    exact split_hi _
  have h2 : σv (.n 6281) = ofK ((σv (.n 3)).limb 1) := by
    rw [zM hl 5723 6281 6279 6280 (by omega) (by omega) (by decide +kernel),
      zA hl 5721 6279 3 6278 (by decide +kernel), zK hl 5722 6280 (word 2 1) (by decide +kernel), word_y_inv, l2]
    exact split_hi _
  have i1 : VSH (coreProgram.Rel rd) rd σv (.atom (.assertInK (.n 6274) (.n 6277))) := by
    show IsInK _ ∧ IsInK _
    rw [l1, h1]; exact ⟨ofK_isInK _, ofK_isInK _⟩
  have i2 : VSH (coreProgram.Rel rd) rd σv (.atom (.assertInK (.n 6278) (.n 6281))) := by
    show IsInK _ ∧ IsInK _
    rw [l2, h2]; exact ⟨ofK_isInK _, ofK_isInK _⟩
  have s1 : VSH (coreProgram.Rel rd) rd σv (.atom (.load (.n 6284) (.n 11) 193)) := by
    show LoadHolds rd _ _ _
    have e : multilinearEval [ofK ((σv (.n 2)).limb 0), ofK ((σv (.n 3)).limb 0)] [σv (.n 6261)] =
        σv (.n 6284) := by
      rw [zA hl 5727 6284 6274 6283 (by decide +kernel),
        zM hl 5726 6283 6261 6282 (by omega) (by omega) (by decide +kernel),
        zA hl 5725 6282 6274 6278 (by decide +kernel), l1, l2]
      simp only [multilinearEval, List.foldl, foldPairs, List.headD]
      ring
    rw [← e]; exact hp0
  have s2 : VSH (coreProgram.Rel rd) rd σv (.atom (.load (.n 6287) (.n 11) 194)) := by
    show LoadHolds rd _ _ _
    have e : multilinearEval [ofK ((σv (.n 2)).limb 1), ofK ((σv (.n 3)).limb 1)] [σv (.n 6261)] =
        σv (.n 6287) := by
      rw [zA hl 5731 6287 6277 6286 (by decide +kernel),
        zM hl 5730 6286 6261 6285 (by omega) (by omega) (by decide +kernel),
        zA hl 5729 6285 6277 6281 (by decide +kernel), h1, h2]
      simp only [multilinearEval, List.foldl, foldPairs, List.headD]
      ring
    rw [← e]; exact hp1
  have kk := vtB_keccakAt (rd := rd) (wo := w) (ins := [.n 4671, .n 4672, .n 1543, .n 1543, .n 1543, .n 1544,
    .n 1545, .n 1546, .n 4665, .n 4666, .n 4667, .n 4668, .n 4669]) (outs := vRun 6261 13) (z := 1543) hl 5714
    (by decide +kernel) rfl (by simp)
    ⟨(vt_constAt hl 1606 (by decide +kernel)).trans word_zero, (vt_constAt hl 1607 (by decide +kernel)).trans word_zero⟩
  have hfa' : VSH (coreProgram.Rel rd) rd σv (.atom (.frameAddr (.n 6288) (vRun 6261 13))) := by
    refine ⟨(hfa 0 (by norm_num)).1, fun k hk v hv ↦ ?_⟩
    simp only [length_vRun] at hk
    rw [(hfa k hk).2] at hv
    simp only [Option.some.injEq] at hv
    simp [vRun, ← hv]
  have cp : ∀ (p d x : ℕ), stmtsEqb [.atom (.copy (.n d) (.n x))] ((vtAt p).take 1) = true →
      σv (.n d) = σv (.n x) := fun p d x heq ↦ vt_goodAt (rd := rd) (w := w) hl p _ heq
  refine ⟨vt_blockR hl 5714 28 zTRest zTail_rest fun s hs _ ↦ ?_, cp 5734 6289 6288 (by decide +kernel),
    ?_, cp 5738 6293 2277 (by decide +kernel), cp 5739 6294 1610 (by decide +kernel),
    cp 5740 6295 6261 (by decide +kernel), cp 5741 6296 2367 (by decide +kernel)⟩
  · simp only [zTRest, List.mem_cons, List.not_mem_nil, or_false] at hs
    obtain rfl | rfl | rfl | rfl | rfl | rfl := hs
    · exact kk
    · exact i1
    · exact i2
    · exact s1
    · exact s2
    · exact hfa'
  · rw [cp 5737 6292 6291 (by decide +kernel),
      zM hl 5736 6291 2367 6290 (by omega) (by omega) (by decide +kernel),
      zK hl 5735 6290 (word 11529215046068470712 0) (by decide +kernel), vtWNEv]

end

end
end LeanVM.Guest.Functions.Tables
