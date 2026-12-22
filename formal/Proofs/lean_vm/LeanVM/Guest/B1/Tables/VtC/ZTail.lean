/-
  LeanVM.Guest.B1.Tables.VtC.ZTail

  `verify_tables`' statements from the last permutation to the return, completely: the
  last permutation and its challenge, the public input's binding, the `frameAddr` of the last run
  and the returns.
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
import LeanVM.Guest.Value.Tower
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The public input's binding, completely

`vtZt_complete`: when the memory holds the last permutation's run at its address (`hfa`), the
permutation's state cells are `KECCAK` cells (`hst`), the public words' top limbs are zero (`hpi`)
and the pool holds the three binding claims at `nPooled ..< nPooled + 3` (the public words' limbs at
the challenge `rm`, then `0`), the statements hold; the function returns the run's address, the
cursor `N_COL_EVALS` words past the rounds', `g^n`, the bytecode value, `rm` and the rounds' cursor
(`ZtOut`).
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Fwd

@[expose] public section

/-- The tail: the last permutation to the return. -/
abbrev vtZtLo : ℕ := vtLastAt
abbrev vtZtHi : ℕ := pos% «verify_tables» "s73#0[5]" + 1

/-- The tail's statements evaluation alone does not settle. -/
noncomputable def zTRest : List Stmt := [
    .atom (.keccak ([.n (val% «verify_tables» "rate[0]@53"), .n (val% «verify_tables» "rate[1]@53"),
        .n (val% «verify_tables» "rate[2]@53"), .n (val% «verify_tables» "rate[3]@53"),
        .n (val% «verify_tables» "rate[4]@52"), .n (val% «verify_tables» "rate[5]@52"),
        .n (val% «verify_tables» "rate[6]@52"), .n (val% «verify_tables» "rate[7]@52"),
        .n (val% «verify_tables» "nxt[8]@52"), .n (val% «verify_tables» "nxt[9]@52"),
      .n (val% «verify_tables» "nxt[10]@52"), .n (val% «verify_tables» "nxt[11]@52"),
          .n (val% «verify_tables» "nxt[12]@52")] ++ zeroSlots vtZ) (vRun vtLastOut 13) fsFlags),
    .atom (.assertInK (.n (val% «verify_tables» "lo[0]@1")) (.n (val% «verify_tables» "hi@1"))),
    .atom (.assertInK (.n (val% «verify_tables» "lo[0]@2")) (.n (val% «verify_tables» "hi@2"))),
    .atom (.load (.n (val% «verify_tables» "s67#2")) (.n (val% «verify_tables» "claim_pool")) nPooled),
    .atom (.load (.n (val% «verify_tables» "s69#2")) (.n (val% «verify_tables» "claim_pool")) (nPooled + 1)),
    .atom (.load (.n (val% «verify_tables» "s71#0")) (.n (val% «verify_tables» "claim_pool")) (nPooled + 2)),
    .atom (.frameAddr (.n vtPtr) (vRun vtLastOut 13))]

theorem zTail_rest : stmtsEqb (((vtAt vtZtLo).take (vtZtHi - vtZtLo)).filter (fun s ↦ !autoB s)) zTRest = true := by
  decide +kernel

/-- What the tail gives: the returned values, the run's address, the cursor past the evaluations,
`g^n`, the bytecode value, `rm` and the rounds' cursor. -/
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
    VSH (coreProgram.Rel rd) rd σv (.atom (.keccak ([.n (val% «verify_tables» "rate[0]@53"),
    .n (val% «verify_tables» "rate[1]@53"), .n (val% «verify_tables» "rate[2]@53"),
    .n (val% «verify_tables» "rate[3]@53"), .n (val% «verify_tables» "rate[4]@52"),
    .n (val% «verify_tables» "rate[5]@52"),
      .n (val% «verify_tables» "rate[6]@52"), .n (val% «verify_tables» "rate[7]@52"),
          .n (val% «verify_tables» "nxt[8]@52"), .n (val% «verify_tables» "nxt[9]@52"),
          .n (val% «verify_tables» "nxt[10]@52"), .n (val% «verify_tables» "nxt[11]@52"),
          .n (val% «verify_tables» "nxt[12]@52")] ++ zeroSlots vtZ) (vRun vtLastOut 13) fsFlags)) := by
  have hzs := vt_zeros (rd := rd) (w := w) (args := args) hl
  have q0 := vtc_packTop (rd := rd) (wo := w) hl (x := .n (val% «verify_tables» "x@207")) (b :=
      (val% «verify_tables» "x@207") + 1) (t := dsObserve)
    (pos := (pos% «verify_tables» "x@207") + 1) (by simp) (by decide +kernel)
  have q1 := vtc_packTop (rd := rd) (wo := w) hl (x := .n (val% «verify_tables» "x@208")) (b :=
      (val% «verify_tables» "x@208") + 1) (t := dsObserve)
    (pos := (pos% «verify_tables» "x@208") + 1) (by simp) (by decide +kernel)
  have q2 := vtc_packTop (rd := rd) (wo := w) hl (x := .n (val% «verify_tables» "x@209")) (b :=
      (val% «verify_tables» "x@209") + 1) (t := dsObserve)
    (pos := (pos% «verify_tables» "x@209") + 1) (by simp) (by decide +kernel)
  have q3 := vtc_packTop (rd := rd) (wo := w) hl (x := .n (val% «verify_tables» "x@210")) (b :=
      (val% «verify_tables» "x@210") + 1) (t := dsObserve)
    (pos := (pos% «verify_tables» "x@210") + 1) (by simp) (by decide +kernel)
  exact vtB_keccakAt (rd := rd) (wo := w) (ins := [.n (val% «verify_tables» "rate[0]@53"),
      .n (val% «verify_tables» "rate[1]@53"), .n (val% «verify_tables» "rate[2]@53"),
      .n (val% «verify_tables» "rate[3]@53"), .n (val% «verify_tables» "rate[4]@52"),
      .n (val% «verify_tables» "rate[5]@52"),
    .n (val% «verify_tables» "rate[6]@52"), .n (val% «verify_tables» "rate[7]@52"),
        .n (val% «verify_tables» "nxt[8]@52"), .n (val% «verify_tables» "nxt[9]@52"),
        .n (val% «verify_tables» "nxt[10]@52"), .n (val% «verify_tables» "nxt[11]@52"),
        .n (val% «verify_tables» "nxt[12]@52")]) (outs := vRun vtLastOut 13) (z := vtZ) hl vtLastAt
    (by decide +kernel) rfl (by simp) ⟨hzs 0 (by norm_num), hzs 1 (by norm_num)⟩ (by
      have hsv : vtStateIn vtNPerm = vRun (val% «verify_tables» "nxt[8]@52") 5 := by decide +kernel
      have hs : ∀ k < 5, (σv (.n ((val% «verify_tables» "nxt[8]@52") + k))).limb 2 = 0 := fun k hk ↦
        hst _ (by rw [hsv]; simp only [vRun, List.mem_map, List.mem_range]; exact ⟨k, hk, rfl⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro v (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact q0.1
      · exact q0.2
      · exact q1.1
      · exact q1.2
      · exact q2.1
      · exact q2.2
      · exact q3.1
      · exact q3.2
      · exact hs 0 (by norm_num)
      · exact hs 1 (by norm_num)
      · exact hs 2 (by norm_num)
      · exact hs 3 (by norm_num)
      · exact hs 4 (by norm_num))

/-- **The tail's statements, completely.** -/
theorem vtZt_complete (hl : args.length = 16)
    (hfa : ∀ k < 13, LoadHolds rd (σv (.n vtPtr)) k (σv (.n (vtLastOut + k))))
    (hst : ∀ v ∈ vtStateIn vtNPerm, (σv v).limb 2 = 0)
    (hpi : (σv (.n (val% «verify_tables» "pi_0"))).limb 2 = 0 ∧ (σv (.n (val% «verify_tables» "pi_1"))).limb 2 = 0)
    (hp0 : LoadHolds rd (σv (.n (val% «verify_tables» "claim_pool"))) nPooled (multilinearEval
      [ofK ((σv (.n (val% «verify_tables» "pi_0"))).limb 0),
      ofK ((σv (.n (val% «verify_tables» "pi_1"))).limb 0)] [σv (.n (val% «verify_tables» "challenge@2"))]))
    (hp1 : LoadHolds rd (σv (.n (val% «verify_tables» "claim_pool"))) (nPooled + 1) (multilinearEval
      [ofK ((σv (.n (val% «verify_tables» "pi_0"))).limb 1),
      ofK ((σv (.n (val% «verify_tables» "pi_1"))).limb 1)] [σv (.n (val% «verify_tables» "challenge@2"))]))
    (hp2 : LoadHolds rd (σv (.n (val% «verify_tables» "claim_pool"))) (nPooled + 2) 0) :
    (∀ s ∈ (vtPre.drop vtZtLo).take (vtZtHi - vtZtLo), VSH (coreProgram.Rel rd) rd σv s) ∧ ZtOut σv := by
  -- the public words' limbs
  have limb : ∀ (p v d : ℕ), stmtsEqb [.atom (.hint (.limbs (.n v) [.n d]))] ((vtAt p).take 1) = true →
      σv (.n d) = ofK ((σv (.n v)).limb 0) := fun p v d heq ↦ by
    have h := vt_goodAt (rd := rd) (w := w) hl p _ heq
    simp only [GoodS, fixNe, Good] at h
    simpa [limbAt] using h 0 (by simp)
  have l1 := limb (pos% «verify_tables» "lo[0]@1") (val% «verify_tables» "pi_0") (val% «verify_tables» "lo[0]@1")
      (by decide +kernel)
  have l2 := limb (pos% «verify_tables» "lo[0]@2") (val% «verify_tables» "pi_1") (val% «verify_tables» "lo[0]@2")
      (by decide +kernel)
  have h1 : σv (.n (val% «verify_tables» "hi@1")) = ofK ((σv (.n (val% «verify_tables» "pi_0"))).limb 1) := by
    rw [zM hl (pos% «verify_tables» "hi@1") (val% «verify_tables» "hi@1") (val% «verify_tables» "hi@1~0")
        (val% «verify_tables» "hi@1~1") (by omega) (by omega) (by decide +kernel),
      zA hl (pos% «verify_tables» "hi@1~0") (val% «verify_tables» "hi@1~0") (val% «verify_tables» "pi_0")
      (val% «verify_tables» "lo[0]@1") (by decide +kernel),
      zK hl (pos% «verify_tables» "hi@1~1") (val% «verify_tables» "hi@1~1") (word 1 0 1) (by decide +kernel),
      word_y_inv, l1]
    exact split_hi hpi.1
  have h2 : σv (.n (val% «verify_tables» "hi@2")) = ofK ((σv (.n (val% «verify_tables» "pi_1"))).limb 1) := by
    rw [zM hl (pos% «verify_tables» "hi@2") (val% «verify_tables» "hi@2") (val% «verify_tables» "hi@2~0")
        (val% «verify_tables» "hi@2~1") (by omega) (by omega) (by decide +kernel),
      zA hl (pos% «verify_tables» "hi@2~0") (val% «verify_tables» "hi@2~0") (val% «verify_tables» "pi_1")
      (val% «verify_tables» "lo[0]@2") (by decide +kernel),
      zK hl (pos% «verify_tables» "hi@2~1") (val% «verify_tables» "hi@2~1") (word 1 0 1) (by decide +kernel),
      word_y_inv, l2]
    exact split_hi hpi.2
  have i1 : VSH (coreProgram.Rel rd) rd σv (.atom (.assertInK (.n (val% «verify_tables» "lo[0]@1")) (.n
      (val% «verify_tables» "hi@1")))) := by
    show IsInK _ ∧ IsInK _
    rw [l1, h1]; exact ⟨ofK_isInK _, ofK_isInK _⟩
  have i2 : VSH (coreProgram.Rel rd) rd σv (.atom (.assertInK (.n (val% «verify_tables» "lo[0]@2")) (.n
      (val% «verify_tables» "hi@2")))) := by
    show IsInK _ ∧ IsInK _
    rw [l2, h2]; exact ⟨ofK_isInK _, ofK_isInK _⟩
  have s1 : VSH (coreProgram.Rel rd) rd σv (.atom (.load (.n (val% «verify_tables» "s67#2")) (.n
      (val% «verify_tables» "claim_pool")) nPooled)) := by
    show LoadHolds rd _ _ _
    have e : multilinearEval [ofK ((σv (.n (val% «verify_tables» "pi_0"))).limb 0),
        ofK ((σv (.n (val% «verify_tables» "pi_1"))).limb 0)] [σv (.n (val% «verify_tables» "challenge@2"))] =
        σv (.n (val% «verify_tables» "s67#2")) := by
      rw [zA hl (pos% «verify_tables» "s67#2") (val% «verify_tables» "s67#2") (val% «verify_tables» "lo[0]@1")
          (val% «verify_tables» "s67#1") (by decide +kernel),
        zM hl (pos% «verify_tables» "s67#1") (val% «verify_tables» "s67#1") (val% «verify_tables» "challenge@2")
        (val% «verify_tables» "s67#0") (by omega) (by omega) (by decide +kernel),
        zA hl (pos% «verify_tables» "s67#0") (val% «verify_tables» "s67#0") (val% «verify_tables» "lo[0]@1")
        (val% «verify_tables» "lo[0]@2") (by decide +kernel),
        l1, l2]
      simp only [multilinearEval, List.foldl, foldPairs, List.headD]
      ring
    rw [← e]; exact hp0
  have s2 : VSH (coreProgram.Rel rd) rd σv (.atom (.load (.n (val% «verify_tables» "s69#2")) (.n
      (val% «verify_tables» "claim_pool")) (nPooled + 1))) := by
    show LoadHolds rd _ _ _
    have e : multilinearEval [ofK ((σv (.n (val% «verify_tables» "pi_0"))).limb 1),
        ofK ((σv (.n (val% «verify_tables» "pi_1"))).limb 1)] [σv (.n (val% «verify_tables» "challenge@2"))] =
        σv (.n (val% «verify_tables» "s69#2")) := by
      rw [zA hl (pos% «verify_tables» "s69#2") (val% «verify_tables» "s69#2") (val% «verify_tables» "hi@1")
          (val% «verify_tables» "s69#1") (by decide +kernel),
        zM hl (pos% «verify_tables» "s69#1") (val% «verify_tables» "s69#1") (val% «verify_tables» "challenge@2")
        (val% «verify_tables» "s69#0") (by omega) (by omega) (by decide +kernel),
        zA hl (pos% «verify_tables» "s69#0") (val% «verify_tables» "s69#0") (val% «verify_tables» "hi@1")
        (val% «verify_tables» "hi@2") (by decide +kernel),
        h1, h2]
      simp only [multilinearEval, List.foldl, foldPairs, List.headD]
      ring
    rw [← e]; exact hp1
  have s3 : VSH (coreProgram.Rel rd) rd σv (.atom (.load (.n (val% «verify_tables» "s71#0")) (.n
      (val% «verify_tables» "claim_pool")) (nPooled + 2))) := by
    show LoadHolds rd _ _ _
    rw [(zK hl (pos% «verify_tables» "s71#0") (val% «verify_tables» "s71#0") (word 0 0)
        (by decide +kernel)).trans word_zero]; exact hp2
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
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := hs
    · exact kk
    · exact i1
    · exact i2
    · exact s1
    · exact s2
    · exact s3
    · exact hfa'
  · rw [cp (pos% «verify_tables» "s73#0[1]") (val% «verify_tables» "s73#0[1]") (val% «verify_tables» "s73#3")
  (by decide +kernel),
      zM hl (pos% «verify_tables» "s73#3") (val% «verify_tables» "s73#3") (val% «verify_tables» "cursor@2")
      (val% «verify_tables» "s73#2") (by omega) (by omega) (by decide +kernel),
      zK hl (pos% «verify_tables» "s73#2") (val% «verify_tables» "s73#2") (word 31158272 0) (by decide +kernel), vtWNEv]

end

end
end LeanVM.Guest.B1.Tables
