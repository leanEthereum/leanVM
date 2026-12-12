/-
  LeanVM.Guest.B1.Tables.VtC.ZTail

  `verify_tables`' statements from the last permutation's tail run to the return, completely: the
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

/-- The tail: the last permutation's tail run to the return. -/
abbrev vtZtLo : ℕ := vtLastAt - 4
abbrev vtZtHi : ℕ := pos% «verify_tables» "s87#0[5]" + 1

/-- The tail's statements evaluation alone does not settle. -/
noncomputable def zTRest : List Stmt := [
    .atom (.keccak ([.n 5992, .n 5994, .n 6002, .n 6004, .n 7723, .n 7724, .n 7725, .n 7726, .n 5981, .n 5982,
      .n 5983, .n 5984, .n 5985] ++ zeroSlots 1197) (vRun 7727 13) fsFlags),
    .atom (.assertInK (.n 7743) (.n 7746)),
    .atom (.assertInK (.n 7747) (.n 7750)),
    .atom (.load (.n 7753) (.n 11) nPooled),
    .atom (.load (.n 7756) (.n 11) (nPooled + 1)),
    .atom (.load (.n 7757) (.n 11) (nPooled + 2)),
    .atom (.frameAddr (.n 7758) (vRun 7727 13))]

theorem zTail_rest : stmtsEqb (((vtAt vtZtLo).take (vtZtHi - vtZtLo)).filter (fun s ↦ !autoB s)) zTRest = true := by
  decide +kernel

/-- What the tail gives: the returned values, the run's address, the cursor past the evaluations,
`g^n`, the bytecode value, `rm` and the rounds' cursor. -/
def ZtOut (σ : Val) : Prop :=
  σ (.n (val% «verify_tables» "s87#0")) = σ (.n vtPtr) ∧ σ (.n (val% «verify_tables» "s87#0[1]")) = σ (.n (val% «verify_tables» "cursor@5")) * gen ^ vtNEv ∧ σ (.n (val% «verify_tables» "s87#0[2]")) = σ (.n (val% «verify_tables» "g_zc_n")) ∧
    σ (.n (val% «verify_tables» "s87#0[3]")) = σ (.n (val% «verify_tables» "x@9")) ∧ σ (.n (val% «verify_tables» "s87#0[4]")) = σ (.n (val% «verify_tables» "challenge@3")) ∧ σ (.n (val% «verify_tables» "s87#0[5]")) = σ (.n (val% «verify_tables» "cursor@5"))

section
variable {rd : Reader} {w : ℕ → E} {args : List E}

local notation "σv" => vtσ rd w args

/-- **The last permutation holds** by evaluation, the state cells it reads `KECCAK` cells. -/
theorem vtZt_perm (hl : args.length = 17) (hst : ∀ v ∈ vtStateIn vtNPerm, (σv v).limb 2 = 0) :
    VSH (coreProgram.Rel rd) rd σv (.atom (.keccak ([.n 5992, .n 5994, .n 6002, .n 6004, .n 7723, .n 7724,
      .n 7725, .n 7726, .n 5981, .n 5982, .n 5983, .n 5984, .n 5985] ++ zeroSlots 1197) (vRun 7727 13) fsFlags)) := by
  have hzs := vt_zeros (rd := rd) (w := w) (args := args) hl
  have q0 := vtc_packTop (rd := rd) (wo := w) hl (x := .n (val% «verify_tables» "x@202")) (b := (val% «verify_tables» "x@202") + 1) (t := dsObserve)
    (pos := (pos% «verify_tables» "x@202") + 1) (by simp) (by decide +kernel)
  have q1 := vtc_packTop (rd := rd) (wo := w) hl (x := .n (val% «verify_tables» "x@203")) (b := (val% «verify_tables» "x@203") + 1) (t := dsObserve)
    (pos := (pos% «verify_tables» "x@203") + 1) (by simp) (by decide +kernel)
  have q2 := vtc_packTop (rd := rd) (wo := w) hl (x := .n (val% «verify_tables» "x@204")) (b := (val% «verify_tables» "x@204") + 1) (t := dsObserve)
    (pos := (pos% «verify_tables» "x@204") + 1) (by simp) (by decide +kernel)
  have cp : ∀ (p d x : ℕ), stmtsEqb [.atom (.copy (.n d) (.n x))] ((vtAt p).take 1) = true →
      σv (.n d) = σv (.n x) := fun p d x heq ↦ vt_goodAt (rd := rd) (w := w) hl p _ heq
  exact vtB_keccakAt (rd := rd) (wo := w) (ins := [.n 5992, .n 5994, .n 6002, .n 6004, .n 7723, .n 7724,
    .n 7725, .n 7726, .n 5981, .n 5982, .n 5983, .n 5984, .n 5985]) (outs := vRun 7727 13) (z := 1197) hl vtLastAt
    (by decide +kernel) rfl (by simp) ⟨hzs 0 (by norm_num), hzs 1 (by norm_num)⟩ (by
      have z0 : ∀ (p d : ℕ), stmtsEqb [.atom (.const (.n d) (word 0 0))] ((vtAt p).take 1) = true →
          (σv (.n d)).limb 2 = 0 := fun p d heq ↦ by rw [(zK hl p d _ heq).trans word_zero]; rfl
      have hsv : vtStateIn vtNPerm = vRun 5981 5 := by decide +kernel
      have hs : ∀ k < 5, (σv (.n (5981 + k))).limb 2 = 0 := fun k hk ↦
        hst _ (by rw [hsv]; simp only [vRun, List.mem_map, List.mem_range]; exact ⟨k, hk, rfl⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro v (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact q0.1
      · exact q0.2
      · exact q1.1
      · exact q1.2
      · rw [cp 7370 7723 6012 (by decide +kernel)]; exact q2.1
      · rw [cp 7371 7724 6014 (by decide +kernel)]; exact q2.2
      · exact z0 7372 7725 (by decide +kernel)
      · exact z0 7373 7726 (by decide +kernel)
      · exact hs 0 (by norm_num)
      · exact hs 1 (by norm_num)
      · exact hs 2 (by norm_num)
      · exact hs 3 (by norm_num)
      · exact hs 4 (by norm_num))

/-- **The tail's statements, completely.** -/
theorem vtZt_complete (hl : args.length = 17)
    (hfa : ∀ k < 13, LoadHolds rd (σv (.n vtPtr)) k (σv (.n (vtLastOut + k))))
    (hst : ∀ v ∈ vtStateIn vtNPerm, (σv v).limb 2 = 0)
    (hpi : (σv (.n 2)).limb 2 = 0 ∧ (σv (.n 3)).limb 2 = 0)
    (hp0 : LoadHolds rd (σv (.n 11)) nPooled (multilinearEval
      [ofK ((σv (.n 2)).limb 0), ofK ((σv (.n 3)).limb 0)] [σv (.n (val% «verify_tables» "challenge@3"))]))
    (hp1 : LoadHolds rd (σv (.n 11)) (nPooled + 1) (multilinearEval
      [ofK ((σv (.n 2)).limb 1), ofK ((σv (.n 3)).limb 1)] [σv (.n (val% «verify_tables» "challenge@3"))]))
    (hp2 : LoadHolds rd (σv (.n 11)) (nPooled + 2) 0) :
    (∀ s ∈ (vtPre.drop vtZtLo).take (vtZtHi - vtZtLo), VSH (coreProgram.Rel rd) rd σv s) ∧ ZtOut σv := by
  -- the public words' limbs
  have limb : ∀ (p v d : ℕ), stmtsEqb [.atom (.hint (.limbs (.n v) [.n d]))] ((vtAt p).take 1) = true →
      σv (.n d) = ofK ((σv (.n v)).limb 0) := fun p v d heq ↦ by
    have h := vt_goodAt (rd := rd) (w := w) hl p _ heq
    simp only [GoodS, fixNe, Good] at h
    simpa [limbAt] using h 0 (by simp)
  have l1 := limb 7378 2 7743 (by decide +kernel)
  have l2 := limb 7383 3 7747 (by decide +kernel)
  have h1 : σv (.n 7746) = ofK ((σv (.n 2)).limb 1) := by
    rw [zM hl 7381 7746 7744 7745 (by omega) (by omega) (by decide +kernel),
      zA hl 7379 7744 2 7743 (by decide +kernel), zK hl 7380 7745 (word 1 0 1) (by decide +kernel), word_y_inv, l1]
    exact split_hi hpi.1
  have h2 : σv (.n 7750) = ofK ((σv (.n 3)).limb 1) := by
    rw [zM hl 7386 7750 7748 7749 (by omega) (by omega) (by decide +kernel),
      zA hl 7384 7748 3 7747 (by decide +kernel), zK hl 7385 7749 (word 1 0 1) (by decide +kernel), word_y_inv, l2]
    exact split_hi hpi.2
  have i1 : VSH (coreProgram.Rel rd) rd σv (.atom (.assertInK (.n 7743) (.n 7746))) := by
    show IsInK _ ∧ IsInK _
    rw [l1, h1]; exact ⟨ofK_isInK _, ofK_isInK _⟩
  have i2 : VSH (coreProgram.Rel rd) rd σv (.atom (.assertInK (.n 7747) (.n 7750))) := by
    show IsInK _ ∧ IsInK _
    rw [l2, h2]; exact ⟨ofK_isInK _, ofK_isInK _⟩
  have s1 : VSH (coreProgram.Rel rd) rd σv (.atom (.load (.n 7753) (.n 11) nPooled)) := by
    show LoadHolds rd _ _ _
    have e : multilinearEval [ofK ((σv (.n 2)).limb 0), ofK ((σv (.n 3)).limb 0)] [σv (.n (val% «verify_tables» "challenge@3"))] =
        σv (.n 7753) := by
      rw [zA hl 7390 7753 7743 7752 (by decide +kernel),
        zM hl 7389 7752 (val% «verify_tables» "challenge@3") 7751 (by omega) (by omega) (by decide +kernel),
        zA hl 7388 7751 7743 7747 (by decide +kernel), l1, l2]
      simp only [multilinearEval, List.foldl, foldPairs, List.headD]
      ring
    rw [← e]; exact hp0
  have s2 : VSH (coreProgram.Rel rd) rd σv (.atom (.load (.n 7756) (.n 11) (nPooled + 1))) := by
    show LoadHolds rd _ _ _
    have e : multilinearEval [ofK ((σv (.n 2)).limb 1), ofK ((σv (.n 3)).limb 1)] [σv (.n (val% «verify_tables» "challenge@3"))] =
        σv (.n 7756) := by
      rw [zA hl 7394 7756 7746 7755 (by decide +kernel),
        zM hl 7393 7755 (val% «verify_tables» "challenge@3") 7754 (by omega) (by omega) (by decide +kernel),
        zA hl 7392 7754 7746 7750 (by decide +kernel), h1, h2]
      simp only [multilinearEval, List.foldl, foldPairs, List.headD]
      ring
    rw [← e]; exact hp1
  have s3 : VSH (coreProgram.Rel rd) rd σv (.atom (.load (.n 7757) (.n 11) (nPooled + 2))) := by
    show LoadHolds rd _ _ _
    rw [(zK hl 7396 7757 (word 0 0) (by decide +kernel)).trans word_zero]; exact hp2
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
    cp 7399 7759 7758 (by decide +kernel), ?_, cp 7403 7763 (val% «verify_tables» "g_zc_n") (by decide +kernel),
    cp 7404 7764 (val% «verify_tables» "x@9") (by decide +kernel), cp 7405 7765 (val% «verify_tables» "challenge@3") (by decide +kernel),
    cp 7406 7766 (val% «verify_tables» "cursor@5") (by decide +kernel)⟩
  · simp only [zTRest, List.mem_cons, List.not_mem_nil, or_false] at hs
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := hs
    · exact kk
    · exact i1
    · exact i2
    · exact s1
    · exact s2
    · exact s3
    · exact hfa'
  · rw [cp 7402 7762 7761 (by decide +kernel),
      zM hl 7401 7761 (val% «verify_tables» "cursor@5") 7760 (by omega) (by omega) (by decide +kernel),
      zK hl 7400 7760 (word 60856 0) (by decide +kernel), vtWNEv]

end

end
end LeanVM.Guest.B1.Tables
