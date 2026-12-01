/-
  Iop.Interface.ExtractorAgrees

  A sound polynomial commitment scheme's extractor agrees with any list decoder of its words on
  the opening's good runs (`Iop.Statement.Interface.ExtractorAgrees`).
-/

module

public import Iop.Statement.Interface.ExtractorAgrees
public import Iop.RoundByRound.SpecRules.Bind
public import Iop.Interface.PaperSound

/-!
# The extractor of a sound scheme agrees with the list decoder

`PolyCommitment.extractorAgrees_of_sound`: the opening's contract (`PolyCommitment.Sound.opening`)
for the bad stacks those violating the claim `c` starts from the pooled relation, which the root
alone gives, `c` being among the claims; where it returns in doom, the scheme's extractor returns
a candidate of the root's word satisfying `c`, which `dec` lists, so it is `q`.

`PolyCommitment.paperReady_of_sound`: such a scheme, whose opening samples before it accepts and
grinds at most `64` bits, is ready for WHIR's compiler with its extractor
(`PolyCommitment.paperSound_of_sound` and the scheme's out-of-domain facts).
-/

namespace Iop

open LeanVM.Parameters Iop.EndToEnd
open Iop.EndToEnd.Front (firstWordC)

@[expose] public section

/-- The first word of a history's commitments is kept by later commitments. -/
theorem firstWordC_commits_append {h₀ : List Ev} {W : Word} (hW : firstWordC (commits h₀) = some W)
    (l : List Ev) : firstWordC (commits (h₀ ++ l)) = some W := by
  rw [commits_append]
  unfold firstWordC at hW ⊢
  cases hc : commits h₀ with
  | nil => rw [hc] at hW; simp at hW
  | cons c cs => rw [hc] at hW; simpa using hW

/-- **A sound scheme's extractor agrees with any list decoder of its words** on the opening's
good runs. -/
theorem PolyCommitment.extractorAgrees_of_sound {C : PolyCommitment} (hC : C.Sound)
    {dec : ListDecoder} (hd : C.ListDecodes dec) : C.ExtractorAgrees dec := by
  intro μ R hadm claims c hc hlen hma h₀ W q hroot hW hq hcq huniq
  obtain ⟨S⟩ := hC.opening hadm claims hlen hma (fun q' ↦ ¬ StackClaim.Holds μ c q') h₀
  refine ⟨S.mono (fun h hp ↦ ⟨hp, ?_⟩) (fun _ h hg ↦ ?_) le_rfl le_rfl le_rfl⟩
  · subst hp
    exact ⟨hroot, fun _ _ _ _ hbad ↦ ⟨c, hc, hbad⟩⟩
  · obtain ⟨l, rfl, W', hW', q', hq', hcand, hgood⟩ := hg
    rw [firstWordC_commits_append hW l, Option.some.injEq] at hW'
    subst hW'
    exact ⟨l, rfl, by rw [hq', huniq q' ((hd hadm W q').2 hcand) (not_not.1 hgood)]⟩

/-- **A sound scheme is ready for WHIR's compiler with its extractor**, with any list decoder of
its words, where its opening samples before it accepts and grinds at most `64` bits. -/
theorem PolyCommitment.paperReady_of_sound {C : PolyCommitment} (hC : C.Sound)
    {dec : ListDecoder} (hd : C.ListDecodes dec)
    (hs : ∀ {μ R : ℕ}, C.Admissible μ R → ∀ (claims : List StackClaim) (l : List Ev),
      (C.opening μ R claims).after l = some (.ret ()) → ∃ c, Ev.sample c ∈ l)
    (hg : ∀ {μ R : ℕ}, C.Admissible μ R → ∀ (claims : List StackClaim) l b k,
      (C.opening μ R claims).after l = some (.grind b k) → b ≤ 64) :
    C.PaperReady dec where
  paperSound := PolyCommitment.paperSound_of_sound hC hd hs hg
  agrees := PolyCommitment.extractorAgrees_of_sound hC hd
  ood_lt_one := hC.ood_lt_one
  ood_row := hC.ood_row

end

end Iop
