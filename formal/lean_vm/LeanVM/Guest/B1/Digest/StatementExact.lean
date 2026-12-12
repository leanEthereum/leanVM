/-
  LeanVM.Guest.B1.Digest.StatementExact

  `statement_digest` is exact on every valid tree: its `pack_pair` hints are pinned by the `KECCAK` cells' zero top
  limbs.
-/

module

public import LeanVM.Guest.Exact.Ok
public import LeanVM.Guest.B1.Digest.Statement
import LeanVM.Guest.B1.Fs.Templates

/-!
# `statement_digest`, exact

Pair `p`'s two `limbs` hints write one limb each: `sdTop p` the low limb of `s·y`, which is `s`'s top limb
(`mul_y_limb0`), and `sdLo p` `t`'s low limb. No atom after them pins them, but on a path that holds the reference
function's commands hold on the core values' words (`sd_linked`), the loads and the hints owning the names `cell`, `top`
and `lo` (`sd_owners`), so the `KECCAK` cells' zero top limbs make the hints those limbs (`sdRef_pins`): every path that
holds is exact (`sd_pathExact`), and `statement_digest`, calling nothing, is in `ExactOk`.
-/

namespace LeanVM.Guest.Memory

open LeanVM.Parameters LeanVM.Guest.Core

@[expose] public section

/-- The atoms of a block's straight-line prefix. -/
def straightAtoms : List Stmt → List Atom
  | [] => []
  | .atom a :: ss => a :: straightAtoms ss
  | .call .. :: ss => straightAtoms ss
  | .callIf .. :: ss => straightAtoms ss
  | .ite .. :: _ => []
  | .match_ .. :: _ => []
  | .dispatch .. :: _ => []
  | .ret _ :: _ => []

/-- **An atom of a block's straight-line prefix holds** when the block does. -/
theorem holds_of_straightAtoms {C : CallRel} {rd : Reader} {σ : Val} {a : Atom} :
    ∀ {ss : List Stmt} {next : Prop} {kret : List E → Prop}, Stmt.HoldsList C rd σ ss next kret →
      a ∈ straightAtoms ss → a.Holds rd σ
  | .atom _ :: _, _, _, h, hm => by
    simp only [Stmt.HoldsList, Stmt.Holds] at h
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h.1
    · exact holds_of_straightAtoms h.2 hm
  | .call .. :: _, _, _, h, hm => holds_of_straightAtoms h.2 hm
  | .callIf .. :: _, _, _, h, hm => holds_of_straightAtoms h.2.2 hm
  | [], _, _, _, hm | .ite .. :: _, _, _, _, hm | .match_ .. :: _, _, _, _, hm | .dispatch .. :: _, _, _, _, hm
  | .ret _ :: _, _, _, _, hm => by simp [straightAtoms] at hm

end
end LeanVM.Guest.Memory

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory LeanVM.Guest.Ref
open LeanVM.Guest.B1 (mul_y_limb0)

@[expose] public section

/-- Pair `p`'s hint of its first word's top limb: one limb of the product by `Y_TOWER`. -/
def sdTop (p : ℕ) : Atom := .hint (.limbs (.n (20 + 15 * p)) [.n (21 + 15 * p)])

/-- Pair `p`'s hint of its second word's low limb. -/
def sdLo (p : ℕ) : Atom := .hint (.limbs (.n (18 + 15 * p)) [.n (22 + 15 * p)])

/-- `statement_digest`'s computed hints. -/
def sdSites : List Atom := (List.range stmtPairs).flatMap fun p => [sdTop p, sdLo p]

theorem sd_sites : Stmt.blockNextOk (fun a => isComputed a && !decide (a ∈ sdSites)) pinsInverse
    (fn% «statement_digest»).body = true := by
  decide +kernel

/-- Pair `p`'s loads and hints. -/
def sdOwned (p : ℕ) : List (ℕ × SdName) :=
  [(17 + 15 * p, .cell (2 * p)), (18 + 15 * p, .cell (2 * p + 1)), (21 + 15 * p, .top p), (22 + 15 * p, .lo p)]

theorem sd_owners : ownersAt sdMap ((List.range stmtPairs).flatMap sdOwned) = true := by
  decide +kernel

/-- Pair `p`'s product by `Y_TOWER`, before any branch. -/
theorem sd_prefix : (List.range stmtPairs).all (fun p =>
    decide (.const (.n (19 + 15 * p)) (LeanVM.Guest.word 0 1) ∈ straightAtoms (fn% «statement_digest»).body) &&
    decide (.mul (.n (20 + 15 * p)) (.n (17 + 15 * p)) (.n (19 + 15 * p)) ∈
      straightAtoms (fn% «statement_digest»).body)) = true := by
  decide +kernel

theorem sd_callees : Stmt.blockCallees (fn% «statement_digest»).body = [] := by
  decide +kernel

/-- **Every path of `statement_digest` that holds is exact.** -/
theorem sd_pathExact : PathExactFn fn% «statement_digest» := by
  refine pathExact_of_sites sd_sites fun rd σ es vs hw hes a ha _ => ?_
  have h : Stmt.HoldsList (fun _ _ _ => True) rd σ (fn% «statement_digest»).body False (fun _ => True) :=
    holdsList_of_walk _ (by rw [hw]; exact ⟨fun e he => ⟨hes e he, fun _ _ _ _ => trivial⟩, trivial⟩)
  obtain ⟨-, hpos, hsat, -⟩ := Map.check_fwd_at sd_linked sd_owners h
  obtain ⟨p, hp, ha⟩ := List.mem_flatMap.mp ha
  have own : ∀ i x, (i, x) ∈ sdOwned p → sdMap.rho σ x = σ (.n i) :=
    fun i x hx => hpos (i, x) (List.mem_flatMap.mpr ⟨p, hp, hx⟩)
  obtain ⟨htop, hlo⟩ := sdRef_pins hsat p (List.mem_range.mp hp)
  rw [own (21 + 15 * p) (.top p) (by simp [sdOwned]), own (17 + 15 * p) (.cell (2 * p)) (by simp [sdOwned])] at htop
  rw [own (22 + 15 * p) (.lo p) (by simp [sdOwned]), own (18 + 15 * p) (.cell (2 * p + 1)) (by simp [sdOwned])] at hlo
  have hpre := List.all_eq_true.mp sd_prefix p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpre
  have hc : σ (.n (19 + 15 * p)) = LeanVM.Guest.word 0 1 := holds_of_straightAtoms h hpre.1
  have hm : σ (.n (20 + 15 * p)) = σ (.n (17 + 15 * p)) * σ (.n (19 + 15 * p)) := holds_of_straightAtoms h hpre.2
  rcases List.mem_cons.mp ha with rfl | ha
  · show [σ (.n (21 + 15 * p))] = [ofK ((σ (.n (20 + 15 * p))).limb 0)]
    rw [hm, hc, mul_y_limb0, htop]
  · rw [List.mem_singleton.mp ha]
    show [σ (.n (22 + 15 * p))] = [ofK ((σ (.n (18 + 15 * p))).limb 0)]
    rw [hlo]

/-- **`statement_digest` is exact on every valid tree.** -/
theorem statement_digest_exactOk : ExactOk fn_idx% «statement_digest» :=
  .node find_statement_digest sd_pathExact fun g hg _ => absurd hg (by rw [sd_callees]; exact List.not_mem_nil)

end
end LeanVM.Guest.B1.Digest
