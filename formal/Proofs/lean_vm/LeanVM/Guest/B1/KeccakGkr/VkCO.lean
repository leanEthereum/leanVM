/-
  LeanVM.Guest.B1.KeccakGkr.VkCO

  `verify_keccak`'s opening up to the slices, completely.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkCCK
public import LeanVM.Guest.B1.KeccakGkr.Lib
import LeanVM.Guest.B1.KeccakGkr.VkOpen
import LeanVM.Guest.B1.KeccakGkr.VkCA
import LeanVM.Guest.B1.KeccakGkr.FsComplete
import LeanVM.Guest.B1.KeccakGkr.PackComplete
import LeanVM.Guest.B1.KeccakGkr.PackChain
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import LeanVM.Guest.B1.Tables.Perms

/-!
# The opening, completely

On a valuation satisfying the equations of the body (`GoodS`, the honest valuation `vkσ`),
`vkOpen_complete`: from the pointer `605` to the run of the layers' last state `S2`, `gamma`'s
permutation (`612`) is a run of `S2`'s next state, `gamma` (`627`) its challenge and its address
`633` names it; the batch (`632`), `eq(rho, z)` on the pack (`659`), the last claim's point pointer
(`660`), the loop's guard and arguments (`663` to `668`), its last record
`672 = records·g^(5(τ - 4))`, the slot's point `673 = z_vals·g^τ` and the words `674` to `676`
read through `672` are what the memory and the oracle give, and the section holds once the first
record (stored through `53`) and the last one (read through `672`) are in memory.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Fwd

@[expose] public section

variable {rd : Reader} {w : ℕ → E} {σ : Val}

/-- The loads of the opening that read memory: the five through the layers' pointer, the last
claim's value and point pointer, the last record's first three words. -/
def openRd : List Atom :=
  [.load (.n 607) (.n 605) 8, .load (.n 608) (.n 605) 9, .load (.n 609) (.n 605) 10,
    .load (.n 610) (.n 605) 11, .load (.n 611) (.n 605) 12, .load (.n 628) (.n 92) 264,
    .load (.n 660) (.n 92) 266, .load (.n 674) (.n 672) 0, .load (.n 675) (.n 672) 1,
    .load (.n 676) (.n 672) 2]

/-- The pointers `eq(rho, z)` loads through: the instance coordinates and the point. -/
def eqLowPs : List (V × ℕ × ℕ) := [(.n 3, 0, 4), (.n 7, 0, 4)]

/-- What the kernel checks of the opening: no pin, its reads are not stores, `eq(rho, z)`'s
residual atoms are reads through `eqLowPs`. -/
theorem open_ker : vkOpenT.all (fun s ↦ !pinB s) = true ∧ noneIn openRd vkSt = true ∧
    (eqLowT 637).all isAtom = true ∧ (resid (atomsL (eqLowT 637))).all (ldR eqLowPs) = true ∧
    noneIn (resid (atomsL (eqLowT 637))) vkSt = true := by
  decide +kernel

/-- **`verify_keccak`'s opening up to the slices, completely.** The hypotheses: the head's
values (`τ`, `pack_g` at `11`, `g^τ` at `2`, the padding run at `62`); the pointer `605` to the
layers' last state `S2`; the run of its next state at the address `633` (the frame's run);
the last claim's value `v` and point pointer `pp` at `claims·g^264`, `claims·g^266`; the
instance coordinates `rs` at `3`, the point's first four `zs` at `z_vals`; the first record at
`records` (`53`): the plain rounds' returns `634 … 636`, `1` and `eq(rho, z)`; the last record
`rm` at `records·g^(5(τ - 4))`. -/
theorem vkOpen_complete (hσ : ∀ v, σ v = σ (.n v.idx))
    (hg : ∀ s ∈ vkOpenT, pinB s = false → GoodS rd vkSt w σ s)
    {τ : ℕ} (hτ1 : 9 ≤ τ) (hτ2 : τ ≤ 28) (h11 : σ (.n 11) = gen ^ (τ - 4))
    (h2 : σ (.n 2) = gen ^ τ) (hpad : PadRunOk σ 62)
    {S2 : KeccakState} (hS2 : PtrAt rd (σ (.n 605)) S2)
    (h679 : StateAt rd (σ (.n 633)) (⟨S2, []⟩ : Fs).perm)
    {v pp : E} (hv : LoadHolds rd (σ (.n 92)) 264 v) (hpp : LoadHolds rd (σ (.n 92)) 266 pp)
    {rs zs : List E} (hrsL : 4 ≤ rs.length) (hzsL : zs.length = 4)
    (hrs : ReadsAt rd (σ (.n 3)) rs) (hzs : ReadsAt rd (σ (.n 7)) zs)
    (h53 : ReadsAt rd (σ (.n 53))
      [σ (.n 634), σ (.n 635), σ (.n 636), 1, eqEval (rs.take 4) zs])
    {rm : List E} (hrmL : 3 ≤ rm.length) (hrm : ReadsAt rd (σ (.n 53) * gen ^ (5 * (τ - 4))) rm) :
    RunOf σ (vRun 612 13) (⟨S2, []⟩ : Fs).perm ∧
    σ (.n 627) = challengeOf (⟨S2, []⟩ : Fs).perm ∧
    σ (.n 632) = v + σ (.n 627) * (σ (.n 83) + σ (.n 627) * σ (.n 5)) ∧
    σ (.n 659) = eqEval (rs.take 4) zs ∧ σ (.n 660) = pp ∧
    σ (.n 663) = 1 + gen ^ (τ - 4) ∧ σ (.n 663) ≠ 0 ∧ σ (.n 664) = 1 ∧
    σ (.n 666) = σ (.n 7) * gen ^ 4 ∧ σ (.n 668) = σ (.n 3) * gen ^ 4 ∧
    σ (.n 672) = σ (.n 53) * gen ^ (5 * (τ - 4)) ∧ σ (.n 673) = σ (.n 7) * gen ^ τ ∧
    (∀ j < 3, σ (.n (674 + j)) = rm.getD j 0) ∧
    ∀ {next : Prop} {kret : List E → Prop}, next →
      Stmt.HoldsList (fun _ _ _ ↦ True) rd σ vkOpenT next kret := by
  obtain ⟨kP, kR, kE1, kE2, kE3⟩ := open_ker
  have gx : ∀ a, Stmt.atom a ∈ vkOpenT → Good rd vkSt w σ a := fun a ha ↦
    hg _ ha (by simpa using List.all_eq_true.mp kP _ ha)
  have nst : ∀ a ∈ openRd, a ∉ vkSt := not_mem_of_noneIn kR
  -- the five loads through the layers' pointer and `gamma`'s permutation
  have hld : ∀ j < 5, σ (.n (607 + j)) = (capOf S2).getD j 0 := by
    intro j hj
    exact load_val (gx (.load (.n (607 + j)) (.n 605) (8 + j)) (by
      simp only [vkOpenT, stLoadT, List.mem_append, List.mem_cons]
      interval_cases j <;> simp)) (nst _ (by simp only [openRd]; interval_cases j <;> simp))
      (hS2 j hj)
  have hst : StLoadOk rd σ (.n 605) 607 := fun j hj ↦ by rw [hld j hj]; exact hS2 j hj
  have hcap := capV_of_load hst hS2.ptrOf
  have hr : (rateIns 0 [] 63).map σ = rateOf (⟨S2, []⟩ : Fs).pend :=
    rateIns_words (σ := σ) (ps := []) (rate := []) (z := 63) (by simp) hpad.2.1 rfl
  have hk := keccakA_complete (ins := rateIns 0 [] 63 ++ vRun 607 5) (outs := vRun 612 13)
    (by simp [rateIns]) (by simp) (gx _ (by simp [vkOpenT, permA])) (permV_even (s := ⟨S2, []⟩) hr hcap)
  have hrun := permV (s := ⟨S2, []⟩) hr hcap hk
  -- `gamma`
  have gc : ∀ x, Stmt.atom x ∈ challengeT (.n 612) (.n 613) 625 → Good rd vkSt w σ x :=
    fun x hx ↦ gx x (by simp [vkOpenT, hx])
  have c671 : σ (.n 625) = word 0 0 1 := gc (.const (.n 625) _) (by simp [challengeT])
  have m672 := mulG (by norm_num) (by norm_num) (gc (.mul (.n 626) (.n 625) (.n 613)) (by simp [challengeT]))
  have a673 : σ (.n 627) = σ (.n 612) + σ (.n 626) := gc (.add (.n 627) (.n 612) (.n 626)) (by simp [challengeT])
  have hch : ChallengeOk σ (.n 612) (.n 613) 625 := ⟨c671, m672, a673⟩
  have c673 : σ (.n 627) = challengeOf (⟨S2, []⟩ : Fs).perm := Tables.runOf_challenge hrun hch
  -- the batch and `gamma`'s address
  have l674 : σ (.n 628) = v := load_val (gx _ (by simp [vkOpenT])) (nst _ (by simp [openRd])) hv
  have m675 := mulG (by norm_num) (by norm_num) (gx (.mul (.n 629) (.n 627) (.n 5)) (by simp [vkOpenT]))
  have a676 : σ (.n 630) = σ (.n 83) + σ (.n 629) := gx (.add (.n 630) (.n 83) (.n 629)) (by simp [vkOpenT])
  have m677 := mulG (by norm_num) (by norm_num) (gx (.mul (.n 631) (.n 627) (.n 630)) (by simp [vkOpenT]))
  have a678 : σ (.n 632) = σ (.n 628) + σ (.n 631) :=
    gx (.add (.n 632) (.n 628) (.n 631)) (by simp [vkOpenT])
  have hA : (Atom.frameAddr (.n 633) (vRun 612 13)).Holds rd σ :=
    frameAddr_of_stateAt (by simp) h679 (runOf_cells hrun)
  -- `eq(rho, z)` on the pack
  have hE : ∀ s ∈ eqLowT 637, s ∈ vkOpenT := fun s hs ↦ by
    simp only [vkOpenT, List.mem_append, hs, or_true, true_or]
  have HE : ∀ {next : Prop} {kret : List E → Prop}, next →
      Stmt.HoldsList (fun _ _ _ ↦ True) rd σ (eqLowT 637) next kret :=
    loads_complete kE1 hσ (fun s hs ↦ hg s (hE s hs) (by simpa using List.all_eq_true.mp kP s (hE s hs)))
      kE2 kE3 (fun q hq off h1 h2 ↦ by
        simp only [eqLowPs, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact ⟨_, hrs off (by simp at h2; omega)⟩
        · exact ⟨_, hzs off (by simp at h2; omega)⟩)
  have e705 : σ (.n 659) = eqEval (rs.take 4) zs :=
    (eqLowT_holds (b := 637) hrsL hzsL hrs hzs (HE (next := True) (kret := fun _ ↦ True) trivial)).1
  -- the loop's arguments, its last record and the slot's point
  have l706 : σ (.n 660) = pp := load_val (gx _ (by simp [vkOpenT])) (nst _ (by simp [openRd])) hpp
  have c707 : σ (.n 661) = word 1 0 := gx (.const (.n 661) _) (by simp [vkOpenT])
  have c708 : σ (.n 662) = word 1 0 := gx (.const (.n 662) _) (by simp [vkOpenT])
  have a709 : σ (.n 663) = σ (.n 662) + σ (.n 11) := gx (.add (.n 663) (.n 662) (.n 11)) (by simp [vkOpenT])
  have c710 : σ (.n 664) = word 1 0 := gx (.const (.n 664) _) (by simp [vkOpenT])
  have c711 : σ (.n 665) = word 16 0 := gx (.const (.n 665) _) (by simp [vkOpenT])
  have m712 := mulG (by norm_num) (by norm_num) (gx (.mul (.n 666) (.n 7) (.n 665)) (by simp [vkOpenT]))
  have c713 : σ (.n 667) = word 16 0 := gx (.const (.n 667) _) (by simp [vkOpenT])
  have m714 := mulG (by norm_num) (by norm_num) (gx (.mul (.n 668) (.n 3) (.n 667)) (by simp [vkOpenT]))
  have m715 := mulG (by norm_num) (by norm_num) (gx (.mul (.n 669) (.n 11) (.n 11)) (by simp [vkOpenT]))
  have m716 := mulG (by norm_num) (by norm_num) (gx (.mul (.n 670) (.n 669) (.n 669)) (by simp [vkOpenT]))
  have m717 := mulG (by norm_num) (by norm_num) (gx (.mul (.n 671) (.n 670) (.n 11)) (by simp [vkOpenT]))
  have m718 := mulG (by norm_num) (by norm_num) (gx (.mul (.n 672) (.n 53) (.n 671)) (by simp [vkOpenT]))
  have m719 := mulG (by norm_num) (by norm_num) (gx (.mul (.n 673) (.n 7) (.n 2)) (by simp [vkOpenT]))
  have h709 : σ (.n 663) = 1 + gen ^ (τ - 4) := by rw [a709, c708, word_one, h11]
  have h718 : σ (.n 672) = σ (.n 53) * gen ^ (5 * (τ - 4)) := by
    rw [m718, m717, m716, m715, h11, pow_mul]; ring
  have l69 : ∀ j < 3, σ (.n (674 + j)) = rm.getD j 0 := by
    intro j hj
    have hl : LoadHolds rd (σ (.n 672)) j (rm.getD j 0) := by
      rw [h718, List.getD_eq_getElem _ _ (by omega)]; exact hrm j (by omega)
    exact load_val (gx (.load (.n (674 + j)) (.n 672) j) (by
      simp only [vkOpenT, List.mem_append, List.mem_cons]
      interval_cases j <;> simp)) (nst _ (by simp only [openRd]; interval_cases j <;> simp)) hl
  have hrm' : ∀ j < 3, LoadHolds rd (σ (.n 672)) j (σ (.n (674 + j))) := fun j hj ↦ by
    rw [l69 j hj, h718, List.getD_eq_getElem _ _ (by omega)]; exact hrm j (by omega)
  refine ⟨hrun, c673, by rw [a678, l674, m677, a676, m675], e705, l706, h709,
    by rw [h709]; exact gen_pow_ne_one (by omega) (by unfold ordG; omega), by rw [c710, word_one],
    by rw [m712, c711, word_16], by rw [m714, c713, word_16], h718, by rw [m719, h2], l69,
    fun {next kret} hn ↦ ?_⟩
  rw [vkOpenT, holdsList_append, holdsList_append, holdsList_append, holdsList_append,
    holdsList_append]
  refine (holds_stLoadT _ _ _ _).2 ⟨hst, ?_⟩
  simp only [permA, Stmt.HoldsList, Stmt.Holds]
  refine ⟨hk, (holds_challengeT _ _ _ _ _).2 ⟨hch, ?_⟩⟩
  simp only [Atom.Holds]
  simp only [addrT, Stmt.Holds]
  refine ⟨by rw [l674]; exact hv, m675, a676, m677, a678, hA, trivial, HE ?_⟩
  exact ⟨by rw [l706]; exact hpp, h53 0 (by simp), h53 1 (by simp), h53 2 (by simp), c707,
    by rw [c707, word_one]; exact h53 3 (by simp), by rw [e705]; exact h53 4 (by simp), c708, a709,
    c710, c711, m712, c713, m714,
    by rw [h709]; exact isInK_add (by rw [← pow_zero gen]; exact gen_pow_isInK 0) (gen_pow_isInK _),
    fun _ ↦ trivial, m715, m716, m717, m718, m719, hrm' 0 (by omega), hrm' 1 (by omega),
    hrm' 2 (by omega), trivial, hn⟩

end
end LeanVM.Guest.B1.VerifySub
