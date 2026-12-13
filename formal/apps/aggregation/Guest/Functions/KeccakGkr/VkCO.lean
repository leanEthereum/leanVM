/-
  Guest.Functions.KeccakGkr.VkCO

  `verify_keccak`'s opening up to the slices, completely.
-/

module

public import Guest.Functions.KeccakGkr.VkCCK
public import Guest.Functions.KeccakGkr.Lib
import Guest.Functions.KeccakGkr.VkOpen
import Guest.Functions.KeccakGkr.VkCA
import Guest.Functions.KeccakGkr.FsComplete
import Guest.Functions.KeccakGkr.PackComplete
import Guest.Functions.KeccakGkr.PackChain
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# The opening, completely

On a valuation satisfying the equations of the body (`GoodS`, the honest valuation `vkσ`),
`vkOpen_complete`: from the pointer `643` to the run of the layers' last state `S2`, `gamma`'s
permutation (`650`) is a run of `S2`'s next state and its address `668` names it; the batch
(`667`), `eq(rho, z)` on the pack (`694`), the last claim's point pointer (`695`), the loop's
guard and arguments (`698` to `703`), its last record `707 = records·g^(5(τ - 4))`, the slot's
point `708 = z_vals·g^τ` and the words `709` to `711` read through `707` are what the memory and
the oracle give, and the section holds once the first record (stored through `54`) and the last
one (read through `707`) are in memory.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.Functions.ForwardEval
open Common.Transcript Iop
open Common Common.Parameters

@[expose] public section

variable {rd : Reader} {w : ℕ → E} {σ : Val}

/-- The loads of the opening that read memory: the five through the layers' pointer, the last
claim's value and point pointer, the last record's first three words. -/
def openRd : List Atom :=
  [.load (.n 645) (.n 643) 8, .load (.n 646) (.n 643) 9, .load (.n 647) (.n 643) 10,
    .load (.n 648) (.n 643) 11, .load (.n 649) (.n 643) 12, .load (.n 663) (.n 84) 264,
    .load (.n 695) (.n 84) 266, .load (.n 709) (.n 707) 0, .load (.n 710) (.n 707) 1,
    .load (.n 711) (.n 707) 2]

/-- The pointers `eq(rho, z)` loads through: the instance coordinates and the point. -/
def eqLowPs : List (V × ℕ × ℕ) := [(.n 3, 0, 4), (.n 7, 0, 4)]

/-- What the kernel checks of the opening: no pin, its reads are not stores, `eq(rho, z)`'s
residual atoms are reads through `eqLowPs`. -/
theorem open_ker : vkOpenT.all (fun s ↦ !pinB s) = true ∧ noneIn openRd vkSt = true ∧
    (eqLowT 672).all isAtom = true ∧ (resid (atomsL (eqLowT 672))).all (ldR eqLowPs) = true ∧
    noneIn (resid (atomsL (eqLowT 672))) vkSt = true := by
  decide +kernel

/-- **`verify_keccak`'s opening up to the slices, completely.** The hypotheses: the head's
values (`τ`, `pack_g` at `12`, `g^τ` at `2`, the padding run at `63`); the pointer `643` to the
layers' last state `S2`; the run of its next state at the address `668` (the frame's run);
the last claim's value `v` and point pointer `pp` at `claims·g^264`, `claims·g^266`; the
instance coordinates `rs` at `3`, the point's first four `zs` at `z_vals`; the first record at
`records` (`54`): the plain rounds' returns `669 … 671`, `1` and `eq(rho, z)`; the last record
`rm` at `records·g^(5(τ - 4))`. -/
theorem vkOpen_complete (hσ : ∀ v, σ v = σ (.n v.idx))
    (hg : ∀ s ∈ vkOpenT, pinB s = false → GoodS rd vkSt w σ s)
    {τ : ℕ} (hτ1 : 9 ≤ τ) (hτ2 : τ ≤ 28) (h12 : σ (.n 12) = gen ^ (τ - 4))
    (h2 : σ (.n 2) = gen ^ τ) (hpad : PadRunOk σ 63)
    {S2 : KeccakState} (hS2 : PtrAt rd (σ (.n 643)) S2)
    (h668 : StateAt rd (σ (.n 668)) (⟨S2, []⟩ : Fs).perm)
    {v pp : E} (hv : LoadHolds rd (σ (.n 84)) 264 v) (hpp : LoadHolds rd (σ (.n 84)) 266 pp)
    {rs zs : List E} (hrsL : 4 ≤ rs.length) (hzsL : zs.length = 4)
    (hrs : ReadsAt rd (σ (.n 3)) rs) (hzs : ReadsAt rd (σ (.n 7)) zs)
    (h54 : ReadsAt rd (σ (.n 54))
      [σ (.n 669), σ (.n 670), σ (.n 671), 1, eqEval (rs.take 4) zs])
    {rm : List E} (hrmL : 3 ≤ rm.length) (hrm : ReadsAt rd (σ (.n 54) * gen ^ (5 * (τ - 4))) rm) :
    RunOf σ (vRun 650 13) (⟨S2, []⟩ : Fs).perm ∧
    σ (.n 650) = challengeOf (⟨S2, []⟩ : Fs).perm ∧
    σ (.n 667) = v + σ (.n 650) * (σ (.n 81) + σ (.n 650) * σ (.n 5)) ∧
    σ (.n 694) = eqEval (rs.take 4) zs ∧ σ (.n 695) = pp ∧
    σ (.n 698) = 1 + gen ^ (τ - 4) ∧ σ (.n 698) ≠ 0 ∧ σ (.n 699) = 1 ∧
    σ (.n 701) = σ (.n 7) * gen ^ 4 ∧ σ (.n 703) = σ (.n 3) * gen ^ 4 ∧
    σ (.n 707) = σ (.n 54) * gen ^ (5 * (τ - 4)) ∧ σ (.n 708) = σ (.n 7) * gen ^ τ ∧
    (∀ j < 3, σ (.n (709 + j)) = rm.getD j 0) ∧
    ∀ {next : Prop} {kret : List E → Prop}, next →
      Stmt.HoldsList (fun _ _ _ ↦ True) rd σ vkOpenT next kret := by
  obtain ⟨kP, kR, kE1, kE2, kE3⟩ := open_ker
  have gx : ∀ a, Stmt.atom a ∈ vkOpenT → Good rd vkSt w σ a := fun a ha ↦
    hg _ ha (by simpa using List.all_eq_true.mp kP _ ha)
  have nst : ∀ a ∈ openRd, a ∉ vkSt := not_mem_of_noneIn kR
  -- the five loads through the layers' pointer and `gamma`'s permutation
  have hld : ∀ j < 5, σ (.n (645 + j)) = (capOf S2).getD j 0 := by
    intro j hj
    exact load_val (gx (.load (.n (645 + j)) (.n 643) (8 + j)) (by
      simp only [vkOpenT, stLoadT, List.mem_append, List.mem_cons]
      interval_cases j <;> simp)) (nst _ (by simp only [openRd]; interval_cases j <;> simp))
      (hS2 j hj)
  have hst : StLoadOk rd σ (.n 643) 645 := fun j hj ↦ by rw [hld j hj]; exact hS2 j hj
  have hz : σ (.n 64) = 0 ∧ σ (.n (64 + 1)) = 0 := ⟨hpad.2.1, hpad.2.2.1⟩
  have hk := keccakA_complete (ins := rateIns 0 [] 64 ++ vRun 645 5) (outs := vRun 650 13) (z := 64)
    (by simp [rateIns]) (by simp) (gx _ (by simp [vkOpenT, permA])) hz
  have hr : (rateIns 0 [] 64).map σ = rateOf (⟨S2, []⟩ : Fs).pend :=
    rateIns_words (σ := σ) (ps := []) (rate := []) (z := 64) (by simp) (by simp) hpad (by omega)
      (by simp)
  have hrun := permV (s := ⟨S2, []⟩) hr (capV_of_load hst hS2.ptrOf) hz hk
  have c650 := (runOf_vRun hrun).1
  -- the batch and `gamma`'s address
  have l663 : σ (.n 663) = v := load_val (gx _ (by simp [vkOpenT])) (nst _ (by simp [openRd])) hv
  have m664 := mulG (by norm_num) (by norm_num) (gx (.mul (.n 664) (.n 650) (.n 5)) (by simp [vkOpenT]))
  have a665 : σ (.n 665) = σ (.n 81) + σ (.n 664) := gx (.add (.n 665) (.n 81) (.n 664)) (by simp [vkOpenT])
  have m666 := mulG (by norm_num) (by norm_num) (gx (.mul (.n 666) (.n 650) (.n 665)) (by simp [vkOpenT]))
  have a667 : σ (.n 667) = σ (.n 663) + σ (.n 666) :=
    gx (.add (.n 667) (.n 663) (.n 666)) (by simp [vkOpenT])
  have hA : (Atom.frameAddr (.n 668) (vRun 650 13)).Holds rd σ :=
    frameAddr_of_stateAt (by simp) h668 (runOf_cells hrun)
  -- `eq(rho, z)` on the pack
  have hE : ∀ s ∈ eqLowT 672, s ∈ vkOpenT := fun s hs ↦ by
    simp only [vkOpenT, List.mem_append, hs, or_true, true_or]
  have HE : ∀ {next : Prop} {kret : List E → Prop}, next →
      Stmt.HoldsList (fun _ _ _ ↦ True) rd σ (eqLowT 672) next kret :=
    loads_complete kE1 hσ (fun s hs ↦ hg s (hE s hs) (by simpa using List.all_eq_true.mp kP s (hE s hs)))
      kE2 kE3 (fun q hq off h1 h2 ↦ by
        simp only [eqLowPs, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact ⟨_, hrs off (by simp at h2; omega)⟩
        · exact ⟨_, hzs off (by simp at h2; omega)⟩)
  have e694 : σ (.n 694) = eqEval (rs.take 4) zs :=
    (eqLowT_holds (b := 672) hrsL hzsL hrs hzs (HE (next := True) (kret := fun _ ↦ True) trivial)).1
  -- the loop's arguments, its last record and the slot's point
  have l695 : σ (.n 695) = pp := load_val (gx _ (by simp [vkOpenT])) (nst _ (by simp [openRd])) hpp
  have c696 : σ (.n 696) = word 1 0 := gx (.const (.n 696) _) (by simp [vkOpenT])
  have c697 : σ (.n 697) = word 1 0 := gx (.const (.n 697) _) (by simp [vkOpenT])
  have a698 : σ (.n 698) = σ (.n 697) + σ (.n 12) := gx (.add (.n 698) (.n 697) (.n 12)) (by simp [vkOpenT])
  have c699 : σ (.n 699) = word 1 0 := gx (.const (.n 699) _) (by simp [vkOpenT])
  have c700 : σ (.n 700) = word 16 0 := gx (.const (.n 700) _) (by simp [vkOpenT])
  have m701 := mulG (by norm_num) (by norm_num) (gx (.mul (.n 701) (.n 7) (.n 700)) (by simp [vkOpenT]))
  have c702 : σ (.n 702) = word 16 0 := gx (.const (.n 702) _) (by simp [vkOpenT])
  have m703 := mulG (by norm_num) (by norm_num) (gx (.mul (.n 703) (.n 3) (.n 702)) (by simp [vkOpenT]))
  have m704 := mulG (by norm_num) (by norm_num) (gx (.mul (.n 704) (.n 12) (.n 12)) (by simp [vkOpenT]))
  have m705 := mulG (by norm_num) (by norm_num) (gx (.mul (.n 705) (.n 704) (.n 704)) (by simp [vkOpenT]))
  have m706 := mulG (by norm_num) (by norm_num) (gx (.mul (.n 706) (.n 705) (.n 12)) (by simp [vkOpenT]))
  have m707 := mulG (by norm_num) (by norm_num) (gx (.mul (.n 707) (.n 54) (.n 706)) (by simp [vkOpenT]))
  have m708 := mulG (by norm_num) (by norm_num) (gx (.mul (.n 708) (.n 7) (.n 2)) (by simp [vkOpenT]))
  have h698 : σ (.n 698) = 1 + gen ^ (τ - 4) := by rw [a698, c697, word_one, h12]
  have h707 : σ (.n 707) = σ (.n 54) * gen ^ (5 * (τ - 4)) := by
    rw [m707, m706, m705, m704, h12, pow_mul]; ring
  have l70 : ∀ j < 3, σ (.n (709 + j)) = rm.getD j 0 := by
    intro j hj
    have hl : LoadHolds rd (σ (.n 707)) j (rm.getD j 0) := by
      rw [h707, List.getD_eq_getElem _ _ (by omega)]; exact hrm j (by omega)
    exact load_val (gx (.load (.n (709 + j)) (.n 707) j) (by
      simp only [vkOpenT, List.mem_append, List.mem_cons]
      interval_cases j <;> simp)) (nst _ (by simp only [openRd]; interval_cases j <;> simp)) hl
  have hrm' : ∀ j < 3, LoadHolds rd (σ (.n 707)) j (σ (.n (709 + j))) := fun j hj ↦ by
    rw [l70 j hj, h707, List.getD_eq_getElem _ _ (by omega)]; exact hrm j (by omega)
  refine ⟨hrun, c650, by rw [a667, l663, m666, a665, m664], e694, l695, h698,
    by rw [h698]; exact gen_pow_ne_one (by omega) (by unfold ordG; omega), by rw [c699, word_one],
    by rw [m701, c700, word_g4], by rw [m703, c702, word_g4], h707, by rw [m708, h2], l70,
    fun {next kret} hn ↦ ?_⟩
  rw [vkOpenT, holdsList_append, holdsList_append, holdsList_append]
  refine (holds_stLoadT _ _ _ _).2 ⟨hst, ?_⟩
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds]
  simp only [permA, addrT, Stmt.Holds]
  refine ⟨hk, by rw [l663]; exact hv, m664, a665, m666, a667, hA, trivial, HE ?_⟩
  exact ⟨by rw [l695]; exact hpp, h54 0 (by simp), h54 1 (by simp), h54 2 (by simp), c696,
    by rw [c696, word_one]; exact h54 3 (by simp), by rw [e694]; exact h54 4 (by simp), c697, a698,
    c699, c700, m701, c702, m703,
    by rw [h698]; exact isInK_add (by rw [← pow_zero gen]; exact gen_pow_isInK 0) (gen_pow_isInK _),
    fun _ ↦ trivial, m704, m705, m706, m707, m708, hrm' 0 (by omega), hrm' 1 (by omega),
    hrm' 2 (by omega), trivial, hn⟩

end
end LeanVM.Guest.Functions.VerifySub
