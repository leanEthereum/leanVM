/-
  LeanVM.Guest.B1.KeccakGkr.VkCO

  `verify_keccak`'s opening up to the slices, completely.
-/

module

import LeanVM.Guest.LitRef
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
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_keccak»

/-!
# The opening, completely

On a valuation satisfying the equations of the body (`GoodS`, the honest valuation `vkσ`),
`vkOpen_complete`: from the pointer `layers_fs` to the run of the layers' last state `S2`, `gamma_run` is a run of
`S2`'s next state, `gamma` its challenge and `fs0@13~4` its address; the batch (`value@1`), `eq(rho, z)` on the pack
(`pack_eq`), the last claim's point pointer (`last_point`), the loop's guard and arguments (`s45#1` to `s45#6`), its
last record `opened = rounds·g^(5(τ - 4))`, the slot's point `slot_z = z_vals·g^τ` and the words `opened_fs` to
`opened_value` read through `opened` are what the memory and the oracle give, and the section holds once the first
record (stored through `rounds`) and the last one (read through `opened`) are in memory.
-/

namespace LeanVM.Guest.B1.VerifySub

set_option guest.valFn "verify_keccak"

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Fwd

@[expose] public section

variable {rd : Reader} {w : ℕ → E} {σ : Val}

/-- The loads of the opening that read memory: the four through the layers' pointer, the last
claim's value and point pointer, the last record's first three words. -/
def openRd : List Atom :=
  [.load (.n v% "gamma_cap") (.n v% "layers_fs") 8, .load (.n lit% (v% "gamma_cap" + 1)) (.n v% "layers_fs") 9,
    .load (.n lit% (v% "gamma_cap" + 2)) (.n v% "layers_fs") 10,
    .load (.n lit% (v% "gamma_cap" + 3)) (.n v% "layers_fs") 11,
    .load (.n lit% (v% "gamma_cap" + 4)) (.n v% "layers_fs") 12,
    .load (.n v% "last_value") (.n v% "claims") 264,
    .load (.n v% "last_point") (.n v% "claims") 266, .load (.n v% "opened_fs") (.n v% "opened") 0,
    .load (.n v% "sp@2~4") (.n v% "opened") 1,
    .load (.n v% "opened_value") (.n v% "opened") 2]

/-- The pointers `eq(rho, z)` loads through: the instance coordinates and the point. -/
def eqLowPs : List (V × ℕ × ℕ) := [(.n v% "rho", 0, 4), (.n v% "z_vals", 0, 4)]

/-- What the kernel checks of the opening: no pin, its reads are not stores, `eq(rho, z)`'s
residual atoms are reads through `eqLowPs`. -/
theorem open_ker : vkOpenT.all (fun s ↦ !pinB s) = true ∧ noneIn openRd vkSt = true ∧
    (eqLowT v% "pack_eq~0").all isAtom = true ∧ (resid (atomsL (eqLowT v% "pack_eq~0"))).all (ldR eqLowPs) = true ∧
    noneIn (resid (atomsL (eqLowT v% "pack_eq~0"))) vkSt = true := by
  decide +kernel

/-- **`verify_keccak`'s opening up to the slices, completely.** The hypotheses: the head's
values (`τ`, `pack_g`, `tau_g = g^τ`, the padding run at `pad[0]`); the pointer `layers_fs` to the
layers' last state `S2`; the run of its next state at the address `fs0@13~4` (the frame's run);
the last claim's value `v` and point pointer `pp` at `claims·g^264`, `claims·g^266`; the
instance coordinates `rs` at `rho`, the point's first four `zs` at `z_vals`; the first record at
`rounds`: the plain rounds' returns (`fs0@13`, `cursor@14`, `value@2`), `1` and `eq(rho, z)`; the last record
`rm` at `rounds·g^(5(τ - 4))`. -/
theorem vkOpen_complete (hσ : ∀ v, σ v = σ (.n v.idx))
    (hg : ∀ s ∈ vkOpenT, pinB s = false → GoodS rd vkSt w σ s)
    {τ : ℕ} (hτ1 : 9 ≤ τ) (hτ2 : τ ≤ 28) (h11 : σ (.n v% "pack_g") = gen ^ (τ - 4))
    (h2 : σ (.n v% "tau_g") = gen ^ τ) (hpad : PadRunOk σ v% "pad[0]")
    {S2 : KeccakState} (hS2 : PtrAt rd (σ (.n v% "layers_fs")) S2)
    (h679 : StateAt rd (σ (.n v% "fs0@13~4")) (⟨S2, []⟩ : Fs).perm)
    {v pp : E} (hv : LoadHolds rd (σ (.n v% "claims")) 264 v) (hpp : LoadHolds rd (σ (.n v% "claims")) 266 pp)
    {rs zs : List E} (hrsL : 4 ≤ rs.length) (hzsL : zs.length = 4)
    (hrs : ReadsAt rd (σ (.n v% "rho")) rs) (hzs : ReadsAt rd (σ (.n v% "z_vals")) zs)
    (h53 : ReadsAt rd (σ (.n v% "rounds"))
      [σ (.n v% "fs0@13"), σ (.n v% "cursor@14"), σ (.n v% "value@2"), 1, eqEval (rs.take 4) zs])
    {rm : List E} (hrmL : 3 ≤ rm.length) (hrm : ReadsAt rd (σ (.n v% "rounds") * gen ^ (5 * (τ - 4))) rm) :
    RunOf σ (vRun v% "gamma_run" 12) (⟨S2, []⟩ : Fs).perm ∧
    σ (.n v% "gamma") = challengeOf (⟨S2, []⟩ : Fs).perm ∧
    σ (.n v% "value@1") = v + σ (.n v% "gamma") * (σ (.n v% "committed") + σ (.n v% "gamma") * σ (.n v% "in_value")) ∧
    σ (.n v% "pack_eq") = eqEval (rs.take 4) zs ∧ σ (.n v% "last_point") = pp ∧
    σ (.n v% "s45#1") = 1 + gen ^ (τ - 4) ∧ σ (.n v% "s45#1") ≠ 0 ∧ σ (.n v% "s45#2") = 1 ∧
    σ (.n v% "s45#4") = σ (.n v% "z_vals") * gen ^ 4 ∧ σ (.n v% "s45#6") = σ (.n v% "rho") * gen ^ 4 ∧
    σ (.n v% "opened") = σ (.n v% "rounds") * gen ^ (5 * (τ - 4)) ∧ σ (.n v% "slot_z") = σ (.n v% "z_vals") * gen ^ τ ∧
    (∀ j < 3, σ (.n (v% "opened_fs" + j)) = rm.getD j 0) ∧
    ∀ {next : Prop} {kret : List E → Prop}, next →
      Stmt.HoldsList (fun _ _ _ ↦ True) rd σ vkOpenT next kret := by
  obtain ⟨kP, kR, kE1, kE2, kE3⟩ := open_ker
  have gx : ∀ a, Stmt.atom a ∈ vkOpenT → Good rd vkSt w σ a := fun a ha ↦
    hg _ ha (by simpa using List.all_eq_true.mp kP _ ha)
  have nst : ∀ a ∈ openRd, a ∉ vkSt := not_mem_of_noneIn kR
  -- the four loads through the layers' pointer and `gamma`'s permutation
  have hld : ∀ j < 4, σ (.n (v% "gamma_cap" + j)) = (capOf S2).getD j 0 := by
    intro j hj
    exact load_val (gx (.load (.n (v% "gamma_cap" + j)) (.n v% "layers_fs") (8 + j)) (by
      simp only [vkOpenT, stLoadT, List.mem_append, List.mem_cons]
      interval_cases j <;> simp)) (nst _ (by simp only [openRd]; interval_cases j <;> simp))
      (hS2 j hj)
  have hst : StLoadOk rd σ (.n v% "layers_fs") v% "gamma_cap" := fun j hj ↦ by rw [hld j hj]; exact hS2 j hj
  have hcap := capV_of_load hst hS2.ptrOf
  have hr : (rateIns 0 [] v% "pad[1]").map σ = rateOf (⟨S2, []⟩ : Fs).pend :=
    rateIns_words (σ := σ) (ps := []) (rate := []) (z := v% "pad[1]") (by simp) hpad.2.1 rfl
  have hk := keccakA_complete (ins := rateIns 0 [] v% "pad[1]" ++ vRun v% "gamma_cap" 4)
      (outs := vRun v% "gamma_run" 12)
    (by simp [rateIns]) (by simp) (gx _ (by simp [vkOpenT, permA])) (permV_cells0 (s := ⟨S2, []⟩) hr hcap)
  have hrun := permV (s := ⟨S2, []⟩) hr hcap hk
  -- `gamma`
  have gc : ∀ x, Stmt.atom x ∈ challengeT (.n v% "gamma_run") (.n v% "gamma_run[1]") v% "gamma~0" → Good rd vkSt w σ x
      :=
    fun x hx ↦ gx x (by simp [vkOpenT, hx])
  have c671 : σ (.n v% "gamma~0") = word 0 0 1 := gc (.const (.n v% "gamma~0") _) (by simp [challengeT])
  have m672 := good_mulN (by norm_num) (by norm_num) (gc (.mul (.n v% "gamma~1") (.n v% "gamma~0") (.n v% "gamma_run[1]"))
      (by simp [challengeT]))
  have a673 : σ (.n v% "gamma") = σ (.n v% "gamma_run") + σ (.n v% "gamma~1") := gc
      (.add (.n v% "gamma") (.n v% "gamma_run") (.n v% "gamma~1")) (by simp [challengeT])
  have hch : ChallengeOk σ (.n v% "gamma_run") (.n v% "gamma_run[1]") v% "gamma~0" := ⟨c671, m672, a673⟩
  have c673 : σ (.n v% "gamma") = challengeOf (⟨S2, []⟩ : Fs).perm := Tables.runOf_challenge hrun hch
  -- the batch and `gamma`'s address
  have l674 : σ (.n v% "last_value") = v := load_val (gx _ (by simp [vkOpenT])) (nst _ (by simp [openRd])) hv
  have m675 := good_mulN (by norm_num) (by norm_num) (gx (.mul (.n v% "value@1~0") (.n v% "gamma") (.n v% "in_value"))
      (by simp [vkOpenT]))
  have a676 : σ (.n v% "value@1~1") = σ (.n v% "committed") + σ (.n v% "value@1~0") := gx
      (.add (.n v% "value@1~1") (.n v% "committed") (.n v% "value@1~0")) (by simp [vkOpenT])
  have m677 := good_mulN (by norm_num) (by norm_num) (gx (.mul (.n v% "value@1~2") (.n v% "gamma") (.n v% "value@1~1"))
      (by simp [vkOpenT]))
  have a678 : σ (.n v% "value@1") = σ (.n v% "last_value") + σ (.n v% "value@1~2") :=
    gx (.add (.n v% "value@1") (.n v% "last_value") (.n v% "value@1~2")) (by simp [vkOpenT])
  have hA : (Atom.frameAddr (.n v% "fs0@13~4") (vRun v% "gamma_run" 12)).Holds rd σ :=
    frameAddr_of_stateAt (by simp) h679 (runOf_cells hrun)
  -- `eq(rho, z)` on the pack
  have hE : ∀ s ∈ eqLowT v% "pack_eq~0", s ∈ vkOpenT := fun s hs ↦ by
    simp only [vkOpenT, List.mem_append, hs, or_true, true_or]
  have HE : ∀ {next : Prop} {kret : List E → Prop}, next →
      Stmt.HoldsList (fun _ _ _ ↦ True) rd σ (eqLowT v% "pack_eq~0") next kret :=
    loads_complete kE1 hσ (fun s hs ↦ hg s (hE s hs) (by simpa using List.all_eq_true.mp kP s (hE s hs)))
      kE2 kE3 (fun q hq off h1 h2 ↦ by
        simp only [eqLowPs, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact ⟨_, hrs off (by simp at h2; omega)⟩
        · exact ⟨_, hzs off (by simp at h2; omega)⟩)
  have e705 : σ (.n v% "pack_eq") = eqEval (rs.take 4) zs :=
    (eqLowT_holds (b := v% "pack_eq~0") hrsL hzsL hrs hzs (HE (next := True) (kret := fun _ ↦ True) trivial)).1
  -- the loop's arguments, its last record and the slot's point
  have l706 : σ (.n v% "last_point") = pp := load_val (gx _ (by simp [vkOpenT])) (nst _ (by simp [openRd])) hpp
  have c707 : σ (.n v% "rec_one") = word 1 0 := gx (.const (.n v% "rec_one") _) (by simp [vkOpenT])
  have c708 : σ (.n v% "s45#0") = word 1 0 := gx (.const (.n v% "s45#0") _) (by simp [vkOpenT])
  have a709 : σ (.n v% "s45#1") = σ (.n v% "s45#0") + σ (.n v% "pack_g") := gx
      (.add (.n v% "s45#1") (.n v% "s45#0") (.n v% "pack_g")) (by simp [vkOpenT])
  have c710 : σ (.n v% "s45#2") = word 1 0 := gx (.const (.n v% "s45#2") _) (by simp [vkOpenT])
  have c711 : σ (.n v% "s45#3") = word 16 0 := gx (.const (.n v% "s45#3") _) (by simp [vkOpenT])
  have m712 := good_mulN (by norm_num) (by norm_num) (gx (.mul (.n v% "s45#4") (.n v% "z_vals") (.n v% "s45#3"))
      (by simp [vkOpenT]))
  have c713 : σ (.n v% "s45#5") = word 16 0 := gx (.const (.n v% "s45#5") _) (by simp [vkOpenT])
  have m714 := good_mulN (by norm_num) (by norm_num) (gx (.mul (.n v% "s45#6") (.n v% "rho") (.n v% "s45#5"))
      (by simp [vkOpenT]))
  have m715 := good_mulN (by norm_num) (by norm_num) (gx (.mul (.n v% "opened~0") (.n v% "pack_g") (.n v% "pack_g"))
      (by simp [vkOpenT]))
  have m716 := good_mulN (by norm_num) (by norm_num) (gx (.mul (.n v% "opened~1") (.n v% "opened~0") (.n v% "opened~0"))
      (by simp [vkOpenT]))
  have m717 := good_mulN (by norm_num) (by norm_num) (gx (.mul (.n v% "opened~2") (.n v% "opened~1") (.n v% "pack_g"))
      (by simp [vkOpenT]))
  have m718 := good_mulN (by norm_num) (by norm_num) (gx (.mul (.n v% "opened") (.n v% "rounds") (.n v% "opened~2"))
      (by simp [vkOpenT]))
  have m719 := good_mulN (by norm_num) (by norm_num) (gx (.mul (.n v% "slot_z") (.n v% "z_vals") (.n v% "tau_g"))
      (by simp [vkOpenT]))
  have h709 : σ (.n v% "s45#1") = 1 + gen ^ (τ - 4) := by rw [a709, c708, word_one, h11]
  have h718 : σ (.n v% "opened") = σ (.n v% "rounds") * gen ^ (5 * (τ - 4)) := by
    rw [m718, m717, m716, m715, h11, pow_mul]; ring
  have l69 : ∀ j < 3, σ (.n (v% "opened_fs" + j)) = rm.getD j 0 := by
    intro j hj
    have hl : LoadHolds rd (σ (.n v% "opened")) j (rm.getD j 0) := by
      rw [h718, List.getD_eq_getElem _ _ (by omega)]; exact hrm j (by omega)
    exact load_val (gx (.load (.n (v% "opened_fs" + j)) (.n v% "opened") j) (by
      simp only [vkOpenT, List.mem_append, List.mem_cons]
      interval_cases j <;> simp)) (nst _ (by simp only [openRd]; interval_cases j <;> simp)) hl
  have hrm' : ∀ j < 3, LoadHolds rd (σ (.n v% "opened")) j (σ (.n (v% "opened_fs" + j))) := fun j hj ↦ by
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
