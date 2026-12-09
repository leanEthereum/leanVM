/-
  LeanVM.Guest.B1.KeccakGkr.VkCL

  `verify_keccak`'s honest valuation on a memory holding its layout: its oracle, its arguments, the
  memory it reads.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkCI
public import LeanVM.Guest.B1.KeccakGkr.VkCSpec
public import LeanVM.Guest.B1.KeccakGkr.VkCJ
public import LeanVM.Guest.B1.KeccakGkr.VkCCK.Steps
public import LeanVM.Guest.Value.Bits
import LeanVM.Guest.B1.KeccakGkr.VkCDK
import LeanVM.Guest.ValRef
import LeanVM.Guest.StmtsAppend
import LeanVM.Guest.Data.ValNames.verify_keccak
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

/-!
# The head and the first record, on the layout

`D.val rd B …`: `verify_keccak`'s honest valuation (`vkσ`) at its arguments `D.args …`, the oracle
`D.w B curE`. `D.Mem rd …`: the memory holds the buffers, the caller's words and the layers'
buffers. `head_first`: there, the head and the first claim's record hold, and the values the rest
reads are the honest ones.
-/
import Mathlib.Logic.Equiv.PartialEquiv

/-!
# The oracle

`D.w B curE`: the values `Fwd.ev` takes from its oracle, honestly: the bits of `y = τ - 4`, the five
buffers' bases from `B`, the layers' returns (layer `s`'s six words from `vkRetB s`, the cursors from
`curE`) and the plain rounds' returns. `w_bits`, `w_alloc`, `w_i`, `w_s`, `w_layer` read them back,
the value numbers apart by `vkRet_free` and `vkRet_mono` (kernel checks).

# The arguments, the memory

`D.args …`, the honest valuation `D.val rd B …` (`vkσ` at the arguments and the oracle), and
`D.Mem rd …`: the memory holds the buffers, the caller's words and the layers' buffers. `val_good`:
every statement but the pins satisfies its equations, and the parameters are the arguments.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory LeanVM.Guest.B1.Fwd
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr
open LeanVM.Guest.B1.Main (MemL RegionL)

@[expose] public noncomputable section

/-- Where layer `s`'s returned words start. -/
def vkRetB (s : ℕ) : ℕ := vkStepB (s + 1) - 6

/-- A value number the oracle gives no other meaning: past the bits, the buffers' bases and the
plain rounds' returns. -/
def VkRetFree (i : ℕ) : Prop :=
  ¬(val% «verify_keccak» "y_bits[0]" ≤ i ∧ i < val% «verify_keccak» "y_bits[0]" + 5) ∧
    i ≠ val% «verify_keccak» "r_word" ∧ i ≠ val% «verify_keccak» "claims" ∧
    i ≠ val% «verify_keccak» "mu_tree" ∧ i ≠ val% «verify_keccak» "word_tree" ∧
    i ≠ val% «verify_keccak» "low_tree" ∧
    ¬(val% «verify_keccak» "fs0@26" ≤ i ∧ i < val% «verify_keccak» "fs0@26" + 7) ∧
    ¬(val% «verify_keccak» "fs0@27" ≤ i ∧ i < val% «verify_keccak» "fs0@27" + 7)

instance (i : ℕ) : Decidable (VkRetFree i) := by unfold VkRetFree; infer_instance

/-- **The layers' returns are apart from the oracle's other values**, and from each other. -/
theorem vkRet_ker : ((List.range 24).all fun s ↦ (List.range 6).all fun j ↦ decide (VkRetFree (vkRetB s + j))) = true ∧
    ((List.range 23).all fun s ↦ Nat.ble (vkRetB s + 6) (vkRetB (s + 1))) = true ∧
    iota0V (vkStepB 0) + 3 = vkRetB 0 ∧
    ((List.range 23).all fun s ↦ iotaLV (s + 1) (vkStepB (s + 1)) + 5 == vkRetB (s + 1)) = true := by
  decide +kernel

theorem vkRet_free {s j : ℕ} (hs : s < 24) (hj : j < 6) : VkRetFree (vkRetB s + j) := by
  have := List.all_eq_true.mp vkRet_ker.1 s (List.mem_range.mpr hs)
  exact of_decide_eq_true (List.all_eq_true.mp this j (List.mem_range.mpr hj))

theorem vkRet_mono : ∀ {a b : ℕ}, a < b → b < 24 → vkRetB a + 6 ≤ vkRetB b := by
  intro a b hab hb
  induction b with
  | zero => omega
  | succ b ih =>
    have hstep := List.all_eq_true.mp vkRet_ker.2.1 b (List.mem_range.mpr (by omega))
    simp only [Nat.ble_eq] at hstep
    rcases Nat.lt_succ_iff_lt_or_eq.mp hab with h | rfl
    · have := ih h (by omega); omega
    · exact hstep

/-- A later layer's returned words, at its call. -/
theorem vkRetB_succ {s : ℕ} (hs : 1 ≤ s) (hs' : s < 24) : iotaLV s (vkStepB s) + 5 = vkRetB s := by
  have := List.all_eq_true.mp vkRet_ker.2.2.2 (s - 1) (List.mem_range.mpr (by omega))
  rw [beq_iff_eq, show s - 1 + 1 = s by omega] at this
  exact this

namespace VkData

variable (D : VkData)

/-- **The oracle.** -/
def w (B curE : ℕ) (i : ℕ) : E :=
  if val% «verify_keccak» "y_bits[0]" ≤ i ∧ i < val% «verify_keccak» "y_bits[0]" + 5 then
    LeanVM.Guest.Value.bitE ((D.τ - 4).testBit (i - val% «verify_keccak» "y_bits[0]"))
  else if i = val% «verify_keccak» "r_word" then ptr B
  else if i = val% «verify_keccak» "claims" then ptr (B + 6)
  else if i = val% «verify_keccak» "mu_tree" then ptr (B + 556)
  else if i = val% «verify_keccak» "word_tree" then ptr (B + 586)
  else if i = val% «verify_keccak» "low_tree" then ptr (B + 712)
  else if val% «verify_keccak» "fs0@26" ≤ i ∧ i < val% «verify_keccak» "fs0@26" + 7 then
    (D.iRets curE).getD (i - val% «verify_keccak» "fs0@26") 0
  else if val% «verify_keccak» "fs0@27" ≤ i ∧ i < val% «verify_keccak» "fs0@27" + 7 then
    (D.sRets curE).getD (i - val% «verify_keccak» "fs0@27") 0
  else if h : ∃ s, s < 24 ∧ vkRetB s ≤ i ∧ i < vkRetB s + 6 then
    ((D.layer h.choose).rets (ptr (curE + D.lcur h.choose))).getD (i - vkRetB h.choose) 0
  else 0

variable {D} {B curE : ℕ}

theorem w_bits {j : ℕ} (hj : j < 5) :
    D.w B curE (val% «verify_keccak» "y_bits[0]" + j) = LeanVM.Guest.Value.bitE ((D.τ - 4).testBit j) := by
  rw [w, ite_eq_left_of_eq_true _ _ (eq_true ⟨Nat.le_add_right _ _, by omega⟩), Nat.add_sub_cancel_left]

theorem w_rword : D.w B curE (val% «verify_keccak» "r_word") = ptr B := by
  rw [w, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), ite_eq_left_of_eq_true _ _ (eq_true rfl)]

theorem w_claims : D.w B curE (val% «verify_keccak» "claims") = ptr (B + 6) := by
  rw [w, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), ite_eq_right_of_eq_false _ _ (eq_false (by decide)), ite_eq_left_of_eq_true _ _ (eq_true rfl)]

theorem w_mu : D.w B curE (val% «verify_keccak» "mu_tree") = ptr (B + 556) := by
  rw [w, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), ite_eq_right_of_eq_false _ _ (eq_false (by decide)), ite_eq_right_of_eq_false _ _ (eq_false (by decide)), ite_eq_left_of_eq_true _ _ (eq_true rfl)]

theorem w_word : D.w B curE (val% «verify_keccak» "word_tree") = ptr (B + 586) := by
  rw [w, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), ite_eq_right_of_eq_false _ _ (eq_false (by decide)), ite_eq_right_of_eq_false _ _ (eq_false (by decide)), ite_eq_right_of_eq_false _ _ (eq_false (by decide)), ite_eq_left_of_eq_true _ _ (eq_true rfl)]

theorem w_low : D.w B curE (val% «verify_keccak» "low_tree") = ptr (B + 712) := by
  rw [w, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), ite_eq_right_of_eq_false _ _ (eq_false (by decide)), ite_eq_right_of_eq_false _ _ (eq_false (by decide)), ite_eq_right_of_eq_false _ _ (eq_false (by decide)),
    ite_eq_right_of_eq_false _ _ (eq_false (by decide)), ite_eq_left_of_eq_true _ _ (eq_true rfl)]

theorem w_i {j : ℕ} (hj : j < 7) :
    D.w B curE (val% «verify_keccak» "fs0@26" + j) = (D.iRets curE).getD j 0 := by
  rw [w, ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
    ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_left_of_eq_true _ _ (eq_true ⟨Nat.le_add_right _ _, by omega⟩), Nat.add_sub_cancel_left]

theorem w_s {j : ℕ} (hj : j < 7) :
    D.w B curE (val% «verify_keccak» "fs0@27" + j) = (D.sRets curE).getD j 0 := by
  rw [w, ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
    ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_left_of_eq_true _ _ (eq_true ⟨Nat.le_add_right _ _, by omega⟩), Nat.add_sub_cancel_left]

theorem w_layer {s : ℕ} (hs : s < 24) {j : ℕ} (hj : j < 6) :
    D.w B curE (vkRetB s + j) = ((D.layer s).rets (ptr (curE + D.lcur s))).getD j 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := vkRet_free hs hj
  have hex : ∃ s', s' < 24 ∧ vkRetB s' ≤ vkRetB s + j ∧ vkRetB s + j < vkRetB s' + 6 :=
    ⟨s, hs, by omega, by omega⟩
  have hu : hex.choose = s := by
    obtain ⟨hs', hlo, hhi⟩ := hex.choose_spec
    rcases Nat.lt_trichotomy hex.choose s with hlt | heq | hgt
    · have := vkRet_mono hlt hs; omega
    · exact heq
    · have := vkRet_mono hgt hs'; omega
  rw [w, ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2), ite_eq_right_of_eq_false _ _ (eq_false h3), ite_eq_right_of_eq_false _ _ (eq_false h4), ite_eq_right_of_eq_false _ _ (eq_false h5), ite_eq_right_of_eq_false _ _ (eq_false h6),
    ite_eq_right_of_eq_false _ _ (eq_false h7), ite_eq_right_of_eq_false _ _ (eq_false h8), dite_eq_left_of_eq_true (eq_true hex)]
  simp only [hu, Nat.add_sub_cancel_left]

end VkData

/-- **The calls' returned values are the oracle's**: a `call`'s returns satisfy their equations by
taking the oracle's words. -/
theorem rets_good {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val} {pre : List Stmt}
    (hg : ∀ s ∈ pre, pinB s = false → GoodS rd S w σ s) :
    ∀ x ∈ pre.filterMap Main.Stmt.callS, ∀ v ∈ x.2.2.2, σ v = w v.idx := by
  intro x hx v hv
  obtain ⟨s, hs, hsx⟩ := List.mem_filterMap.mp hx
  cases s with
  | call f args rets =>
    simp only [Main.Stmt.callS, Option.some.injEq] at hsx
    subst hsx
    exact hg _ hs rfl v hv
  | callIf c f args =>
    simp only [Main.Stmt.callS, Option.some.injEq] at hsx
    subst hsx
    simp at hv
  | _ => simp [Main.Stmt.callS] at hsx

theorem alloc_goodP {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val} {pre : List Stmt}
    (hg : ∀ s ∈ pre, pinB s = false → GoodS rd S w σ s) :
    ∀ x ∈ pre.filterMap Main.Stmt.allocSz, σ x.1 = w x.1.idx := by
  intro x hx
  obtain ⟨s, hs, hsx⟩ := List.mem_filterMap.mp hx
  have h := hg s hs
  cases s with
  | atom a =>
    cases a with
    | hint hh =>
      cases hh with
      | alloc d n =>
        simp only [Main.Stmt.allocSz, Option.some.injEq] at hsx
        subst hsx
        exact h rfl
      | allocDyn d sz =>
        simp only [Main.Stmt.allocSz, Option.some.injEq] at hsx
        subst hsx
        exact h rfl
      | _ => simp [Main.Stmt.allocSz] at hsx
    | _ => simp [Main.Stmt.allocSz] at hsx
  | _ => simp [Main.Stmt.allocSz] at hsx

namespace VkData

variable (D : VkData)

/-- `verify_keccak`'s arguments. -/
def args (curE chiE owE ipE slE tbE stE : ℕ) : List E :=
  D.f ++ [ptr curE, gen ^ D.τ, ptr chiE, ptr owE, ptr ipE, ptr slE, ptr tbE, ptr stE]

/-- **The honest valuation.** -/
def val (rd : Reader) (B curE chiE owE ipE slE tbE stE : ℕ) : Val :=
  vkσ rd (D.w B curE) (D.args curE chiE owE ipE slE tbE stE)

/-- **The memory holds the buffers, the caller's words and the layers' buffers.** -/
structure Mem (rd : Reader) (B curE chiE owE ipE slE tbE : ℕ) (ls : ℕ → ℕ) : Prop where
  own : MemL rd (bufL B D.sizes (D.own B chiE ls))
  lin : MemL rd (D.lin curE chiE owE ipE slE tbE)
  lay : ∀ s < 24, MemL rd (layerBufs (D.layer s) (ptr (curE + D.lcur s)) (ls s))

variable {D} {rd : Reader} {B curE chiE owE ipE slE tbE stE : ℕ} {ls : ℕ → ℕ}

/-- **The buffers, each in memory.** -/
theorem own_mem (hm : MemL rd (bufL B D.sizes (D.own B chiE ls))) :
    ReadsAt rd (ptr B) D.wp ∧ ReadsAt rd (ptr (B + 6)) (D.claims B chiE ls) ∧
      ReadsAt rd (ptr (B + 556)) (eqLevels (D.chis.take 4) 4) ∧
      ReadsAt rd (ptr (B + 586)) (eqLevels D.wp 6) ∧ ReadsAt rd (ptr (B + 712)) (eqLevels D.I.1 4) := by
  rw [bufL_eq] at hm
  exact ⟨memL_entry hm (by simp), memL_entry hm (by simp), memL_entry hm (by simp),
    memL_entry hm (by simp), memL_entry hm (by simp)⟩

theorem outWs_length (s : ℕ) : (D.outWs ls s).length = 22 := by
  simp [outWs, LayerData.outW, LayerData.next, layerClaim, keccakInstanceWeights_length]

theorem cw0_length (h : D.Ok) : (D.cw0 B chiE).length = 22 := by simp [cw0, c0_mu h]

theorem claims_length (h : D.Ok) : (D.claims B chiE ls).length = 550 := by
  rw [claims, List.length_append, cw0_length h, List.length_flatMap]
  simp [outWs_length]

theorem claims_cw0 (h : D.Ok) {j : ℕ} (hj : j < 22) :
    (D.claims B chiE ls).getD j 0 = (D.cw0 B chiE).getD j 0 := by
  rw [claims, List.getD_append _ _ _ _ (by rw [cw0_length h]; exact hj)]

theorem args_length (h : D.Ok) : (D.args curE chiE owE ipE slE tbE stE).length = 13 := by
  simp [args, h.f_len]

/-- The facts every section starts from: the values by index, the equations, the arguments. -/
theorem val_good (h : D.Ok) :
    (∀ v, D.val rd B curE chiE owE ipE slE tbE stE v = D.val rd B curE chiE owE ipE slE tbE stE (.n v.idx)) ∧
    (∀ s ∈ vkT, pinB s = false →
      GoodS rd vkSt (D.w B curE) (D.val rd B curE chiE owE ipE slE tbE stE) s) ∧
    (∀ i < 13, D.val rd B curE chiE owE ipE slE tbE stE (.n i) = (D.args curE chiE owE ipE slE tbE stE).getD i 0) :=
  ⟨fun v ↦ vkσ_idx v, fun _ hs hp ↦ vk_good (args_length h) hs hp,
    fun _ hi ↦ vk_param (args_length h) hi⟩

theorem val_tabs (h : D.Ok) :
    D.val rd B curE chiE owE ipE slE tbE stE (.n (val% «verify_keccak» "tabs")) = ptr tbE := by
  rw [(val_good h).2.2 11 (by norm_num), args,
    List.getD_append_right _ _ _ _ (by rw [h.f_len]; norm_num), h.f_len]
  rfl

theorem val_stream (h : D.Ok) :
    D.val rd B curE chiE owE ipE slE tbE stE (.n (val% «verify_keccak» "stream")) = ptr stE := by
  rw [(val_good h).2.2 12 (by norm_num), args,
    List.getD_append_right _ _ _ _ (by rw [h.f_len]; norm_num), h.f_len]
  rfl

/-- Every statement after the head satisfies its equations. -/
theorem val_good' (h : D.Ok) {s : Stmt} (hs : s ∈ vkWordT ⧺ vkFirstT ⧺ vkStepsT ⧺ vkInT ⧺ vkFinT) :
    GoodS rd vkSt (D.w B curE) (D.val rd B curE chiE owE ipE slE tbE stE) s :=
  (val_good h).2.1 s (by
    rw [vkT]; simp only [List.append_assoc, List.mem_append] at hs ⊢; exact Or.inr hs)
    (by have := List.all_eq_true.mp vk_ker2.2 s hs; simpa using this)

theorem val_alloc (h : D.Ok) :
    ∀ x ∈ vkAllocs, D.val rd B curE chiE owE ipE slE tbE stE x.1 = D.w B curE x.1.idx := by
  have := alloc_goodP (pre := vkPre) (fun s hs hp ↦ (val_good (rd := rd) (B := B) (curE := curE)
    (chiE := chiE) (owE := owE) (ipE := ipE) (slE := slE) (tbE := tbE) (stE := stE) h).2.1 s
    (by rw [vkT_pre]; exact List.mem_append_left _ hs) hp)
  rwa [vkPre_kernel.2.2.1] at this

end VkData

end
end LeanVM.Guest.B1.VerifySub
