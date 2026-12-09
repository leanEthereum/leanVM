/-
  LeanVM.Guest.B1.VerifySub.C.ValsB

  `verify_sub`'s honest valuation, its back: the ring map's challenges, `c_table`, `λ` and the
  target, the tail's candidate and arguments.
-/

module

public import LeanVM.Guest.B1.VerifySub.C.Vals
public import LeanVM.Guest.B1.VerifySub.Ctab
import LeanVM.Guest.B1.VerifySub.Lam
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_sub
import LeanVM.Guest.B1.VerifySub.Known
import LeanVM.Guest.B1.VerifySub.Mid
import Clean.Circuit.Explicit
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.IntervalCases

/-!
# The back, honestly

On the honest valuation (`ς`, a free reader's: KECCAK outputs are the oracle's):

* `vs_sizesV`, `vs_placeV`, `vs_pushP`: the sizes section's `g`-powers and `kb`, the stack's
  log's selector, the push blocks' pointers;
* `vs_maps`: the ring map's nonce, the grind's permutation outputs and the sixteen challenges'
  values (`vsChW`);
* `vs_ctabV`: `c_table`'s products `f_p · g_b^(2^(8p))` of the challenges;
* `vs_lamV`: `λ` and the batched target's equations;
* `vs_tailV`: the stream's next pointer and `tabs`.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.B1.Fwd LeanVM.Guest.B1.Tables
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {rd : Reader} {w : ℕ → E} {args : List E}

local notation "ς" => vsσ rd w args

theorem vs_word_gen1 : word 2 0 = gen := by
  rw [show (2 : ℕ) = 2 ^ 1 from rfl, word_two_pow (by norm_num), pow_one]

/-! ## The sizes, the placement, the push blocks -/

/-- **The sizes**: `g^(rate - 1)` and its bound `g^3`, `g^logMem` and its bounds `g^30`, `g^32`,
`g^(logMem - 1)`, `kb[0] = 1`, `kb[1] = g^logMem`, and the tables' log-heights read from `dims_g`. -/
theorem vs_sizesV (hl : args.length = 6) {rate logMem : ℕ} (hr : 1 ≤ rate) (hm : 1 ≤ logMem)
    (h42 : w 42 = gen ^ rate) (h50 : w 50 = gen ^ logMem) :
    ς (.n 43) = gen ∧ ς (.n 44) = gen ^ (rate - 1) ∧ ς (.n 45) = gen ^ 3 ∧ ς (.n 50) = gen ^ logMem ∧
      ς (.n 51) = gen ^ 30 ∧ ς (.n 55) = gen ^ 32 ∧ ς (.n 56) = gen ∧ ς (.n 57) = gen ^ (logMem - 1) ∧
      ς (.n 62) = 1 ∧ ς (.n 63) = gen ^ logMem ∧ ∀ t < 6, ς (.n (64 + t)) = rdAt rd (w 49) (1 + t) := by
  have hG := vsSizesT_good (rd := rd) (w := w) hl
  have hS6 : ∀ t < 6, Atom.load (.n (64 + t)) (.n 49) (1 + t) ∉ vsSL := by decide +kernel
  have h43 : ς (.n 43) = word 2 0 := vsg_const (hG _ (by simp [vsSizesT, vsConst]))
  have h44 : ς (.n 44) = ς (.n 42) * (ς (.n 43))⁻¹ := vsg_quot (by norm_num) (hG _ (by simp [vsSizesT, vsMul]))
  have h45 : ς (.n 45) = word 8 0 := vsg_const (hG _ (by simp [vsSizesT, vsConst]))
  have h51 : ς (.n 51) = word 1073741824 0 := vsg_const (hG _ (by simp [vsSizesT, vsConst]))
  have h55 : ς (.n 55) = word 4294967296 0 := vsg_const (hG _ (by simp [vsSizesT, vsConst]))
  have h56 : ς (.n 56) = word 2 0 := vsg_const (hG _ (by simp [vsSizesT, vsConst]))
  have h57 : ς (.n 57) = ς (.n 50) * (ς (.n 56))⁻¹ := vsg_quot (by norm_num) (hG _ (by simp [vsSizesT, vsMul]))
  have h62 : ς (.n 62) = word 1 0 := vsg_const (hG _ (by simp [vsSizesT, vsConst]))
  have h63 : ς (.n 63) = ς (.n 50) := vsg_copy (hG _ (by simp [vsSizesT, vsCopy]))
  have e50 : ς (.n 50) = gen ^ logMem := by rw [vs_w hl (by decide), h50]
  have e43 : ς (.n 43) = gen := by rw [h43, vs_word_gen1]
  have e56 : ς (.n 56) = gen := by rw [h56, vs_word_gen1]
  refine ⟨e43, ?_, by rw [h45, show (8 : ℕ) = 2 ^ 3 from rfl, word_two_pow (by norm_num)], e50,
    by rw [h51, show (1073741824 : ℕ) = 2 ^ 30 from rfl, word_two_pow (by norm_num)],
    by rw [h55, show (4294967296 : ℕ) = 2 ^ 32 from rfl, word_two_pow (by norm_num)], e56, ?_,
    by rw [h62, word_one], by rw [h63, e50], fun t ht ↦ ?_⟩
  · rw [h44, e43, vs_w hl (by decide), h42]
    nth_rewrite 2 [← pow_one gen]
    rw [← pow_sub₀ _ gen_ne_zero hr]
  · rw [h57, e50, e56]
    nth_rewrite 2 [← pow_one gen]
    rw [← pow_sub₀ _ gen_ne_zero hm]
  · rw [vsg_rdAt (hG _ (by
      rw [vsSizesT]
      exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.2 ⟨t, List.mem_range.2 ht, rfl⟩)))) (hS6 t ht), vs_w hl (by decide)]

/-- **The stack's log's selector**: `g^(m - 20)` and its bound `g^10`. -/
theorem vs_placeV (hl : args.length = 6) {m : ℕ} (hm : 20 ≤ m) (h205 : w 205 = gen ^ m) :
    ς (.n 207) = gen ^ (m - 20) ∧ ς (.n 208) = gen ^ 10 := by
  have hG := vsPlaceT_good (rd := rd) (w := w) hl
  have h206 : ς (.n 206) = vsGinv20 := vsg_const (hG _ (by simp [vsPlaceT, vsConst]))
  have h207 : ς (.n 207) = ς (.n 205) * ς (.n 206) :=
    vsg_mul (by norm_num) (by norm_num) (hG _ (by simp [vsPlaceT, vsMul]))
  have h208 : ς (.n 208) = word 1024 0 := vsg_const (hG _ (by simp [vsPlaceT, vsConst]))
  refine ⟨?_, by rw [h208, show (1024 : ℕ) = 2 ^ 10 from rfl, word_two_pow (by norm_num)]⟩
  rw [h207, h206, vs_w hl (by decide), h205, show m = (m - 20) + 20 by omega, pow_add,
    Nat.add_sub_cancel, mul_assoc, mul_comm (gen ^ 20), vsGinv20_mul, mul_one]

/-- The pointer push block `b` reads through. -/
def vsPushP (b : ℕ) : ℕ := if b = 0 then 70 else 69 + 3 * b

/-- The value push block `b` reads. -/
def vsPushD (b : ℕ) : ℕ := if b = 0 then 71 else 70 + 3 * b

theorem vsPushStep_mul (b : ℕ) :
    vsMul (vsPushP b) 4 (62 + Tables.blockKappaSrc.getD b 0) ∈ vsPushStep b := by
  unfold vsPushStep vsPushP
  split <;> simp_all

theorem vsPushStep_ld (b : ℕ) :
    vsLd (vsPushD b) (vsPushP b) (Tables.blockKappaAdj b) ∈ vsPushStep b := by
  unfold vsPushStep vsPushP vsPushD
  split <;> simp_all

/-- **The push blocks' pointers**: `g_squares · kb[src]`. -/
theorem vs_pushP (hl : args.length = 6) {b : ℕ} (hb : b < nPush) :
    ς (.n (vsPushP b)) = ς (.n 4) * ς (.n (62 + Tables.blockKappaSrc.getD b 0)) := by
  have hb' : b < 41 := by rwa [nPush_eq] at hb
  have hm : vsMul (vsPushP b) 4 (62 + Tables.blockKappaSrc.getD b 0) ∈ vsPushT := by
    rw [vsPushT]
    exact List.mem_append_left _ (List.mem_flatMap.2 ⟨b, List.mem_range.2 hb, vsPushStep_mul b⟩)
  have hsrc : Tables.blockKappaSrc.getD b 0 < 8 := blockKappaSrc_lt b hb'
  exact vsg_mul (by unfold vsPushP; split <;> omega) (by unfold vsPushP; split <;> omega)
    (vsPushT_good hl _ hm)

/-! ## The ring map's challenges -/

/-- Challenge `i`'s oracle word: the grind's permutation's first output, then the squeezes'. -/
def vsChW (i : ℕ) : ℕ := if i = 0 then 409 else 467 + 4 * (i - 1)

/-- The ring map's grind, inlined, on the honest valuation: its statements' equations. -/
theorem vsMapGrind_good (hl : args.length = 6) :
    ∀ s ∈ gcInlineOT 13 412 winTabAt (.n 410) (.n 4), GoodS rd vsSL w ς s := fun s hs ↦
  vsMapsT_good hl s (by
    rw [vsMapsT]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ hs))))

/-- **The ring map**: its nonce read at `verify_keccak`'s cursor `w 405`, the grind's permutation's
outputs, and the sixteen challenges' values, the oracle's. -/
theorem vs_maps (hl : args.length = 6) {n : E} (hn : LoadHolds rd (w 405) 0 n) :
    ς (.n 406) = n ∧ (∀ j < 3, ς (.n (409 + j)) = w (409 + j)) ∧
      ∀ i < 16, ς (.n (vsCh i)) = w (vsChW i) := by
  have hG := vsMapsT_good (rd := rd) (w := w) hl
  have hn' : LoadHolds rd (ς (.n 405)) 0 n := by rw [vs_w hl (by decide)]; exact hn
  have e406 : ς (.n 406) = n :=
    vsg_read (hG _ (by simp [vsMapsT, fsNonceT])) (by decide +kernel) hn'
  have hk := hG _ (show permA (permIns 1 [.n 407, .n 408] 8) (.n 404) (vsRun 409 3) ∈ vsMapsT by
    rw [vsMapsT]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)))))
  have o409 : ∀ j < 3, ς (.n (409 + j)) = w (409 + j) := fun j hj ↦ vsg_keccakOut hk (by simp [vsRun]; omega)
  refine ⟨e406, o409, fun i hi ↦ ?_⟩
  by_cases h0 : i = 0
  · subst h0
    have c := vsg_copy (hG _ (show vsCopy 466 409 ∈ vsMapsT by
      rw [vsMapsT]
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ List.mem_cons_self))))
    rw [show vsCh 0 = 466 from rfl, c, show vsChW 0 = 409 from rfl]
    exact o409 0 (by omega)
  · have hmem : ∀ s ∈ [permA vsZeroMsgs (.n (vsChTok (i - 1))) (vsRun (467 + 4 * (i - 1)) 3),
        vsCopy (470 + 4 * (i - 1)) (467 + 4 * (i - 1))], s ∈ vsMapsT := fun s hs ↦ by
      rw [vsMapsT]
      exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.2 ⟨i - 1, List.mem_range.2 (by omega), hs⟩))
    have hk' := hG _ (hmem _ List.mem_cons_self)
    have c := vsg_copy (hG _ (hmem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    rw [show vsCh i = 470 + 4 * (i - 1) by simp only [vsCh]; omega, c]
    simp only [vsChW, h0, ↓reduceIte]
    exact vsg_keccakOut hk' (by simp [vsRun])

/-! ## `c_table` -/

theorem vsSqT_noSide : ∀ b < 8, ∀ q < 7, (vsSqT b (529 + 64 * b) q).all vsNoSideB = true := by
  decide +kernel

/-- Where `c_table[8 p + b]` is computed: block `b`'s first product, then term `p`'s. -/
def vsCtabD (b p : ℕ) : ℕ := if p = 0 then 529 + 64 * b else 529 + 64 * b + 1 + 9 * (p - 1) + 8

theorem vsCtabBlock_mem {b : ℕ} (hb : b < 8) {s : Stmt} (hs : s ∈ vsCtabBlock b) : s ∈ vsCtabT := by
  rw [vsCtabT]
  exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨b, List.mem_range.2 hb, hs⟩))

/-- **`c_table`'s products**: `c[8 p + b] = f_p · g_b^(2^(8 p))`, the challenges
`f = vsCh 0 .. 7`, `g = vsCh 8 .. 15`. -/
theorem vs_ctabV (hl : args.length = 6) {b : ℕ} (hb : b < 8) :
    ∀ p < 8, ς (.n (vsCtabD b p)) = ς (.n (vsCh p)) * ς (.n (vsCh (8 + b))) ^ 2 ^ (8 * p) := by
  have hG : ∀ s ∈ vsCtabBlock b, GoodS rd vsSL w ς s :=
    fun s hs ↦ vsCtabT_good hl s (vsCtabBlock_mem hb hs)
  set s0 := 529 + 64 * b with hs0
  have hsq : ∀ q < 7, ς (.n (if q = 0 then vsCh (8 + b) else s0 + 1 + 9 * q - 2)) =
      ς (.n (vsCh (8 + b))) ^ 2 ^ (8 * q) := by
    intro q
    induction q with
    | zero => intro _; simp
    | succ q ih =>
      intro hq
      have hS := vs_holdsList_good (C := fun _ _ _ ↦ True) (kret := fun _ ↦ True)
        (vsSqT_noSide b hb q (by omega)) (fun s hs ↦ hG s (by
          rw [vsCtabBlock]
          exact List.mem_append_right _ (List.mem_flatMap.2 ⟨q, List.mem_range.2 (by omega),
            List.mem_append_left _ hs⟩))) (next := True) trivial
      obtain ⟨e7, -⟩ := vsSqT_holds (ih (by omega)) hS
      simp only [Nat.add_one_ne_zero, ↓reduceIte]
      rw [show s0 + 1 + 9 * (q + 1) - 2 = s0 + 1 + 9 * q + 7 by omega, e7, ← pow_mul, ← pow_add,
        show 8 * q + 8 = 8 * (q + 1) by ring]
  intro p hp
  rcases p with _ | q
  · have m := vsg_mul (by simp [vsCh]; omega) (by simp [vsCh]; omega)
      (hG (.atom (.mul (.n s0) (.n (vsCh 0)) (.n (vsCh (8 + b))))) (by
        rw [vsCtabBlock]; exact List.mem_append_left _ List.mem_cons_self))
    simp only [vsCtabD, ↓reduceIte, Nat.mul_zero, pow_zero, pow_one]
    exact m
  · have hS := vs_holdsList_good (C := fun _ _ _ ↦ True) (kret := fun _ ↦ True)
      (vsSqT_noSide b hb q (by omega)) (fun s hs ↦ hG s (by
        rw [vsCtabBlock]
        exact List.mem_append_right _ (List.mem_flatMap.2 ⟨q, List.mem_range.2 (by omega),
          List.mem_append_left _ hs⟩))) (next := True) trivial
    obtain ⟨e7, -⟩ := vsSqT_holds (hsq q (by omega)) hS
    have m := vsg_mul (x := vsCh (q + 1)) (by simp [vsCh]; omega) (by omega)
      (hG (.atom (.mul (.n (s0 + 1 + 9 * q + 8)) (.n (vsCh (q + 1))) (.n (s0 + 1 + 9 * q + 7))))
        (by
          rw [vsCtabBlock]
          exact List.mem_append_right _ (List.mem_flatMap.2 ⟨q, List.mem_range.2 (by omega),
            List.mem_append_right _ List.mem_cons_self⟩)))
    simp only [vsCtabD, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [m, e7, ← pow_mul, ← pow_add, show 8 * q + 8 = 8 * (q + 1) by ring]

/-! ## `λ` and the target -/

theorem vsLamStep_mem {i : ℕ} (hi : i < vsBatched) {s : Stmt} (hs : s ∈ vsLamStep i) : s ∈ vsLamT := by
  rw [vsLamT]
  exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, hs⟩))

/-- **`λ` and the batched target**: `λ` the oracle's, each batched claim's value read where it
sits, the target and the power updated, and the out-of-domain value added. -/
theorem vs_lamV (hl : args.length = 6) :
    ς (.n 1042) = w 1042 ∧
      (∀ i < vsBatched, ς (.n (1046 + 4 * i)) = ς (.n (vsPw i)) * ς (.n (1045 + 4 * i)) ∧
        ς (.n (1047 + 4 * i)) = ς (.n (vsTg i)) + ς (.n (1046 + 4 * i)) ∧
        ς (.n (1048 + 4 * i)) = ς (.n (vsPw i)) * ς (.n 1042)) ∧
      ς (.n 1534) = ς (.n 1532) * ς (.n 1533) ∧ ς (.n 1535) = ς (.n 1531) + ς (.n 1534) := by
  have hG := vsLamT_good (rd := rd) (w := w) hl
  refine ⟨vsg_keccakOut (hG _ (by rw [vsLamT]; exact List.mem_append_left _ List.mem_cons_self))
    (by simp [vsRun]), fun i hi ↦ ?_, ?_, ?_⟩
  · have hpw : vsPw i < 1046 + 4 * i := by unfold vsPw; split <;> omega
    have htg : vsTg i < 1047 + 4 * i := by unfold vsTg; split <;> omega
    refine ⟨vsg_mul hpw (by omega) (hG (vsMul (1046 + 4 * i) (vsPw i) (1045 + 4 * i))
        (vsLamStep_mem hi (List.mem_cons_of_mem _ List.mem_cons_self))),
      hG (vsAdd (1047 + 4 * i) (vsTg i) (1046 + 4 * i))
        (vsLamStep_mem hi (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))),
      vsg_mul (by omega) (by omega) (hG (vsMul (1048 + 4 * i) (vsPw i) 1042)
        (vsLamStep_mem hi (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self)))))⟩
  · exact vsg_mul (by norm_num) (by norm_num) (hG (vsMul 1534 1532 1533) (by
      rw [vsLamT]; exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  · exact hG (vsAdd 1535 1531 1534) (by
      rw [vsLamT]; exact List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)))

/-! ## The tail -/

/-- **The tail's values**: the stream's pointer past `verify_keccak`'s cursor, `tabs`. -/
theorem vs_tailV (hl : args.length = 6) :
    ς (.n 1537) = w 405 * gen ∧ ς (.n 1539) = ς (.n 4) * gen ^ winTabAt := by
  have hG : ∀ s ∈ [vsConst 1536 (word 2 0), vsMul 1537 405 1536] ⧺ vsTabsT 1538 1539,
      GoodS rd vsSL w ς s := vs_goodL hl (n := 1554) (by decide +kernel)
  have c : ς (.n 1536) = word 2 0 := vsg_const (hG _ (by simp [vsConst]))
  have m : ς (.n 1537) = ς (.n 405) * ς (.n 1536) :=
    vsg_mul (by norm_num) (by norm_num) (hG _ (by simp [vsMul]))
  refine ⟨by rw [m, c, vs_word_gen1, vs_w hl (by decide)], vsg_tabs (by decide) fun s hs ↦ hG s
    (List.mem_append_right _ hs)⟩

end
end LeanVM.Guest.B1.VerifySub
