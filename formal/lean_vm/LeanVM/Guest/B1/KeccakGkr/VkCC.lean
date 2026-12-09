/-
  LeanVM.Guest.B1.KeccakGkr.VkCC

  `verify_keccak`'s steps, completely: the `ι` terms and the claims' pointers the layers take.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkCA
public import LeanVM.Guest.B1.KeccakGkr.VkCCK.Steps
public import LeanVM.Guest.B1.KeccakGkr.InterfaceP
import LeanVM.Guest.B1.KeccakGkr.VkStep
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_keccak
import LeanVM.Guest.StmtsAppend
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv

/-!
# The steps, completely

`step0_complete`: on a valuation satisfying the first step's equations, with the word table at
`word_tree·g^62` in memory, the `ι` term is the table's (`iota0Terms`), the next claim's pointer
`claims·g^22`, and the step holds. `stepL_complete`: a later step `s` from `b`, its claim's flips at
`claims·g^(22 s + 5)` in memory: the `ι` term their sum over `vkIotaIdx s`, the claim's pointer
`cv·g^22` and the next one's `ov·g^22` (`stepL_ptrs`, by the equations alone), and the step holds.

`vkSteps_complete`: the twenty-four steps at their positions (`vkStepB`): the claims' pointers
`claims·g^(22 s)` in order (`vkStep_ptrs`), each `ι` term the claim's (`keccakIota`), and the steps
hold. The calls hold as a trivial relation: what a layer does is its callee's.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr LeanVM.Guest.B1.Fwd

@[expose] public section

variable {rd : Reader} {w : ℕ → E} {σ : Val}

private theorem sum_flatMapC (l : List ℕ) (f : ℕ → List E) :
    (l.flatMap f).sum = (l.map fun a ↦ (f a).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.sum_append, ih, List.map_cons, List.sum_cons]

/-- Blocks over a range, each holding whatever follows, hold. -/
theorem holdsList_flatMap_range {C : CallRel} (f : ℕ → List Stmt) {kret : List E → Prop} (n : ℕ)
    (h : ∀ j < n, ∀ {next : Prop}, next → Stmt.HoldsList C rd σ (f j) next kret) {next : Prop}
    (hn : next) : Stmt.HoldsList C rd σ ((List.range n).flatMap f) next kret := by
  induction n generalizing next with
  | zero => simpa [Stmt.HoldsList] using hn
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, holdsList_append]
    exact ih (fun j hj ↦ h j (by omega)) (by simpa [Stmt.HoldsList] using h n (by omega) hn)

/-- The first step's `ι` term from the word table `L`: per bit `i`, lane `0`'s at `x^(2^i - 1)` and
its piece's at `x^((2^i - 1) % 16)`. -/
noncomputable def iota0Of (L : ℕ → E) : E := (iota0Terms.map fun t ↦ L (t.1 - 62) * word t.2 0).sum

/-- **The first step's `ι` term is the first claim's**, its weights the word table's. -/
theorem iota0Of_eq {L : ℕ → E} {c : KeccakClaim}
    (hw : ∀ z < 64, c.weights.getD z 0 =
      L 0 * eOfNat (2 ^ z) + L (25 + z / 16) * eOfNat (2 ^ (z % 16))) :
    iota0Of L = keccakIota 0 c := by
  rw [iota0Of, keccakIota_eq (by norm_num), iota0Terms, List.map_flatMap, sum_flatMapC]
  refine congrArg List.sum (List.map_congr_left fun i hi ↦ ?_)
  have hi7 := vkIotaIdx_lt hi
  have hz : 2 ^ i - 1 < 64 := by
    have : 2 ^ i ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  rw [hw _ hz]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Nat.add_sub_cancel_left, Nat.sub_self, word_eOfNat]

/-- The first step's next claim, by the equations: `claims·g^22`. -/
theorem step0_ptr (hg : ∀ st ∈ step0T (vkStepB 0), GoodS rd vkSt w σ st) :
    σ (.n (iota0V (vkStepB 0) + 2)) = σ (.n (val% «verify_keccak» "claims")) * gen ^ 22 := by
  obtain ⟨-, -, -, hcb, -⟩ := vkSteps_ker
  have hB : vkStepB 0 ≤ iota0V (vkStepB 0) := by unfold iota0V; omega
  have gA : ∀ a, Stmt.atom a ∈ step0T (vkStepB 0) → Good rd vkSt w σ a := fun a h ↦ hg _ h
  have c0 := gA (.const (.n (iota0V (vkStepB 0) + 1)) (word 4194304 0)) (by simp [step0T])
  have m1 := mulG (by omega) (by omega) (gA (.mul (.n (iota0V (vkStepB 0) + 1 + 1))
    (.n (val% «verify_keccak» "claims")) (.n (iota0V (vkStepB 0) + 1))) (by simp [step0T]))
  simp only [Good] at c0
  rw [show iota0V (vkStepB 0) + 2 = iota0V (vkStepB 0) + 1 + 1 from rfl, m1, c0, word_g22]

/-- **The first step, completely**: its `ι` term from the word table `L` at `word_tree·g^62`. -/
theorem step0_complete (hσ : ∀ v, σ v = σ (.n v.idx))
    (hg : ∀ st ∈ step0T (vkStepB 0), GoodS rd vkSt w σ st) {L : ℕ → E}
    (hL : ∀ k < 64, LoadHolds rd (σ (.n (val% «verify_keccak» "word_tree"))) (62 + k) (L k)) :
    σ (.n (iota0V (vkStepB 0))) = iota0Of L ∧
      σ (.n (iota0V (vkStepB 0) + 2)) = σ (.n (val% «verify_keccak» "claims")) * gen ^ 22 ∧
      ∀ {next : Prop} {kret : List E → Prop}, next →
        Stmt.HoldsList (fun _ _ _ ↦ True) rd σ (step0T (vkStepB 0)) next kret := by
  obtain ⟨k1, k2, k3, -, -⟩ := vkSteps_ker
  have hmemD : ∀ st ∈ constDotT (.n (val% «verify_keccak» "word_tree")) iota0Terms (vkStepB 0),
      st ∈ step0T (vkStepB 0) := fun st h ↦ by
    simp only [step0T]; exact List.mem_append_left _ h
  have HD : ∀ {next : Prop} {kret : List E → Prop}, next → Stmt.HoldsList (fun _ _ _ ↦ True) rd σ
      (constDotT (.n (val% «verify_keccak» "word_tree")) iota0Terms (vkStepB 0)) next kret :=
    fun hn ↦ loads_complete k1 hσ (fun st h ↦ hg st (hmemD st h)) k2 k3
      (fun q hq off h1 h2 ↦ by
        simp only [vkStep0Ps, List.mem_cons, List.not_mem_nil, or_false] at hq
        subst hq
        simp only at h1 h2 ⊢
        exact ⟨_, by rw [show off = 62 + (off - 62) by omega]; exact hL (off - 62) (by omega)⟩) hn
  obtain ⟨hio, -⟩ := constDotT_holds (P := fun o ↦ L (o - 62)) (fun t ht v hv ↦ by
      simp only [iota0Terms, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ht
      obtain ⟨i, hi, rfl | rfl⟩ := ht
      · exact loadHolds_unique hv (by simpa using hL 0 (by omega))
      · have hi7 := vkIotaIdx_lt hi
        have : (2 ^ i - 1) / 16 < 4 := by
          have : 2 ^ i ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        show v = L (62 + (25 + (2 ^ i - 1) / 16) - 62)
        rw [Nat.add_sub_cancel_left]
        exact loadHolds_unique hv (hL _ (by omega)))
    (by decide) (HD (next := True) (kret := fun _ ↦ True) trivial)
  have hptr := step0_ptr hg
  have hB : vkStepB 0 ≤ iota0V (vkStepB 0) := by unfold iota0V; omega
  refine ⟨hio, hptr, fun {next kret} hn ↦ ?_⟩
  have gA : ∀ a, Stmt.atom a ∈ step0T (vkStepB 0) → Good rd vkSt w σ a := fun a h ↦ hg _ h
  have g0 := gA (.const (.n (iota0V (vkStepB 0) + 1)) (word 4194304 0)) (by simp [step0T])
  have g1 := gA (.mul (.n (iota0V (vkStepB 0) + 1 + 1)) (.n (val% «verify_keccak» "claims"))
    (.n (iota0V (vkStepB 0) + 1))) (by simp [step0T])
  have hcb := vkSteps_ker.2.2.2.1
  have m1 := mulG (by omega) (by omega) g1
  simp only [Good] at g0
  simp only [step0T]
  rw [holdsList_append]
  exact HD (by simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds]; exact ⟨g0, m1, trivial, hn⟩)

/-- A later step's claims' pointers, by the equations: `cv·g^22` and `ov·g^22`. -/
theorem stepL_ptrs {s b cv ov : ℕ} (hs : s < 24) (hcvb : cv < b) (hovb : ov < b)
    (hg : ∀ st ∈ stepLT s b cv ov, GoodS rd vkSt w σ st) :
    σ (.n (iotaLV s b + 2)) = σ (.n cv) * gen ^ 22 ∧ σ (.n (iotaLV s b + 4)) = σ (.n ov) * gen ^ 22 := by
  have hl : 0 < (vkIotaIdx s).length := List.length_pos_iff.2 (vkIotaIdx_ne s hs)
  have hB : b + 1 ≤ iotaLV s b := by unfold iotaLV; omega
  have gT : ∀ a, Stmt.atom a ∈ stepLT s b cv ov → Good rd vkSt w σ a := fun a h ↦ hg _ h
  have g0 := gT (.const (.n (iotaLV s b + 1)) (word 4194304 0)) (by simp [stepLT])
  have g1 := gT (.mul (.n (iotaLV s b + 1 + 1)) (.n cv) (.n (iotaLV s b + 1))) (by simp [stepLT])
  have g2 := gT (.const (.n (iotaLV s b + 1 + 2)) (word 4194304 0)) (by simp [stepLT])
  have g3 := gT (.mul (.n (iotaLV s b + 1 + 3)) (.n ov) (.n (iotaLV s b + 1 + 2))) (by simp [stepLT])
  have m1 := mulG (by omega) (by omega) g1
  have m3 := mulG (by omega) (by omega) g3
  simp only [Good] at g0 g2
  exact ⟨by rw [show iotaLV s b + 2 = iotaLV s b + 1 + 1 by omega, m1, g0, word_g22],
    by rw [show iotaLV s b + 4 = iotaLV s b + 1 + 3 by omega, m3, g2, word_g22]⟩

/-- **A later step, completely**: its claim's flips `F` at `fl`, the word at `claims·g^(22 s + 5)`. -/
theorem stepL_complete {s b cv ov : ℕ} (hs : s < 24) (hcvb : cv < b) (hovb : ov < b)
    (hg : ∀ st ∈ stepLT s b cv ov, GoodS rd vkSt w σ st) (hk : noneIn (atomsL (iotaLT s b)) vkSt = true)
    {fl : E} {F : ℕ → E} (hfl : LoadHolds rd (σ (.n (val% «verify_keccak» "claims"))) (22 * s + 5) fl)
    (hF : ∀ i < 7, LoadHolds rd fl i (F i)) :
    σ (.n (iotaLV s b)) = ((vkIotaIdx s).map F).sum ∧
      σ (.n (iotaLV s b + 2)) = σ (.n cv) * gen ^ 22 ∧ σ (.n (iotaLV s b + 4)) = σ (.n ov) * gen ^ 22 ∧
      ∀ {next : Prop} {kret : List E → Prop}, next →
        Stmt.HoldsList (fun _ _ _ ↦ True) rd σ (stepLT s b cv ov) next kret := by
  have hl : 0 < (vkIotaIdx s).length := List.length_pos_iff.2 (vkIotaIdx_ne s hs)
  have hB : b + 1 ≤ iotaLV s b := by unfold iotaLV; omega
  have hmemI : ∀ st ∈ iotaLT s b, st ∈ stepLT s b cv ov := fun st h ↦ by
    simp only [stepLT]; exact List.mem_append_left _ h
  have hnS : ∀ a, Stmt.atom a ∈ iotaLT s b → a ∉ vkSt := fun a h ↦
    not_mem_of_noneIn hk a (mem_atomsL.mpr h)
  have hgA : ∀ a, Stmt.atom a ∈ iotaLT s b → Good rd vkSt w σ a := fun a h ↦ hg _ (hmemI _ h)
  have hidx : ∀ j < (vkIotaIdx s).length, (vkIotaIdx s).getD j 0 < 7 := fun j hj ↦ by
    rw [List.getD_eq_getElem _ _ hj]; exact vkIotaIdx_lt (List.getElem_mem hj)
  -- block `j` of the `ι` term
  have hblk : ∀ {kret : List E → Prop} j, j < (vkIotaIdx s).length →
      Stmt.HoldsList (fun _ _ _ ↦ True) rd σ
        (if j = 0 then [.atom (.load (.n b) (.n (val% «verify_keccak» "claims")) (22 * s + 5)),
          .atom (.load (.n (b + 1)) (.n b) ((vkIotaIdx s).getD 0 0))]
        else [.atom (.load (.n (b + 3 * j - 1)) (.n (val% «verify_keccak» "claims")) (22 * s + 5)),
          .atom (.load (.n (b + 3 * j)) (.n (b + 3 * j - 1)) ((vkIotaIdx s).getD j 0)),
          .atom (.add (.n (b + 3 * j + 1)) (.n (if j = 1 then b + 1 else b + 3 * j - 2))
            (.n (b + 3 * j)))]) True kret := by
    intro kret j hj
    have mem : ∀ st ∈ (if j = 0 then [Stmt.atom (.load (.n b) (.n (val% «verify_keccak» "claims")) (22 * s + 5)),
          .atom (.load (.n (b + 1)) (.n b) ((vkIotaIdx s).getD 0 0))]
        else [.atom (.load (.n (b + 3 * j - 1)) (.n (val% «verify_keccak» "claims")) (22 * s + 5)),
          .atom (.load (.n (b + 3 * j)) (.n (b + 3 * j - 1)) ((vkIotaIdx s).getD j 0)),
          .atom (.add (.n (b + 3 * j + 1)) (.n (if j = 1 then b + 1 else b + 3 * j - 2))
            (.n (b + 3 * j)))]), st ∈ iotaLT s b := fun st h ↦ by
      rw [iotaLT]
      exact List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩, h⟩
    -- the pointer load and the flip load of block `j`
    have pair : ∀ p d : ℕ, Stmt.atom (.load (.n p) (.n (val% «verify_keccak» "claims")) (22 * s + 5)) ∈ iotaLT s b →
        Stmt.atom (.load (.n d) (.n p) ((vkIotaIdx s).getD j 0)) ∈ iotaLT s b →
        (Atom.load (.n p) (.n (val% «verify_keccak» "claims")) (22 * s + 5)).Holds rd σ ∧
          (Atom.load (.n d) (.n p) ((vkIotaIdx s).getD j 0)).Holds rd σ := by
      intro p d h1 h2
      have e : σ (.n p) = fl := load_val (hgA _ h1) (hnS _ h1) hfl
      refine ⟨holds_read (hnS _ h1) (hgA _ h1) hfl, holds_read (hnS _ h2) (hgA _ h2) (v := F ((vkIotaIdx s).getD j 0)) ?_⟩
      rw [e]; exact hF _ (hidx j hj)
    rcases j with _ | j
    · obtain ⟨h1, h2⟩ := pair b (b + 1) (mem _ (by rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]; exact List.mem_cons_self))
        (mem _ (by rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]; exact List.mem_cons_of_mem _ List.mem_cons_self))
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      exact ⟨h1, h2, trivial⟩
    · obtain ⟨h1, h2⟩ := pair (b + 3 * (j + 1) - 1) (b + 3 * (j + 1))
        (mem _ (by rw [ite_eq_right_of_eq_false _ _ (eq_false (Nat.add_one_ne_zero j))]; exact List.mem_cons_self))
        (mem _ (by rw [ite_eq_right_of_eq_false _ _ (eq_false (Nat.add_one_ne_zero j))]; exact List.mem_cons_of_mem _ List.mem_cons_self))
      have h3 := hgA _ (mem _ (by
        rw [ite_eq_right_of_eq_false _ _ (eq_false (Nat.add_one_ne_zero j))]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      rw [ite_eq_right_of_eq_false _ _ (eq_false (Nat.add_one_ne_zero j))]
      exact ⟨h1, h2, h3, trivial⟩
  have HI : ∀ {next : Prop} {kret : List E → Prop}, next →
      Stmt.HoldsList (fun _ _ _ ↦ True) rd σ (iotaLT s b) next kret := by
    intro next kret hn
    rw [iotaLT, holdsList_range_flatten _ _ (fun k ↦ by split <;> rfl)]
    exact ⟨fun j hj ↦ hblk j hj, hn⟩
  obtain ⟨hio, -⟩ := iotaLT_holds (F := F) hs hfl rfl (fun i hi v hv ↦ loadHolds_unique hv (hF i hi))
    (HI (next := True) (kret := fun _ ↦ True) trivial)
  obtain ⟨p2, p4⟩ := stepL_ptrs hs hcvb hovb hg
  refine ⟨hio, p2, p4, fun {next kret} hn ↦ ?_⟩
  have gT : ∀ a, Stmt.atom a ∈ stepLT s b cv ov → Good rd vkSt w σ a := fun a h ↦ hg _ h
  have g0 := gT (.const (.n (iotaLV s b + 1)) (word 4194304 0)) (by simp [stepLT])
  have g1 := gT (.mul (.n (iotaLV s b + 1 + 1)) (.n cv) (.n (iotaLV s b + 1))) (by simp [stepLT])
  have g2 := gT (.const (.n (iotaLV s b + 1 + 2)) (word 4194304 0)) (by simp [stepLT])
  have g3 := gT (.mul (.n (iotaLV s b + 1 + 3)) (.n ov) (.n (iotaLV s b + 1 + 2))) (by simp [stepLT])
  have m1 := mulG (by omega) (by omega) g1
  have m3 := mulG (by omega) (by omega) g3
  simp only [Good] at g0 g2
  simp only [stepLT]
  rw [holdsList_append]
  exact HI (by simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds]; exact ⟨g0, m1, g2, m3, trivial, hn⟩)

/-- **The claims' pointers**, by the equations: a later step `s`'s claim `claims·g^(22 s)` is
`KC_SIZE` words past `vkStepC s`, its next one past `vkStepO s`. -/
theorem vkStep_ptrs (hg : ∀ st ∈ vkStepsT, GoodS rd vkSt w σ st) :
    ∀ s, 1 ≤ s → s < 24 →
      σ (.n (vkStepC s)) = σ (.n (val% «verify_keccak» "claims")) * gen ^ (22 * (s - 1)) ∧
        σ (.n (vkStepO s)) = σ (.n (val% «verify_keccak» "claims")) * gen ^ (22 * s) := by
  obtain ⟨-, -, -, -, hk⟩ := vkSteps_ker
  have hgL : ∀ j < 23, ∀ st ∈ stepLT (1 + j) (vkStepB (1 + j)) (vkStepC (1 + j)) (vkStepO (1 + j)),
      GoodS rd vkSt w σ st := fun j hj st h ↦ hg st (by
    rw [vkStepsT_eq]
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, h⟩))
  intro s
  induction s with
  | zero => intro h; omega
  | succ s ih =>
    intro _ hs
    rcases Nat.eq_zero_or_pos s with rfl | hs0
    · refine ⟨by simp [vkStepC], ?_⟩
      show σ (.n (iota0V (vkStepB 0) + 2)) = _
      rw [step0_ptr (fun st h ↦ hg st (by rw [vkStepsT_eq]; exact List.mem_append_left _ h))]
    · obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
      obtain ⟨-, hO⟩ := ih (by omega) (by omega)
      obtain ⟨-, hc, ho⟩ := hk (s + 1) (by omega) (by omega)
      have hgs := hgL s (by omega)
      rw [show 1 + s = s + 1 by omega] at hgs
      obtain ⟨-, p4⟩ := stepL_ptrs (by omega) hc ho hgs
      refine ⟨?_, ?_⟩
      · show σ (.n (vkStepO (s + 1))) = _
        rw [hO, show s + 1 + 1 - 1 = s + 1 by omega]
      · show σ (.n (iotaLV (s + 1) (vkStepB (s + 1)) + 4)) = _
        rw [p4, hO, mul_assoc, ← pow_add, show 22 * (s + 1) + 22 = 22 * (s + 1 + 1) by ring]

/-- Step `s`'s `ι` term's value. -/
def vkIotaV (s : ℕ) : ℕ := if s = 0 then iota0V (vkStepB 0) else iotaLV s (vkStepB s)

/-- **The twenty-four steps, completely**: with the word table `L` at `word_tree·g^62` and the first
claim's weights its words', each later claim `cs s`'s record at `claims·g^(22 s)` (`ClaimRec`, whose
flips the step reads), each step's `ι` term is its claim's, its next claim's pointer
`claims·g^(22 (s + 1))`, and the steps hold. -/
theorem vkSteps_complete (hσ : ∀ v, σ v = σ (.n v.idx)) (hg : ∀ st ∈ vkStepsT, GoodS rd vkSt w σ st)
    {L : ℕ → E} (hL : ∀ k < 64, LoadHolds rd (σ (.n (val% «verify_keccak» "word_tree"))) (62 + k) (L k))
    (cs : ℕ → KeccakClaim)
    (hw : ∀ z < 64, (cs 0).weights.getD z 0 =
      L 0 * eOfNat (2 ^ z) + L (25 + z / 16) * eOfNat (2 ^ (z % 16))) {y : ℕ}
    (hcr : ∀ s, 1 ≤ s → s < 24 →
      ClaimRec rd false (σ (.n (val% «verify_keccak» "claims")) * gen ^ (22 * s)) (cs s) y) :
    σ (.n (iota0V (vkStepB 0) + 2)) = σ (.n (val% «verify_keccak» "claims")) * gen ^ 22 ∧
      (∀ s, 1 ≤ s → s < 24 →
        σ (.n (iotaLV s (vkStepB s) + 2)) = σ (.n (val% «verify_keccak» "claims")) * gen ^ (22 * s) ∧
        σ (.n (iotaLV s (vkStepB s) + 4)) = σ (.n (val% «verify_keccak» "claims")) * gen ^ (22 * (s + 1))) ∧
      (∀ s < 24, σ (.n (vkIotaV s)) = keccakIota s (cs s)) ∧
      ∀ {next : Prop} {kret : List E → Prop}, next →
        Stmt.HoldsList (fun _ _ _ ↦ True) rd σ vkStepsT next kret := by
  obtain ⟨-, -, -, -, hk⟩ := vkSteps_ker
  have hg0 : ∀ st ∈ step0T (vkStepB 0), GoodS rd vkSt w σ st := fun st h ↦
    hg st (by rw [vkStepsT_eq]; exact List.mem_append_left _ h)
  have hgL : ∀ j < 23, ∀ st ∈ stepLT (1 + j) (vkStepB (1 + j)) (vkStepC (1 + j)) (vkStepO (1 + j)),
      GoodS rd vkSt w σ st := fun j hj st h ↦ hg st (by
    rw [vkStepsT_eq]
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, h⟩))
  have hP := vkStep_ptrs hg
  obtain ⟨hio0, hp0, H0⟩ := step0_complete hσ hg0 hL
  -- a later step, its flips from its claim's record
  have hstep : ∀ s, 1 ≤ s → s < 24 →
      σ (.n (iotaLV s (vkStepB s))) = keccakIota s (cs s) ∧
      σ (.n (iotaLV s (vkStepB s) + 2)) = σ (.n (val% «verify_keccak» "claims")) * gen ^ (22 * s) ∧
      σ (.n (iotaLV s (vkStepB s) + 4)) = σ (.n (val% «verify_keccak» "claims")) * gen ^ (22 * (s + 1)) ∧
      ∀ {next : Prop} {kret : List E → Prop}, next → Stmt.HoldsList (fun _ _ _ ↦ True) rd σ
        (stepLT s (vkStepB s) (vkStepC s) (vkStepO s)) next kret := by
    intro s hs1 hs
    obtain ⟨-, -, -, -, -, -, lp, lanes, -, -, hrest⟩ := hcr s hs1 hs
    simp only [Bool.false_eq_true, ↓reduceIte] at hrest
    obtain ⟨-, lc, fl, loc, -, -, -, hfl, hflips, -⟩ := hrest
    obtain ⟨hki, hc, ho⟩ := hk s hs hs1
    have hgs := hgL (s - 1) (by omega)
    rw [show 1 + (s - 1) = s by omega] at hgs
    obtain ⟨hio, p2, p4, H⟩ := stepL_complete (F := fun i ↦ (cs s).weights.getD (2 ^ i - 1) 0) hs hc ho
      hgs hki ((loadHolds_mul_gen_pow rd _ _ _ _).1 hfl) (fun i hi ↦ by
        have := hflips i (by simp [flipsOf]; omega)
        simp only [flipsOf, List.getElem_map, List.getElem_range] at this
        exact this)
    obtain ⟨hC, hO⟩ := hP s hs1 hs
    refine ⟨by rw [hio, keccakIota_eq hs], ?_, ?_, H⟩
    · rw [p2, hC, mul_assoc, ← pow_add, show 22 * (s - 1) + 22 = 22 * s by omega]
    · rw [p4, hO, mul_assoc, ← pow_add, show 22 * s + 22 = 22 * (s + 1) by ring]
  refine ⟨hp0, fun s hs1 hs ↦ ⟨(hstep s hs1 hs).2.1, (hstep s hs1 hs).2.2.1⟩, fun s hs ↦ ?_,
    fun {next kret} hn ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos s with rfl | hs0
    · simp only [vkIotaV, ↓reduceIte]
      rw [hio0, iota0Of_eq hw]
    · simp only [vkIotaV, Nat.pos_iff_ne_zero.mp hs0, ↓reduceIte]
      exact (hstep s hs0 hs).1
  · rw [vkStepsT_eq, holdsList_append]
    refine H0 (holdsList_flatMap_range _ 23 (fun j hj {next'} hn' ↦ ?_) hn)
    exact (hstep (1 + j) (by omega) (by omega)).2.2.2 hn'

end
end LeanVM.Guest.B1.VerifySub
