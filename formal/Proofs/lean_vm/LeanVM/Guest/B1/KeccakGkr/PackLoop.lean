/-
  LeanVM.Guest.B1.KeccakGkr.PackLoop

  B1 of the pack rounds' loop helpers (`keccak_layer__L1_loop0` .. `keccak_layer__L0_loop1`, two per
  `keccak_layer` specialization): eight equality-mode rounds an iteration, then one an iteration,
  from one round record to the next.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.LayerSpec
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.LitRef
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«keccak_layer__L_loop0»
import LeanVM.Guest.Data.ValNames.«keccak_layer__L_loop1»
import LeanVM.Guest.KernelLit
public import LeanVM.Core.StmtsAppend
public import LeanVM.Guest.B1.KeccakGkr.Lib
public import LeanVM.Guest.CoreData
import LeanVM.Guest.B1.Common.Find
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import LeanVM.Guest.B1.Tables.Perms

/-!
# The pack rounds' loops (`keccak_layer`)

`for xs in mul_range(1, step_g)` in `keccak_layer` is lowered to a helper of parameters
`[xs, step_g, rounds, prev_point, point]` (`fn% «keccak_layer__L1_loop0»`, `fn%
«keccak_layer__L0_loop0»`: the same body but for the self-call's name, `pack8T`). At `x = g^j` it
reads the record `rounds·x` (`RoundRec`: a pointer to the carried state, a cursor and a claim), the
eight coordinates `prev_point[8j ..]` (`prev_point·x⁸`), runs eight equality-mode rounds (`eqRound`,
a round each `packRoundT`: its permutation on the four words loaded through the pointer, then on
the run before), stores their challenges at `point[8j ..]` and writes the record `rounds·x·g`, its
pointer the last run's address (`PackStep`). `for x1 in mul_range(1, rem_g)` (`fn%
«keccak_layer__L1_loop1»`, `fn% «keccak_layer__L0_loop1»`, `packRemT`, parameters `[x1, rem_g,
rounds, prev_point, point]`) runs one round an iteration on `rounds·g^⌊y/8⌋`,
`prev_point·g^(8⌊y/8⌋)`, `point·g^(8⌊y/8⌋)`.

`packRunF_chain`: rounds whose permutations each continue the state before compute `packRunF`.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val}

/-! ## Rounds chained -/

/-- A round of `packRunF` is `eqRound`. -/
theorem packRunF_cons (r g1 g2 v : E) (rs : List E) (ms : List (E × E)) (s : Fs) :
    packRunF (r :: rs) ((g1, g2) :: ms) v s =
      (((packRunF rs ms (eqRound s g1 g2 r v).2.1 (eqRound s g1 g2 r v).2.2).1.1,
        (eqRound s g1 g2 r v).1 ::
          (packRunF rs ms (eqRound s g1 g2 r v).2.1 (eqRound s g1 g2 r v).2.2).1.2),
        (packRunF rs ms (eqRound s g1 g2 r v).2.1 (eqRound s g1 g2 r v).2.2).2) := by
  have e : polyEval [v + r * sumE [g1, g2], g1, g2]
      (s.absorbAll [g1, g2] dsObserve).squeeze.1 = (eqRound s g1 g2 r v).2.1 := by
    simp only [eqRound, polyEval, sumE, List.foldl, List.foldr]
    ring
  simp only [packRunF]
  rw [e]
  rfl

theorem packRunF_chs_length : ∀ (rs : List E) (ms : List (E × E)) (v : E) (s : Fs),
    ms.length = rs.length → (packRunF rs ms v s).1.2.length = rs.length
  | [], [], _, _, _ => rfl
  | r :: rs, (g1, g2) :: ms, v, s, h => by
    rw [packRunF_cons, List.length_cons, packRunF_chs_length rs ms _ _ (by simpa using h)]
    rfl
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by simp at h

/-- **Rounds chained compute `packRunF`**: rounds `k .. k + n`, each from a state satisfying `Inv`
at its index, giving its challenge, its next claim and a state satisfying `Inv` at the next. -/
theorem packRunF_chain (R G1 G2 CH CL : ℕ → E) (Inv : ℕ → KeccakState → Prop) :
    ∀ n k (S : KeccakState), Inv k S →
      (∀ q < n, ∀ S, Inv (k + q) S →
        CH (k + q) = (eqRound ⟨S, []⟩ (G1 (k + q)) (G2 (k + q)) (R (k + q)) (CL (k + q))).1 ∧
        CL (k + q + 1) = (eqRound ⟨S, []⟩ (G1 (k + q)) (G2 (k + q)) (R (k + q)) (CL (k + q))).2.1 ∧
        Inv (k + q + 1)
          (eqRound ⟨S, []⟩ (G1 (k + q)) (G2 (k + q)) (R (k + q)) (CL (k + q))).2.2.state ∧
        (eqRound ⟨S, []⟩ (G1 (k + q)) (G2 (k + q)) (R (k + q)) (CL (k + q))).2.2.pend = []) →
      ∃ S', packRunF ((List.range' k n).map R) ((List.range' k n).map fun q ↦ (G1 q, G2 q)) (CL k)
          ⟨S, []⟩ = ((CL (k + n), (List.range' k n).map CH), ⟨S', []⟩) ∧ Inv (k + n) S'
  | 0, k, S, hS, _ => ⟨S, by simp [packRunF], by simpa using hS⟩
  | n + 1, k, S, hS, h => by
    simp only [List.range'_succ, List.map_cons]
    obtain ⟨hch, hcl, hinv, hpe⟩ := h 0 (by omega) S (by simpa using hS)
    simp only [Nat.add_zero] at hch hcl hinv hpe
    obtain ⟨S', hrun, hS'⟩ := packRunF_chain R G1 G2 CH CL Inv n (k + 1) _ hinv fun q hq S hq' ↦ by
      have := h (q + 1) (by omega) S (by rwa [show k + (q + 1) = k + 1 + q by omega])
      rwa [show k + (q + 1) = k + 1 + q by omega] at this
    refine ⟨S', ?_, by rwa [show k + 1 + n = k + (n + 1) by omega] at hS'⟩
    rw [packRunF_cons, Fs.eq_of_pend hpe, ← hcl, hrun, ← hch, show k + 1 + n = k + (n + 1) by omega]

/-! ## A round -/

/-- The rate values of a squeeze of two words read at `b + 1`, `b + 10` (their cells at `b + 7`,
`b + 9`, `b + 16`, `b + 18`), the padding run's zero `z` past them. -/
def rate2 (b z : ℕ) : List V := rateIns 2 [.n (b + 7), .n (b + 9), .n (b + 16), .n (b + 18)] z

/-- Round `q` reads its coordinate and two coefficients, then `pre` (the first round's loads through
the record's pointer and the padding run), permutes into the run from `c`, takes its challenge at
`c + 14` (`challengeT`), stores it and the next normalized claim. -/
def packRoundT (pp cu pt : V) (q b c : ℕ) (pre : List Stmt) (cap : List V) (z : ℕ) (cl : V) :
    List Stmt :=
  [.atom (.load (.n b) pp q)] ⧺ fsNextT cu (2 * q) (b + 1) ⧺ fsNextT cu (2 * q + 1) (b + 10) ⧺
    pre ⧺ [permA (rate2 b z ++ cap) (vRun c 12)] ⧺ challengeT (.n c) (.n (c + 1)) (c + 12) ⧺
  [.atom (.load (.n (c + 14)) pt q), .atom (.add (.n (c + 15)) (.n b) (.n (c + 14))),
    .atom (.mul (.n (c + 16)) (.n (c + 15)) (.n (b + 1))),
    .atom (.add (.n (c + 17)) cl (.n (c + 16))),
    .atom (.mul (.n (c + 18)) (.n (c + 14)) (.n (c + 14))),
    .atom (.add (.n (c + 19)) (.n b) (.n (c + 18))),
    .atom (.mul (.n (c + 20)) (.n (c + 19)) (.n (b + 10))),
    .atom (.add (.n (c + 21)) (.n (c + 17)) (.n (c + 20)))]

theorem fsNextT_atoms (cu : V) (off b : ℕ) : AllAtoms (fsNextT cu off b) := by
  intro s hs
  simp only [fsNextT, fsPackT, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩

theorem challengeT_atoms (s0 s1 : V) (b : ℕ) : AllAtoms (challengeT s0 s1 b) := by
  intro s hs
  simp only [challengeT, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl <;> exact ⟨_, rfl⟩

theorem challengeT_facts {s0 s1 : V} {b : ℕ}
    (H : ∀ a, Stmt.atom a ∈ challengeT s0 s1 b → a.Holds rd σ) : ChallengeOk σ s0 s1 b :=
  ((holds_challengeT (C := fun _ _ _ ↦ True) s0 s1 b True (fun _ ↦ False)).1
    ((holdsList_atoms (challengeT_atoms s0 s1 b) True _).2 ⟨H, trivial⟩)).1

theorem fsNextT_facts {cu : V} {off b : ℕ} (H : ∀ a, Stmt.atom a ∈ fsNextT cu off b → a.Holds rd σ) :
    LoadHolds rd (σ cu) off (σ (.n b)) ∧ FsPackOk σ (.n b) (b + 1) dsObserve :=
  ((holds_fsNextT (C := fun _ _ _ ↦ True) cu off b True (fun _ ↦ False)).1
    ((holdsList_atoms (fsNextT_atoms cu off b) True _).2 ⟨H, trivial⟩)).1

/-- **A squeeze of two packed words** on the padding run's zero and the capacity of `S`: the challenge
(`challengeT` on the run, at `d + 2`) is the squeeze's, the run is the state after. -/
theorem sq2_run {b z c d : ℕ} {cap : List V} {S : KeccakState}
    (p1 : FsPackOk σ (.n (b + 1)) (b + 1 + 1) dsObserve)
    (p2 : FsPackOk σ (.n (b + 10)) (b + 10 + 1) dsObserve) (hz : σ (.n z) = 0)
    (hc : CapV σ cap S)
    (hk : (Atom.keccak (rate2 b z ++ cap) (vRun c 12) fsFlags).Holds rd σ)
    (hch : ChallengeOk σ (.n c) (.n (c + 1)) d) :
    σ (.n (d + 2)) = ((⟨S, []⟩ : Fs).absorbAll [σ (.n (b + 1)), σ (.n (b + 10))] dsObserve).squeeze.1 ∧
      RunOf σ (vRun c 12) ((⟨S, []⟩ : Fs).absorbAll [σ (.n (b + 1)), σ (.n (b + 10))]
        dsObserve).squeeze.2.state ∧
      ((⟨S, []⟩ : Fs).absorbAll [σ (.n (b + 1)), σ (.n (b + 10))] dsObserve).squeeze.2.pend = [] := by
  have habs : (⟨S, []⟩ : Fs).absorbAll [σ (.n (b + 1)), σ (.n (b + 10))] dsObserve =
      ⟨S, [(σ (.n (b + 1)), dsObserve), (σ (.n (b + 10)), dsObserve)]⟩ := by
    rw [absorbAll_short _ _ _ (by simp)]
    rfl
  have hcl := Tables.rate_limb2 (by simp [rate2, rateIns]) hc.length hk
  have e1 := fsPackT_cells p1 (hcl _ (by simp [rate2, rateIns]))
  have e2 := fsPackT_cells p2 (hcl _ (by simp [rate2, rateIns]))
  simp only [Prod.ext_iff] at e1 e2
  have hr : (rate2 b z).map σ = rateOf [(σ (.n (b + 1)), dsObserve), (σ (.n (b + 10)), dsObserve)] := by
    refine rateIns_words (ps := [(σ (.n (b + 1)), dsObserve), (σ (.n (b + 10)), dsObserve)]) (by simp) hz ?_
    simp [pendCells, ← e1.1, ← e1.2, ← e2.1, ← e2.2]
  have hrun := permV (s := ⟨S, _⟩) hr hc hk
  rw [habs]
  exact ⟨Tables.runOf_challenge hrun hch, hrun, rfl⟩

/-- **A round's facts**: the coordinate and the two words read, the challenge stored at `pt[q]`;
from a state whose capacity `cap` holds, the challenge, the next claim and the run of the state
after are `eqRound`'s. -/
theorem packRound_run {pp cu pt : V} {q b c : ℕ} {pre : List Stmt} {cap : List V} {z : ℕ}
    {cl : V} (H : ∀ a, Stmt.atom a ∈ packRoundT pp cu pt q b c pre cap z cl → a.Holds rd σ) :
    LoadHolds rd (σ pp) q (σ (.n b)) ∧ LoadHolds rd (σ cu) (2 * q) (σ (.n (b + 1))) ∧
      LoadHolds rd (σ cu) (2 * q + 1) (σ (.n (b + 10))) ∧ LoadHolds rd (σ pt) q (σ (.n (c + 14))) ∧
      (σ (.n z) = 0 → ∀ S, CapV σ cap S →
        σ (.n (c + 14)) = (eqRound ⟨S, []⟩ (σ (.n (b + 1))) (σ (.n (b + 10))) (σ (.n b)) (σ cl)).1 ∧
        σ (.n (c + 21)) =
          (eqRound ⟨S, []⟩ (σ (.n (b + 1))) (σ (.n (b + 10))) (σ (.n b)) (σ cl)).2.1 ∧
        RunOf σ (vRun c 12)
          (eqRound ⟨S, []⟩ (σ (.n (b + 1))) (σ (.n (b + 10))) (σ (.n b)) (σ cl)).2.2.state ∧
        (eqRound ⟨S, []⟩ (σ (.n (b + 1))) (σ (.n (b + 10))) (σ (.n b)) (σ cl)).2.2.pend = []) := by
  have m1 : ∀ a, Stmt.atom a ∈ fsNextT cu (2 * q) (b + 1) → a.Holds rd σ := fun a ha ↦
    H a (by simp only [packRoundT, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl
      (Or.inl (Or.inr ha))))))
  have m2 : ∀ a, Stmt.atom a ∈ fsNextT cu (2 * q + 1) (b + 10) → a.Holds rd σ := fun a ha ↦
    H a (by simp only [packRoundT, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl
      (Or.inr ha)))))
  have mc : ∀ a, Stmt.atom a ∈ challengeT (.n c) (.n (c + 1)) (c + 12) → a.Holds rd σ := fun a ha ↦
    H a (by simp only [packRoundT, List.mem_append]; exact Or.inl (Or.inr ha))
  have hk := H (.keccak (rate2 b z ++ cap) (vRun c 12) fsFlags) (by simp [packRoundT, permA])
  have l0 : LoadHolds rd (σ pp) q (σ (.n b)) := H (.load (.n b) pp q) (by simp [packRoundT])
  obtain ⟨l1, p1⟩ := fsNextT_facts m1
  obtain ⟨l2, p2⟩ := fsNextT_facts m2
  have hch := challengeT_facts mc
  have l3 : LoadHolds rd (σ pt) q (σ (.n (c + 14))) := H (.load (.n (c + 14)) pt q) (by simp [packRoundT])
  have e16 : σ (.n (c + 15)) = σ (.n b) + σ (.n (c + 14)) := H (.add (.n (c + 15)) (.n b) (.n (c + 14))) (by simp
      [packRoundT])
  have e17 : σ (.n (c + 16)) = σ (.n (c + 15)) * σ (.n (b + 1)) := H (.mul (.n (c + 16)) (.n (c + 15)) (.n (b + 1)))
      (by simp [packRoundT])
  have e18 : σ (.n (c + 17)) = σ cl + σ (.n (c + 16)) := H (.add (.n (c + 17)) cl (.n (c + 16))) (by simp [packRoundT])
  have e19 : σ (.n (c + 18)) = σ (.n (c + 14)) * σ (.n (c + 14)) := H (.mul (.n (c + 18)) (.n (c + 14)) (.n
      (c + 14))) (by simp [packRoundT])
  have e20 : σ (.n (c + 19)) = σ (.n b) + σ (.n (c + 18)) := H (.add (.n (c + 19)) (.n b) (.n (c + 18))) (by simp
      [packRoundT])
  have e21 : σ (.n (c + 20)) = σ (.n (c + 19)) * σ (.n (b + 10)) := H (.mul (.n (c + 20)) (.n (c + 19)) (.n
      (b + 10))) (by simp [packRoundT])
  have e22 : σ (.n (c + 21)) = σ (.n (c + 17)) + σ (.n (c + 20)) := H (.add (.n (c + 21)) (.n (c + 17)) (.n
      (c + 20))) (by simp [packRoundT])
  refine ⟨l0, l1, l2, l3, fun hz S hc ↦ ?_⟩
  obtain ⟨q1, q2, q3⟩ := sq2_run (by simpa [Nat.add_assoc] using p1)
    (by simpa [Nat.add_assoc] using p2) hz hc hk hch
  replace q1 : σ (.n (c + 14)) = _ := q1
  simp only [eqRound]
  refine ⟨q1, ?_, q2, q3⟩
  rw [e22, e21, e20, e19, e18, e17, e16, ← q1]

/-! ## The eight-round loop -/

/-- Round `q`'s first value. -/
def pkB (q : ℕ) : ℕ := if q = 0 then 17 else 25 + 41 * q

/-- Round `q`'s permutation outputs. -/
def pkC (q : ℕ) : ℕ := 44 + 41 * q

/-- The claim round `q` reads. -/
def pkCl (q : ℕ) : ℕ := if q = 0 then 16 else pkC (q - 1) + 21

/-- The loads through the record's pointer (`14`) and the padding run, round `0`'s. -/
def pkPre (q : ℕ) : List Stmt := if q = 0 then stLoadT (.n 14) 36 ⧺ padRunT 40 else []

/-- The capacity round `q` reads: the loaded words, then the run before's cells `8..11`. -/
def pkCap (q : ℕ) : List V := if q = 0 then vRun 36 4 else vRun (pkC (q - 1) + 8) 4

/-- Round `q` of the eight-round loop: the coordinates at `pp` (value `9`), the cursor (`15`),
the challenges at `pt` (`13`), the zero `41`. -/
def pkRound (q : ℕ) : List Stmt :=
  packRoundT (.n 9) (.n 15) (.n 13) q (pkB q) (pkC q) (pkPre q) (pkCap q) 41 (.n (pkCl q))

/-- The first value of the run that the pack loop hands on, its eighth round's. -/
def pkRunV : ℕ := valf% «keccak_layer» «_loop0» "run"

/-- The first value of the remainder loop's run. -/
def remRunV : ℕ := valf% «keccak_layer» «_loop1» "run"

/-- The loop body's head (parameters `[xs, step_g, rounds, prev_point, point]`):
`rd = rounds·x` (`5`), `pp = prev_point·x⁸` (`9`), `pt = point·x⁸` (`13`), the record read. -/
def pk8Head : List Stmt :=
  [.atom (.mul (.n 5) (.n 2) (.n 0)), .atom (.mul (.n 6) (.n 0) (.n 0)),
    .atom (.mul (.n 7) (.n 6) (.n 6)), .atom (.mul (.n 8) (.n 7) (.n 7)),
    .atom (.mul (.n 9) (.n 3) (.n 8)), .atom (.mul (.n 10) (.n 0) (.n 0)),
    .atom (.mul (.n 11) (.n 10) (.n 10)), .atom (.mul (.n 12) (.n 11) (.n 11)),
    .atom (.mul (.n 13) (.n 4) (.n 12)),
    .atom (.load (.n 14) (.n 5) 0), .atom (.load (.n 15) (.n 5) 11), .atom (.load (.n 16) (.n 5) 22)]

/-- The eight rounds. -/
def pk8Rounds : List Stmt := ((List.range 8).map pkRound).flatten

/-- The next record written (the last run's address), the counter's step. -/
def pk8Tail : List Stmt :=
  [addrT 353 (vRun lit% pkRunV 12), .atom (.load (.n 353) (.n 5) 1),
    .atom (.const (.n 354) (word 65536 0)),
    .atom (.mul (.n 355) (.n 15) (.n 354)), .atom (.load (.n 355) (.n 5) 12),
    .atom (.load (.n 352) (.n 5) 23),
    .atom (.const (.n 356) (word 2 0)), .atom (.mul (.n 357) (.n 0) (.n 356)),
    .atom (.add (.n 358) (.n 357) (.n 1)), .atom (.const (.n 359) (word 2 0)),
    .atom (.mul (.n 360) (.n 0) (.n 359))]

/-- The loop body's atoms. -/
def pack8Pre : List Stmt := pk8Head ⧺ pk8Rounds ⧺ pk8Tail

theorem pack8Pre_atoms : pack8Pre.all isAtom = true := by decide +kernel

/-- The loop body, the self-call named `name`. -/
def pack8T (name : FnId) : List Stmt :=
  pack8Pre ⧺ [.callIf (.n 358) name [.n 360, .n 1, .n 2, .n 3, .n 4], .ret []]

/-- The remainder loop's atoms (parameters `[x1, rem_g, rem_rounds, rem_prev, rem_point]`): one
round on the record `rounds·x` (`5`), its coordinate at `rem_prev·x`. -/
def packRemPre : List Stmt :=
  [.atom (.mul (.n 5) (.n 2) (.n 0)), .atom (.mul (.n 6) (.n 3) (.n 0)),
    .atom (.load (.n 7) (.n 6) 0), .atom (.load (.n 8) (.n 5) 0), .atom (.load (.n 9) (.n 5) 11)] ⧺
    fsNextT (.n 9) 0 10 ⧺ fsNextT (.n 9) 1 19 ⧺ stLoadT (.n 8) 28 ⧺ padRunT 32 ⧺
    [permA (rate2 9 33 ++ vRun 28 4) (vRun lit% remRunV 12)] ⧺ challengeT (.n lit% remRunV) (.n 37) 48 ⧺
    [.atom (.mul (.n 51) (.n 4) (.n 0)), .atom (.load (.n 50) (.n 51) 0),
      .atom (.add (.n 52) (.n 7) (.n 50)), addrT 53 (vRun lit% remRunV 12),
      .atom (.load (.n 53) (.n 5) 1),
      .atom (.const (.n 54) (word 4 0)), .atom (.mul (.n 55) (.n 9) (.n 54)),
      .atom (.load (.n 55) (.n 5) 12), .atom (.load (.n 56) (.n 5) 22),
      .atom (.mul (.n 57) (.n 52) (.n 10)), .atom (.add (.n 58) (.n 56) (.n 57)),
      .atom (.mul (.n 59) (.n 50) (.n 50)), .atom (.add (.n 60) (.n 7) (.n 59)),
      .atom (.mul (.n 61) (.n 60) (.n 19)), .atom (.add (.n 62) (.n 58) (.n 61)),
      .atom (.load (.n 62) (.n 5) 23),
      .atom (.const (.n 63) (word 2 0)), .atom (.mul (.n 64) (.n 0) (.n 63)),
      .atom (.add (.n 65) (.n 64) (.n 1)), .atom (.const (.n 66) (word 2 0)),
      .atom (.mul (.n 67) (.n 0) (.n 66))]

theorem packRemPre_atoms : packRemPre.all isAtom = true := by decide +kernel

/-- The remainder loop's body, the self-call named `name`. -/
def packRemT (name : FnId) : List Stmt :=
  packRemPre ⧺ [.callIf (.n 65) name [.n 67, .n 1, .n 2, .n 3, .n 4], .ret []]

/-- The two helpers' names, by `keccak_layer` specialization: the eight-round loop. -/
def packLoopName : ℕ → FnId
  | 1 => fn_idx% «keccak_layer__L1_loop0»
  | _ => fn_idx% «keccak_layer__L0_loop0»

/-- The remainder loop. -/
def remLoopName : ℕ → FnId
  | 1 => fn_idx% «keccak_layer__L1_loop1»
  | _ => fn_idx% «keccak_layer__L0_loop1»

open LeanVM.Guest.KernelLit in
kernel_rfl pack8_body456 : (fn% «keccak_layer__L1_loop0»).body = pack8T fn_idx% «keccak_layer__L1_loop0»
open LeanVM.Guest.KernelLit in
kernel_rfl pack8_body458 : (fn% «keccak_layer__L0_loop0»).body = pack8T fn_idx% «keccak_layer__L0_loop0»
open LeanVM.Guest.KernelLit in
kernel_rfl packRem_body457 : (fn% «keccak_layer__L1_loop1»).body = packRemT
    fn_idx% «keccak_layer__L1_loop1»
open LeanVM.Guest.KernelLit in
kernel_rfl packRem_body459 : (fn% «keccak_layer__L0_loop1»).body = packRemT
    fn_idx% «keccak_layer__L0_loop1»

theorem find_pack8_L1 : coreProgram.find? fn_idx% «keccak_layer__L1_loop0» = some
    fn% «keccak_layer__L1_loop0» :=
  find% «keccak_layer__L1_loop0»
theorem find_packRem_L1 : coreProgram.find? fn_idx% «keccak_layer__L1_loop1» = some
    fn% «keccak_layer__L1_loop1» :=
  find% «keccak_layer__L1_loop1»
theorem find_pack8_L0 : coreProgram.find? fn_idx% «keccak_layer__L0_loop0» = some
    fn% «keccak_layer__L0_loop0» :=
  find% «keccak_layer__L0_loop0»
theorem find_packRem_L0 : coreProgram.find? fn_idx% «keccak_layer__L0_loop1» = some
    fn% «keccak_layer__L0_loop1» :=
  find% «keccak_layer__L0_loop1»

/-- The loops' parameters: `[x, bound, rounds, prev_point, point]`. -/
def loopParams : List V := [.n 0, .n 1, .n 2, .n 3, .n 4]

theorem find_pack8 {first : ℕ} (hf : first < 2) :
    ∃ fn, coreProgram.find? (packLoopName first) = some fn ∧ fn.body = pack8T (packLoopName first) ∧
      fn.params = loopParams := by
  interval_cases first
  · exact ⟨_, find_pack8_L0, pack8_body458, rfl⟩
  · exact ⟨_, find_pack8_L1, pack8_body456, rfl⟩

theorem find_packRem {first : ℕ} (hf : first < 2) :
    ∃ fn, coreProgram.find? (remLoopName first) = some fn ∧ fn.body = packRemT (remLoopName first) ∧
      fn.params = loopParams := by
  interval_cases first
  · exact ⟨_, find_packRem_L0, packRem_body459, rfl⟩
  · exact ⟨_, find_packRem_L1, packRem_body457, rfl⟩

/-! ## The steps -/

/-- An iteration of a loop of `n` rounds on the record `recx`: the record holds a pointer, a cursor
and a normalized claim, the `n` coordinates are at `ppx` and the `2n` words at the cursor; the next
record holds the cursor `2n` words on; from a state the pointer names, `packRunF`'s challenges are
stored at `ptx`, and the next record holds the address of a run of its state and its claim. -/
def PackStep (rd : Reader) (n : ℕ) (recx ppx ptx : E) : Prop :=
  ∃ (t cur claim : E) (rs : List E) (ms : List (E × E)), RoundRec rd recx 0 t cur claim ∧
    rs.length = n ∧ ms.length = n ∧ ReadsAt rd ppx rs ∧
    ReadsAt rd cur (ms.flatMap fun m ↦ [m.1, m.2]) ∧
    LoadHolds rd recx (1 + krCap) (cur * gen ^ (2 * n)) ∧ ∀ S, PtrOf rd t S → ∃ S', (packRunF rs ms claim ⟨S, []⟩).2 = ⟨S', []⟩ ∧
      ReadsAt rd ptx (packRunF rs ms claim ⟨S, []⟩).1.2 ∧ ∃ t', StateAt rd t' S' ∧
      RoundRec rd recx 1 t' (cur * gen ^ (2 * n)) (packRunF rs ms claim ⟨S, []⟩).1.1

/-- An iteration of the eight-round loop at `x`. -/
abbrev Pack8Step (rd : Reader) (rec pp pt x : E) : Prop :=
  PackStep rd 8 (rec * x) (pp * x ^ 8) (pt * x ^ 8)

/-- An iteration of the remainder loop at `x`: one round, on the coordinate at `prev_point·x`, its
challenge at `point·x`. -/
abbrev PackRemStep (rd : Reader) (rec pp pt x : E) : Prop :=
  PackStep rd 1 (rec * x) (pp * x) (pt * x)

theorem word_16 : word 16 0 = gen ^ 4 := word_two_pow (a := 4) (by decide)

/-- Pairs read in order from `p`. -/
theorem readsAt_pairs {p : E} : ∀ (ms : List (E × E)) (o : ℕ),
    (∀ q < ms.length, LoadHolds rd p (o + 2 * q) (ms.getD q (0, 0)).1 ∧
      LoadHolds rd p (o + 2 * q + 1) (ms.getD q (0, 0)).2) →
    ReadsAt rd (p * gen ^ o) (ms.flatMap fun m ↦ [m.1, m.2])
  | [], _, _ => readsAt_nil _ _
  | (g1, g2) :: ms, o, h => by
    have ih := readsAt_pairs ms (o + 2) fun q hq ↦ by
      have := h (q + 1) (by simp; omega)
      simp only [List.getD_cons_succ] at this
      rw [show o + 2 + 2 * q = o + 2 * (q + 1) by ring]
      exact this
    have h0 := h 0 (by simp)
    simp only [List.getD_cons_zero, Nat.mul_zero, Nat.add_zero] at h0
    rw [List.flatMap_cons, show [(g1, g2).1, (g1, g2).2] = [g1, g2] from rfl, List.cons_append,
      List.cons_append, List.nil_append]
    intro k hk
    rcases k with _ | _ | k
    · simpa [loadHolds_mul_gen_pow] using h0.1
    · simpa [loadHolds_mul_gen_pow] using h0.2
    · have := ih k (by simpa using hk)
      rw [loadHolds_mul_gen_pow] at this ⊢
      simpa [show o + 2 + k = o + (k + 2) by ring] using this

theorem gen_pow_eight_of (x a b c : E) (ha : a = x * x) (hb : b = a * a) (hc : c = b * b) :
    c = x ^ 8 := by
  subst ha hb hc; ring

/-! ## The eight-round step -/

theorem pk8_mem_round {q : ℕ} (hq : q < 8) {a : Atom} (ha : Stmt.atom a ∈ pkRound q) :
    Stmt.atom a ∈ pack8Pre :=
  List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatten.2 ⟨pkRound q, List.mem_map.2 ⟨q, List.mem_range.2 hq, rfl⟩, ha⟩))

theorem pkCl_succ (q : ℕ) : pkCl (q + 1) = pkC q + 21 := by simp [pkCl]

/-- **The eight-round loop's step**: at depth `d + 1` and `x`, an iteration's meaning, and the
call at `x·g` one level shallower unless `x·g = step_g`. -/
theorem pack8_step {name : FnId} {fn : Fn} (hf : coreProgram.find? name = some fn)
    (hb : fn.body = pack8T name) (hp : fn.params = loopParams) (d : ℕ)
    (x hg rec pp pt : E) (h : coreProgram.relN rd (d + 1) name [x, hg, rec, pp, pt] []) :
    Pack8Step rd rec pp pt x ∧
      (x * gen + hg ≠ 0 → coreProgram.relN rd d name [x * gen, hg, rec, pp, pt] []) := by
  obtain ⟨fn', hf', σ, hpar, hbody⟩ := h
  rw [hf] at hf'
  cases hf'
  rw [hp] at hpar
  simp only [loopParams, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hpar
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hpar
  rw [hb, pack8T, holdsList_append] at hbody
  obtain ⟨H, hc⟩ := (holdsList_atoms (allAtoms_of_all pack8Pre_atoms) _ _).1 hbody
  simp only [Stmt.HoldsList, Stmt.Holds] at hc
  obtain ⟨-, hcall, -⟩ := hc
  have HH : ∀ a, Stmt.atom a ∈ pk8Head → a.Holds rd σ := fun a ha ↦
    H a (List.mem_append_left _ (List.mem_append_left _ ha))
  have HT : ∀ a, Stmt.atom a ∈ pk8Tail → a.Holds rd σ := fun a ha ↦
    H a (List.mem_append_right _ ha)
  have HR : ∀ q < 8, ∀ a, Stmt.atom a ∈ pkRound q → a.Holds rd σ := fun q hq a ha ↦
    H a (pk8_mem_round hq ha)
  simp only [pk8Head, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, Atom.Holds,
    Stmt.atom.injEq, forall_eq] at HH
  have ⟨e5, e6, e7, e8, e9, e10, e11, e12, e13, L14, L15, L16⟩ := HH
  have hA := HT (.frameAddr (.n 353) (vRun lit% pkRunV 12)) (by simp [pk8Tail, addrT])
  have S353 : LoadHolds rd (σ (.n 5)) 1 (σ (.n 353)) := HT (.load (.n 353) (.n 5) 1) (by simp [pk8Tail])
  have e354 : σ (.n 354) = word 65536 0 := HT (.const (.n 354) (word 65536 0)) (by simp [pk8Tail])
  have e355 : σ (.n 355) = σ (.n 15) * σ (.n 354) := HT (.mul (.n 355) (.n 15) (.n 354)) (by simp [pk8Tail])
  have S355 : LoadHolds rd (σ (.n 5)) 12 (σ (.n 355)) := HT (.load (.n 355) (.n 5) 12) (by simp [pk8Tail])
  have S352 : LoadHolds rd (σ (.n 5)) 23 (σ (.n 352)) := HT (.load (.n 352) (.n 5) 23) (by simp [pk8Tail])
  have e356 : σ (.n 356) = word 2 0 := HT (.const (.n 356) (word 2 0)) (by simp [pk8Tail])
  have e357 : σ (.n 357) = σ (.n 0) * σ (.n 356) := HT (.mul (.n 357) (.n 0) (.n 356)) (by simp [pk8Tail])
  have e358 : σ (.n 358) = σ (.n 357) + σ (.n 1) := HT (.add (.n 358) (.n 357) (.n 1)) (by simp [pk8Tail])
  have e359 : σ (.n 359) = word 2 0 := HT (.const (.n 359) (word 2 0)) (by simp [pk8Tail])
  have e360 : σ (.n 360) = σ (.n 0) * σ (.n 359) := HT (.mul (.n 360) (.n 0) (.n 359)) (by simp [pk8Tail])
  have hz : σ (.n 41) = 0 :=
    HR 0 (by omega) (.const (.n 41) 0) (by simp [pkRound, packRoundT, pkPre, padRunT])
  have hst : StLoadOk rd σ (.n 14) 36 := fun j hj ↦ by
    exact HR 0 (by omega) (.load (.n (36 + j)) (.n 14) (8 + j))
      (by interval_cases j <;> simp [pkRound, packRoundT, pkPre, stLoadT])
  have F := fun q (hq : q < 8) ↦ packRound_run (HR q hq)
  have hx8 : σ (.n 8) = σ (.n 0) ^ 8 := gen_pow_eight_of _ _ _ _ e6 e7 e8
  have hx12 : σ (.n 12) = σ (.n 0) ^ 8 := gen_pow_eight_of _ _ _ _ e10 e11 e12
  let R : ℕ → E := fun q ↦ σ (.n (pkB q))
  let G1 : ℕ → E := fun q ↦ σ (.n (pkB q + 1))
  let G2 : ℕ → E := fun q ↦ σ (.n (pkB q + 10))
  let CH : ℕ → E := fun q ↦ σ (.n (pkC q + 14))
  let CL : ℕ → E := fun q ↦ σ (.n (pkCl q))
  let Inv : ℕ → KeccakState → Prop := fun q S ↦
    if q = 0 then CapV σ (vRun 36 4) S else RunOf σ (vRun (pkC (q - 1)) 12) S
  refine ⟨⟨σ (.n 14), σ (.n 15), CL 0, (List.range' 0 8).map R,
    (List.range' 0 8).map fun q ↦ (G1 q, G2 q), ?_, by simp, by simp, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [← e5]
    exact ⟨L14, L15, L16⟩
  · intro k hk
    simp only [List.length_map, List.length_range'] at hk
    have := (F k hk).1
    rw [e9, hx8] at this
    simpa [R] using this
  · have := readsAt_pairs (rd := rd) (p := σ (.n 15)) ((List.range' 0 8).map fun q ↦ (G1 q, G2 q)) 0
      fun q hq ↦ by
        simp only [List.length_map, List.length_range'] at hq
        have h1 := (F q hq).2.1
        have h2 := (F q hq).2.2.1
        simp only [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range' hq, Option.map_some, Option.getD_some, G1, G2]
        exact ⟨by simpa using h1, by simpa using h2⟩
    simpa using this
  · rw [← e5]
    rw [e355, e354, show (65536 : ℕ) = 2 ^ 16 from rfl, word_two_pow (by decide)] at S355
    simpa [krCap] using S355
  · intro S hS
    have h0 : Inv 0 S := by simpa [Inv] using capV_of_load hst hS
    obtain ⟨S', hrun, hS'⟩ := packRunF_chain R G1 G2 CH CL Inv 8 0 S h0 fun q hq S hI ↦ by
      simp only [Nat.zero_add] at hI ⊢
      have hcap : CapV σ (pkCap q) S := by
        rcases Nat.eq_zero_or_pos q with rfl | hq0
        · simpa [Inv, pkCap] using hI
        · have : RunOf σ (vRun (pkC (q - 1)) 12) S := by simpa [Inv, show q ≠ 0 by omega] using hI
          simpa [pkCap, show q ≠ 0 by omega] using (runOf_vRun this).2.2
      obtain ⟨c1, c2, c3, c4⟩ := (F q hq).2.2.2.2 hz S hcap
      refine ⟨c1, ?_, by simpa [Inv] using c3, c4⟩
      simpa [CL, pkCl_succ] using c2
    rw [hrun]
    simp only
    refine ⟨S', rfl, ?_, σ (.n 353), ?_, ?_⟩
    · intro k hk
      simp only [List.length_map, List.length_range'] at hk
      have := (F k hk).2.2.2.1
      rw [e13, hx12] at this
      simpa [CH] using this
    · have hr : RunOf σ (vRun lit% pkRunV 12) S' := by simpa [Inv, pkC] using hS'
      exact addrT_stateAt (by simp) hA hr
    · rw [← e5]
      refine ⟨S353, ?_, by simpa [CL, pkCl, pkC, krCap] using S352⟩
      rw [e355, e354, show (65536 : ℕ) = 2 ^ 16 from rfl, word_two_pow (by decide)] at S355
      simpa [krCap] using S355
  · intro hne
    have e : σ (.n 358) = σ (.n 0) * gen + σ (.n 1) := by rw [e358, e357, e356, word_gen]
    have e' : σ (.n 360) = σ (.n 0) * gen := by rw [e360, e359, word_gen]
    have := hcall (by rw [e]; exact hne)
    simpa [e'] using this

/-- **The remainder loop's step**: at depth `d + 1` and `x`, an iteration's meaning, and the call
at `x·g` one level shallower unless `x·g = rem_g`. -/
theorem packRem_step {name : FnId} {fn : Fn} (hf : coreProgram.find? name = some fn)
    (hb : fn.body = packRemT name) (hp : fn.params = loopParams) (d : ℕ)
    (x hg rec pp pt : E) (h : coreProgram.relN rd (d + 1) name [x, hg, rec, pp, pt] []) :
    PackRemStep rd rec pp pt x ∧
      (x * gen + hg ≠ 0 → coreProgram.relN rd d name [x * gen, hg, rec, pp, pt] []) := by
  obtain ⟨fn', hf', σ, hpar, hbody⟩ := h
  rw [hf] at hf'
  cases hf'
  rw [hp] at hpar
  simp only [loopParams, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hpar
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hpar
  rw [hb, packRemT, holdsList_append] at hbody
  obtain ⟨H, hc⟩ := (holdsList_atoms (allAtoms_of_all packRemPre_atoms) _ _).1 hbody
  simp only [Stmt.HoldsList, Stmt.Holds] at hc
  obtain ⟨-, hcall, -⟩ := hc
  have e5 : σ (.n 5) = σ (.n 2) * σ (.n 0) := H (.mul (.n 5) (.n 2) (.n 0)) (by simp [packRemPre])
  have e6 : σ (.n 6) = σ (.n 3) * σ (.n 0) := H (.mul (.n 6) (.n 3) (.n 0)) (by simp [packRemPre])
  have L7 : LoadHolds rd (σ (.n 6)) 0 (σ (.n 7)) := H (.load (.n 7) (.n 6) 0) (by simp [packRemPre])
  have L8 : LoadHolds rd (σ (.n 5)) 0 (σ (.n 8)) := H (.load (.n 8) (.n 5) 0) (by simp [packRemPre])
  have L9 : LoadHolds rd (σ (.n 5)) 11 (σ (.n 9)) := H (.load (.n 9) (.n 5) 11) (by simp [packRemPre])
  have n1 := fsNextT_facts (cu := .n 9) (off := 0) (b := 10) fun a ha ↦
    H a (by simp only [packRemPre, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
      (Or.inl (Or.inr ha)))))))
  have n2 := fsNextT_facts (cu := .n 9) (off := 1) (b := 19) fun a ha ↦
    H a (by simp only [packRemPre, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
      (Or.inr ha))))))
  have hch := challengeT_facts (s0 := .n lit% remRunV) (s1 := .n 37) (b := 48) fun a ha ↦
    H a (by simp only [packRemPre, List.mem_append]; exact Or.inl (Or.inr ha))
  have hst : StLoadOk rd σ (.n 8) 28 := fun j hj ↦ by
    exact H (.load (.n (28 + j)) (.n 8) (8 + j)) (by interval_cases j <;> simp [packRemPre, stLoadT])
  have hz : σ (.n 33) = 0 := H (.const (.n 33) 0) (by simp [packRemPre, padRunT])
  have hk := H (.keccak (rate2 9 33 ++ vRun 28 4) (vRun lit% remRunV 12) fsFlags)
    (by simp [packRemPre, permA])
  have e51 : σ (.n 51) = σ (.n 4) * σ (.n 0) := H (.mul (.n 51) (.n 4) (.n 0)) (by simp [packRemPre])
  have L50 : LoadHolds rd (σ (.n 51)) 0 (σ (.n 50)) := H (.load (.n 50) (.n 51) 0) (by simp [packRemPre])
  have e52 : σ (.n 52) = σ (.n 7) + σ (.n 50) := H (.add (.n 52) (.n 7) (.n 50)) (by simp [packRemPre])
  have hA := H (.frameAddr (.n 53) (vRun lit% remRunV 12)) (by simp [packRemPre, addrT])
  have L53 : LoadHolds rd (σ (.n 5)) 1 (σ (.n 53)) := H (.load (.n 53) (.n 5) 1) (by simp [packRemPre])
  have e54 : σ (.n 54) = word 4 0 := H (.const (.n 54) (word 4 0)) (by simp [packRemPre])
  have e55 : σ (.n 55) = σ (.n 9) * σ (.n 54) := H (.mul (.n 55) (.n 9) (.n 54)) (by simp [packRemPre])
  have L55 : LoadHolds rd (σ (.n 5)) 12 (σ (.n 55)) := H (.load (.n 55) (.n 5) 12) (by simp [packRemPre])
  have L56 : LoadHolds rd (σ (.n 5)) 22 (σ (.n 56)) := H (.load (.n 56) (.n 5) 22) (by simp [packRemPre])
  have e57 : σ (.n 57) = σ (.n 52) * σ (.n 10) := H (.mul (.n 57) (.n 52) (.n 10)) (by simp [packRemPre])
  have e58 : σ (.n 58) = σ (.n 56) + σ (.n 57) := H (.add (.n 58) (.n 56) (.n 57)) (by simp [packRemPre])
  have e59 : σ (.n 59) = σ (.n 50) * σ (.n 50) := H (.mul (.n 59) (.n 50) (.n 50)) (by simp [packRemPre])
  have e60 : σ (.n 60) = σ (.n 7) + σ (.n 59) := H (.add (.n 60) (.n 7) (.n 59)) (by simp [packRemPre])
  have e61 : σ (.n 61) = σ (.n 60) * σ (.n 19) := H (.mul (.n 61) (.n 60) (.n 19)) (by simp [packRemPre])
  have e62 : σ (.n 62) = σ (.n 58) + σ (.n 61) := H (.add (.n 62) (.n 58) (.n 61)) (by simp [packRemPre])
  have L62 : LoadHolds rd (σ (.n 5)) 23 (σ (.n 62)) := H (.load (.n 62) (.n 5) 23) (by simp [packRemPre])
  have e63 : σ (.n 63) = word 2 0 := H (.const (.n 63) (word 2 0)) (by simp [packRemPre])
  have e64 : σ (.n 64) = σ (.n 0) * σ (.n 63) := H (.mul (.n 64) (.n 0) (.n 63)) (by simp [packRemPre])
  have e65 : σ (.n 65) = σ (.n 64) + σ (.n 1) := H (.add (.n 65) (.n 64) (.n 1)) (by simp [packRemPre])
  have e66 : σ (.n 66) = word 2 0 := H (.const (.n 66) (word 2 0)) (by simp [packRemPre])
  have e67 : σ (.n 67) = σ (.n 0) * σ (.n 66) := H (.mul (.n 67) (.n 0) (.n 66)) (by simp [packRemPre])
  refine ⟨⟨σ (.n 8), σ (.n 9), σ (.n 56), [σ (.n 7)], [(σ (.n 10), σ (.n 19))], ?_, rfl, rfl,
    ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [← e5]
    exact ⟨L8, L9, L56⟩
  · intro k hk
    simp only [List.length_cons, List.length_nil] at hk
    interval_cases k
    rw [← e6]; exact L7
  · intro k hk
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_cons,
      List.length_nil] at hk
    interval_cases k
    · exact n1.1
    · exact n2.1
  · rw [← e5]
    rw [e55, e54, show (4 : ℕ) = 2 ^ 2 from rfl, word_two_pow (by decide)] at L55
    simpa [krCap] using L55
  · intro S hS
    obtain ⟨q1, q2, q3⟩ := sq2_run (b := 9) (by simpa using n1.2) (by simpa using n2.2) hz
      (capV_of_load hst hS) hk hch
    replace q1 : σ (.n 50) = _ := q1
    have hrun : packRunF [σ (.n 7)] [(σ (.n 10), σ (.n 19))] (σ (.n 56)) ⟨S, []⟩ =
        ((σ (.n 62), [σ (.n 50)]),
          ((⟨S, []⟩ : Fs).absorbAll [σ (.n 10), σ (.n 19)] dsObserve).squeeze.2) := by
      rw [packRunF_cons]
      simp only [eqRound, packRunF, ← q1]
      rw [e62, e61, e60, e59, e58, e57, e52]
    rw [hrun]
    refine ⟨_, Fs.eq_of_pend q3, ?_, σ (.n 53), addrT_stateAt (by simp) hA q2, ?_⟩
    · intro k hk
      simp only [List.length_cons, List.length_nil] at hk
      interval_cases k
      rw [← e51]; exact L50
    · rw [← e5]
      refine ⟨L53, ?_, L62⟩
      rw [e55, e54, show (4 : ℕ) = 2 ^ 2 from rfl, word_two_pow (by decide)] at L55
      simpa [krCap] using L55
  · intro hne
    have e : σ (.n 65) = σ (.n 0) * gen + σ (.n 1) := by rw [e65, e64, e63, word_gen]
    have e' : σ (.n 67) = σ (.n 0) * gen := by rw [e67, e66, word_gen]
    have := hcall (by rw [e]; exact hne)
    simpa [e'] using this

end
end LeanVM.Guest.B1.VerifySub
