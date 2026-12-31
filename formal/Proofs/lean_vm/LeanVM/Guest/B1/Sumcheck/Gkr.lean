/-
  LeanVM.Guest.B1.Sumcheck.Gkr

  The radix-four GKR layer's loop (`gkr_layer`'s `__loop0`): eight equality-mode sumcheck rounds
  between round records an iteration, soundly.
-/

module

public import LeanVM.Guest.B1.Gkr.Rounds
public import LeanVM.Guest.B1.Fs.Steps
public import LeanVM.Guest.CoreData
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Core.Value.Tower
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Tables.Basic
import LeanVM.Core.Vc
import LeanVM.Guest.ValRef
import LeanVM.KernelRfl
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# The layer loop

`gkr_layer__L{p}_L{o}`'s loop (`LeanVM/Guest/Program/`, `gkr_layer`'s `for y in mul_range(1,
x_m)`), at `(y, x_m, head, qrow, nqrow)`, reads the record `head·y^3` (`ROUND_SLOTS = 3`: a
pointer to the sponge's state, the cursor, the claim), runs eight rounds (`gkr_round`, inlined:
four words at the cursor absorbed, the permutation and its challenge, the first from the five words
loaded through the pointer, the eq factor `qrow·y^8[q]`, the challenge stored at `nqrow·y^8[q]`, the
claim folded), stores a pointer to the last state, the cursor `32` words on and the claim in the
next record, and runs on at `y·g` below `x_m`.

`vc` computes an iteration's condition, its call of the next under any call relation, which the
kernel compares with `GlIterV` (`kernel_rfl`, `glLoop_sem`);
`GkLoopV` is a run of rounds from a source (`PermFrom`), which `gkLoopV_some_iff` reads as
`gkrRun` from a state and `GkLoopV.sound` through a pointer naming one; so an iteration is
`GkRoundsOut 8 1` (`glIter_sound`), and the loop from `g^k` to `x_m = g^m` the iterations
`k ≤ j < m` (`glLoop_sound`).
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Core.Value.Keccak (cellsOfState)

@[expose] public section

/-- `gkr_layer__L{p}_L{o}`'s loop. -/
def glLoopName : ℕ → ℕ → FnId
  | 0, 0 => fn_idx% «gkr_layer__L0_L0_loop0»
  | 1, 0 => fn_idx% «gkr_layer__L1_L0_loop0»
  | 2, 0 => fn_idx% «gkr_layer__L2_L0_loop0»
  | 3, 0 => fn_idx% «gkr_layer__L3_L0_loop0»
  | 0, _ => fn_idx% «gkr_layer__L0_L1_loop0»
  | 1, _ => fn_idx% «gkr_layer__L1_L1_loop0»
  | 2, _ => fn_idx% «gkr_layer__L2_L1_loop0»
  | _, _ => fn_idx% «gkr_layer__L3_L1_loop0»

/-- The claim after an equality-mode round, the guest's Horner form: the eq factor `f`, the
coefficients `a, b, c, e`, the challenge `r`. -/
def gkFold (claim f a b c e r : E) : E :=
  claim + f * (a + b + c + e) + r * (a + r * (b + r * (c + r * e)))

/-- A state's challenge as `vc` computes it (`challenge_from_state`): its cell `0` plus `y²` times
its cell `1` (`Keccak.challengeOf_cells`). -/
abbrev chCells (S : KeccakState) : E := cellsOfState S false 0 + y * y * cellsOfState S false 1

/-- `n` rounds from round `q` on the claim `claim` and the source `st`, as `vc` computes them:
each round's four words at `cur[4q ..]`, each with its hinted top limb (`fs_pack`), its permutation
(`PermFrom`, the first from the five words loaded through `t`), its eq factor at `pt[q]`, its
challenge at `npt[noff + q]`, the claim folded; then `post` of the final claim and state. -/
def GkLoopV (rd : Reader) (t cur pt npt : E) (noff : ℕ) (post : E → KeccakState → Prop) :
    ℕ → ℕ → E → Option KeccakState → Prop
  | _, 0, claim, some S => post claim S
  | _, 0, _, none => False
  | q, n + 1, claim, st =>
    ∃ a, LoadHolds rd cur (4 * q) a ∧ ∃ la, IsInK la ∧ IsInK la ∧
    ∃ b, LoadHolds rd cur (4 * q + 1) b ∧ ∃ lb, IsInK lb ∧ IsInK lb ∧
    ∃ c, LoadHolds rd cur (4 * q + 2) c ∧ ∃ lc, IsInK lc ∧ IsInK lc ∧
    ∃ e, LoadHolds rd cur (4 * q + 3) e ∧ ∃ le, IsInK le ∧ IsInK le ∧
      PermFrom rd t (scalarRate [a, b, c, e] [la, lb, lc, le] dsObserve ++ List.replicate 0 0) st
        fun S ↦ ∃ f, LoadHolds rd pt q f ∧ LoadHolds rd npt (noff + q) (chCells S) ∧
          GkLoopV rd t cur pt npt noff post (q + 1) n (gkFold claim f a b c e (chCells S)) (some S)

/-- **Four words read and packed, then their permutation**, as `vc` writes it (`fs_next` four
times, each word's top limb hinted): the hints are the words' top limbs and the permutation is
`tagRate`'s. -/
theorem packedFour_iff {rd : Reader} {fs0 : E} {st : Option KeccakState} {t : ℕ}
    {A B C D : E → Prop} {k : E → E → E → E → KeccakState → Prop} :
    (∃ a, A a ∧ ∃ la, IsInK la ∧ IsInK la ∧ ∃ b, B b ∧ ∃ lb, IsInK lb ∧ IsInK lb ∧
      ∃ c, C c ∧ ∃ lc, IsInK lc ∧ IsInK lc ∧ ∃ e, D e ∧ ∃ le, IsInK le ∧ IsInK le ∧
      PermFrom rd fs0 (scalarRate [a, b, c, e] [la, lb, lc, le] t ++ List.replicate 0 0) st
        (k a b c e)) ↔
      ∃ a, A a ∧ ∃ b, B b ∧ ∃ c, C c ∧ ∃ e, D e ∧
        PermFrom rd fs0 (tagRate [(a, t), (b, t), (c, t), (e, t)]) st (k a b c e) := by
  constructor
  · rintro ⟨a, ha, la, hla, -, b, hb, lb, hlb, -, c, hc, lc, hlc, -, e, he, le, hle, -, h⟩
    exact ⟨a, ha, b, hb, c, hc, e, he, ((permFrom_scalarRate (xs := [a, b, c, e])
      (ls := [la, lb, lc, le]) rfl (by simp [hla, hlb, hlc, hle]) st (k a b c e)).mp h).2⟩
  · rintro ⟨a, ha, b, hb, c, hc, e, he, h⟩
    exact ⟨a, ha, _, ofK_isInK _, ofK_isInK _, b, hb, _, ofK_isInK _, ofK_isInK _,
      c, hc, _, ofK_isInK _, ofK_isInK _, e, he, _, ofK_isInK _, ofK_isInK _,
      (permFrom_scalarRate (xs := [a, b, c, e]) (ls := topsOf [a, b, c, e]) rfl
        (by simp [topsOf, ofK_isInK]) st (k a b c e)).mpr ⟨rfl, h⟩⟩

/-- `packedFour_iff` with a fact `P` of the four words between their hints and their
permutation (a layer's product check). -/
theorem packedFourP_iff {rd : Reader} {fs0 : E} {st : Option KeccakState} {t : ℕ}
    {A B C D : E → Prop} {P : E → E → E → E → Prop} {k : E → E → E → E → KeccakState → Prop} :
    (∃ a, A a ∧ ∃ la, IsInK la ∧ IsInK la ∧ ∃ b, B b ∧ ∃ lb, IsInK lb ∧ IsInK lb ∧
      ∃ c, C c ∧ ∃ lc, IsInK lc ∧ IsInK lc ∧ ∃ e, D e ∧ ∃ le, IsInK le ∧ IsInK le ∧ P a b c e ∧
      PermFrom rd fs0 (scalarRate [a, b, c, e] [la, lb, lc, le] t ++ List.replicate 0 0) st
        (k a b c e)) ↔
      ∃ a, A a ∧ ∃ b, B b ∧ ∃ c, C c ∧ ∃ e, D e ∧ P a b c e ∧
        PermFrom rd fs0 (tagRate [(a, t), (b, t), (c, t), (e, t)]) st (k a b c e) := by
  constructor
  · rintro ⟨a, ha, la, hla, -, b, hb, lb, hlb, -, c, hc, lc, hlc, -, e, he, le, hle, -, hP, h⟩
    exact ⟨a, ha, b, hb, c, hc, e, he, hP, ((permFrom_scalarRate (xs := [a, b, c, e])
      (ls := [la, lb, lc, le]) rfl (by simp [hla, hlb, hlc, hle]) st (k a b c e)).mp h).2⟩
  · rintro ⟨a, ha, b, hb, c, hc, e, he, hP, h⟩
    exact ⟨a, ha, _, ofK_isInK _, ofK_isInK _, b, hb, _, ofK_isInK _, ofK_isInK _,
      c, hc, _, ofK_isInK _, ofK_isInK _, e, he, _, ofK_isInK _, ofK_isInK _, hP,
      (permFrom_scalarRate (xs := [a, b, c, e]) (ls := topsOf [a, b, c, e]) rfl
        (by simp [topsOf, ofK_isInK]) st (k a b c e)).mpr ⟨rfl, h⟩⟩

/-- An iteration of the loop `nm`, its call of the next under `C`, as `vc` computes it. -/
def GlIterV (C : CallRel) (rd : Reader) (nm : FnId) (y xm head qrow nqrow : E) : Prop :=
  ∃ t, LoadHolds rd (head * (y * y * y)) 0 t ∧
    ∃ cur, LoadHolds rd (head * (y * y * y)) 1 cur ∧
      ∃ claim, LoadHolds rd (head * (y * y * y)) 2 claim ∧
        GkLoopV rd t cur (qrow * (y * y * (y * y) * (y * y * (y * y))))
          (nqrow * (y * y * (y * y) * (y * y * (y * y)))) 0
          (fun claim' S' ↦ RetRun rd S' fun t' ↦ LoadHolds rd (head * (y * y * y)) 3 t' ∧
            LoadHolds rd (head * (y * y * y)) 4 (cur * word 4294967296 0) ∧
            LoadHolds rd (head * (y * y * y)) 5 claim' ∧ IsInK (y * gen + xm) ∧
            (y * gen + xm ≠ 0 → C nm [y * gen, xm, head, qrow, nqrow] []) ∧
            True) 0 8 claim none

private theorem glLoop_sem00 (C : CallRel) (rd : Reader) (y xm head qrow nqrow : E) :
    (fn% «gkr_layer__L0_L0_loop0»).Sem C rd [y, xm, head, qrow, nqrow] [] ↔
      GlIterV C rd fn_idx% «gkr_layer__L0_L0_loop0» y xm head qrow nqrow := by
  vc [word_gen, word_zero, word_one, word_y_sq]
  kernel_rfl

/-- `coreProgram` finds `gkr_layer__L0_L0_loop0`. -/
theorem glLoop_find00 : coreProgram.find? fn_idx% «gkr_layer__L0_L0_loop0» = some (fn% «gkr_layer__L0_L0_loop0») :=
  coreProgram_find?_nth (j := idx% «gkr_layer__L0_L0_loop0») (by kernel_rfl) (by kernel_rfl)

private theorem glLoop_sem10 (C : CallRel) (rd : Reader) (y xm head qrow nqrow : E) :
    (fn% «gkr_layer__L1_L0_loop0»).Sem C rd [y, xm, head, qrow, nqrow] [] ↔
      GlIterV C rd fn_idx% «gkr_layer__L1_L0_loop0» y xm head qrow nqrow := by
  vc [word_gen, word_zero, word_one, word_y_sq]
  kernel_rfl

/-- `coreProgram` finds `gkr_layer__L1_L0_loop0`. -/
theorem glLoop_find10 : coreProgram.find? fn_idx% «gkr_layer__L1_L0_loop0» = some (fn% «gkr_layer__L1_L0_loop0») :=
  coreProgram_find?_nth (j := idx% «gkr_layer__L1_L0_loop0») (by kernel_rfl) (by kernel_rfl)

private theorem glLoop_sem20 (C : CallRel) (rd : Reader) (y xm head qrow nqrow : E) :
    (fn% «gkr_layer__L2_L0_loop0»).Sem C rd [y, xm, head, qrow, nqrow] [] ↔
      GlIterV C rd fn_idx% «gkr_layer__L2_L0_loop0» y xm head qrow nqrow := by
  vc [word_gen, word_zero, word_one, word_y_sq]
  kernel_rfl

/-- `coreProgram` finds `gkr_layer__L2_L0_loop0`. -/
theorem glLoop_find20 : coreProgram.find? fn_idx% «gkr_layer__L2_L0_loop0» = some (fn% «gkr_layer__L2_L0_loop0») :=
  coreProgram_find?_nth (j := idx% «gkr_layer__L2_L0_loop0») (by kernel_rfl) (by kernel_rfl)

private theorem glLoop_sem30 (C : CallRel) (rd : Reader) (y xm head qrow nqrow : E) :
    (fn% «gkr_layer__L3_L0_loop0»).Sem C rd [y, xm, head, qrow, nqrow] [] ↔
      GlIterV C rd fn_idx% «gkr_layer__L3_L0_loop0» y xm head qrow nqrow := by
  vc [word_gen, word_zero, word_one, word_y_sq]
  kernel_rfl

/-- `coreProgram` finds `gkr_layer__L3_L0_loop0`. -/
theorem glLoop_find30 : coreProgram.find? fn_idx% «gkr_layer__L3_L0_loop0» = some (fn% «gkr_layer__L3_L0_loop0») :=
  coreProgram_find?_nth (j := idx% «gkr_layer__L3_L0_loop0») (by kernel_rfl) (by kernel_rfl)

private theorem glLoop_sem01 (C : CallRel) (rd : Reader) (y xm head qrow nqrow : E) :
    (fn% «gkr_layer__L0_L1_loop0»).Sem C rd [y, xm, head, qrow, nqrow] [] ↔
      GlIterV C rd fn_idx% «gkr_layer__L0_L1_loop0» y xm head qrow nqrow := by
  vc [word_gen, word_zero, word_one, word_y_sq]
  kernel_rfl

/-- `coreProgram` finds `gkr_layer__L0_L1_loop0`. -/
theorem glLoop_find01 : coreProgram.find? fn_idx% «gkr_layer__L0_L1_loop0» = some (fn% «gkr_layer__L0_L1_loop0») :=
  coreProgram_find?_nth (j := idx% «gkr_layer__L0_L1_loop0») (by kernel_rfl) (by kernel_rfl)

private theorem glLoop_sem11 (C : CallRel) (rd : Reader) (y xm head qrow nqrow : E) :
    (fn% «gkr_layer__L1_L1_loop0»).Sem C rd [y, xm, head, qrow, nqrow] [] ↔
      GlIterV C rd fn_idx% «gkr_layer__L1_L1_loop0» y xm head qrow nqrow := by
  vc [word_gen, word_zero, word_one, word_y_sq]
  kernel_rfl

/-- `coreProgram` finds `gkr_layer__L1_L1_loop0`. -/
theorem glLoop_find11 : coreProgram.find? fn_idx% «gkr_layer__L1_L1_loop0» = some (fn% «gkr_layer__L1_L1_loop0») :=
  coreProgram_find?_nth (j := idx% «gkr_layer__L1_L1_loop0») (by kernel_rfl) (by kernel_rfl)

private theorem glLoop_sem21 (C : CallRel) (rd : Reader) (y xm head qrow nqrow : E) :
    (fn% «gkr_layer__L2_L1_loop0»).Sem C rd [y, xm, head, qrow, nqrow] [] ↔
      GlIterV C rd fn_idx% «gkr_layer__L2_L1_loop0» y xm head qrow nqrow := by
  vc [word_gen, word_zero, word_one, word_y_sq]
  kernel_rfl

/-- `coreProgram` finds `gkr_layer__L2_L1_loop0`. -/
theorem glLoop_find21 : coreProgram.find? fn_idx% «gkr_layer__L2_L1_loop0» = some (fn% «gkr_layer__L2_L1_loop0») :=
  coreProgram_find?_nth (j := idx% «gkr_layer__L2_L1_loop0») (by kernel_rfl) (by kernel_rfl)

private theorem glLoop_sem31 (C : CallRel) (rd : Reader) (y xm head qrow nqrow : E) :
    (fn% «gkr_layer__L3_L1_loop0»).Sem C rd [y, xm, head, qrow, nqrow] [] ↔
      GlIterV C rd fn_idx% «gkr_layer__L3_L1_loop0» y xm head qrow nqrow := by
  vc [word_gen, word_zero, word_one, word_y_sq]
  kernel_rfl

/-- `coreProgram` finds `gkr_layer__L3_L1_loop0`. -/
theorem glLoop_find31 : coreProgram.find? fn_idx% «gkr_layer__L3_L1_loop0» = some (fn% «gkr_layer__L3_L1_loop0») :=
  coreProgram_find?_nth (j := idx% «gkr_layer__L3_L1_loop0») (by kernel_rfl) (by kernel_rfl)

/-- `gkr_layer__L{p}_L{o}`'s loop function. -/
noncomputable def glLoopFn : ℕ → ℕ → Fn
  | 0, 0 => fn% «gkr_layer__L0_L0_loop0»
  | 1, 0 => fn% «gkr_layer__L1_L0_loop0»
  | 2, 0 => fn% «gkr_layer__L2_L0_loop0»
  | 3, 0 => fn% «gkr_layer__L3_L0_loop0»
  | 0, _ => fn% «gkr_layer__L0_L1_loop0»
  | 1, _ => fn% «gkr_layer__L1_L1_loop0»
  | 2, _ => fn% «gkr_layer__L2_L1_loop0»
  | _, _ => fn% «gkr_layer__L3_L1_loop0»

theorem glLoop_find (p o : ℕ) (hp : p < 4) (ho : o < 2) :
    coreProgram.find? (glLoopName p o) = some (glLoopFn p o) :=
  match p, o, hp, ho with
  | 0, 0, _, _ => glLoop_find00
  | 1, 0, _, _ => glLoop_find10
  | 2, 0, _, _ => glLoop_find20
  | 3, 0, _, _ => glLoop_find30
  | 0, 1, _, _ => glLoop_find01
  | 1, 1, _, _ => glLoop_find11
  | 2, 1, _, _ => glLoop_find21
  | 3, 1, _, _ => glLoop_find31

/-- **The loop's iteration is its condition**, its call of the next under any `C`. -/
theorem glLoop_sem (p o : ℕ) (hp : p < 4) (ho : o < 2) (C : CallRel) (rd : Reader)
    (y xm head qrow nqrow : E) :
    (glLoopFn p o).Sem C rd [y, xm, head, qrow, nqrow] [] ↔
      GlIterV C rd (glLoopName p o) y xm head qrow nqrow :=
  match p, o, hp, ho with
  | 0, 0, _, _ => glLoop_sem00 C rd y xm head qrow nqrow
  | 1, 0, _, _ => glLoop_sem10 C rd y xm head qrow nqrow
  | 2, 0, _, _ => glLoop_sem20 C rd y xm head qrow nqrow
  | 3, 0, _, _ => glLoop_sem30 C rd y xm head qrow nqrow
  | 0, 1, _, _ => glLoop_sem01 C rd y xm head qrow nqrow
  | 1, 1, _, _ => glLoop_sem11 C rd y xm head qrow nqrow
  | 2, 1, _, _ => glLoop_sem21 C rd y xm head qrow nqrow
  | 3, 1, _, _ => glLoop_sem31 C rd y xm head qrow nqrow

/-- **The loop's iteration is its condition**, at depth `d + 1`. -/
theorem glLoop_iff (p o : ℕ) (hp : p < 4) (ho : o < 2) (rd : Reader) (d : ℕ)
    (y xm head qrow nqrow : E) :
    coreProgram.relN rd (d + 1) (glLoopName p o) [y, xm, head, qrow, nqrow] [] ↔
      GlIterV (coreProgram.relN rd d) rd (glLoopName p o) y xm head qrow nqrow := by
  rw [relN_succ_iff_fnSem (glLoop_find p o hp ho)]
  exact glLoop_sem p o hp ho _ rd y xm head qrow nqrow

/-! ## The rounds -/

/-- The guest's Horner form of a round polynomial. -/
theorem gkFold_eq (claim f a b c e r : E) :
    gkFold claim f a b c e r = polyEval ((claim + f * sumE [a, b, c, e]) :: [a, b, c, e]) r := by
  simp only [gkFold, polyEval, List.foldr, sumE, List.foldl, zero_add, zero_mul]
  ring

/-- A round of `gkrRun` from a sponge with nothing waiting: the permutation of its four words, its
challenge `chCells`. -/
theorem gkrRun_cons_eq (S0 : KeccakState) (a b c e f : E) (cs : List (List E)) (es : List E)
    (claim : E) :
    gkrRun ([a, b, c, e] :: cs) (f :: es) claim ⟨S0, []⟩ =
      let P := (⟨S0, [(a, dsObserve), (b, dsObserve), (c, dsObserve), (e, dsObserve)]⟩ : Fs).perm
      let res := gkrRun cs es (gkFold claim f a b c e (chCells P)) ⟨P, []⟩
      (chCells P :: res.1, res.2) := by
  have h : (⟨S0, []⟩ : Fs).absorbAll [a, b, c, e] dsObserve =
      ⟨S0, [(a, dsObserve), (b, dsObserve), (c, dsObserve), (e, dsObserve)]⟩ := by
    rw [absorbAll_short _ _ _ (by simp)]
    rfl
  rw [gkrRun, h]
  simp only [Fs.squeeze, Keccak.challengeOf_cells, gkFold_eq]

/-- From two sponges of one capacity and one queue, at least one round runs the same. -/
theorem gkrRun_cons_sim {s t : Fs} (h : s.Sim t) (c : List E) (cs : List (List E)) (e : E)
    (es : List E) (claim : E) : gkrRun (c :: cs) (e :: es) claim s = gkrRun (c :: cs) (e :: es) claim t := by
  simp only [gkrRun, (h.absorbAll c dsObserve).squeeze]

/-- Four words at `p·g^(4q)`, then a run four words on. -/
theorem readsAt_four_pow {rd : Reader} {p a b c e : E} {q : ℕ} {xs : List E} :
    ReadsAt rd (p * gen ^ (4 * q)) ([a, b, c, e] ++ xs) ↔
      LoadHolds rd p (4 * q) a ∧ LoadHolds rd p (4 * q + 1) b ∧ LoadHolds rd p (4 * q + 2) c ∧
        LoadHolds rd p (4 * q + 3) e ∧ ReadsAt rd (p * gen ^ (4 * (q + 1))) xs := by
  rw [List.cons_append, List.cons_append, List.cons_append, List.cons_append, List.nil_append,
    readsAt_cons_pow, readsAt_cons_pow, readsAt_cons_pow, readsAt_cons_pow,
    show 4 * q + 1 + 1 = 4 * q + 2 by omega, show 4 * q + 2 + 1 = 4 * q + 3 by omega,
    show 4 * q + 3 + 1 = 4 * (q + 1) by omega]

/-- A list of length four is four words. -/
theorem length_four {c : List E} (h : c.length = 4) : ∃ a b d e, c = [a, b, d, e] :=
  match c, h with
  | [a, b, d, e], _ => ⟨a, b, d, e, rfl⟩

/-- **`GkLoopV` from a state is `gkrRun`**: `n` rounds from round `q`, their words at
`cur·g^(4q)`, their eq factors at `pt·g^q`, their challenges stored at `npt·g^(noff + q)`. -/
theorem gkLoopV_some_iff (rd : Reader) (t cur pt npt : E) (noff : ℕ)
    (post : E → KeccakState → Prop) :
    ∀ (n q : ℕ) (claim : E) (S : KeccakState),
      GkLoopV rd t cur pt npt noff post q n claim (some S) ↔
        ∃ (cs : List (List E)) (es : List E), cs.length = n ∧ (∀ c ∈ cs, c.length = 4) ∧
          ReadsAt rd (cur * gen ^ (4 * q)) cs.flatten ∧ es.length = n ∧ ReadsAt rd (pt * gen ^ q) es ∧
          ReadsAt rd (npt * gen ^ (noff + q)) (gkrRun cs es claim ⟨S, []⟩).1 ∧
          post (gkrRun cs es claim ⟨S, []⟩).2.1 (gkrRun cs es claim ⟨S, []⟩).2.2.state
  | 0, q, claim, S => by
    rw [GkLoopV]
    constructor
    · intro h
      exact ⟨[], [], rfl, by simp, readsAt_nil _ _, rfl, readsAt_nil _ _, readsAt_nil _ _, h⟩
    · rintro ⟨cs, es, hl, -, -, he, -, -, h⟩
      rw [List.length_eq_zero_iff.mp hl, List.length_eq_zero_iff.mp he] at h
      exact h
  | n + 1, q, claim, S => by
    rw [GkLoopV, packedFour_iff]
    constructor
    · rintro ⟨a, ha, b, hb, c, hc, e, he, hp⟩
      rw [permFrom_iff (pend := [(a, dsObserve), (b, dsObserve), (c, dsObserve), (e, dsObserve)])
        (by simp), startOf_some] at hp
      obtain ⟨f, hf, hr, hrest⟩ := hp
      obtain ⟨cs, es, hl, h4, hcs, hel, hes, hrs, hpost⟩ :=
        (gkLoopV_some_iff rd t cur pt npt noff post n (q + 1) _ _).mp hrest
      refine ⟨[a, b, c, e] :: cs, f :: es, by simp [hl], fun c' hc' => ?_, ?_, by simp [hel], ?_, ?_, ?_⟩
      · rcases List.mem_cons.mp hc' with rfl | h
        · rfl
        · exact h4 c' h
      · rw [List.flatten_cons, readsAt_four_pow]
        exact ⟨ha, hb, hc, he, hcs⟩
      · exact readsAt_cons_pow.mpr ⟨hf, hes⟩
      · simp only [gkrRun_cons_eq]
        rw [readsAt_cons_pow]
        exact ⟨hr, by rwa [Nat.add_assoc]⟩
      · simp only [gkrRun_cons_eq]
        exact hpost
    · rintro ⟨_ | ⟨c0, cs⟩, _ | ⟨f, es⟩, hl, h4, hcs, hel, hes, hrs, hpost⟩
      · simp at hl
      · simp at hl
      · simp at hel
      obtain ⟨a, b, c, e, rfl⟩ := length_four (h4 c0 (by simp))
      rw [List.flatten_cons, readsAt_four_pow] at hcs
      obtain ⟨hf, hes⟩ := readsAt_cons_pow.mp hes
      simp only [gkrRun_cons_eq] at hrs hpost
      obtain ⟨hr, hrs⟩ := readsAt_cons_pow.mp hrs
      refine ⟨a, hcs.1, b, hcs.2.1, c, hcs.2.2.1, e, hcs.2.2.2.1, ?_⟩
      rw [permFrom_iff (pend := [(a, dsObserve), (b, dsObserve), (c, dsObserve), (e, dsObserve)])
        (by simp), startOf_some]
      exact ⟨f, hf, hr, (gkLoopV_some_iff rd t cur pt npt noff post n (q + 1) _ _).mpr
        ⟨cs, es, by simpa using hl, fun c' hc' => h4 c' (by simp [hc']), hcs.2.2.2.2,
          by simpa using hel, hes, by rwa [Nat.add_assoc] at hrs, hpost⟩⟩

/-- **`GkLoopV` from the pointer `t`**: at least one round, the first from the five words `ws`
loaded through `t`, the rest `gkrRun` from `Fs.ofWords ws`. -/
theorem gkLoopV_none_iff (rd : Reader) (t cur pt npt : E) (noff : ℕ)
    (post : E → KeccakState → Prop) (n q : ℕ) (claim : E) :
    GkLoopV rd t cur pt npt noff post q (n + 1) claim none ↔
      ∃ (cs : List (List E)) (es : List E), cs.length = n + 1 ∧ (∀ c ∈ cs, c.length = 4) ∧
        ReadsAt rd (cur * gen ^ (4 * q)) cs.flatten ∧ es.length = n + 1 ∧
        ReadsAt rd (pt * gen ^ q) es ∧ ∃ ws, CapAt rd t ws ∧
          ReadsAt rd (npt * gen ^ (noff + q)) (gkrRun cs es claim (Fs.ofWords ws)).1 ∧
          post (gkrRun cs es claim (Fs.ofWords ws)).2.1 (gkrRun cs es claim (Fs.ofWords ws)).2.2.state := by
  rw [GkLoopV, packedFour_iff]
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, e, he, hp⟩
    rw [permFrom_iff (pend := [(a, dsObserve), (b, dsObserve), (c, dsObserve), (e, dsObserve)])
      (by simp)] at hp
    obtain ⟨ws, hw, f, hf, hr, hrest⟩ := hp
    obtain ⟨cs, es, hl, h4, hcs, hel, hes, hrs, hpost⟩ :=
      (gkLoopV_some_iff rd t cur pt npt noff post n (q + 1) _ _).mp hrest
    refine ⟨[a, b, c, e] :: cs, f :: es, by simp [hl], fun c' hc' => ?_, ?_, by simp [hel],
      readsAt_cons_pow.mpr ⟨hf, hes⟩, ws, hw, ?_, ?_⟩
    · rcases List.mem_cons.mp hc' with rfl | h
      · rfl
      · exact h4 c' h
    · rw [List.flatten_cons, readsAt_four_pow]
      exact ⟨ha, hb, hc, he, hcs⟩
    · simp only [Fs.ofWords, gkrRun_cons_eq]
      rw [readsAt_cons_pow]
      exact ⟨hr, by rwa [Nat.add_assoc]⟩
    · simp only [Fs.ofWords, gkrRun_cons_eq]
      exact hpost
  · rintro ⟨_ | ⟨c0, cs⟩, _ | ⟨f, es⟩, hl, h4, hcs, hel, hes, ws, hw, hrs, hpost⟩
    · simp at hl
    · simp at hl
    · simp at hel
    obtain ⟨a, b, c, e, rfl⟩ := length_four (h4 c0 (by simp))
    rw [List.flatten_cons, readsAt_four_pow] at hcs
    obtain ⟨hf, hes⟩ := readsAt_cons_pow.mp hes
    simp only [Fs.ofWords, gkrRun_cons_eq] at hrs hpost
    obtain ⟨hr, hrs⟩ := readsAt_cons_pow.mp hrs
    refine ⟨a, hcs.1, b, hcs.2.1, c, hcs.2.2.1, e, hcs.2.2.2.1, ?_⟩
    rw [permFrom_iff (pend := [(a, dsObserve), (b, dsObserve), (c, dsObserve), (e, dsObserve)])
      (by simp)]
    exact ⟨ws, hw, f, hf, hr, (gkLoopV_some_iff rd t cur pt npt noff post n (q + 1) _ _).mpr
      ⟨cs, es, by simpa using hl, fun c' hc' => h4 c' (by simp [hc']), hcs.2.2.2.2,
        by simpa using hel, hes, by rwa [Nat.add_assoc] at hrs, hpost⟩⟩

/-- **Rounds from the loaded words are the rounds from a state the pointer names**: at least one
round, the five words loaded through a pointer naming `S` give the run from `⟨S, []⟩`. -/
theorem gkrRun_ofWords {rd : Reader} {t : E} {ws : List E} {S : KeccakState} (hw : CapAt rd t ws)
    (hS : PtrOf rd t S) (c : List E) (cs : List (List E)) (e : E) (es : List E) (claim : E) :
    gkrRun (c :: cs) (e :: es) claim (Fs.ofWords ws) = gkrRun (c :: cs) (e :: es) claim ⟨S, []⟩ := by
  rw [hw.eq_capOf hS]
  exact gkrRun_cons_sim (sim_ofWords S) c cs e es claim

/-! ## The iteration and the loop -/

theorem word_g32 : word 4294967296 0 = gen ^ 32 := by
  rw [show (4294967296 : ℕ) = 2 ^ 32 by norm_num]
  exact word_two_pow (by norm_num)

/-- The powers of `y = g^j` an iteration computes. -/
private theorem pow3_eq (j : ℕ) : gen ^ j * gen ^ j * gen ^ j = gen ^ (3 * j) := by ring

private theorem pow8_eq (j : ℕ) : gen ^ j * gen ^ j * (gen ^ j * gen ^ j) *
    (gen ^ j * gen ^ j * (gen ^ j * gen ^ j)) = gen ^ (8 * j) := by ring

/-- **An iteration** at `y = g^j`: eight rounds from the record `head·g^(3j)` to the next, their
eq factors at `qrow·g^(8j)`, their challenges at `nqrow·g^(8j)`; and the guard and the next call. -/
theorem glIter_sound {rd : Reader} {d : ℕ} {nm : FnId} {j : ℕ} {xm head qrow nqrow : E}
    (h : GlIterV (coreProgram.relN rd d) rd nm (gen ^ j) xm head qrow nqrow) :
    GkRoundsOut 8 1 rd (head * gen ^ (3 * j)) (qrow * gen ^ (8 * j)) (nqrow * gen ^ (8 * j)) ∧
      (gen ^ j * gen + xm ≠ 0 →
        coreProgram.relN rd d nm [gen ^ j * gen, xm, head, qrow, nqrow] []) := by
  obtain ⟨t, ht, cur, hcur, claim, hcl, hv⟩ := h
  obtain ⟨cs, es, hl, h4, hcs, hel, hes, ws, hw, hrs, hpost⟩ := (gkLoopV_none_iff ..).mp hv
  obtain ⟨t', hst, h3, h4', h5, -, hcall, -⟩ := retRun_iff.mp hpost
  rw [pow3_eq] at ht hcur hcl h3 h4' h5
  rw [pow8_eq] at hes hrs
  simp only [Nat.mul_zero, Nat.add_zero, pow_zero, mul_one] at hcs hes hrs
  rw [word_g32] at h4'
  obtain ⟨c0, cs', rfl⟩ : ∃ c0 cs', cs = c0 :: cs' :=
    match cs, hl with
    | c0 :: cs', _ => ⟨c0, cs', rfl⟩
  obtain ⟨f0, es', rfl⟩ : ∃ f0 es', es = f0 :: es' :=
    match es, hel with
    | f0 :: es', _ => ⟨f0, es', rfl⟩
  refine ⟨⟨t, cur, claim, c0 :: cs', f0 :: es', ht, hcur, hcl, hl, h4, hcs, hel, hes, t', h3, h4',
    fun S hS => ?_⟩, hcall⟩
  rw [← gkrRun_ofWords hw hS]
  exact ⟨hrs, h5, hst.ptrOf⟩

/-- **The loop from `g^k`**: it ends at `x_m = g^m`, `k < m`, and every iteration `k ≤ j < m` is
eight rounds between records. -/
theorem glLoop_sound {p o : ℕ} (hp : p < 4) (ho : o < 2) {rd : Reader} {k : ℕ}
    {xm head qrow nqrow : E}
    (h : coreProgram.Rel rd (glLoopName p o) (gen ^ k :: [xm, head, qrow, nqrow]) []) :
    ∃ m, k < m ∧ xm = gen ^ m ∧ ∀ j, k ≤ j → j < m →
      GkRoundsOut 8 1 rd (head * gen ^ (3 * j)) (qrow * gen ^ (8 * j)) (nqrow * gen ^ (8 * j)) := by
  refine tb_loop_sound (B := fun x ↦ ∀ j, x = gen ^ j →
    GkRoundsOut 8 1 rd (head * gen ^ (3 * j)) (qrow * gen ^ (8 * j)) (nqrow * gen ^ (8 * j)))
    (fun d x hx => ?_) k h |>.imp fun m ⟨h1, h2, h3⟩ => ⟨h1, h2, fun j hj1 hj2 => h3 j hj1 hj2 j rfl⟩
  rw [glLoop_iff p o hp ho] at hx
  refine ⟨fun j hj => ?_, fun hne => ?_⟩
  · subst hj
    exact (glIter_sound hx).1
  · obtain ⟨t, -, cur, -, claim, -, hv⟩ := hx
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hpost⟩ := (gkLoopV_none_iff ..).mp hv
    obtain ⟨-, -, -, -, -, -, hcall, -⟩ := retRun_iff.mp hpost
    exact hcall hne

/-- Iterations `k ≤ j ≤ k + n` in sequence: `8(n + 1)` rounds from the record `head·g^(3k)`. -/
theorem glIters_append {rd : Reader} {head qrow nqrow : E} {k : ℕ} :
    ∀ n, (∀ j, k ≤ j → j ≤ k + n →
      GkRoundsOut 8 1 rd (head * gen ^ (3 * j)) (qrow * gen ^ (8 * j)) (nqrow * gen ^ (8 * j))) →
      GkRoundsOut (8 * (n + 1)) (n + 1) rd (head * gen ^ (3 * k)) (qrow * gen ^ (8 * k))
        (nqrow * gen ^ (8 * k))
  | 0, h => h k le_rfl (by omega)
  | n + 1, h => by
    have h1 := glIters_append n fun j h1 h2 => h j h1 (by omega)
    have h2 := h (k + (n + 1)) (by omega) le_rfl
    have e1 : head * gen ^ (3 * (k + (n + 1))) = head * gen ^ (3 * k) * gen ^ (3 * (n + 1)) := by
      rw [mul_assoc, ← pow_add]; ring_nf
    have e2 : ∀ x : E, x * gen ^ (8 * (k + (n + 1))) = x * gen ^ (8 * k) * gen ^ (8 * (n + 1)) :=
      fun x => by rw [mul_assoc, ← pow_add]; ring_nf
    rw [e1, e2, e2] at h2
    have := gkRoundsOut_append h1 h2
    rwa [show 8 * (n + 1) + 8 = 8 * (n + 1 + 1) by ring] at this

end
end LeanVM.Guest.B1.Tables
