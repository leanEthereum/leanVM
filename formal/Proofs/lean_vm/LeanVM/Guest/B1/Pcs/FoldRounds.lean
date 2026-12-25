/-
  LeanVM.Guest.B1.Pcs.FoldRounds

  B1 for `pcs_fold_rounds`: a level's fold rounds of leanPCS's opening, each after its grind,
  soundly.
-/

module

public import LeanVM.Guest.B1.Pcs.FoldRun
public import LeanVM.Guest.B1.Fs.PlainRound
public import LeanVM.Guest.B1.Bits.Grind
public import LeanVM.Guest.B1.Tables.Perms
public import LeanVM.Guest.B1.Whir.DataSpec
public import LeanVM.Guest.B1.Whir.Loops
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.B1.Whir.Commit
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Core.Lemmas
import LeanVM.Core.StmtsAppend
import LeanVM.KernelRfl
import Mathlib.Tactic.Ring

/-!
# `pcs_fold_rounds`

`pcs_fold_rounds(fs0, cursor, claim, alphas, tabs, rounds_g, nbits)` (`LeanVM/Guest/Program/`)
runs a level's `rounds_g = g^rounds` fold rounds: a run-time loop over `x = g^j`, the sponge's
pointer and the claim carried in a heap chain of two cells a round (`chain·x²`), the round's words
read at the cursor (`cursor·x²`, or `cursor·x³` when the level grinds), its challenge stored at
`alphas·x`. A round is `plain_round` at zero bits, else `pcs_grind_round`, inlined: `c0`, `c2` and
the nonce absorbed (`fs_next`, `fs_absorb_nonce`), the permutation, its challenge and its proof of
work (`challenge_lanes`, `grind_check`). One specialization a grind width, `0 ≤ nbits <
PCS_GRIND_ARMS`, each with its loop helper.

* `foldRoundsBody bits loop`, `plainLoopBody self`, `grindLoopBody bits self`: the bodies, as
  templates over the grind width (`foldRoundsTable_ok`, the kernel's check of the
  specializations).
* `RoundAt bits rd chain cursor alphas x`: what the loop's iteration at `x` establishes
  (`plainLoop_step`, `grindLoop_step`).
* `rounds_of_roundAt`: the iterations in order are a run of the rounds (`foldRun`).
* `FoldRoundsOut bits n rd S cur claim alphas rets`: what a call on `g^n` establishes through a
  pointer naming `S`; **`pcs_fold_rounds_sound`**: every specialization's relation gives it, on a
  memory image of `2^κ` words, `11 ≤ κ ≤ 32`, for `n` below the order of `g`.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Core.Value LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile (dsObserve dsPowNonce challengeOf)
open LeanVM.Guest.B1.Whir (FnIs osParams AllOk loop_sound_flat loop_guarded holdsList_of_allOk
  gcInlineT_flat)

@[expose] public section

/-! ## The bodies -/

/-- **`pcs_fold_rounds`'s body** at the grind width `bits`, its loop helper `loop`: the chain
allocated and seeded with the sponge and the claim, the loop behind its guard, then the last
sponge, the cursor past the rounds' words and the last claim. -/
def foldRoundsBody (bits : ℕ) (loop : FnId) : List Stmt :=
  [.atom (.const (.n 6) (word 2 0)), .atom (.mul (.n 7) (.n 5) (.n 6)),
    .atom (.mul (.n 8) (.n 7) (.n 7)), .atom (.hint (.allocDyn (.n 9) (.n 8))),
    .atom (.load (.n 0) (.n 9) 0), .atom (.load (.n 2) (.n 9) 1),
    .atom (.const (.n 10) (word 1 0)), .atom (.add (.n 11) (.n 10) (.n 5)),
    .atom (.const (.n 12) (word 1 0)),
    .callIf (.n 11) loop [.n 12, .n 5, .n 9, .n 1, .n 4, .n 3],
    .atom (.mul (.n 13) (.n 5) (.n 5)), .atom (.mul (.n 14) (.n 9) (.n 13))] ⧺
  (if bits = 0 then
    [.atom (.mul (.n 15) (.n 5) (.n 5)), .atom (.mul (.n 16) (.n 1) (.n 15)),
      .atom (.load (.n 17) (.n 14) 0), .atom (.copy (.n 18) (.n 16)),
      .atom (.load (.n 19) (.n 14) 1), .ret [.n 17, .n 18, .n 19]]
  else
    [.atom (.mul (.n 15) (.n 5) (.n 5)), .atom (.mul (.n 16) (.n 15) (.n 5)),
      .atom (.mul (.n 17) (.n 1) (.n 16)), .atom (.load (.n 18) (.n 14) 0),
      .atom (.copy (.n 19) (.n 17)), .atom (.load (.n 20) (.n 14) 1),
      .ret [.n 18, .n 19, .n 20]])

/-- The loop's iteration at zero bits, before its tail: the round's cells of the chain, the
cursor, `plain_round`, its sponge and claim into the next cells, its challenge stored. -/
def plainLoopA : List Stmt :=
  [.atom (.mul (.n 6) (.n 0) (.n 0)), .atom (.mul (.n 7) (.n 2) (.n 6)),
    .atom (.load (.n 8) (.n 7) 0), .atom (.mul (.n 9) (.n 0) (.n 0)),
    .atom (.mul (.n 10) (.n 3) (.n 9)), .atom (.load (.n 11) (.n 7) 1),
    .call fn_idx% «plain_round» [.n 8, .n 10, .n 11] [.n 12, .n 13, .n 14, .n 15],
    .atom (.load (.n 12) (.n 7) 2), .atom (.load (.n 14) (.n 7) 3),
    .atom (.mul (.n 16) (.n 5) (.n 0)), .atom (.load (.n 15) (.n 16) 0),
    .atom (.const (.n 17) (word 2 0)), .atom (.mul (.n 18) (.n 0) (.n 17)),
    .atom (.add (.n 19) (.n 18) (.n 1)), .atom (.const (.n 20) (word 2 0)),
    .atom (.mul (.n 21) (.n 0) (.n 20))]

/-- **The loop helper's body at zero bits.** -/
def plainLoopBody (self : FnId) : List Stmt :=
  plainLoopA ⧺ [.callIf (.n 19) self [.n 21, .n 1, .n 2, .n 3, .n 4, .n 5], .ret []]

/-- A grinding round's cells of the chain and its cursor: the sponge's pointer at `8`, the cursor
at `11`, the claim at `12`. -/
def grindRoundHead : List Stmt :=
  [.atom (.mul (.n 6) (.n 0) (.n 0)), .atom (.mul (.n 7) (.n 2) (.n 6)),
    .atom (.load (.n 8) (.n 7) 0), .atom (.mul (.n 9) (.n 0) (.n 0)),
    .atom (.mul (.n 10) (.n 9) (.n 0)), .atom (.mul (.n 11) (.n 3) (.n 10)),
    .atom (.load (.n 12) (.n 7) 1)]

/-- A grinding round's sponge (`pcs_grind_round` up to its `grind_check`): `c0` at `13`, `c2` at
`22` and the nonce at `31`, each read and packed, the five loads through the pointer, the
permutation of the three scalars into the run from `54`, its proof-of-work lane at `70` and its
challenge at `73`. -/
def grindRoundFs : List Stmt :=
  fsNextT (.n 11) 0 13 ⧺ fsNextT (.n 11) 1 22 ⧺ fsNonceT (.n 11) 2 31 ⧺ stLoadT (.n 8) 40 ⧺
    tail3T (.n 37) (.n 39) 45 ⧺ padRunT 49 ⧺
    [permA ([.n 19, .n 21, .n 28, .n 30, .n 45, .n 46, .n 47, .n 48] ++ vRun 40 5) (vRun 54 13)
      50] ⧺
    challengeLanesT (.n 54) (.n 55) 67

/-- A grinding round after its `grind_check`, from the value `q`: the folded claim at `q + 5`, the
pointer to the permutation's run at `q + 6`, both into the chain's next cells, the challenge
stored, and the loop's next `x` at `q + 12` behind its guard at `q + 10`. -/
def grindRoundTail (q : ℕ) : List Stmt :=
  [.atom (.const (.n q) (word 1 0)), .atom (.add (.n (q + 1)) (.n q) (.n 73)),
    .atom (.mul (.n (q + 2)) (.n (q + 1)) (.n 22)),
    .atom (.add (.n (q + 3)) (.n 12) (.n (q + 2))),
    .atom (.mul (.n (q + 4)) (.n 73) (.n (q + 3))),
    .atom (.add (.n (q + 5)) (.n 13) (.n (q + 4))),
    addrT (q + 6) (vRun 54 13),
    .atom (.load (.n (q + 6)) (.n 7) 2), .atom (.load (.n (q + 5)) (.n 7) 3),
    .atom (.mul (.n (q + 7)) (.n 5) (.n 0)), .atom (.load (.n 73) (.n (q + 7)) 0),
    .atom (.const (.n (q + 8)) (word 2 0)), .atom (.mul (.n (q + 9)) (.n 0) (.n (q + 8))),
    .atom (.add (.n (q + 10)) (.n (q + 9)) (.n 1)), .atom (.const (.n (q + 11)) (word 2 0)),
    .atom (.mul (.n (q + 12)) (.n 0) (.n (q + 11)))]

/-- The value after an inlined `grind_check` of `bits` whose own values start at `74`. -/
def grindEnd (bits : ℕ) : ℕ := 72 + gcLen bits

/-- The loop's iteration at a grind of `bits`, before its tail. -/
def grindLoopA (bits : ℕ) : List Stmt :=
  grindRoundHead ⧺ grindRoundFs ⧺ gcInlineT bits 74 (.n 70) (.n 4) ⧺
    grindRoundTail (grindEnd bits)

/-- **The loop helper's body at a grind of `bits`.** -/
def grindLoopBody (bits : ℕ) (self : FnId) : List Stmt :=
  grindLoopA bits ⧺
    [.callIf (.n (grindEnd bits + 10)) self
        [.n (grindEnd bits + 12), .n 1, .n 2, .n 3, .n 4, .n 5], .ret []]

/-- The loop helper's body at the grind width `bits`. -/
def foldLoopBody (bits : ℕ) (self : FnId) : List Stmt :=
  if bits = 0 then plainLoopBody self else grindLoopBody bits self

/-- The specializations `pcs_fold_rounds__L{bits}`: the grind width, the function and its loop
helper. -/
def foldRoundsTable : List (ℕ × FnId × FnId) :=
  [(0, fn_idx% «pcs_fold_rounds__L0», fn_idx% «pcs_fold_rounds__L0_loop0»),
    (1, fn_idx% «pcs_fold_rounds__L1», fn_idx% «pcs_fold_rounds__L1_loop0»),
    (2, fn_idx% «pcs_fold_rounds__L2», fn_idx% «pcs_fold_rounds__L2_loop0»),
    (3, fn_idx% «pcs_fold_rounds__L3», fn_idx% «pcs_fold_rounds__L3_loop0»),
    (4, fn_idx% «pcs_fold_rounds__L4», fn_idx% «pcs_fold_rounds__L4_loop0»),
    (5, fn_idx% «pcs_fold_rounds__L5», fn_idx% «pcs_fold_rounds__L5_loop0»),
    (6, fn_idx% «pcs_fold_rounds__L6», fn_idx% «pcs_fold_rounds__L6_loop0»),
    (7, fn_idx% «pcs_fold_rounds__L7», fn_idx% «pcs_fold_rounds__L7_loop0»),
    (8, fn_idx% «pcs_fold_rounds__L8», fn_idx% «pcs_fold_rounds__L8_loop0»),
    (9, fn_idx% «pcs_fold_rounds__L9», fn_idx% «pcs_fold_rounds__L9_loop0»),
    (10, fn_idx% «pcs_fold_rounds__L10», fn_idx% «pcs_fold_rounds__L10_loop0»),
    (11, fn_idx% «pcs_fold_rounds__L11», fn_idx% «pcs_fold_rounds__L11_loop0»),
    (12, fn_idx% «pcs_fold_rounds__L12», fn_idx% «pcs_fold_rounds__L12_loop0»),
    (13, fn_idx% «pcs_fold_rounds__L13», fn_idx% «pcs_fold_rounds__L13_loop0»),
    (14, fn_idx% «pcs_fold_rounds__L14», fn_idx% «pcs_fold_rounds__L14_loop0»),
    (15, fn_idx% «pcs_fold_rounds__L15», fn_idx% «pcs_fold_rounds__L15_loop0»),
    (16, fn_idx% «pcs_fold_rounds__L16», fn_idx% «pcs_fold_rounds__L16_loop0»)]

/-- A specialization's two core functions are their templates. -/
def FoldRoundsIs (e : ℕ × FnId × FnId) : Prop :=
  FnIs e.2.1 (osParams 6) (foldRoundsBody e.1 e.2.2) ∧
    FnIs e.2.2 (osParams 6) (foldLoopBody e.1 e.2.2)

/-- **Every specialization's core functions are their templates.** -/
theorem foldRoundsTable_ok : ∀ e ∈ foldRoundsTable, FoldRoundsIs e :=
  List.forall_mem_cons.2 ⟨⟨⟨_, find% «pcs_fold_rounds__L0», rfl, by kernel_rfl⟩,
    ⟨_, find% «pcs_fold_rounds__L0_loop0», rfl, by kernel_rfl⟩⟩,
  List.forall_mem_cons.2 ⟨⟨⟨_, find% «pcs_fold_rounds__L1», rfl, by kernel_rfl⟩,
    ⟨_, find% «pcs_fold_rounds__L1_loop0», rfl, by kernel_rfl⟩⟩,
  List.forall_mem_cons.2 ⟨⟨⟨_, find% «pcs_fold_rounds__L2», rfl, by kernel_rfl⟩,
    ⟨_, find% «pcs_fold_rounds__L2_loop0», rfl, by kernel_rfl⟩⟩,
  List.forall_mem_cons.2 ⟨⟨⟨_, find% «pcs_fold_rounds__L3», rfl, by kernel_rfl⟩,
    ⟨_, find% «pcs_fold_rounds__L3_loop0», rfl, by kernel_rfl⟩⟩,
  List.forall_mem_cons.2 ⟨⟨⟨_, find% «pcs_fold_rounds__L4», rfl, by kernel_rfl⟩,
    ⟨_, find% «pcs_fold_rounds__L4_loop0», rfl, by kernel_rfl⟩⟩,
  List.forall_mem_cons.2 ⟨⟨⟨_, find% «pcs_fold_rounds__L5», rfl, by kernel_rfl⟩,
    ⟨_, find% «pcs_fold_rounds__L5_loop0», rfl, by kernel_rfl⟩⟩,
  List.forall_mem_cons.2 ⟨⟨⟨_, find% «pcs_fold_rounds__L6», rfl, by kernel_rfl⟩,
    ⟨_, find% «pcs_fold_rounds__L6_loop0», rfl, by kernel_rfl⟩⟩,
  List.forall_mem_cons.2 ⟨⟨⟨_, find% «pcs_fold_rounds__L7», rfl, by kernel_rfl⟩,
    ⟨_, find% «pcs_fold_rounds__L7_loop0», rfl, by kernel_rfl⟩⟩,
  List.forall_mem_cons.2 ⟨⟨⟨_, find% «pcs_fold_rounds__L8», rfl, by kernel_rfl⟩,
    ⟨_, find% «pcs_fold_rounds__L8_loop0», rfl, by kernel_rfl⟩⟩,
  List.forall_mem_cons.2 ⟨⟨⟨_, find% «pcs_fold_rounds__L9», rfl, by kernel_rfl⟩,
    ⟨_, find% «pcs_fold_rounds__L9_loop0», rfl, by kernel_rfl⟩⟩,
  List.forall_mem_cons.2 ⟨⟨⟨_, find% «pcs_fold_rounds__L10», rfl, by kernel_rfl⟩,
    ⟨_, find% «pcs_fold_rounds__L10_loop0», rfl, by kernel_rfl⟩⟩,
  List.forall_mem_cons.2 ⟨⟨⟨_, find% «pcs_fold_rounds__L11», rfl, by kernel_rfl⟩,
    ⟨_, find% «pcs_fold_rounds__L11_loop0», rfl, by kernel_rfl⟩⟩,
  List.forall_mem_cons.2 ⟨⟨⟨_, find% «pcs_fold_rounds__L12», rfl, by kernel_rfl⟩,
    ⟨_, find% «pcs_fold_rounds__L12_loop0», rfl, by kernel_rfl⟩⟩,
  List.forall_mem_cons.2 ⟨⟨⟨_, find% «pcs_fold_rounds__L13», rfl, by kernel_rfl⟩,
    ⟨_, find% «pcs_fold_rounds__L13_loop0», rfl, by kernel_rfl⟩⟩,
  List.forall_mem_cons.2 ⟨⟨⟨_, find% «pcs_fold_rounds__L14», rfl, by kernel_rfl⟩,
    ⟨_, find% «pcs_fold_rounds__L14_loop0», rfl, by kernel_rfl⟩⟩,
  List.forall_mem_cons.2 ⟨⟨⟨_, find% «pcs_fold_rounds__L15», rfl, by kernel_rfl⟩,
    ⟨_, find% «pcs_fold_rounds__L15_loop0», rfl, by kernel_rfl⟩⟩,
  List.forall_mem_cons.2 ⟨⟨⟨_, find% «pcs_fold_rounds__L16», rfl, by kernel_rfl⟩,
    ⟨_, find% «pcs_fold_rounds__L16_loop0», rfl, by kernel_rfl⟩⟩,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- A width of the table that grinds is a deployed grind. -/
theorem foldRoundsTable_bits : ∀ e ∈ foldRoundsTable, e.1 = 0 ∨ e.1 ∈ grindBitsDeployed := by
  decide

/-- The fold rounds' table lists the grinds in order. -/
theorem foldRoundsTable_idx :
    ∀ j (hj : j < foldRoundsTable.length), foldRoundsTable[j].1 = j := by decide

/-! ## One iteration -/

variable {C : CallRel} {rd : Reader} {σ : Val}

/-- The cursor of the iteration at `x`: `cursor·x²`, or `cursor·x³` when the level grinds. -/
def cursorAt (bits : ℕ) (cursor x : E) : E :=
  if bits = 0 then cursor * (x * x) else cursor * (x * x * x)

/-- **What the loop's iteration at `x` establishes**: the chain's four cells at `chain·x²` hold a
sponge's pointer, a claim, and the next of each; through a pointer naming `S`, the round's words
are at its cursor, the round runs from `S` (`foldStep`) to the state the next pointer names, the
next claim is the folded one, and the challenge is stored at `alphas·x`. -/
def RoundAt (bits : ℕ) (rd : Reader) (chain cursor alphas x : E) : Prop :=
  ∃ fs claim fs' claim' : E,
    LoadHolds rd (chain * (x * x)) 0 fs ∧ LoadHolds rd (chain * (x * x)) 1 claim ∧
    LoadHolds rd (chain * (x * x)) 2 fs' ∧ LoadHolds rd (chain * (x * x)) 3 claim' ∧
    ∀ S, PtrOf rd fs S → ∃ r : E × E × E,
      ReadsAt rd (cursorAt bits cursor x) (roundWords bits r) ∧
      ∃ c S', foldStep bits S r = some (c, S') ∧ PtrOf rd fs' S' ∧
        claim' = r.1 + c * (claim + (1 + c) * r.2.1) ∧ LoadHolds rd (alphas * x) 0 c

theorem plainLoopA_flat : plainLoopA.all Whir.Stmt.flat = true := rfl

/-- The loop helper's first two parameters are its `x` and its bound. -/
theorem loop_params {x N : E} {rest : List E} (hp : (osParams 6).map σ = x :: N :: rest) :
    σ (.n 0) = x ∧ σ (.n 1) = N := by
  have h0 := congrArg (·.getD 0 0) hp
  have h1 := congrArg (·.getD 1 0) hp
  exact ⟨by simpa [osParams, List.range_succ] using h0,
    by simpa [osParams, List.range_succ] using h1⟩

/-- **The iteration at zero bits**: `plain_round` on the chain's cells. -/
theorem plainLoop_step
    (hT : ∀ a r, C fn_idx% «plain_round» a r → MeaningPlainRound rd a r) {x N : E}
    {rest : List E} (hp : (osParams 6).map σ = x :: N :: rest) (hA : AllOk C rd σ plainLoopA) :
    RoundAt 0 rd (σ (.n 2)) (σ (.n 3)) (σ (.n 5)) x ∧ σ (.n 19) = x * gen + N ∧
      [σ (.n 21), σ (.n 1), σ (.n 2), σ (.n 3), σ (.n 4), σ (.n 5)] =
        x * gen :: N :: [σ (.n 2), σ (.n 3), σ (.n 4), σ (.n 5)] := by
  obtain ⟨rfl, rfl⟩ := loop_params hp
  have h := holdsList_of_allOk plainLoopA_flat hA
  simp only [plainLoopA, Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons, List.map_nil,
    and_true] at h
  obtain ⟨e6, e7, l8, e9, e10, l11, hcall, l12, l14, e16, l15, e17, e18, e19, e20, e21⟩ := h
  rw [e7, e6] at l8 l11 l12 l14
  rw [e16] at l15
  refine ⟨⟨_, _, _, _, l8, l11, l12, l14, fun S hS ↦ ?_⟩, by rw [e19, e18, e17, word_gen],
    by rw [e21, e20, word_gen]⟩
  obtain ⟨c0, c2, hrd, p, hst, -, hret⟩ := (hT _ _ hcall).sound hS
  simp only [List.cons.injEq, and_true] at hret
  obtain ⟨r12, -, r14, r15⟩ := hret
  rw [e10, e9] at hrd
  rw [r15] at l15
  exact ⟨(c0, c2, 0), hrd, _, _, foldStep_zero S (c0, c2, 0), by rw [r12]; exact hst.ptrOf,
    r14, l15⟩

/-- A grinding round's nonce is the third scalar of its permutation. -/
theorem nonceState_two (S : KeccakState) (c0 c2 n : E) :
    ((⟨S, []⟩ : Fs).absorbAll [c0, c2] dsObserve).nonceState n =
      (⟨S, [(c0, dsObserve), (c2, dsObserve), (n, dsPowNonce)]⟩ : Fs).perm := rfl

theorem holds_fsNonceT (cur : V) (off b : ℕ) (next : Prop) (kret : List E → Prop) :
    Stmt.HoldsList C rd σ (fsNonceT cur off b) next kret ↔
      (LoadHolds rd (σ cur) off (σ (.n b)) ∧ FsPackOk σ (.n b) (b + 1) dsPowNonce) ∧ next := by
  rw [fsNonceT, Stmt.HoldsList, Stmt.Holds, Atom.Holds, holds_fsPackT, and_assoc]

/-- **A grinding round's sponge**, through a pointer naming `S`: the round's three words at the
cursor, the round run from `S` (`foldStep`), its challenge at the value `73` and the run from `54`
holding the state left. -/
theorem grindRound_sound {κ : ℕ} (hκ : κ ≤ 32) (hκ11 : 11 ≤ κ) (L : MemoryImage κ)
    (hrd : rd = L.read) {bits : ℕ} (hb : bits ∈ grindBitsDeployed) (hb0 : bits ≠ 0)
    (ht : WinTabs rd (σ (.n 4))) {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ grindRoundFs
      (Stmt.HoldsList C rd σ (gcInlineT bits 74 (.n 70) (.n 4)) next kret) kret) :
    (∀ S, PtrOf rd (σ (.n 8)) S →
      ReadsAt rd (σ (.n 11)) [σ (.n 13), σ (.n 22), σ (.n 31)] ∧
        ∃ S', foldStep bits S (σ (.n 13), σ (.n 22), σ (.n 31)) = some (σ (.n 73), S') ∧
          RunOf σ (vRun 54 13) S') ∧ next := by
  simp only [grindRoundFs, holdsList_append, holds_fsNextT, holds_fsNonceT, holds_stLoadT,
    holds_tail3T, holds_padRunT] at h
  obtain ⟨⟨l13, p13⟩, ⟨l22, p22⟩, ⟨l31, p31⟩, hst, htl, -, hperm⟩ := h
  simp only [permA, Stmt.HoldsList, Stmt.Holds] at hperm
  obtain ⟨hk, hrest⟩ := hperm
  rw [holds_challengeLanesT] at hrest
  obtain ⟨hcl, hgc⟩ := hrest
  obtain ⟨hlow, hn⟩ := gcInline_sound hκ hκ11 L hrd hb ht hgc
  refine ⟨fun S hS ↦ ?_, hn⟩
  have hrun : RunOf σ (vRun 54 13)
      (⟨S, [(σ (.n 13), dsObserve), (σ (.n 22), dsObserve), (σ (.n 31), dsPowNonce)]⟩ :
        Fs).perm := by
    refine Tables.perm_ptr (C := C) (z := 50)
      (rate := [.n 19, .n 21, .n 28, .n 30, .n 45, .n 46, .n 47, .n 48]) rfl (fun hz ↦ ?_) hS hst
      ⟨kret, by simpa only [permA, Stmt.HoldsList, Stmt.Holds, and_true] using hk⟩
    have c13 := fsPackT_cells p13 (hz (.n 19) (by simp))
    have c22 := fsPackT_cells p22 (hz (.n 28) (by simp))
    have c31 := fsPackT_cells p31 (by
      have := hz (.n 45) (by simp)
      rwa [htl.1] at this)
    refine rateIns_words_three (rate := [.n 19, .n 21, .n 28, .n 30, .n 37, .n 39]) rfl htl ?_
    simp only [pendCells, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
      ← c13, ← c22, ← c31]
    rfl
  rw [← nonceState_two] at hrun
  obtain ⟨hc, hw⟩ := challengeLanesT_values hcl (Tables.runOf_cells01 hrun).1
    (Tables.runOf_cells01 hrun).2
  have hok : ((⟨S, []⟩ : Fs).absorbAll [σ (.n 13), σ (.n 22)] dsObserve).GrindOk bits
      (σ (.n 31)) := by
    rw [grindOk_iff, ← hw]
    exact hlow
  refine ⟨fun k hk ↦ ?_, _, ?_, hrun⟩
  · match k, hk with
    | 0, _ => exact l13
    | 1, _ => exact l22
    | 2, _ => exact l31
  · rw [show σ (.n 73) = _ from hc]
    exact foldStep_grind hb0 S hok

theorem grindLoopA_flat (bits : ℕ) : (grindLoopA bits).all Whir.Stmt.flat = true := by
  simp only [grindLoopA, List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨rfl, rfl⟩, gcInlineT_flat _ _ _ _⟩, rfl⟩

/-- **The iteration at a grind of `bits`**: `pcs_grind_round` on the chain's cells. -/
theorem grindLoop_step {κ : ℕ} (hκ : κ ≤ 32) (hκ11 : 11 ≤ κ) (L : MemoryImage κ)
    (hrd : rd = L.read) {bits : ℕ} (hb : bits ∈ grindBitsDeployed) (hb0 : bits ≠ 0)
    (ht : WinTabs rd (σ (.n 4))) {x N : E} {rest : List E}
    (hp : (osParams 6).map σ = x :: N :: rest) (hA : AllOk C rd σ (grindLoopA bits)) :
    RoundAt bits rd (σ (.n 2)) (σ (.n 3)) (σ (.n 5)) x ∧
      σ (.n (grindEnd bits + 10)) = x * gen + N ∧
      [σ (.n (grindEnd bits + 12)), σ (.n 1), σ (.n 2), σ (.n 3), σ (.n 4), σ (.n 5)] =
        x * gen :: N :: [σ (.n 2), σ (.n 3), σ (.n 4), σ (.n 5)] := by
  obtain ⟨rfl, rfl⟩ := loop_params hp
  have h := holdsList_of_allOk (grindLoopA_flat bits) hA
  simp only [grindLoopA, holdsList_append] at h
  simp only [grindRoundHead, Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h
  obtain ⟨e6, e7, l8, e9, e10, e11, l12, h⟩ := h
  obtain ⟨hround, h⟩ := grindRound_sound hκ hκ11 L hrd hb hb0 ht h
  simp only [grindRoundTail, addrT, Stmt.HoldsList, Stmt.Holds, and_true] at h
  obtain ⟨t0, t1, t2, t3, t4, t5, haddr, lf, lc, t7, la, t8, t9, t10, t11, t12⟩ := h
  simp only [Atom.Holds] at t0 t1 t2 t3 t4 t5 lf lc t7 la t8 t9 t10 t11 t12
  rw [e7, e6] at l8 l12 lf lc
  rw [t7] at la
  refine ⟨⟨_, _, _, _, l8, l12, lf, lc, fun S hS ↦ ?_⟩, by rw [t10, t9, t8, word_gen],
    by rw [t12, t11, word_gen]⟩
  obtain ⟨hreads, S', hstep, hrun⟩ := hround S hS
  refine ⟨(σ (.n 13), σ (.n 22), σ (.n 31)), ?_, _, _, hstep,
    (addrT_stateAt (by simp) haddr hrun).ptrOf, ?_, la⟩
  · rw [cursorAt, ite_eq_right hb0, roundWords, ite_eq_right hb0, ← e9, ← e10, ← e11]
    exact hreads
  · show σ (.n (grindEnd bits + 5)) =
      σ (.n 13) + σ (.n 73) * (σ (.n 12) + (1 + σ (.n 73)) * σ (.n 22))
    rw [t5, t4, t3, t2, t1, t0, word_one]

/-! ## The rounds in order -/

theorem cursorAt_gen_pow (bits : ℕ) (cursor : E) (j : ℕ) :
    cursorAt bits cursor (gen ^ j) = cursor * gen ^ (roundLen bits * j) := by
  unfold cursorAt roundLen
  split
  · rw [← pow_add, ← two_mul]
  · rw [← pow_add, ← pow_add, show j + j + j = 3 * j by ring]

/-- The chain's cells of the iteration at `g^j`, from the chain's start. -/
theorem chain_load {chain : E} {j k : ℕ} {w : E} :
    LoadHolds rd (chain * (gen ^ j * gen ^ j)) k w ↔ LoadHolds rd chain (2 * j + k) w := by
  rw [← pow_add, ← two_mul, loadHolds_mul_gen_pow]

/-- **The iterations `j ..< j + m` in order are a run of the rounds**: from the sponge the
chain's cell `2j` names and the claim in cell `2j + 1`, the rounds' words at the cursor, a run of
them, its challenges stored from `alphas·g^j`, and the chain's cells after them holding a pointer
naming the state left and the final claim. -/
theorem rounds_of_roundAt {bits : ℕ} {chain cursor alphas : E} :
    ∀ (m j : ℕ) (fs claim : E) (S : KeccakState), LoadHolds rd chain (2 * j) fs →
      LoadHolds rd chain (2 * j + 1) claim → PtrOf rd fs S →
      (∀ i, j ≤ i → i < j + m → RoundAt bits rd chain cursor alphas (gen ^ i)) →
      ∃ rounds : List (E × E × E), rounds.length = m ∧
        ReadsAt rd (cursor * gen ^ (roundLen bits * j)) (foldWords bits rounds) ∧
        ∃ out, foldRun bits rounds S claim = some out ∧
          (∀ i < m, LoadHolds rd alphas (j + i) (out.1.getD i 0)) ∧
          ∃ fs', LoadHolds rd chain (2 * (j + m)) fs' ∧ PtrOf rd fs' out.2.2 ∧
            LoadHolds rd chain (2 * (j + m) + 1) out.2.1
  | 0, j, fs, claim, S, hfs, hclaim, hS, _ =>
    ⟨[], rfl, readsAt_nil _ _, _, rfl, fun i hi ↦ absurd hi (Nat.not_lt_zero _), fs, hfs, hS,
      hclaim⟩
  | m + 1, j, fs, claim, S, hfs, hclaim, hS, hall => by
    obtain ⟨fs0, claim0, fs1, claim1, l0, l1, l2, l3, hround⟩ := hall j le_rfl (by omega)
    rw [chain_load] at l0 l1 l2 l3
    obtain rfl := loadHolds_unique l0 hfs
    obtain rfl := loadHolds_unique l1 hclaim
    obtain ⟨r, hreads, c, S', hstep, hS', rfl, hc⟩ := hround S hS
    rw [cursorAt_gen_pow] at hreads
    rw [loadHolds_mul_gen_pow] at hc
    obtain ⟨rounds, hlen, hrs, out, hrun, hloads, fs', hfs', hptr, hclaim'⟩ :=
      rounds_of_roundAt m (j + 1) fs1 _ S' (by rw [Nat.mul_succ]; exact l2)
        (by rw [Nat.mul_succ]; exact l3) hS' (fun i h1 h2 ↦ hall i (by omega) (by omega))
    refine ⟨r :: rounds, by rw [List.length_cons, hlen], ?_, _, foldRun_cons hstep hrun, ?_, fs',
      ?_, hptr, ?_⟩
    · rw [foldWords_cons]
      refine readsAt_append.mpr ⟨hreads, ?_⟩
      rw [length_roundWords, mul_assoc, ← pow_add, ← Nat.mul_succ]
      exact hrs
    · intro i hi
      rcases i with _ | i
      · exact hc
      · have := hloads i (by omega)
        rwa [show j + 1 + i = j + (i + 1) by ring] at this
    · rw [show j + (m + 1) = j + 1 + m by ring]
      exact hfs'
    · rw [show j + (m + 1) = j + 1 + m by ring]
      exact hclaim'

/-! ## The function -/

/-- **What `pcs_fold_rounds__L{bits}(fs0, cursor, claim, alphas, tabs, g^n)` establishes**, `fs0`
naming the sponge `S`: `n` rounds' words at the cursor, their run from `S` and the claim
(`foldRun`, a run of `LeanPcs.foldRounds`, `foldRounds_runsTo`), the challenges at `alphas`; it
returns a pointer naming the state left, the cursor past the words and the final claim. -/
def FoldRoundsOut (bits n : ℕ) (rd : Reader) (S : KeccakState) (cur claim alphas : E)
    (rets : List E) : Prop :=
  ∃ rounds : List (E × E × E), rounds.length = n ∧ ReadsAt rd cur (foldWords bits rounds) ∧
    ∃ (as : List E) (claim' : E) (S' : KeccakState),
      foldRun bits rounds S claim = some (as, claim', S') ∧ ReadsAt rd alphas as ∧
        ∃ p, PtrOf rd p S' ∧ rets = [p, cur * gen ^ (roundLen bits * n), claim']

/-- The loop helper's iterations, soundly: from its relation at `g^k`, the loop ends at the first
`g^m` that is `N`, and every iteration before it holds `RoundAt`. -/
theorem foldLoop_sound {κ : ℕ} (hκ : κ ≤ 32) (hκ11 : 11 ≤ κ) (L : MemoryImage κ)
    (hrd : rd = L.read) {bits : ℕ} {loop : FnId}
    (hl : FnIs loop (osParams 6) (foldLoopBody bits loop))
    (hb : bits = 0 ∨ bits ∈ grindBitsDeployed) {N chain cursor tabs alphas : E}
    (ht : bits ≠ 0 → WinTabs rd tabs) :
    ∀ k, coreProgram.Rel rd loop (gen ^ k :: N :: [chain, cursor, tabs, alphas]) [] →
      ∃ m, k < m ∧ N = gen ^ m ∧ (∀ j, k < j → j < m → gen ^ j ≠ N) ∧
        ∀ j, k ≤ j → j < m → RoundAt bits rd chain cursor alphas (gen ^ j) := by
  obtain ⟨fn, hfind, hps, hbody⟩ := hl
  have hrest : ∀ (σ : Val) (x : E),
      (osParams 6).map σ = x :: N :: [chain, cursor, tabs, alphas] →
      σ (.n 2) = chain ∧ σ (.n 3) = cursor ∧ σ (.n 4) = tabs ∧ σ (.n 5) = alphas := by
    intro σ x h
    have h2 := congrArg (·.getD 2 0) h
    have h3 := congrArg (·.getD 3 0) h
    have h4 := congrArg (·.getD 4 0) h
    have h5 := congrArg (·.getD 5 0) h
    exact ⟨by simpa [osParams, List.range_succ] using h2,
      by simpa [osParams, List.range_succ] using h3,
      by simpa [osParams, List.range_succ] using h4,
      by simpa [osParams, List.range_succ] using h5⟩
  by_cases hb0 : bits = 0
  · rw [foldLoopBody, ite_eq_left hb0, plainLoopBody] at hbody
    subst hb0
    refine loop_sound_flat hfind plainLoopA_flat hbody fun σ x hp hA ↦ ?_
    rw [hps] at hp
    obtain ⟨h2, h3, h4, h5⟩ := hrest σ x hp
    obtain ⟨hr, hc, ha⟩ := plainLoop_step (fun a r hc ↦ (plain_round_holds rd a r).mp hc) hp hA
    rw [h2, h3, h5] at hr
    refine ⟨hr, hc, ?_⟩
    rw [← h2, ← h3, ← h4, ← h5]
    exact ha
  · rw [foldLoopBody, ite_eq_right hb0, grindLoopBody] at hbody
    refine loop_sound_flat hfind (grindLoopA_flat bits) hbody fun σ x hp hA ↦ ?_
    rw [hps] at hp
    obtain ⟨h2, h3, h4, h5⟩ := hrest σ x hp
    obtain ⟨hr, hc, ha⟩ := grindLoop_step hκ hκ11 L hrd (hb.resolve_left hb0) hb0
      (by rw [h4]; exact ht hb0) hp hA
    rw [h2, h3, h5] at hr
    refine ⟨hr, hc, ?_⟩
    rw [← h2, ← h3, ← h4, ← h5]
    exact ha

/-- A specialization whose two bodies are the templates, soundly. -/
theorem foldRounds_sound_of {κ : ℕ} (hκ : κ ≤ 32) (hκ11 : 11 ≤ κ) (L : MemoryImage κ)
    (hrd : rd = L.read) {e : ℕ × FnId × FnId} (he : FoldRoundsIs e)
    (hb : e.1 = 0 ∨ e.1 ∈ grindBitsDeployed) {fs0 cur claim alphas tabs : E} {rets : List E}
    {S : KeccakState} {n : ℕ} (hn : n < ordG) (hS : PtrOf rd fs0 S)
    (ht : e.1 ≠ 0 → WinTabs rd tabs)
    (h : coreProgram.Rel rd e.2.1 [fs0, cur, claim, alphas, tabs, gen ^ n] rets) :
    FoldRoundsOut e.1 n rd S cur claim alphas rets := by
  obtain ⟨bits, name, loop⟩ := e
  obtain ⟨⟨fn, hfind, hps, hbody⟩, hl⟩ := he
  dsimp only at hbody hl hb ht h ⊢
  obtain ⟨σ, hargs, hbd⟩ := (rel_iff_fnSem hfind _ _).mp h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, h5⟩ : σ (.n 0) = fs0 ∧ σ (.n 1) = cur ∧ σ (.n 2) = claim ∧
      σ (.n 3) = alphas ∧ σ (.n 4) = tabs ∧ σ (.n 5) = gen ^ n := by
    simpa [hps, osParams, List.range_succ] using hargs
  rw [hbody, foldRoundsBody, holdsList_append] at hbd
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons, List.map_nil,
    true_and] at hbd
  obtain ⟨-, -, -, l0, l1, e10, e11, e12, -, hcall, e13, e14, hend⟩ := hbd
  -- The iterations: none at `n = 0`, else the loop behind its guard.
  have hall : ∀ j, 0 ≤ j → j < 0 + n →
      RoundAt bits rd (σ (.n 9)) (σ (.n 1)) (σ (.n 3)) (gen ^ j) := by
    intro j _ hj
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · omega
    · refine loop_guarded (B := RoundAt bits rd (σ (.n 9)) (σ (.n 1)) (σ (.n 3)))
        (rest := [σ (.n 9), σ (.n 1), σ (.n 4), σ (.n 3)]) hn0 hn h5
        (foldLoop_sound hκ hκ11 L hrd hl hb ht) (fun hne ↦ ?_) j (by omega)
      have := hcall (by rw [e11, e10, word_one]; exact hne)
      rwa [e12, word_one] at this
  obtain ⟨rounds, hlen, hreads, out, hrun, hloads, fs', hfs', hptr, hclaim'⟩ :=
    rounds_of_roundAt n 0 _ _ S l0 l1 hS hall
  rw [Nat.mul_zero, pow_zero, mul_one] at hreads
  rw [Nat.zero_add] at hfs' hclaim'
  have hreadsA : ReadsAt rd (σ (.n 3)) out.1 := fun k hk ↦ by
    have := hloads k (by rw [← hlen, ← length_foldRun hrun]; exact hk)
    rwa [Nat.zero_add, List.getD_eq_getElem _ _ hk] at this
  have hchain : σ (.n 14) = σ (.n 9) * gen ^ (2 * n) := by
    rw [e14, e13, h5, ← pow_add, ← two_mul]
  refine ⟨rounds, hlen, hreads, out.1, out.2.1, out.2.2, hrun, hreadsA, fs', hptr, ?_⟩
  by_cases hb0 : bits = 0
  · rw [ite_eq_left hb0] at hend
    simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons, List.map_nil] at hend
    obtain ⟨e15, e16, l17, e18, l19, rfl⟩ := hend
    rw [hchain, loadHolds_mul_gen_pow] at l17 l19
    rw [loadHolds_unique l17 hfs', loadHolds_unique l19 hclaim', e18, e16, e15, h5, roundLen,
      ite_eq_left hb0, ← pow_add, ← two_mul]
  · rw [ite_eq_right hb0] at hend
    simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons, List.map_nil] at hend
    obtain ⟨e15, e16, e17, l18, e19, l20, rfl⟩ := hend
    rw [hchain, loadHolds_mul_gen_pow] at l18 l20
    rw [loadHolds_unique l18 hfs', loadHolds_unique l20 hclaim', e19, e17, e16, e15, h5, roundLen,
      ite_eq_right hb0, ← pow_add, ← pow_add, show n + n + n = 3 * n by ring]

/-- **`pcs_fold_rounds` is sound**, at every specialization: on a memory image of `2^κ` words,
`11 ≤ κ ≤ 32`, with `rounds_g = g^n` for `n` below the order of `g` and, when the level grinds,
the window table at `tabs`, its relation through a pointer naming `S` gives `FoldRoundsOut`. -/
theorem pcs_fold_rounds_sound : ∀ e ∈ foldRoundsTable, ∀ {κ : ℕ} (L : MemoryImage κ), κ ≤ 32 →
    11 ≤ κ → ∀ (rd : Reader), rd = L.read → ∀ {fs0 cur claim alphas tabs : E} {rets : List E}
      {S : KeccakState} {n : ℕ}, n < ordG → PtrOf rd fs0 S → (e.1 ≠ 0 → WinTabs rd tabs) →
      coreProgram.Rel rd e.2.1 [fs0, cur, claim, alphas, tabs, gen ^ n] rets →
        FoldRoundsOut e.1 n rd S cur claim alphas rets :=
  fun e he _ L hκ hκ11 _ hrd _ _ _ _ _ _ _ _ hn hS ht h ↦
    foldRounds_sound_of hκ hκ11 L hrd (foldRoundsTable_ok e he) (foldRoundsTable_bits e he) hn hS
      ht h

end
end LeanVM.Guest.B1.Pcs
