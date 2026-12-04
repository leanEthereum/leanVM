/-
  Rv64mcFaithful.ProofF.Walk.Obligations.Bool

  **What `BoolVerdict` needs of `walk` and `main` beyond their contracts**: that on a decodable input below `2^24`
  words `walk` neither panics (`walkFail`) nor needs more than `verifyBound` (`walkP`), so that `main`'s stop
  `MainStopC` reduces to `MainDecodeSpecT`'s (`MainC.toDecodeSpec`), which `MainDecodeSpecT.stopB` takes to
  `BoolVerdict`'s abort clause. Off the soundness path: `SafeVerdict` reads neither.

  **No panic** (`WalkNoFailObligation`, owed by E). By `walkFail`'s disjuncts, in program order:
  * the transcript calls' `Fail`s (`nextScalarsFail`, `readOodFail`, `grindFail`, `ring_switch`'s `grindFail 13`):
    excluded where the sponge holds no ground (`Shared/Lemmas/TranscriptFail.lean`: `not_nextScalarsFail`,
    `not_grindFail`), which every stage before a grind leaves;
  * `VerifyBusBalanceFail`: `VbbNoFailObligation`, with `EvaluateNewObligation`, `FormsIndexObligation`,
    `LayoutBlocksObligation`, `JumpWidthObligation` and `NextScalarsLengthObligation` (B's statements,
    `Bus/Obligations/Defs.lean`; the last two are proved below);
  * `tablePhaseFail`: the grind's as above, `dot`'s at `powers`' length (`xp.drop nC` is three long against the bus's
    three totals), `TableSumcheckFail`'s with `FormsIndexObligation`;
  * `walk`'s own Rust-only panics: `Memory0VarsObligation` (`publicFail`) and `EvalsShapeObligation` (`keccakFail`'s
    first two disjuncts);
  * `vkFail`: excluded at depth `12` (K's `not_vkFail'`, `keccak_depth`);
  * `ExtendClaimsFail`: `ExtendColumnsObligation`;
  * `vsoFail`: a Model lemma owed by W, `¬ vsoFail` at the transcript, root and stack claims `walk` passes (its
    `levelsFail` has panics beyond the transcript's; no such lemma exists yet).

  **The budget** (`WalkBudgetObligation`): `Walk/Budget.lean`'s owed bounds, which give `walkP_le`.

  ## Main definitions

  * `WalkNoFailObligation`, `Memory0VarsObligation`, `EvalsShapeObligation`, `ExtendColumnsObligation`,
    `WalkBudgetObligation`

  ## Main results

  * `nextScalarsLength`, `jumpWidth`: two of B's obligations, closed
  * `bytecode_lt`: the bytecode of a decodable input below `2^24` words has fewer than `2^24` words
  * `not_walkStopAt`, `MainC.toDecodeSpec`
-/

import Rv64mcFaithful.ProofF.Walk.Budget
import Rv64mcFaithful.ProofF.Main.Defs

namespace Rv64mc.ProofF.Walk.Obligations

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.Heap.Budget LeanVM.Parameters
  LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Rv64mc.ProofF.Walk Rv64mc.ProofF.Main
  Rv64mc.MainDecode
open Rv64mc.ProofF.Shared.Contracts (ExtendClaimsFail)

/-! ## No panic -/

/-- **`walk` does not panic** on a bytecode `Bytecode::new` made from fewer than `2^24` words, whatever the public
input and the proof. -/
def WalkNoFailObligation : Prop :=
  ∀ (words : List (BitVec 64)) (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof),
    words.length < 2 ^ 24 → Model.newRust words = some bc → ¬ walkFail bc pi pf

/-- **`MEMORY_0`'s placement has a variable** on a layout `build_layout` made (`publicFail`). -/
def Memory0VarsObligation : Prop :=
  ∀ (n : Nat) (l : Model.LayoutRust), BuiltFor n l → ∀ m0, l.committed 0 = some m0 → 0 < m0.variableCount

/-- **The table phase returns six or more evaluations, the `KECCAK` row long enough for its output lanes**
(`keccakFail`'s first two disjuncts), on a layout `build_layout` made. -/
def EvalsShapeObligation : Prop :=
  ∀ (n : Nat) (l : Model.LayoutRust) (bus : Model.BusResultRust) (t t' : Model.TState)
    (evs : List (List E × List E)),
    BuiltFor n l → (Model.tablePhaseRust l bus).run t = some (evs, t') →
      Model.opKeccakRust < evs.length ∧
        ∀ pv, evs[Model.opKeccakRust]? = some pv → Model.keccakOutRust + Model.stateLanesRust ≤ pv.2.length

/-- **Every column claim is on a placement** at `extend_desugared`'s call (`ExtendClaimsFail`). -/
def ExtendColumnsObligation : Prop :=
  ∀ (words : List (BitVec 64)) (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof)
    (l : Model.LayoutRust) (rate : Nat) (claims : List ColumnClaim) (cs : List (Model.StackWeightRust × E)),
    Model.newRust words = some bc → stE bc pi pf = some (l, rate, claims, cs) → ¬ ExtendClaimsFail claims l

/-- `next_scalars(n)` returns `n` scalars. -/
theorem nextScalarsLength : Bus.Obligations.NextScalarsLengthObligation :=
  fun n _ _ _ h => Bus.TableSumcheck.nextScalars_length n h

/-- `JUMP`'s width is `14`. -/
theorem jumpWidth : Bus.Obligations.JumpWidthObligation := by
  unfold Bus.Obligations.JumpWidthObligation; decide

/-! ## The budget -/

/-- **Every owed bound of `walkP`** (`Walk/Budget.lean`). -/
def WalkBudgetObligation : Prop :=
  VbbPLe ∧ TsPLe ∧ VkPLe ∧ RingPLe ∧ VsoPLe ∧ WalkOwnPLe ∧ WalkShapes

/-- **The bytecode of a decodable input** below `2^24` words has fewer than `2^24` words. -/
theorem bytecode_lt {words : List Word} {bc : List K} {pi : Digest} {pf : Proof}
    (hd : decodeInput words = some (bc, pi, pf)) (hlen : words.length < maxDecodeWords) :
    (bc.map BF64.toBitVec).length < 2 ^ 24 := by
  have := length_of_decode hd
  rw [List.length_map]
  unfold maxDecodeWords at hlen
  omega

/-! ## `main`'s stop -/

/-- **`walk` does not stop** on a decodable input below `2^24` words, under the obligations. -/
theorem not_walkStopAt (hnf : WalkNoFailObligation) (hb : WalkBudgetObligation) {words : List Word}
    (hlen : words.length < maxDecodeWords) {r' : Reg → Word} : ¬ WalkStopAt words r' := by
  rintro ⟨-, bc, pi, pf, b, hd, hn, hf | hp⟩
  · exact hnf _ b _ _ (bytecode_lt hd hlen) hn hf
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hb
    have := walkP_le h1 h2 h3 h4 h5 h6 h7 (Model.digestBits pi) pf (bytecode_lt hd hlen) hn
    omega

/-- **`main`'s contract gives `MainDecodeSpecT`** under the obligations. -/
theorem MainC.toDecodeSpec {env : EnvH} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : MainC env p i need)
    (hnf : WalkNoFailObligation) (hb : WalkBudgetObligation) : MainDecodeSpecT env p i need := by
  intro he words hlen
  refine (h.post he words hlen).mono_stop fun _ _ _ _ _ hs => ?_
  rcases hs with hs | hs
  · exact hs
  · exact absurd hs (not_walkStopAt hnf hb hlen)

/-! ## Axioms -/

/--
info: 'Rv64mc.ProofF.Walk.Obligations.MainC.toDecodeSpec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms MainC.toDecodeSpec

end Rv64mc.ProofF.Walk.Obligations
