/-
  LeanVM.Guest.B1.LeanPcs.HashExact

  The leanPCS hash functions that continue a state from memory, exact where that state is one.
-/

module

public import LeanVM.Guest.Exact.State
public import LeanVM.Guest.B1.LeanPcs.HashFns
import LeanVM.Guest.B1.Common.Family
import LeanVM.Guest.B1.Common.Find
import LeanVM.Core.Value.Bits
import LeanVM.Core.Value.FieldBits
import LeanVM.Core.Value.Tower
import LeanVM.KernelRfl

/-!
# `lean_pcs_shake`'s callees, exact

A function of these that splits the cell two blocks share is exact only where the words of `8` bytes its `KECCAK`s add to
the two halves are such words (`Guest/Exact/State.lean`):

* `lean_pcs_absorb_pair` adds word `8` of the state at its second argument (`pair_exact`);
* `lean_pcs_absorb`'s loop passes it the state of its record, so it is exact on a chain of states (`absorbLoop_exact`);
* `lean_pcs_shake_tail` adds word `8` of the state at its first argument and, where the message ends in the shared cell
  (`sel = 9`), the pad's high half (`tail_exact`).

`lean_pcs_absorb`, `lean_pcs_shake` and their callers write or compute these words: a tree of theirs is exact by its own
hints and its callees' trees (`HashPlaced`, `StatementPlaced`, `ClaimPlaced`).
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Guest.Memory LeanVM.Core.Memory
open LeanVM.Core.Value LeanVM.Core.Value.Keccak LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1 LeanVM.Guest.B1.Digest

@[expose] public section

/-- A record that holds a state has a word `8` of `8` bytes. -/
theorem state8_of_recState {rd : Reader} {p : E} {S : KeccakState} (h : RecState rd p S) : State8 rd p :=
  .of_load (h.load (by decide)) (wordHolds_eight_iff.mpr ⟨limb2_cellN S false 8, rfl⟩)

/-! ## The pair of blocks -/

/-- `lean_pcs_absorb_pair` is exact where its record's word `8` holds `8` bytes. -/
theorem pair_exact : ExactWhen fn_idx% «lean_pcs_absorb_pair» (StateArg 1) :=
  exactWhen_leaf (j := idx% «lean_pcs_absorb_pair») (by decide +kernel) (by decide +kernel)

/-! ## The loop over the pairs -/

/-- `lean_pcs_absorb`'s loop at the counter `g^k`, `k < p`, on a chain whose records `0 ..< p` have a word `8` of `8`
bytes. -/
def ChainArg (rd : Reader) (args : List E) : Prop :=
  ∃ k p, k < p ∧ args.getD 0 0 = gen ^ k ∧ args.getD 1 0 = gen ^ p ∧
    ∀ j < p, State8 rd (args.getD 3 0 * gen ^ (keccakState * j))

/-- The loop's statements but its return. -/
private noncomputable def loopStmts : List Stmt := (fn% «lean_pcs_absorb_loop0»).body.dropLast

/-- The loop's calls: the pair at the record `chain·x^13`, and the loop at `x·g` where `x·g + pairs_g` is not zero. -/
private noncomputable def loopCallOk : Stmt → Bool
  | .atom _ => true
  | .call f args _ => f == fn_idx% «lean_pcs_absorb_pair» && args.length == 2 &&
      monoIs (Stmt.runAtoms loopStmts) (args.getD 1 default) (.n 3) (.n 0) keccakState
  | .callIf x f args => f == fn_idx% «lean_pcs_absorb_loop0» && decide (args.tail = [.n 1, .n 2, .n 3]) &&
      genMulOk (Stmt.runAtoms loopStmts) (args.headD default) (.n 0) &&
      match addOf (Stmt.runAtoms loopStmts) x with
      | some (a, b) => genMulOk (Stmt.runAtoms loopStmts) a (.n 0) && decide (b = .n 1)
      | none => false
  | _ => false

private theorem loop_calls : loopStmts.all loopCallOk = true ∧ loopStmts.all Digest.Stmt.flat = true ∧
    Stmt.blockPinOk isComputed pinsAll [] (fn% «lean_pcs_absorb_loop0»).body = true := by decide +kernel

/-- **`lean_pcs_absorb`'s loop is exact on a chain of states.** -/
theorem absorbLoop_exact : ExactWhen fn_idx% «lean_pcs_absorb_loop0» ChainArg := by
  refine exactWhen_node (find% «lean_pcs_absorb_loop0») fun rd σ es vs kids hw hes _ hA ↦
    ⟨exact_of_pins loop_calls.2.2 hw hes rd, fun c hc ht ↦ ?_⟩
  have hb : (fn% «lean_pcs_absorb_loop0»).body = loopStmts ++ [.ret []] := by kernel_rfl
  have hp : (fn% «lean_pcs_absorb_loop0»).params = [.n 0, .n 1, .n 2, .n 3] := by kernel_rfl
  rw [hp] at hA
  obtain ⟨k, p, hk, h0, h1, h8⟩ := hA
  replace h0 : σ (.n 0) = gen ^ k := h0
  replace h1 : σ (.n 1) = gen ^ p := h1
  replace h8 : ∀ j < p, State8 rd (σ (.n 3) * gen ^ (keccakState * j)) := h8
  have hat : ∀ a ∈ Stmt.runAtoms loopStmts, a.Holds rd σ := fun a ha ↦ by
    have e : Stmt.runAtoms (fn% «lean_pcs_absorb_loop0»).body = Stmt.runAtoms loopStmts := by kernel_rfl
    rw [← e] at ha
    exact hes (.atom a) (by simpa [hw, Out.evs] using runAtoms_mem (σ := σ) _ (by rw [hw]; simp) a ha)
  obtain ⟨s, hs, hcs⟩ := calls_flat (σ := σ) (vs := []) loopStmts loop_calls.2.1 (by rw [← hb, hw]; exact hc)
  have hok := List.all_eq_true.mp loop_calls.1 s hs
  cases s with
  | call f args rets =>
    obtain rfl : c = _ := hcs
    simp only [loopCallOk, Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨rfl, hl⟩, hm⟩ := hok
    refine .inr ⟨_, pair_exact, ?_⟩
    have hs := monoIs_sound hm hat
    rw [h0, ← pow_mul, Nat.mul_comm] at hs
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hl
    show State8 rd (σ b)
    rw [show σ b = _ from hs]
    exact h8 k hk
  | callIf x f args =>
    obtain rfl : c = _ := hcs
    simp only [loopCallOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨rfl, htl⟩, hg⟩, hx⟩ := hok
    split at hx
    · rename_i a b hab
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
      obtain ⟨ha, rfl⟩ := hx
      rcases args with _ | ⟨n, l⟩
      · simp at htl
      obtain rfl : l = _ := htl
      have hn : σ n = gen ^ (k + 1) := (genMul_sound hg hat).trans (by rw [h0, pow_succ])
      have hne : k + 1 ≠ p := fun e ↦ by
        refine of_decide_eq_true ht ?_
        rw [addOf_sound hab hat, genMul_sound ha hat, h0, h1, ← pow_succ, e]
        exact e_add_eq_zero_iff.mpr rfl
      exact .inl ⟨rfl, k + 1, p, by omega, hn, h1, h8⟩
    · exact absurd hx (by simp)
  | dispatch => simp [loopCallOk] at hok
  | _ => exact hcs.elim

/-! ## The tails -/

/-- The words `pad·y⁻¹` a tail computes, `pad` its third argument. -/
private def padHigh (as : List Atom) : List V := as.filterMap fun a ↦ match a with
  | .mul d p k => if p = .n 2 ∧ Atom.const k (word 1 0 1) ∈ as then some d else none
  | _ => none

/-- The words of `8` bytes the tail `s` adds to the shared cell's halves. -/
private def tailWs (s : ℕ) (as : List Atom) : List V := loads8 as (.n 0) ++ if s = 9 then padHigh as else []

/-- What the tail `s` asks of its arguments: the word `8` of its record holds `8` bytes, and so does the pad's high half
where the message ends in the cell the last two blocks share. -/
def TailArg (s : ℕ) (rd : Reader) (args : List E) : Prop :=
  State8 rd (args.getD 0 0) ∧ (s = 9 → WordHolds 8 (args.getD 2 0 * y⁻¹))

private theorem tails_pinned : coreRunB (idxs% «lean_pcs_shake_tail__L» 0 18) (stailFns.getD · 0) (fun s fn ↦
    decide (fn.params = [.n 0, .n 1, .n 2]) && (Stmt.blockCallees fn.body).isEmpty &&
      Stmt.blockPinOk isComputed (pinsWith (tailWs s (Stmt.runAtoms fn.body))) [] fn.body) = true := by
  decide +kernel

/-- **Every `lean_pcs_shake_tail__L{s}` is exact** where its record and its pad are as `TailArg` asks. -/
theorem tail_exact {s : ℕ} (hs : s < leanPcsTails) : ExactWhen (stailFns.getD s 0) (TailArg s) := by
  obtain ⟨fn, hf, hok⟩ := coreRunB_find tails_pinned hs
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hok
  obtain ⟨⟨hp, hc⟩, hpin⟩ := hok
  refine exactWhen_node hf fun rd σ es vs kids hw hes _ hA ↦
    ⟨exact_of_pinsWith hpin hw hes (fun v hv ↦ ?_) rd, fun c hc' _ ↦ ?_⟩
  · rw [hp] at hA
    obtain ⟨h8, h9⟩ := hA
    have hat : ∀ a ∈ Stmt.runAtoms fn.body, a.Holds rd σ := fun a ha ↦
      hes (.atom a) (by simpa [hw, Out.evs] using runAtoms_mem (σ := σ) fn.body (by rw [hw]; simp) a ha)
    rcases List.mem_append.mp hv with hv | hv
    · exact loads8_holds hat h8 v hv
    · split at hv
      · obtain ⟨a, ha, hd⟩ := List.mem_filterMap.mp hv
        cases a with
        | mul d p k =>
          simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hd
          obtain ⟨⟨rfl, hk⟩, rfl⟩ := hd
          have e : σ d = σ (.n 2) * σ k := hat _ ha
          have ek : σ k = word 1 0 1 := hat _ hk
          rw [e, ek, show (word 1 0 1 : E) = y⁻¹ by rw [y_inv]; rfl]
          exact h9 ‹_›
        | _ => simp at hd
      · simp at hv
  · have := walk_callees (σ := σ) fn.body (by rw [hw]; exact hc')
    rw [hc] at this
    exact (List.not_mem_nil this).elim

end
end LeanVM.Guest.B1.LeanPcs
