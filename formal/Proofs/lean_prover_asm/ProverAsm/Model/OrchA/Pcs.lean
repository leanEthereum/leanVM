module

public import ProverAsm.Model.OrchA.Layout
public import ProverAsm.Model.Merkle.Ood.Commit
public import ProverAsm.Model.Merkle.Ood.Sample

/-!
# The commitment's contracts, from `commit_keeping`'s and `ood_sample`'s models

The orchestration's contracts on `pcs::commit`'s callees (`Stages.whirCommit`, `oodSample`): the
committed matrix is the specification's word of the witness's stack (`stackWordFast`), and the
out-of-domain sample `oodFast`.

The glue: the Rust's stack `q` is `n_lanes ≤ 64` whole lane blocks of the specification's stack,
which is zero past them (`StackCut`, `witness::alloc_stack`'s `committed_len`).
`Callees.whirCommit` is `whirCommitA`, the rows `commit_keeping` hashes (`Merkle.encodeBuf`, each
behind `64 - row_words` zero words, `Merkle.stackWord_eq`); `Callees.oodSample` is `oodSampleA`,
the OOD model (`Merkle.oodSample_eq`) with `mle_eval_par`'s meaning `MleSpec`.
-/

namespace ProverAsm.Model.OrchA

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol.Verifier
open LeanVM.Extraction LeanVM.Protocol.Compile ProverAsm.Model.Orch

@[expose] public section

variable {T : Types}

/-- **The Rust's stack `q` cuts the specification's `stack` of `2^μ` words**: `n ≤ 64` whole lane
blocks of `2^(μ-6)` words, `stack` agreeing with `q` (zero past it). -/
def StackCut (q stack : Array K) (μ : Nat) : Prop :=
  ∃ n ≤ 64, q.size = n * 2 ^ (μ - 6) ∧ ∀ i, stack.getD i 0 = q.getD i 0

/-! ## The commitment -/

/-- **`whir::commit`'s matrix** (`Callees.whirCommit`) at the stack's log-size `μ` and the rate
`ρ`: row `p` of the codeword `commit_keeping` encodes, behind `64 - row_words` zero words, as its
builder hashes it; no row past the codeword's `2^(μ-6+ρ)`. -/
def whirCommitA (q : Array K) (μ ρ : Nat) : Word := fun p ↦
  let nLanes := q.size >>> (μ - 6)
  let rowWords := Merkle.rowWordsOf nLanes
  if p < 2 ^ (μ - 6 + ρ) then
    List.replicate (64 - rowWords) 0 ++ (List.range rowWords).map fun lane ↦
      Merkle.encodeBuf (Ntt.AdditiveNtt.standard (μ - 6 + ρ)) q nLanes rowWords (μ - 6) ρ p lane
  else List.replicate 64 0

theorem size_ntt (tws : Array (Array K)) (κ R : Nat) (msg : Array K) :
    (ntt tws κ R msg).size = 2 ^ (κ + R) := by
  unfold ntt
  suffices ∀ i (a : Array K), a.size = 2 ^ (κ + R) → (ntt.go tws κ R i a).size = 2 ^ (κ + R) from
    this κ _ (by simp)
  intro i
  induction i with
  | zero => intro a h; exact h
  | succ i ih =>
    intro a _
    rw [ntt.go]
    exact ih _ (by simp [nttStage, nttStage.nttStageAt])

/-- Past the codeword, the specification's word is zero. -/
theorem stackWordFast_out (μ R : Nat) (stack : Array K) {p : Nat} (hp : 2 ^ (μ - 6 + R) ≤ p) :
    stackWordFast μ R stack p = List.replicate 64 0 := by
  show ((List.range 64).map fun u ↦ ((stackCodes μ R stack).getD u #[]).getD p 0).reverse = _
  have : ∀ u ∈ List.range 64, ((stackCodes μ R stack).getD u #[]).getD p 0 = 0 := by
    intro u hu
    rw [Merkle.getD_stackCodes μ R stack (List.mem_range.1 hu), Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_none (by rw [size_ntt]; omega)]
    rfl
  rw [List.map_congr_left this]
  simp

/-- **The commitment's word** (`Stages.whirCommit`): `commit_keeping`'s rows are the
specification's word of the stack, on a stack of `2^μ` words, `μ - 6 + ρ ≤ 63`. -/
theorem whirCommitA_eq {q stack : Array K} {μ : Nat} (ρ : Nat) (hcut : StackCut q stack μ)
    (hN : μ - 6 + ρ ≤ 63) : whirCommitA q μ ρ = stackWordFast μ ρ stack := by
  obtain ⟨n, hn, hsize, hpre⟩ := hcut
  have hlanes : q.size >>> (μ - 6) = n := by
    rw [Nat.shiftRight_eq_div_pow, hsize, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  obtain ⟨h1, h2⟩ := Merkle.rowWordsOf_bounds hn
  funext p
  unfold whirCommitA
  dsimp only
  rw [hlanes]
  split
  · rename_i hp
    exact (Merkle.stackWord_eq hsize hpre hN h1 h2 hp).symm
  · rename_i hp
    exact (stackWordFast_out μ ρ stack (by omega)).symm

/-! ## The out-of-domain sample -/

/-- **`mle_eval_par`'s meaning**: a stack's multilinear at `z`, the stack zero-padded to
`2^|z|` words. -/
def MleSpec (mle : Array K → List E → E) : Prop :=
  ∀ q z, mle q z = mleK (Array.ofFn (n := 2 ^ z.length) fun i ↦ q.getD i 0) z

/-- **`pcs::ood::ood_sample` as the orchestration calls it** (`Callees.oodSample`): the OOD model,
its claim as the orchestration's. -/
def oodSampleA (mle : Array K → List E → E) (q : Array K) (μ : Nat) : Script Orch.StackClaim :=
  (Merkle.oodSample mle q μ).map fun c ↦ ⟨c.offset, c.lowPoint, c.value⟩

/-- **The out-of-domain sample** (`Stages.oodSample`) on a stack of `2^μ` words. -/
theorem oodSampleA_eq {mle : Array K → List E → E} (hmle : MleSpec mle) {q stack : Array K}
    {μ : Nat} (hcut : StackCut q stack μ) (hsize : stack.size = 2 ^ μ) :
    oodSampleA mle q μ = (oodFast μ stack).map fun ood ↦ ⟨0, ood.1, ood.2⟩ := by
  obtain ⟨-, -, -, hpre⟩ := hcut
  rw [oodSampleA, Merkle.oodSample_eq mle q stack μ hsize hpre (fun z _ ↦ hmle q z)]
  simp only [Script.map, Script.bind_assoc]
  rfl

/-! ## The witness's stack -/

private theorem size_fold {n : Nat} (f : (i : Nat) → i < n → Array K → Array K)
    (hf : ∀ i h s, (f i h s).size = s.size) (s : Array K) : (Nat.fold n f s).size = s.size := by
  induction n generalizing s with
  | zero => rw [Nat.fold_zero]
  | succ n ih => rw [Nat.fold_succ, hf]; exact ih _ (fun i h s ↦ hf i _ s) s

private theorem size_foldl {α : Type} (f : Array K → α → Array K)
    (hf : ∀ s x, (f s x).size = s.size) (l : List α) (s : Array K) :
    (l.foldl f s).size = s.size := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih => rw [List.foldl_cons, ih, hf]

/-- **The specification's stack has `2^stackLog` words.** -/
theorem stackArray_size (layout : LeanVM.Protocol.Verifier.Layout) (cols : Array (Array K)) :
    (stackArray layout cols).size = 2 ^ layout.stackLog := by
  unfold stackArray
  rw [size_foldl _ (fun s x ↦ ?_), Array.size_replicate]
  rcases x with ⟨_ | p, col⟩
  · rfl
  · exact size_fold _ (fun i h s ↦ by simp) s

/-- **A witness's stack has `2^stackLog` words.** -/
theorem witness_stack_size {prog : LeanIsaProgram} {input : PublicInput}
    {t : LeanVM.Semantics.Execution prog} {W : LeanVM.Prover.Witness}
    (h : witness? prog input t = some W) : W.stack.size = 2 ^ W.layout.stackLog := by
  unfold witness? at h
  split at h
  · dsimp only at h
    split at h
    · split at h
      · obtain ⟨layout, -, rfl⟩ := Option.map_eq_some_iff.1 h
        exact stackArray_size _ _
      · cases h
    · cases h
  · cases h

/-! ## The contracts -/

/-- **The commitment's contracts** (`Stages.whirCommit`, `oodSample`): given that the
orchestration's `whir::commit` and `ood_sample` are lane A's models (`hwhir`, `hood`, with
`mle_eval_par`'s meaning `hmle`), that the witness build's stack cuts the witness's (`hq`, the
witness build's model), a stack of at most `2^maxLogStack` words (`prove_execution`'s check) and a
rate of at most `4` (`cpu::prove`'s). -/
theorem commit_of (C : Callees T) (hwhir : C.whirCommit = whirCommitA)
    {mle : Array K → List E → E} (hood : C.oodSample = oodSampleA mle) (hmle : MleSpec mle)
    {prog : LeanIsaProgram} {input : PublicInput} {t : LeanVM.Semantics.Execution prog}
    {W : LeanVM.Prover.Witness} (hW : witness? prog input t = some W) {w : Orch.Witness T}
    (hq : StackCut w.q W.stack W.layout.stackLog) (hμ : W.layout.stackLog ≤ Whir.maxLogStack)
    {ρ : Nat} (hρ : ρ ≤ 4) :
    C.whirCommit w.q W.layout.stackLog ρ = stackWordFast W.layout.stackLog ρ W.stack ∧
      C.oodSample w.q W.layout.stackLog =
        (oodFast W.layout.stackLog W.stack).map fun ood ↦ ⟨0, ood.1, ood.2⟩ := by
  have : Whir.maxLogStack = 30 := rfl
  rw [hwhir, hood]
  exact ⟨whirCommitA_eq ρ hq (by omega), oodSampleA_eq hmle hq (witness_stack_size hW)⟩

end

end ProverAsm.Model.OrchA
