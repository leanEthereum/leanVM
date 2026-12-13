/-
  Guest.Child.Accepted

  The layout a child's proof announces: one `buildLayout` gives, of stack log at least `20`.
-/

module

public import Guest.AcceptableChild
public import Zkvm.Verifier.Phases
import Zkvm.FiatShamir.WithHashBridge
import Guest.Functions.VerifySub.Sizes
import Guest.Functions.Placement.Kappas
public import Zkvm.Verifier.Claims
public import Guest.Functions.Placement.InterfaceP

/-!
# The stack log of a child the verifier accepts

A child whose proof the deferring verifier accepts has a stack log of at least `20`
(`stackLog_ge_of_buildLayout`): every layout the verifier reads for a bytecode of `2^23` words
(`built_of_announced`) stacks the memory's three columns and the bytecode's `2^19`-word column,
more than `2^19` words. With the scalars' bound (`childStream_le`) and the openings' agreement,
that makes it a child the guest program accepts (`Child/Agree.lean`).
-/

namespace LeanVM.Guest.Child

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile Iop Common
  Common.Parameters Common.Transcript
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash LeanVM.Node
open LeanVM.Guest.Completeness LeanVM.Protocol.Verifier.Claims

@[expose] public section

/-! ## The announced layout -/

/-- **Every value a program returns, run, satisfies what every value it can return does.** -/
theorem runWithHash_of_allRet {α : Type} {P : α → Prop} (H : Bytes → Id Digest256)
    (F : KeccakState → Id KeccakState) {p : VerifierProgram α} (hp : AllRet p P) :
    ∀ {s : VerifierProgramState} {r : α × VerifierProgramState},
      Snark.runWithHash (m := Id) H F p s = some r → P r.1 := by
  induction hp with
  | ret h =>
    intro s r e
    obtain rfl := Option.some.inj e
    exact h
  | fail => intro s r e; cases e
  | read _ ih =>
    intro s r e
    obtain ⟨x, rest, -, -, e⟩ := (Snark.runWithHash_read_eq_some_iff H F _ s r).mp e
    exact ih x e
  | @sample k _ ih =>
    intro s r e
    exact ih (Id.run (squeeze F s.sponge)).1
      (s := { s with sponge := (Id.run (squeeze F s.sponge)).2 }) e
  | grind _ ih =>
    intro s r e
    obtain ⟨n, rest, -, -, -, e⟩ := (Snark.runWithHash_grind_eq_some_iff H F _ _ s r).mp e
    exact ih e
  | commit _ ih =>
    intro s r e
    obtain ⟨x0, x1, b0, b1, -, -, -, e⟩ :=
      (Snark.runWithHash_commit_eq_some_iff H F _ _ _ _ s r).mp e
    exact ih e
  | query _ ih =>
    intro s r e
    obtain ⟨_, _, _, _, ops, rest, -, -, e⟩ :=
      (Snark.runWithHash_query_eq_some_iff H F _ _ _ s r).mp e
    exact ih _ e

/-- Every value `readAnnouncedSizes` returns has a layout `buildLayout` gives. -/
theorem allRet_readSizes_built (bytecode : List K) :
    AllRet (readAnnouncedSizes bytecode) fun x ↦
      ∃ logMemory tableRows, buildLayout bytecode logMemory tableRows = some x.1 := by
  rw [readAnnouncedSizes_eq]
  refine AllRet.bind (fun _ _ ↦ ?_) _ (allRet_true _)
  exact AllRet.mono (fun _ hx ↦ ⟨_, _, (sizesOf_spec hx).layout⟩) (allRet_liftOption _)

/-- **The layout a proof announces is one `buildLayout` gives.** -/
theorem built_of_announced {bytecode : List K} {proof : Proof} {layout : Layout} {r : ℕ}
    (h : announcedLayoutAndRate bytecode proof = some (layout, r)) :
    ∃ logMemory tableRows, buildLayout bytecode logMemory tableRows = some layout := by
  unfold announcedLayoutAndRate at h
  rw [runPure_eq_withHash] at h
  obtain ⟨⟨x, s'⟩, hrun, hx⟩ := Option.map_eq_some_iff.mp h
  subst hx
  exact runWithHash_of_allRet _ _ (allRet_readSizes_built bytecode) hrun

/-- The guest's first four columns are committed: the memory's three and the bytecode's. -/
theorem committedCols_take : (Functions.Tables.committedCols Functions.Tables.nGlobalCols).take 4 = [0, 1, 2, 3] := by
  decide +kernel

/-- **A layout of a bytecode of `2^23` words stacks more than `2^19` words**, so its stack log is
at least `20`: its bytecode column alone has `2^19`. -/
theorem stackLog_ge_of_buildLayout {bytecode : List K} (hbl : bytecode.length = 2 ^ 23)
    {logMemory : ℕ} {tableRows : List ℕ} {layout : Layout}
    (h : buildLayout bytecode logMemory tableRows = some layout) :
    Coverage.minChildStackLog ≤ layout.stackLog := by
  have hls : log2Strict bytecode.length = some 23 := by rw [hbl]; decide
  have hc : 1 ≤ logMemory ∧ logMemory ≤ 30 ∧ tableRows.all (· ≤ 2 ^ 30) ∧
      tableRows.length = tables.length := by
    have h' := h
    unfold buildLayout minLogMem maxLogMem at h'
    rw [hls] at h'
    simp only at h'
    split_ifs at h' with hc
    · exact ⟨hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.2⟩
  obtain ⟨hlm1, hlm30, hrows, hlen⟩ := hc
  rw [Functions.VerifySub.buildLayout_eq hbl hlm1 hlm30 (by rw [hlen]; rfl) (by simpa using hrows),
    Option.some.injEq] at h
  subst h
  rw [Functions.VerifySub.stackLog_eq hbl]
  refine le_trans ?_ (le_max_right _ _)
  generalize Functions.Tables.tableHeightsOf tableRows = hs
  have hlen' := Functions.Tables.columnKappas_length logMemory 19 hs
  have hcols : Functions.Tables.committedCols Functions.Tables.nGlobalCols =
      [0, 1, 2, 3] ++ (Functions.Tables.committedCols Functions.Tables.nGlobalCols).drop 4 := by
    conv_lhs => rw [← List.take_append_drop 4 (Functions.Tables.committedCols Functions.Tables.nGlobalCols)]
    rw [committedCols_take]
  have htot : 2 ^ 19 < Functions.Tables.stackTotal (columnKappas logMemory 19 hs) := by
    unfold Functions.Tables.stackTotal Functions.Tables.committedKappas
    rw [hlen', hcols]
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, columnKappas, List.cons_append, List.getD_cons_zero, List.getD_cons_succ]
    have := Nat.two_pow_pos logMemory
    omega
  by_contra hlt
  have hle := Functions.VerifySub.le_pow_of_log2Ceil
    (r := Functions.Tables.stackTotal (columnKappas logMemory 19 hs)) (k := 19)
    (by unfold Coverage.minChildStackLog at hlt; omega)
  omega

end
end LeanVM.Guest.Child
