/-
  LeanVM.Guest.Child.Accepted

  The layout a child's proof announces: one `buildLayout` gives, of stack log at least `20`.
-/

module

public import LeanVM.Guest.AcceptableChild
import LeanVM.Protocol.WithHashBridge
import LeanVM.Guest.B1.VerifySub.Sizes
import LeanVM.Guest.B1.Placement.Kappas
public import LeanVM.Protocol.Verifier.Phases
public import LeanVM.Protocol.Verifier.Claims
public import LeanVM.Guest.B1.Placement.InterfaceP

/-!
# The stack log of a child the verifier accepts

A child whose proof the deferring verifier accepts has a stack log of at least `20`
(`stackLog_ge_of_buildLayout`): every layout the verifier reads for a bytecode of `2^23` words
(`built_of_announced`) stacks the memory's three columns and the bytecode's `2^19`-word column,
more than `2^19` words. With the scalars' bound (`childStream_le`) and the openings' agreement,
that makes it a child the guest program accepts (`Child/Agree.lean`).
-/

namespace LeanVM.Guest.Child

open LeanVM.Core LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash LeanVM.Node
open LeanVM.Guest.Completeness LeanVM.Protocol.Verifier.Claims

@[expose] public section

/-! ## The announced layout -/

/-- **Every value a program returns, run, satisfies what every value it can return does.** -/
theorem runWithHash_of_allRet {α : Type} {P : α → Prop} (H : Bytes → Id Digest256)
    (F : KeccakState → Id KeccakState) {p : VerifierProgram α} (hp : AllRet p P) :
    ∀ {s : VerifierProgramState} {r : α × VerifierProgramState},
      Compile.runWithHash (m := Id) H F p s = some r → P r.1 := by
  induction hp with
  | ret h =>
    intro s r e
    obtain rfl := Option.some.inj e
    exact h
  | fail => intro s r e; cases e
  | read _ ih =>
    intro s r e
    obtain ⟨x, rest, -, -, e⟩ := (Compile.runWithHash_read_eq_some_iff H F _ s r).mp e
    exact ih x e
  | @sample k _ ih =>
    intro s r e
    exact ih (Id.run (squeeze F s.sponge)).1
      (s := { s with sponge := (Id.run (squeeze F s.sponge)).2 }) e
  | grind _ ih =>
    intro s r e
    obtain ⟨n, rest, -, -, -, e⟩ := (Compile.runWithHash_grind_eq_some_iff H F _ _ s r).mp e
    exact ih e
  | commit _ ih =>
    intro s r e
    obtain ⟨root, rest, -, -, e⟩ :=
      (Compile.runWithHash_commit_eq_some_iff H F _ _ _ _ s r).mp e
    exact ih e
  | query _ ih =>
    intro s r e
    obtain ⟨_, _, _, _, ops, rest, -, -, e⟩ :=
      (Compile.runWithHash_query_eq_some_iff H F _ _ _ s r).mp e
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

/-- The guest's first five columns are committed: the memory's four and the bytecode's. -/
theorem committedCols_take : (B1.Tables.committedCols B1.Tables.nGlobalCols).take 5 = [0, 1, 2, 3, 4] := by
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
    unfold buildLayout minLogMem maxLogMem maxLogRows maxLogBytecode at h'
    rw [hls] at h'
    simp only at h'
    split_ifs at h' with hc
    · exact ⟨hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.2⟩
  obtain ⟨hlm1, hlm30, hrows, hlen⟩ := hc
  rw [B1.VerifySub.buildLayout_eq hbl hlm1 hlm30 (by rw [hlen]; rfl) (by simpa using hrows),
    Option.some.injEq] at h
  subst h
  rw [B1.VerifySub.stackLog_eq hbl]
  refine le_trans ?_ (le_max_right _ _)
  generalize B1.Tables.tableHeightsOf tableRows = hs
  have hlen' : (columnKappas logMemory 19 hs).length = B1.Tables.nGlobalCols :=
    B1.Tables.columnKappas_length logMemory 19 hs
  have hcols : B1.Tables.committedCols B1.Tables.nGlobalCols =
      [0, 1, 2, 3, 4] ++ (B1.Tables.committedCols B1.Tables.nGlobalCols).drop 5 := by
    conv_lhs => rw [← List.take_append_drop 5 (B1.Tables.committedCols B1.Tables.nGlobalCols)]
    rw [committedCols_take]
  have htot : 2 ^ 19 < B1.Tables.stackTotal (columnKappas logMemory 19 hs) := by
    unfold B1.Tables.stackTotal B1.Tables.committedKappas
    rw [hlen', hcols]
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, columnKappas, List.cons_append, List.getD_cons_zero, List.getD_cons_succ]
    have := Nat.two_pow_pos logMemory
    omega
  by_contra hlt
  have hle := B1.VerifySub.le_pow_of_log2Ceil
    (r := B1.Tables.stackTotal (columnKappas logMemory 19 hs)) (k := 19)
    (by unfold Coverage.minChildStackLog at hlt; omega)
  omega

end
end LeanVM.Guest.Child
