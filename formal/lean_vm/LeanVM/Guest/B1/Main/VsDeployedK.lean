/-
  LeanVM.Guest.B1.Main.VsDeployedK

  Each child's `verify_sub` call at the deployed instance by a tree popping its hints, exact at every node, decorated
  on its token accesses and covered by owners, given its callees with token values so (`VsKidsK`).
-/

module

public import LeanVM.Guest.B1.Main.VsDeployedE
public import LeanVM.Guest.B1.VerifySub.SubKOKids
public import LeanVM.Guest.B1.Exact.VerifyTablesKS
public import LeanVM.Guest.Budget.ClosedPEKL5
public import LeanVM.Guest.Budget.ClosedN
import LeanVM.Guest.ChildShape
import LeanVM.Guest.B1.Whir.CRecHosK
import LeanVM.Guest.B2C.RunsFit
import LeanVM.Guest.B2C.RunsInj
import LeanVM.Guest.B2C.RunsConsec
import LeanVM.Guest.B1.Exact.Terminal
import LeanVM.Guest.Start

/-!
# `verify_sub` at the deployed instance, `KO`

`VsKidsK`: `verify_sub`'s callees with token values, `verify_bus_gkr`, `verify_shift`, `verify_keccak` (`VsKidK` at
their positions) and `open_stacked` on a child whose query steps are the child's (`VsOsK`), by trees exact at every node
and `KSlot` at their states. `verify_sub_completeBTSEKK`: `verify_sub` complete on an honest child
by a node popping `childHints`, exact at every node and `Main.KO` (`verify_sub_completeBTGK`, `verify_tables`' tree by
`vt_kidBWPEKS`, then `verify_sub_completeBTPEKX`). `vs_completeRK`: on a child `VsChildOk` holds of, at its announced
stack log and rate. `verifySubGoalsTBR_deployedEK`: each child's call at the deployed instance
(`verifySubGoalsTBR_deployedX`). `vsKidsK_fs`: `VsKidsK` at the deployed instance from `open_stacked`'s decoration
alone (the others by `SubKOKids`); `Budget.vsKHyp_of`: `Budget.VsKHyp` from it. `Budget.vsOsK_fs`: `VsOsK` at the
deployed instance (`vs_hos_ofEK` on `open_stacked_completeAtBPE`, its bound below the order of `g`:
`Main.osBosAt_deployed_le`), so `Budget.vsKHyp_fs : Budget.VsKHyp`.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Guest.Memory

@[expose] public section

/-- **`open_stacked` in `verify_sub` on every honest child whose query steps are the child's**, by trees of
`vs_hos_ofE`'s predicate, exact at every node and `KSlot` from the third chain's end. -/
def VsOsK (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) (W : VsWordsOs fs) : Prop :=
  ∀ {bytecode : List K}, bytecode.length = 2 ^ 23 → ∀ {iv : Digest256} {c : Child}
    (S : ChildSegs bytecode iv c), SegSteps S →
    verifyDeferred bytecode iv (Node.statementDigest iv c.statement) c.freshClaim c.proof = true →
    ∀ (bs : List ℕ) (sqE : ℕ) (pv : List (List E × Main.Layout)),
    CompleteAtDTBR fs cert κ (Whir.openName S.μs) ((S.honQ bs sqE S.tkH).os pv).Lin
      ((S.honQ bs sqE S.tkH).os pv).args ((S.honQ bs sqE S.tkH).os pv).Out
      (fun rd t => ((vsPos bytecode iv c S.layout.stackLanes rd t ∧
        OsWithin fs W.Bnd (S.μs - Whir.minOpenLog) t) ∧ t.Every (ExactAt coreProgram rd)) ∧
        KSlot (fun ins _ => ins 1 = S.s7.perm) t)
      (osBosAt fs W.Bnd S.μs)

/-- **`verify_sub`'s callees with token values whose decoration it takes**: `verify_bus_gkr`, `verify_shift`,
`verify_keccak` at their positions (`VsKidK`), and `open_stacked` (`VsOsK`). -/
structure VsKidsK (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) (W : VsWordsOs fs) (Bvk : ℕ) : Prop where
  vbg : VsKidK fs cert κ 8 fn_idx% «verify_bus_gkr» (Tables.vbgMax fs W.vbg)
  vsh : VsKidK fs cert κ 10 fn_idx% «verify_shift» W.Bsh
  vk : VsKidK fs cert κ 11 fn_idx% «verify_keccak» Bvk
  os : VsOsK fs cert κ W

/-- **`VsKidsK` at the deployed instance** from `open_stacked`'s decoration, the other callees' derived. -/
theorem vsKidsK_fs (hos : VsOsK LeanVM.Guest.B2C.fs LeanVM.Guest.B2C.cert 16 LeanVM.Guest.Count.vsWordsOs) :
    VsKidsK LeanVM.Guest.B2C.fs LeanVM.Guest.B2C.cert 16 LeanVM.Guest.Count.vsWordsOs vkBound :=
  ⟨vsKidK_vbg_fs, vsKidK_vsh_fs, vsKidK_vk_fs, hos⟩

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **`verify_sub` is complete on an honest child within its own bound by a node popping `childHints`, exact at
every node, decorated on its token accesses and covered by owners**, given `VsKidsK`, its bound below the order of
`g`. -/
theorem verify_sub_completeBTSEKK {bytecode : List K} (hbl : bytecode.length = 2 ^ 23) (W : VsWordsOs fs)
    {Bvk κ : ℕ} (hκ : 16 ≤ κ) (hKK : VsKidsK fs cert κ W Bvk) {iv : Digest256} {c : Child}
    (S : ChildSegs bytecode iv c) (hS : SegSteps S)
    (hvd : verifyDeferred bytecode iv (Node.statementDigest iv c.statement)
      c.freshClaim c.proof = true) (sqE outE : ℕ) (Lin : Main.Layout)
    (hst : (Coverage.childStream bytecode iv c).length ≤ Coverage.childStreamCap)
    (hexp : ∀ q ∈ vsExpLin sqE, q ∈ Lin) (hout : (outE, BytecodeClaim.toWords c.freshClaim) ∈ Lin)
    (hB : vsBoundAt W Bvk S.μs S.rate ≤ 2 ^ 64 - 1) :
    CompleteAtDTBR fs cert κ fn_idx% «verify_sub» Lin (vsArgs iv c sqE outE) (Returns [])
      (fun rd t ↦ ((vsTsAny fs W Bvk S.μs S.rate t ∧
        SameStreams (t.pops coreProgram rd) (Hints.childHints bytecode iv c)) ∧
        t.Every (ExactAt coreProgram rd)) ∧ Main.KO t)
      (vsBoundAt W Bvk S.μs S.rate) :=
  (verify_sub_completeBTPEKX hbl W S sqE outE Lin hst (X := fun _ t => Main.KO t)
    (verify_sub_completeBTGK hbl W hκ hKK.vbg hKK.vsh hKK.vk S sqE outE Lin hst hexp hout
      (fun _ _ ↦ S.cp_kidBP hbl (by omega) _ _)
      (fun bs pv => (S.vt_kidBWPEKS hbl (by omega) W vtOwnExact bs sqE S.tkH pv).mono le_rfl fun _ _ h =>
        ⟨h.1, h.2.1, tokCover_of_tokOwn h.2.2.1⟩)
      (fun bs pv => hKK.os hbl S hS hvd bs sqE pv) (fun _ _ h ↦ h.2)
      (fun bs pv => S.term_kidBWE hbl (by omega) W bs sqE S.tkH pv) hB)).mono le_rfl
    fun _ _ h => ⟨h.1.1, h.2⟩

end
end LeanVM.Guest.B1.VerifySub

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Guest (DeployedLimits ChildrenOk)
open LeanVM.Guest.B1 (CompleteAtDTBR Returns)
open LeanVM.Guest.B1.VerifySub (vsBoundAt vsTsAny vkBound vsExpLin vsArgs VsWordsOs VsKidsK)
open LeanVM.Guest.End (bytecode bytecode_length)
open LeanVM.Guest.Budget (deployedVsT)

@[expose] public section

/-- **`verify_sub` on a child `VsChildOk` holds of**, at its announced stack log and rate, by a tree popping the
child's hints, stream by stream, every node exact, `KO`, given `VsKidsK` and `verify_sub`'s bounds at the opening
arms below the order of `g`. -/
theorem vs_completeRK {bc : List K} (hbl : bc.length = 2 ^ 23) {fs : FnId → ℕ} {cert : FnId → V → ℕ}
    (W : VsWordsOs fs) {Bvk κ : ℕ} (hκ : 16 ≤ κ) (hKK : VsKidsK fs cert κ W Bvk)
    (hB : ∀ μ r, 20 ≤ μ → μ ≤ 30 → 1 ≤ r → r ≤ 4 → vsBoundAt W Bvk μ r ≤ 2 ^ 64 - 1) (iv : Digest256) (c : Child)
    (sqE outE : ℕ) (Lin : Layout) (hok : VsChildOk bc iv c) (hexp : ∀ q ∈ vsExpLin sqE, q ∈ Lin)
    (hout : (outE, BytecodeClaim.toWords c.freshClaim) ∈ Lin) :
    CompleteAtDTBR fs cert κ fn_idx% «verify_sub» Lin (vsArgs iv c sqE outE) (Returns [])
      (fun rd t ↦ (((20 ≤ (childShape bc c).1 ∧ (childShape bc c).1 ≤ 30 ∧
        vsTsAny fs W Bvk (childShape bc c).1 (childShape bc c).2 t) ∧
        SameStreams (t.pops coreProgram rd) (Hints.childHints bc iv c)) ∧
        t.Every (ExactAt coreProgram rd)) ∧ KO t)
      (vsBoundAt W Bvk (childShape bc c).1 (childShape bc c).2) := by
  obtain ⟨S, hS⟩ := B1.VerifySub.child_segments_steps hbl iv c hok.1 hok.2.2.1 hok.2.2.2
  rw [childShape_of S.hann]
  exact (B1.VerifySub.verify_sub_completeBTSEKK hbl W hκ hKK S hS hok.2.2.1 sqE outE Lin hok.2.1 hexp hout
    (hB _ _ S.hmu20 S.hmu30 S.hr1 S.hr4)).mono le_rfl fun _ _ h ↦ ⟨⟨⟨⟨S.hmu20, S.hmu30, h.1.1.1⟩, h.1.1.2⟩, h.1.2⟩,
      h.2⟩

/-- `verify_sub`'s bounds at the deployed instance's opening arms are below the order of `g`. -/
theorem vsBound_deployed_lt (μ r : ℕ) (h1 : 20 ≤ μ) (h2 : μ ≤ 30) (h3 : 1 ≤ r) (h4 : r ≤ 4) :
    vsBoundAt LeanVM.Guest.Count.vsWordsOs vkBound μ r ≤ 2 ^ 64 - 1 := by
  rw [Budget.vsBoundAt_eq_deployedBvAt h1 h2 h3 h4]
  refine (Budget.deployedBvAt_le μ r).trans ?_
  unfold Budget.deployedBvMax
  norm_num

/-- `open_stacked`'s bound at the deployed instance is below the order of `g`. -/
theorem osBosAt_deployed_le {bytecode : List K} {iv : Digest256} {c : Child} (S : VerifySub.ChildSegs bytecode iv c) :
    osBosAt LeanVM.Guest.B2C.fs LeanVM.Guest.Count.vsWordsOs.Bnd S.μs ≤ 2 ^ 64 - 1 := by
  refine le_trans ?_ (vsBound_deployed_lt S.μs S.rate S.hmu20 S.hmu30 S.hr1 S.hr4)
  unfold vsBoundAt VerifySub.vsBsAt
  exact le_trans (List.le_sum_of_mem (by simp [VerifySub.vsBsWith])) (Nat.le_add_left _ _)

/-- **Each child's `verify_sub` call at the deployed instance, exact at every node, its tree `KO`**, within
`vsBoundAt Count.vsWordsOs vkBound` at its announced stack log and rate, by a tree of `deployedVsT` popping its hints,
given `VsKidsK` at `B2C.fs`. -/
theorem verifySubGoalsTBR_deployedEK {iv : Digest256} {s : NodeStatement} {w : NodeWitness}
    (hKK : VsKidsK LeanVM.Guest.B2C.fs LeanVM.Guest.B2C.cert 16 LeanVM.Guest.Count.vsWordsOs vkBound)
    (hr : NodeRelation bytecode iv s w) (hok : ChildrenOk bytecode iv w) :
    VerifySubGoalsTBR LeanVM.Guest.B2C.fs LeanVM.Guest.B2C.cert 0 iv s w
      (fun rd c t ↦ ((deployedVsT w c t ∧ SameStreams (t.pops coreProgram rd) (pvH bytecode iv w c)) ∧
        t.Every (ExactAt coreProgram rd)) ∧ KO t)
      (childBv (vsBoundAt LeanVM.Guest.Count.vsWordsOs vkBound) w) :=
  verifySubGoalsTBR_deployedX hr hok fun c sqE outE Lin hok' hexp hout =>
    vs_completeRK bytecode_length LeanVM.Guest.Count.vsWordsOs le_rfl hKK vsBound_deployed_lt iv c sqE outE Lin
      hok' hexp hout

end
end LeanVM.Guest.B1.Main

namespace LeanVM.Guest.Budget

@[expose] public section

/-- **`VsKHyp` from `open_stacked`'s decoration** at the deployed instance. -/
theorem vsKHyp_of (hos : B1.VerifySub.VsOsK B2C.fs B2C.cert 16 Count.vsWordsOs) : VsKHyp :=
  fun _ _ _ hr hok => B1.Main.verifySubGoalsTBR_deployedEK (B1.VerifySub.vsKidsK_fs hos) hr hok

/-- **`open_stacked` in `verify_sub` at the deployed instance**, decorated from the third chain's end. -/
theorem vsOsK_fs : B1.VerifySub.VsOsK B2C.fs B2C.cert 16 Count.vsWordsOs := by
  intro _ hbl _ _ S hS hvd bs sqE pv
  exact (B1.VerifySub.vs_hos_ofEK B1.VerifySub.open_stacked_completeAtBPE hbl S hS hvd (by norm_num) B2C.runsFit
    B2C.runsConsec B2C.runsInj Count.vsWordsOs bs sqE S.tkH pv).mono le_rfl
    fun _ _ h => ⟨h.1, (h.2 (B1.Main.osBosAt_deployed_le S)).1⟩

/-- **`VsKHyp` at the deployed instance.** -/
theorem vsKHyp_fs : VsKHyp := vsKHyp_of vsOsK_fs

end
end LeanVM.Guest.Budget
