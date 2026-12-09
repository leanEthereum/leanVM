/-
  LeanVM.Guest.B1.Whir.CRecHosFs

  `verify_sub` complete on an honest child at the deployed frame sizes and certificates, by a node popping its
  hints and exact at every node: its callees' completeness discharged.
-/

module

public import LeanVM.Guest.B1.Whir.CRecHosPE
public import LeanVM.Guest.B1.KeccakGkr.VkCWE
public import LeanVM.Guest.B1.VerifySub.H.ShiftKidsFs
public import LeanVM.Guest.B2C.RunsFit
public import LeanVM.Guest.B2C.RunsInj
public import LeanVM.Guest.B2C.RunsConsec

/-!
# `verify_sub` at the deployed frame sizes

`vs_kids_exact_fs`: `VsKidsExact` at `B2C.fs`, `B2C.cert`, `Count.vsWordsOs` and `vkBound`, from `verify_keccak`'s
(`verify_keccak_completeAtBE_fs`), `verify_shift`'s (`vshKidExact_fs`), `verify_tables`' own hints (`vtOwnExact`) and
`open_stacked`'s (`open_stacked_completeAtBPE`) completeness. `verify_sub_completeBTSE_fs`: `verify_sub` on an honest
child, its segments' query steps the child's, complete within `vsBoundAt` by a node popping `childHints` and exact at
every node; `verify_sub_completeBTSEK_fs` also its `KECCAK`s exact on a table naming its tokens.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Guest.Memory

@[expose] public section

/-- **`verify_sub`'s callees with computed hints, exact, at the deployed instance.** -/
theorem vs_kids_exact_fs :
    VsKidsExact LeanVM.Guest.B2C.fs LeanVM.Guest.B2C.cert 16 LeanVM.Guest.Count.vsWordsOs vkBound :=
  vs_kids_exact_of_vk LeanVM.Guest.B2C.runsInj (verify_keccak_completeAtBE_fs (by norm_num)) vshKidExact_fs

/-- **`verify_sub_completeBTSE_fs` with its `KECCAK`s exact given its tokens** (`ChildSegs.VsTok`). -/
theorem verify_sub_completeBTSEK_fs {bytecode : List K} (hbl : bytecode.length = 2 ^ 23) {iv : Digest256}
    {c : Child} (S : ChildSegs bytecode iv c) (hS : SegSteps S)
    (hvd : verifyDeferred bytecode iv (Node.statementDigest iv c.statement) c.freshClaim c.proof = true)
    (sqE outE : ℕ) (Lin : Main.Layout)
    (hst : (Coverage.childStream bytecode iv c).length ≤ Coverage.childStreamCap)
    (hexp : ∀ q ∈ vsExpLin sqE, q ∈ Lin) (hout : (outE, BytecodeClaim.toWords c.freshClaim) ∈ Lin) :
    CompleteAtDTBR LeanVM.Guest.B2C.fs LeanVM.Guest.B2C.cert 16 fn_idx% «verify_sub» Lin (vsArgs iv c sqE outE)
      (Returns [])
      (fun rd t ↦ ((vsTsAny LeanVM.Guest.B2C.fs LeanVM.Guest.Count.vsWordsOs vkBound S.μs S.rate t ∧
        SameStreams (t.pops coreProgram rd) (Hints.childHints bytecode iv c)) ∧
        t.Every (ExactAt coreProgram rd)) ∧ KeccakTokFn S.VsTok t fn_idx% «verify_sub» ∧
        KeccakTokFn S.H.VtTok t fn_idx% «verify_tables» ∧ KeccakTokFn S.H.LTok t fn_idx% «verify_tables_loop0»)
      (vsBoundAt LeanVM.Guest.Count.vsWordsOs vkBound S.μs S.rate) :=
  verify_sub_completeBTSEK hbl LeanVM.Guest.B2C.runsFit LeanVM.Guest.B2C.runsConsec LeanVM.Guest.Count.vsWordsOs
    le_rfl vs_kids_exact_fs S hS hvd sqE outE Lin hst hexp hout

/-- **`verify_sub` is complete on an honest child at the deployed instance** within `vsBoundAt` at its stack log and
rate, by a node popping `childHints` and exact at every node, on segments whose query steps are the child's. -/
theorem verify_sub_completeBTSE_fs {bytecode : List K} (hbl : bytecode.length = 2 ^ 23) {iv : Digest256}
    {c : Child} (S : ChildSegs bytecode iv c) (hS : SegSteps S)
    (hvd : verifyDeferred bytecode iv (Node.statementDigest iv c.statement) c.freshClaim c.proof = true)
    (sqE outE : ℕ) (Lin : Main.Layout)
    (hst : (Coverage.childStream bytecode iv c).length ≤ Coverage.childStreamCap)
    (hexp : ∀ q ∈ vsExpLin sqE, q ∈ Lin) (hout : (outE, BytecodeClaim.toWords c.freshClaim) ∈ Lin) :
    CompleteAtDTBR LeanVM.Guest.B2C.fs LeanVM.Guest.B2C.cert 16 fn_idx% «verify_sub» Lin (vsArgs iv c sqE outE)
      (Returns [])
      (fun rd t ↦ (vsTsAny LeanVM.Guest.B2C.fs LeanVM.Guest.Count.vsWordsOs vkBound S.μs S.rate t ∧
        SameStreams (t.pops coreProgram rd) (Hints.childHints bytecode iv c)) ∧
        t.Every (ExactAt coreProgram rd))
      (vsBoundAt LeanVM.Guest.Count.vsWordsOs vkBound S.μs S.rate) :=
  verify_sub_completeBTSE hbl LeanVM.Guest.B2C.runsFit LeanVM.Guest.B2C.runsConsec LeanVM.Guest.Count.vsWordsOs
    le_rfl vs_kids_exact_fs S hS hvd sqE outE Lin hst hexp hout

end
end LeanVM.Guest.B1.VerifySub
