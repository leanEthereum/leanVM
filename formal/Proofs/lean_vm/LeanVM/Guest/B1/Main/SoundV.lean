/-
  LeanVM.Guest.B1.Main.SoundV

  `main`, soundly, its witness decoded from the frame map (the witness convention of G6,
  2026-10-23): every witness a function of a valuation, the memory and the frame map.
-/

module

public import LeanVM.Guest.B1.Main.SoundVX
public import LeanVM.Guest.B1.Sig.XmssEnd
public import LeanVM.Guest.B1.Sig.SphincsObl
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main
import LeanVM.Guest.Data.ValNames.main_loop4

/-!
# `main`, its witness decoded from the frame map

`decWitV σ rd V piOf pcsOf` is `decWit` with the callees' witness functions read off the frame map `V`:
a raw leanXMSS check's claim and signature off its `main_loop3` iteration's valuation
(`Sig.xClaimOf`, `Sig.xSigOf`: the check is inline there), a raw leanSPHINCS check's
signature off its `main_loop4` iteration's and its three `sp_layer` calls' (`Sig.spSigOf`,
`Sig.spLayersOf`; its claim off the five cells the check writes), the DA
matrix off `da_verify`'s and its callees' (`Da.dvWit`), a raw leanPCS statement's claims and
openings by `pcsOf` off `verify_lean_pcs_statement`'s, a child proof by `piOf` off `verify_sub`'s
(B1-d), the batching's hints off `aggregate_claims`' valuation and the memory (`aggHints`). It
mentions no hash and no verifier.

`main_sound_V bytecode piOf pcsOf`: under any call relation `C` that unfolds at `V`, lies below
`coreProgram.Rel` and has `sp_layer`'s calls in its relation (`LayerAt`), a run of `main`'s body
whose hashed leanPCS entries have zero padding lanes (`PcsPadZero`) gives the statement of the
public input's digest, held by `decWitV σ rd V piOf pcsOf`. `main_sound_V_of_sub`: it holds given
the claim lists' statements, `verify_sub`'s with its proof named by `piOf` and
`verify_lean_pcs_statement`'s with its claims named by `pcsOf`: `SoundVX`'s `main_sound_VX` at the
checks' proofs (`Sig.verify_lean_xmss_sound`, `Sig.verify_lean_sphincs_sound`).
`main_rawPcsCapped_V`: the run's raw leanPCS openings are at most `PCS_MAX_OPENINGS`.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest LeanVM.Node

@[expose] public section

/-- **`main`'s witness, decoded from the frame map `V`.** -/
noncomputable def decWitV (σ : Val) (rd : Reader) (V : FrameMap) (piOf : Reader → Val → FrameMap → Proof)
    (pcsOf : Reader → Val → FrameMap → List (Bytes × Proof)) : NodeWitness :=
  decWitVX (fun τ => Sig.xClaimOf (Sig.xMap.rho τ)) (fun τ => Sig.xSigOf (Sig.xMap.rho τ)) (fun τ ρl => Sig.spSigOf (Sig.sphMap.rho τ) ρl)
    Sig.spLayersOf σ rd V piOf pcsOf

/-- **`main`, soundly, its witness decoded from the frame map**, at a run whose hashed leanPCS
entries have zero padding lanes (`PcsPadZero`). -/
def main_sound_V (bytecode : List K) (piOf : Reader → Val → FrameMap → Proof)
    (pcsOf : Reader → Val → FrameMap → List (Bytes × Proof)) : Prop :=
  bytecode.length = 2 ^ bytecodeVars → ∀ (rd : Reader), MemOk rd → ∀ (C : CallRel) (V : FrameMap), UnfoldsV rd C V →
      LayerAt C rd → CallRel.Le C (coreProgram.Rel rd) → ∀ (D : Digest256) (σ : Val), PcsPadZero rd σ →
      LoadHolds rd 1 0 (digestHalves D).1 → LoadHolds rd 1 1 (digestHalves D).2 →
      Stmt.HoldsList C rd σ (fn% «main»).body False (fun rs ↦ rs = []) →
        statementDigest (decIv σ) (decStmt σ rd) = D ∧
          NodeRelation bytecode (decIv σ) (decStmt σ rd) (decWitV σ rd V piOf pcsOf)

/-- **`main` is sound, its witness decoded from the frame map**, given the claim lists' statements,
`verify_sub`'s with its proof named and `verify_lean_pcs_statement`'s with its claims named. -/
theorem main_sound_V_of_sub {bytecode : List K} {piOf : Reader → Val → FrameMap → Proof}
    {pcsOf : Reader → Val → FrameMap → List (Bytes × Proof)}
    (hcld : Digest.claim_list_digest_sound_Spec) (hccl : Digest.child_claim_list_digest_sound_Spec)
    (hv : SubSoundW bytecode piOf) (hpcs : Pcs.PcsSoundW pcsOf) : main_sound_V bytecode piOf pcsOf :=
  main_sound_VX Sig.verify_lean_xmss_sound Sig.verify_lean_sphincs_sound
    (fun _ _ _ _ _ _ _ hV hh => Sig.spLayersAt_of_frames hV hh) hcld hccl hv hpcs

/-- **`main` caps the node's raw leanPCS openings, its witness decoded from the frame map**: the
claims of `decWitV`'s raw statements are together at most `PCS_MAX_OPENINGS`. -/
theorem main_rawPcsCapped_V {bytecode : List K} {piOf : Reader → Val → FrameMap → Proof}
    {pcsOf : Reader → Val → FrameMap → List (Bytes × Proof)}
    (hcld : Digest.claim_list_digest_sound_Spec) (hccl : Digest.child_claim_list_digest_sound_Spec)
    (hv : SubSoundW bytecode piOf) (hpcs : Pcs.PcsSoundW pcsOf) :
    bytecode.length = 2 ^ bytecodeVars → ∀ (rd : Reader), MemOk rd → ∀ (C : CallRel) (V : FrameMap), UnfoldsV rd C V →
      LayerAt C rd → CallRel.Le C (coreProgram.Rel rd) → ∀ (σ : Val),
        Stmt.HoldsList C rd σ (fn% «main»).body False (fun rs ↦ rs = []) →
          RawPcsCapped pcsMaxOpenings (decWitV σ rd V piOf pcsOf) :=
  main_rawPcsCapped_VX Sig.verify_lean_xmss_sound Sig.verify_lean_sphincs_sound
    (fun _ _ _ _ _ _ _ hV hh => Sig.spLayersAt_of_frames hV hh) hcld hccl hv hpcs

/-- **The hashed leanPCS entries' padding lanes are zero when the children's lists' entries'
are** (`pcsPadZero_VX`), at the checks' proofs. -/
theorem pcsPadZero_V {bytecode : List K} {piOf : Reader → Val → FrameMap → Proof}
    {pcsOf : Reader → Val → FrameMap → List (Bytes × Proof)}
    (hcld : Digest.claim_list_digest_sound_Spec) (hccl : Digest.child_claim_list_digest_sound_Spec)
    (hv : SubSoundW bytecode piOf) (hpcs : Pcs.PcsSoundW pcsOf) :
    bytecode.length = 2 ^ bytecodeVars → ∀ (rd : Reader), MemOk rd → ∀ (C : CallRel) (V : FrameMap), UnfoldsV rd C V →
      LayerAt C rd → CallRel.Le C (coreProgram.Rel rd) → ∀ (σ : Val),
        Stmt.HoldsList C rd σ (fn% «main»).body False (fun rs ↦ rs = []) →
        (∀ c < nKids σ, ∀ s ∈ kidPcsSlots rd σ c,
          PcsPadAt rd (σ (.n (val% «main» "pc_table"))) s) → PcsPadZero rd σ :=
  pcsPadZero_VX Sig.verify_lean_xmss_sound Sig.verify_lean_sphincs_sound
    (fun _ _ _ _ _ _ _ hV hh => Sig.spLayersAt_of_frames hV hh) hcld hccl hv hpcs

/-- **What every child's `verify_sub` frame gives** (`kids_of_sub`), at the checks' proofs. -/
theorem kids_of_sub_V (hcld : Digest.claim_list_digest_sound_Spec)
    (hccl : Digest.child_claim_list_digest_sound_Spec) {Q : Reader → Val → FrameMap → Prop}
    (hq : ∀ {κ : ℕ} (L : MemoryImage κ), κ ≤ 32 → ∀ (rd : Reader), rd = L.read → ∀ (C : CallRel) (V : FrameMap),
      UnfoldsV rd C V → CallRel.Le C (coreProgram.Rel rd) → ∀ (σ : Val) (rets : List E),
        Stmt.HoldsList C rd σ (Fn.body fn% «verify_sub») False (fun rs ↦ rs = rets) →
        VerifySub.VerifySubPre rd ((fn% «verify_sub»).params.map σ) → Q rd σ V)
    (rd : Reader) (hm : MemOk rd) (C : CallRel) (V : FrameMap) (hV : UnfoldsV rd C V)
    (hlay : LayerAt C rd) (hle : CallRel.Le C (coreProgram.Rel rd)) (σ : Val)
    (hb : Stmt.HoldsList C rd σ (fn% «main»).body False (fun rs ↦ rs = [])) {c : ℕ}
    (hc : c < nKids σ) : Q rd (kidFrame rd σ V c) V :=
  kids_of_sub Sig.verify_lean_xmss_sound Sig.verify_lean_sphincs_sound
    (fun _ _ _ _ _ _ _ hV hh => Sig.spLayersAt_of_frames hV hh) hcld hccl hq rd hm C V hV hlay hle σ hb hc

end
end LeanVM.Guest.B1.Main
