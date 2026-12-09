/-
  LeanVM.Guest.B1.Main.SoundV

  `main`, soundly, its witness decoded from the frame map (the witness convention of G6,
  2026-10-23): every witness a function of a valuation, the memory and the frame map.
-/

module

public import LeanVM.Guest.B1.Main.SoundVX
public import LeanVM.Guest.B1.Sig.XmssEnd
public import LeanVM.Guest.B1.Sig.SphincsLinks
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop3

/-!
# `main`, its witness decoded from the frame map

`decWitV xvals svals σ rd V piOf` is `decWit` with the callees' witness functions read off the frame
map `V`: a raw leanXMSS check's cells and signature off its `main_loop2` iteration's valuation
(`Sig.xCs`, `Sig.xSigOf` at the hinted values `xvals` reads: the check is inline there), a raw
leanSPHINCS check's off its `main_loop3` iteration's (`Sig.spCs`, `Sig.spSigOf` at `svals`), the DA
matrix off `da_verify`'s and its callees' (`Da.dvWit`), a child proof by `piOf` off `verify_sub`'s
(B1-d), the batching's hints off `aggregate_claims`' valuation and the memory (`aggHints`). It
mentions no hash and no verifier.

`main_sound_V bytecode xvals svals piOf`: under any call relation `C` that unfolds at `V`, lies
below `coreProgram.Rel`, at which `xvals` and `svals` fit the checks' rows (`XFitsV`, `SFitsV`) and
`sp_layer`'s calls are in its relation (`LayerAt`), a run of `main`'s body gives the statement of the
public input's digest, held by `decWitV xvals svals σ rd V piOf`. `main_sound_V_of_sub`: it holds
given the leanSPHINCS check's statement (`SphincsSoundV`), the claim lists' statements and
`verify_sub`'s with its proof named by `piOf`: `SoundVX`'s `main_sound_VX` at the leanXMSS check's
proof (`Sig.verify_lean_xmss_sound`).
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest LeanVM.Node

@[expose] public section

/-- **`main`'s witness, decoded from the frame map `V`.** -/
noncomputable def decWitV (xvals : Reader → FrameMap → List E → Sig.XSlot → List UInt8)
    (svals : Reader → FrameMap → List E → Sig.SpSlot → List UInt8) (σ : Val) (rd : Reader)
    (V : FrameMap) (piOf : Reader → Val → FrameMap → Proof) : NodeWitness :=
  decWitVX (fun τ => Sig.xCs (Sig.xMap.rho τ)) (fun τ vals => Sig.xSigOf (Sig.xMap.rho τ) vals) xvals
    (fun τ => Sig.spCs (Sig.sphMap.rho τ)) (fun τ vals => Sig.spSigOf (Sig.sphMap.rho τ) vals) svals
    σ rd V piOf

/-- `xvals` fits the leanXMSS check's rows (`Sig.XFits`) at the run `(C, rd, V)`. -/
abbrev XFitsV (xvals : Reader → FrameMap → List E → Sig.XSlot → List UInt8) (C : CallRel)
    (rd : Reader) (V : FrameMap) : Prop :=
  XFitsAt (fun rd σ vals => Sig.XFits rd (Sig.xMap.rho σ) vals) xvals C rd V

/-- `svals` fits the leanSPHINCS check's rows (`Sig.SpFits`) at the run `(C, rd, V)`. -/
abbrev SFitsV (svals : Reader → FrameMap → List E → Sig.SpSlot → List UInt8) (C : CallRel)
    (rd : Reader) (V : FrameMap) : Prop :=
  SFitsAt (fun rd σ vals => Sig.SpFits rd (Sig.sphMap.rho σ) vals) svals C rd V

/-- **The leanSPHINCS check's statement** at its names (`Sig.sphMap`), in `main_loop3`. -/
abbrev SphincsSoundV : Prop :=
  Sig.verify_lean_sphincs_sound_Spec l3Seg (.n (val% «main_loop3» "s3#1"))
    (.n (val% «main_loop3» "byte_bits")) (fun τ => Sig.spCs (Sig.sphMap.rho τ))
    (fun rd σ vals => Sig.SpFits rd (Sig.sphMap.rho σ) vals)
    (fun τ vals => Sig.spSigOf (Sig.sphMap.rho τ) vals)

/-- **`main`, soundly, its witness decoded from the frame map.** -/
def main_sound_V (bytecode : List K) (xvals : Reader → FrameMap → List E → Sig.XSlot → List UInt8)
    (svals : Reader → FrameMap → List E → Sig.SpSlot → List UInt8)
    (piOf : Reader → Val → FrameMap → Proof) : Prop :=
  bytecode.length = 2 ^ bytecodeVars → ∀ (rd : Reader), MemOk rd → rd.free = false → rd.rows ≤ 2 ^ 30 →
    ∀ (C : CallRel) (V : FrameMap), UnfoldsV rd C V → XFitsV xvals C rd V → SFitsV svals C rd V →
      LayerAt C rd → CallRel.Le C (coreProgram.Rel rd) → ∀ (D : Digest256) (σ : Val),
      LoadHolds rd 1 0 (digestHalves D).1 → LoadHolds rd 1 1 (digestHalves D).2 →
      Stmt.HoldsList C rd σ (fn% «main»).body False (fun rs ↦ rs = []) →
        statementDigest (decIv σ) (decStmt σ rd) = D ∧
          NodeRelation bytecode (decIv σ) (decStmt σ rd) (decWitV xvals svals σ rd V piOf)

/-- **`main` is sound, its witness decoded from the frame map**, given the leanSPHINCS check's
statement, the claim lists' and `verify_sub`'s with its proof named. -/
theorem main_sound_V_of_sub {bytecode : List K}
    {xvals : Reader → FrameMap → List E → Sig.XSlot → List UInt8}
    {svals : Reader → FrameMap → List E → Sig.SpSlot → List UInt8}
    {piOf : Reader → Val → FrameMap → Proof} (hs : SphincsSoundV)
    (hcld : Digest.claim_list_digest_sound_Spec) (hccl : Digest.child_claim_list_digest_sound_Spec)
    (hv : SubSoundW bytecode piOf) : main_sound_V bytecode xvals svals piOf :=
  main_sound_VX Sig.verify_lean_xmss_sound hs hcld hccl hv

/-- **What every child's `verify_sub` frame gives** (`kids_of_sub`), at the leanXMSS check's
proof. -/
theorem kids_of_sub_V {xvals : Reader → FrameMap → List E → Sig.XSlot → List UInt8}
    {svals : Reader → FrameMap → List E → Sig.SpSlot → List UInt8} (hs : SphincsSoundV)
    (hcld : Digest.claim_list_digest_sound_Spec) (hccl : Digest.child_claim_list_digest_sound_Spec)
    {Q : Reader → Val → FrameMap → Prop}
    (hq : ∀ {κ : ℕ} (L : MemoryImage κ), κ ≤ 32 → ∀ (rd : Reader), rd.read = L.read → rd.free = false →
      rd.rows ≤ 2 ^ 30 → ∀ (C : CallRel) (V : FrameMap),
      UnfoldsV rd C V → CallRel.Le C (coreProgram.Rel rd) → ∀ (σ : Val) (rets : List E),
        Stmt.HoldsList C rd σ (Fn.body fn% «verify_sub») False (fun rs ↦ rs = rets) →
        VerifySub.VerifySubPre rd ((fn% «verify_sub»).params.map σ) → Q rd σ V)
    (rd : Reader) (hm : MemOk rd) (hf : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30) (C : CallRel)
    (V : FrameMap) (hV : UnfoldsV rd C V) (hfit : XFitsV xvals C rd V) (hsfit : SFitsV svals C rd V)
    (hlay : LayerAt C rd) (hle : CallRel.Le C (coreProgram.Rel rd)) (σ : Val)
    (hb : Stmt.HoldsList C rd σ (fn% «main»).body False (fun rs ↦ rs = [])) {c : ℕ}
    (hc : c < nKids σ) : Q rd (kidFrame rd σ V c) V :=
  kids_of_sub Sig.verify_lean_xmss_sound hs hcld hccl hq rd hm hf hrows C V hV hfit hsfit hlay hle σ
    hb hc

end
end LeanVM.Guest.B1.Main
