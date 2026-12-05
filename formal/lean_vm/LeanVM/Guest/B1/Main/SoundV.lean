/-
  LeanVM.Guest.B1.Main.SoundV

  `main`, soundly, its witness decoded from the frame map (the witness convention of G6,
  2026-10-23): every witness a function of a valuation, the memory and the frame map.
-/

module

public import LeanVM.Guest.B1.Main.SoundVX
public import LeanVM.Guest.B1.Sig.XmssSegSound
public import LeanVM.Guest.B1.Sig.XmssSegData
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«main»

/-!
# `main`, its witness decoded from the frame map

`decWitV σ rd V piOf` is `decWit` with the callees' witness functions read off the frame map `V`:
a raw leanXMSS signature off its `main_loop2` iteration's valuation (`Sig.xmssSigOf`: the check is
inline there), a leanSPHINCS one off its check's with `main`'s byte table (`Sig.sphincsSigOf`), the DA matrix off `da_verify`'s and its
callees' (`Da.dvWit`), a child proof by `piOf` off `verify_sub`'s (B1-d), the batching's hints off
`aggregate_claims`' valuation and the memory (`aggHints`). It mentions no hash and no verifier.

`main_sound_V bytecode piOf` (G6's `MainSoundV bytecode (fun σ rd V ↦ decWitV σ rd V piOf)`):
under any call relation `C` that unfolds at `V` and lies below `coreProgram.Rel`, a run of
`main`'s body gives the statement of the public input's digest, held by `decWitV σ rd V piOf`.
`main_sound_V_of_sub`: it holds given `SubSoundW bytecode piOf`, `verify_sub`'s statement with its
proof named by `piOf` (the form B1-d's `verify_sub_sound_w` takes): `SoundVX`'s
`main_sound_VX` at the leanXMSS segment's proof (`Sig.verify_lean_xmss_sound_holds`).
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest LeanVM.Node

@[expose] public section

/-- **`main`'s witness, decoded from the frame map `V`.** -/
noncomputable def decWitV (σ : Val) (rd : Reader) (V : FrameMap)
    (piOf : Reader → Val → FrameMap → Proof) : NodeWitness :=
  decWit σ rd (fun args => Sig.xmssSigOf (V fn_idx% «main_loop2» args []))
    (fun p => Sig.sphincsSigOf (V fn_idx% «verify_sig_lean_sphincs» [p, σ (.n (val% «main» "byte_bits"))] []) V)
    (fun args rets => Da.dvWit (V fn_idx% «da_verify» args rets) V)
    (fun args => piOf rd (V fn_idx% «verify_sub» args []) V)
    (fun args => aggHints rd (V fn_idx% «aggregate_claims» args []))

/-- **`main`, soundly, its witness decoded from the frame map** (G6's `MainSoundV`). -/
def main_sound_V (bytecode : List K) (piOf : Reader → Val → FrameMap → Proof) : Prop :=
  bytecode.length = 2 ^ bytecodeVars → ∀ (rd : Reader), MemOk rd → ∀ (C : CallRel) (V : FrameMap),
    UnfoldsV rd C V → CallRel.Le C (coreProgram.Rel rd) → ∀ (D : Digest256) (σ : Val),
      LoadHolds rd 1 0 (digestHalves D).1 → LoadHolds rd 1 1 (digestHalves D).2 →
      Stmt.HoldsList C rd σ (fn% «main»).body False (fun rs ↦ rs = []) →
        statementDigest (decIv σ) (decStmt σ rd) = D ∧
          NodeRelation bytecode (decIv σ) (decStmt σ rd) (decWitV σ rd V piOf)

/-- **`main` is sound, its witness decoded from the frame map**, given `verify_sub`'s statement
with its proof named. -/
theorem main_sound_V_of_sub {bytecode : List K} {piOf : Reader → Val → FrameMap → Proof}
    (hv : SubSoundW bytecode piOf) : main_sound_V bytecode piOf :=
  main_sound_VX Sig.verify_lean_xmss_sound_holds hv

/-- **What every child's `verify_sub` frame gives** (`kids_of_sub`), at the leanXMSS segment's
proof. -/
theorem kids_of_sub_V {Q : Reader → Val → FrameMap → Prop}
    (hq : ∀ {κ : ℕ} (L : MemoryImage κ), κ ≤ 32 → ∀ (C : CallRel) (V : FrameMap),
      UnfoldsV L.read C V → CallRel.Le C (coreProgram.Rel L.read) → ∀ (σ : Val) (rets : List E),
        Stmt.HoldsList C L.read σ (Fn.body fn% «verify_sub») False (fun rs ↦ rs = rets) →
        VerifySub.VerifySubPre L.read ((fn% «verify_sub»).params.map σ) → Q L.read σ V)
    (rd : Reader) (hm : MemOk rd) (C : CallRel) (V : FrameMap) (hV : UnfoldsV rd C V)
    (hle : CallRel.Le C (coreProgram.Rel rd)) (σ : Val)
    (hb : Stmt.HoldsList C rd σ (fn% «main»).body False (fun rs ↦ rs = [])) {c : ℕ}
    (hc : c < nKids σ) : Q rd (kidFrame rd σ V c) V :=
  kids_of_sub Sig.verify_lean_xmss_sound_holds hq rd hm C V hV hle σ hb hc

end
end LeanVM.Guest.B1.Main
