/-
  LeanVM.Guest.B1.VerifySub.Sound

  **`verify_sub` is sound**: a run of its body gives a child proof, read off its valuation,
  the memory and the frame map, that the deferring verifier accepts.
-/

module

import LeanVM.Guest.B1.VerifySub.SoundOf
import LeanVM.Guest.B1.Whir.Sound
public import LeanVM.Guest.B1.Main.SoundVX
public import LeanVM.Guest.B1.VerifySub.Proof

/-!
# `verify_sub` is sound

`verify_sub_sound_w`: `verify_sub_sound_of` with `open_stacked`'s soundness
(`Whir.open_stacked_sound_w`): for a bytecode of `2^23` words, on a memory image of at most `2^32`
words, under any call relation below `coreProgram.Rel` that unfolds at the frame map `V`, a run of
`verify_sub`'s body under `VerifySubPre` returns nothing, and the deferring verifier accepts the
child proof `vsBytesOf bytecode L.read σ V` for the statement at its arguments:
`Main.SubSoundW bytecode (vsBytesOf bytecode)`.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- **`verify_sub` is sound**, its child proof read off its valuation, the memory and the frame
map. -/
theorem verify_sub_sound_w (bytecode : List K) :
    Main.SubSoundW bytecode (vsBytesOf bytecode) :=
  fun hbl _ L hκ C V hU hLe σ rets hb hpre ↦
    verify_sub_sound_of Whir.open_stacked_sound_w bytecode hbl L hκ C V hU hLe σ rets hb hpre

/-- **The deferring verifier's typed run accepts what `verify_sub` read**, no scalar left. -/
theorem verify_sub_typed (bytecode : List K) (hbl : bytecode.length = 2 ^ bytecodeVars)
    {κ : ℕ} (L : MemoryImage κ) (hκ : κ ≤ 32) (C : CallRel) (V : FrameMap)
    (hU : UnfoldsV L.read C V) (hLe : CallRel.Le C (coreProgram.Rel L.read)) (σ : Val)
    (rets : List E)
    (hb : Stmt.HoldsList C L.read σ (Fn.body fn% «verify_sub») False (fun rs ↦ rs = rets))
    (hpre : VerifySubPre L.read ((fn% «verify_sub»).params.map σ)) :
    ∃ (claim : BytecodeClaim) (pi iv : Digest256)
      (st' : TypedState),
      runTyped (m := Id) keccak256 keccakF1600
        (deferringVerifierProgram claim bytecode pi)
        ⟨⟨keccakF1600 (seedInput iv pi), [], none⟩,
          (vsPiOf L.read σ V).scalars, (vsPiOf L.read σ V).openings, []⟩ = some (true, st') ∧
      st'.stream = [] := by
  obtain ⟨-, -, -, -, -, -, -, -, iv, pi, fresh, st', -, -, -, -, hrun, hst, -⟩ :=
    verify_sub_run_of Whir.open_stacked_sound_w bytecode hbl L hκ C V hU hLe σ rets hb hpre
  exact ⟨fresh, pi, iv, st', hrun, hst⟩

end
end LeanVM.Guest.B1.VerifySub
