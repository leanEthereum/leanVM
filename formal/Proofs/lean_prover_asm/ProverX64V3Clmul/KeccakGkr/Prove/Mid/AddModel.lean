module

public import ProverX64V3Clmul.KeccakGkr.Prove.P1666

/-!
# `Witness::prove`'s script up to `add_scalar` (the model at `1658`)

`whole_1658`: once the segment is sampled and `add_scalar` sent the committed value `cv`, the
script left to run, from the first claim valued (`claim0M`) at step `0`, completes the model's
`prove` (`Whole`), for `open`'s moved arguments the model's `eq` and `AtInstance`. It is
`P1666.res`'s last clause, from the transcript `add_scalar` leaves: the sponge `observed (sp1 c)
(cvM c)`, the proof `c.pf ++ (cvM c).toBytes`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open LeanVM.Prover LeanVM.Protocol.Compile ProverAsm.Statement.Transcript

public section

/-- **`sample_vec` run**: the `n` challenges `sampledN` squeezes, the proof unchanged. -/
theorem drive_sampleN :
    ∀ (n : Nat) (sp : Sponge) (pf : List UInt8), drive (Script.sampleN n) sp pf =
      some ((ProverAsm.Statement.Commit.X64.sampledN sp n).1,
        (ProverAsm.Statement.Commit.X64.sampledN sp n).2, pf)
  | 0, _, _ => rfl
  | n + 1, sp, pf => by
    show drive (Script.bind Script.sampleE fun x ↦
      Script.bind (Script.sampleN n) fun xs ↦ Script.ret (x :: xs)) sp pf = _
    rw [drive_bind, show drive Script.sampleE sp pf = some ((sampled sp).1, (sampled sp).2, pf)
      from rfl, Option.bind_some, drive_bind, drive_sampleN n]
    rfl

/-- **`add_scalar` run**: `x` observed, its bytes appended. -/
theorem drive_sendE (x : LeanVM.Parameters.E) (sp : Sponge) (pf : List UInt8) :
    drive (Script.sendE x) sp pf = some ((), observed sp x, pf ++ x.toBytes) := rfl

/-- **The script left at `1658`**: the layers from the first claim valued, then `open` of the
model's `eq` and `AtInstance`, complete the model's `prove`. -/
theorem whole_1658 (c : Call)
    (pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
      LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim)
    {a : OpenMoved} (heq : a.eq = eqM c) (hai : a.ai = atM c) :
    Whole c pl a 0 (claim0M c) (observed (sp1 c) (cvM c)) (c.pf ++ (cvM c).toBytes) := by
  refine Cont.intro fun r h ↦ ?_
  unfold ProverAsm.Model.KeccakGkr.Witness.WitnessM.prove
  rw [drive_bind, ProverAsm.Model.KeccakGkr.Ps.sampleVec, drive_sampleN, Option.bind_some,
    drive_bind, ProverAsm.Model.KeccakGkr.Ps.addScalar, drive_sendE, Option.bind_some,
    List.range_eq_range']
  rw [heq, hai, Nat.sub_zero] at h
  exact h

end

end ProverX64V3Clmul.KeccakGkr.Prove
