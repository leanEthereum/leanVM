module

public import ProverAsm.Layout.X64.Build.D2End
public import ProverAsm.Layout.X64.Build.RunG

/-!
# From S2's end to S4's start, over the segments not yet proved

`toC4`: from `c1038` with S2's facts (`X1038`), the pad tail's dispatch (D2, `SegD2`), the hand-off to S3's start
(`c1552_c3`, proved) and S3 with `write_committed`'s dispatch (D3, `SegS3D3`) reach S4's start with `PD4`, `X4`,
`TabKeep` and the model's buffers linked to `build`'s (`Link4`), or stop. D2 and S3 to D3 are hypotheses, in the
shape their proofs give.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout

@[expose] public section

section
variable [Host]

/-- **What S4's start holds**: `PD4` for some model's buffers `M` linked to `build`'s, with `X4`, `TabKeep` and
`TABLES`' buffers the start's or off the scratches (`GbOff`). -/
def At4 (k : Nat) (S : Nat) (σs : RtState) (T : Nat) (pool wp tb : BitVec 64) (sc : Scratches)
    (a : BuildArgs) (m0 : MachineData) (R : RtState → MachineData → Prop) (st : MachineState) : Prop :=
  ∃ g M, Link4 a M ∧ At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) c4
    (fun g d => PD4 R σs T sc pool wp k tb m0 M g d ∧ X4 a M g d ∧ TabKeep m0 d ∧ GbOff T sc m0 d) g st

/-- **The pad tail's dispatch** (D2): from `c1038` with `X1038` to `c1552` with `q`'s rest zeroed (`XD2`), or a
stop. -/
def SegD2 (k S : Nat) (σs : RtState) (T : Nat) (pool wp tb : BitVec 64) (sc : Scratches) (a : BuildArgs)
    (m0 : MachineData) (R : RtState → MachineData → Prop) : Prop :=
  ∀ g st, At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) c1038
      (PA R (X1038 σs T sc m0 a) σs T pool wp k tb (tb + addrOf inTaskDtpoffLabel) m0) g st →
    Eventually (step1 Host.exe) (fun st2 => (∃ g, At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0)
      (fun _ _ => False) c1552 (PA R (XD2 σs T sc m0 a) σs T pool wp k tb (tb + addrOf inTaskDtpoffLabel) m0) g st2) ∨
      AtStop st2) st

/-- **S3 and `write_committed`'s dispatch** (D3): from `c3` with `split_stack`'s result (`P3W`) to S4's start
(`At4`), or a stop. -/
def SegS3D3 (k : Nat) (S : Nat) (σs : RtState) (T : Nat) (pool wp tb : BitVec 64)
    (sc : Scratches) (a : BuildArgs) (m0 : MachineData) (R : RtState → MachineData → Prop) : Prop :=
  ∀ g st, At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) c3
      (P3W R σs T sc pool wp k tb (tb + addrOf inTaskDtpoffLabel) m0 a) g st →
    Eventually (step1 Host.exe) (fun st2 => At4 k S σs T pool wp tb sc a m0 R st2 ∨ AtStop st2) st

/-- **From S2's end to S4's start**: D2 (`SegD2`), the hand-off `c1552_c3`, then S3 and D3 (`SegS3D3`). -/
theorem toC4 {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat} {pool wp cell tb : BitVec 64}
    {sc : Scratches} {a : BuildArgs} {m0 : MachineData} {R : RtState → MachineData → Prop}
    (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hD2 : SegD2 k S σs T pool wp tb sc a m0 R)
    (hS3 : SegS3D3 k S σs T pool wp tb sc a m0 R) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) c1038
      (PA R (X1038 σs T sc m0 a) σs T pool wp k tb (tb + addrOf inTaskDtpoffLabel) m0) g st) :
    Eventually (step1 Host.exe) (fun st2 => At4 k S σs T pool wp tb sc a m0 R st2 ∨ AtStop st2) st := by
  refine (hD2 g st hA).bind fun st1 h1 => ?_
  rcases h1 with ⟨g1, hA1⟩ | hs
  · obtain ⟨g3, hA3⟩ := c1552_c3 h hA1
    exact hS3 g3 st1 hA3
  · exact .done _ (.inr hs)

end

end

end ProverAsm.Layout.X64.Build
