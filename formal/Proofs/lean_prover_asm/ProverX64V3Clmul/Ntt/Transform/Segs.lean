module

public import ProverX64V3Clmul.Ntt.Transform.Cuts

/-!
# `transform`'s segments that the walks do not cross

`transform`'s cut proof (`Cfg.spec2` over `Ntt.Transform.Cuts`) walks every directive between its cuts
but five segments, each from a cut to a cut (`SegSpec`):

| segment | from | to | what runs |
| --- | --- | --- | --- |
| `transpose` | `c291` | `c427` | the transpose's dispatch (the kit's site `tpK`) |
| `gathered` | `c602` | `c457` | a gathered pass's dispatch (`gaK`), inside the passes' loop (`Ntt.Transform.Walks3`) |
| `withMessage` | `c926` | `c1158` | `DeepPass::with_message`'s call, returning to 927, which jumps to 1158 |
| `deep` | `c1022` | `c1158` | the deep pass's dispatch (`dpK`) |
| `handOver` | `c1231` | `c1417` | the hand-over's dispatch (`hoK`), its inline path calling the sink |

They are hypotheses of the proof (`Segments`), each a proof obligation: the kit's `disp_specK` (the
transpose, a gathered pass, the deep pass, sites `tpK`, `gaK`, `dpK` of `Ntt.Transform.Sites`) or
`disp_spec_poolK` (the hand-over, `hoK`) with the jobs' contracts (`Contract.Commit.TransformJobs`) and
the walks of the sites' code (`Ntt.Transform.SegAll`).

`with_message`'s segment is unreachable (`seg_withMessage`): directive 919 enters `c926` only with the
source `Rows` (tag `2`, R14), and the new tag at `c842` is `0` (`Replicas`), so the cut proof's fact at
`c926` is `False`.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

variable [Host]

/-- **A segment of `transform`** from cut `A` to cut `B`, the cuts' heaps and facts indexed by their
directives (as `Cfg.spec2`'s): from `A`, the machine reaches `Q` (a stop entry or the return) or `B`. -/
def SegSpec (k : Nat) (m0 : MachineData) (Out : BitVec 64 → Prop)
    (heap : Nat → (Nat → BitVec 64) → BitVec 64 → Prop)
    (fact : Nat → (Nat → BitVec 64) → MachineData → Prop) (Q : MachineState → Prop) (A B : Cut2) : Prop :=
  ∀ g st, At2 k m0 fsz Out (heap A.i) A (fact A.i) g st →
    Eventually (step1 Host.exe) (fun st' ↦ Q st' ∨ ∃ g', At2 k m0 fsz Out (heap B.i) B (fact B.i) g' st') st

/-- **A segment that keeps the ghosts**: `SegSpec` with `B`'s ghosts `A`'s. The gathered passes' loop runs
the gathered segment once a pass, each from the layer the cut's ghost `80` names; its end names the same layer. -/
def SegSpecSame (k : Nat) (m0 : MachineData) (Out : BitVec 64 → Prop)
    (heap : Nat → (Nat → BitVec 64) → BitVec 64 → Prop)
    (fact : Nat → (Nat → BitVec 64) → MachineData → Prop) (Q : MachineState → Prop) (A B : Cut2) : Prop :=
  ∀ g st, At2 k m0 fsz Out (heap A.i) A (fact A.i) g st →
    Eventually (step1 Host.exe) (fun st' ↦ Q st' ∨ At2 k m0 fsz Out (heap B.i) B (fact B.i) g st') st

/-- **The segments the walks do not cross.** -/
structure Segments (k : Nat) (m0 : MachineData) (Out : BitVec 64 → Prop)
    (heap : Nat → (Nat → BitVec 64) → BitVec 64 → Prop)
    (fact : Nat → (Nat → BitVec 64) → MachineData → Prop) (Q : MachineState → Prop) : Prop where
  transpose : SegSpec k m0 Out heap fact Q c291 c427
  gathered : SegSpecSame k m0 Out heap fact Q c602 c457
  withMessage : SegSpec k m0 Out heap fact Q c926 c1158
  deep : SegSpec k m0 Out heap fact Q c1022 c1158
  handOver : SegSpec k m0 Out heap fact Q c1231 c1417

/-- **`with_message`'s segment**, for a fact at `c926` that never holds: no state is at `c926`. -/
theorem seg_withMessage {k : Nat} {m0 : MachineData} {Out : BitVec 64 → Prop}
    {heap : Nat → (Nat → BitVec 64) → BitVec 64 → Prop}
    {fact : Nat → (Nat → BitVec 64) → MachineData → Prop} {Q : MachineState → Prop}
    (h926 : ∀ g d, ¬ fact c926.i g d) : SegSpec k m0 Out heap fact Q c926 c1158 :=
  fun _ _ hA ↦ (h926 _ _ hA.p).elim

end

end ProverX64V3Clmul.Ntt.Transform
