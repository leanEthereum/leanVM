module

public import ProverAsm.Commit.X64.Absorb.AExit
public import ProverAsm.Commit.X64.Keep.SegComplete
public import ProverAsm.Heavy

/-!
# The sink call's runs between `complete`'s atomic accesses, and its return

The machine side of a sink call's segments after its first `lock xadd` (`Keep/SinkSteps.lean`), for a call `c`
of `complete` made by `absorb` (entered at `m0`), whose every return in its contract reaches `absorb`'s epilogue
(`Absorb.cC`, `hdone`):

- `xadd_step`: the `lock xadd` (`Complete.cX`) is one machine step to right after it (`Complete.cXa`), in the
  call pinned to the builders the arrival leaves (`Call.arrivePin`), which returns as `c` does;
- `cXa_next`: from right after a `lock xadd`, the machine reaches a stop, the next `lock xadd` (`xadd_round`)
  of the unit's group, or `absorb`'s return in its contract (`cC_ret`: `complete`'s return, the epilogue
  `Absorb.absorb_exit`).
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Keccak
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle
open ProverAsm.Commit.X64.Complete
open ProverAsm.Commit.X64.Absorb (AbsorbPreW Xa Xn PC)
open ProverAsm.Commit.X64.Finish (AtF)
open LeanVM.Parameters

@[expose] public section

section
variable [Host] {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder} {np up : BitVec 64}
  {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} {first : Nat} {xs : List K}
  {m0 : MachineData} {ka kq : Nat}

/-- `absorb`'s return in its contract, from its entry `m0`. -/
def AbsorbRet (rt : Runtime) (S lanes : Nat) (σ0 : RtState) (st : Builder) (np up : BitVec 64)
    (ups : List (BitVec 64)) (fp : Option (BitVec 64 × Nat)) (done : Nat → Bool) (first : Nat) (xs : List K)
    (m0 : MachineData) (s : MachineState) : Prop :=
  s.pc = retOf m0 ∧ rspOf s.data = rspOf m0 + 8#64 ∧ AbsorbPost rt S lanes σ0 st np up ups fp done first xs m0 s.data

/-- **`complete`'s return to `absorb`'s**: from a return of the call `c` in its contract, which reaches
`absorb`'s epilogue (`hdone`), the epilogue returns in `absorb`'s contract. -/
theorem cC_ret (hpa : Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) (hF : FlagsAt m0.dmem st fp done)
    (hS : Absorb.fsz ≤ S) (hl0 : 0 < lanes) (hl : lanes ≤ 512) {c : Call}
    (hdone : ∀ s2, c.Done s2 → ∃ g', AtF ka m0 Absorb.fsz σ0 S (Xa m0 st np up ups fp) Absorb.cC
      (PC rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs) g' s2)
    {s : MachineState} (hs : c.Done s) :
    Eventually (step1 Host.exe) (AbsorbRet rt S lanes σ0 st np up ups fp done first xs m0) s :=
  let ⟨_, hA⟩ := hdone s hs
  Absorb.absorb_exit hpa h hF hS hl0 hl hA

/-- **The `lock xadd`, as a sink call's atomic access**: one machine step to right after it, in the call
pinned to the builders the arrival leaves, which returns as `c` does (`Done` does not read the pin). -/
theorem xadd_step (hpq : Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq) {c : Call} (hp : PreC c)
    {g : Nat → BitVec 64} {s : MachineState} (hA : At2 kq c.m0 fsz c.Out c.Hx cX c.PX g s) :
    step1 Host.exe s (fun s' => ∃ c' : Call, c' = { c with pin := c.arrivePin g } ∧ PreC c' ∧
      (∀ s2, c'.Done s2 ↔ c.Done s2) ∧ ∃ g', At2 kq c'.m0 fsz c'.Out c'.Hx cXa c'.PA g' s' ∧
        ∀ j, j ≠ 44 → g' j = g j) :=
  step1_mono (cX_xadd hpq hp hA) fun _ ⟨g', hX, hg⟩ => ⟨_, rfl, hp.repin _, fun _ => Iff.rfl, g', hX, hg⟩

/-- **From right after a `lock xadd`**: the machine reaches a stop, `absorb`'s return in its contract, or the
next `lock xadd` of the unit's group (ghosts `20`, `21`, `22` the unit, `level + h` and the unit's first
node). -/
theorem cXa_next (hpa : Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpq : Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) (hF : FlagsAt m0.dmem st fp done)
    (hS : Absorb.fsz ≤ S) (hl0 : 0 < lanes) (hl : lanes ≤ 512) {c : Call} (hp : PreC c)
    (hHM : HashManySpec c.S0)
    (hdone : ∀ s2, c.Done s2 → ∃ g', AtF ka m0 Absorb.fsz σ0 S (Xa m0 st np up ups fp) Absorb.cC
      (PC rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs) g' s2)
    {g : Nat → BitVec 64} {s : MachineState} (hA : At2 kq c.m0 fsz c.Out c.Hx cXa c.PA g s) :
    Eventually (step1 Host.exe) (fun s' => AtStop s' ∨ AbsorbRet rt S lanes σ0 st np up ups fp done first xs m0 s' ∨
      ∃ g', At2 kq c.m0 fsz c.Out c.Hx cX c.PX g' s' ∧
        g' 20 = g 31 ∧ g' 21 = g 24 ∧ g' 22 = BinOp.apply .sub .W64 (g 33) (g 41)) s :=
  (xadd_round hpq hp hHM hA).bind fun s' hs => by
    rcases hs with hs | hs | hs
    · exact (cC_ret hpa h hF hS hl0 hl hdone hs).mono fun _ hs => .inr (.inl hs)
    · exact .done _ (.inl hs)
    · exact .done _ (.inr (.inr hs))

end

end

#guard_axioms cC_ret
#guard_axioms xadd_step
#guard_axioms cXa_next

end ProverAsm.Commit.X64.Keep
