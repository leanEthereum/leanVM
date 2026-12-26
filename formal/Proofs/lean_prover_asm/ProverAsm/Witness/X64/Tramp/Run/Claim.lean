module

public import ProverAsm.Witness.X64.Tramp.Run.Loop
public import ProverAsm.Witness.X64.Tramp.Slice.Spec
public import ProverAsm.Witness.X64.Tramp.Round.Spec
public import ProverAsm.Witness.X64.Tramp.Pad

/-!
# `run`'s trampoline on a claim

The pieces, cut by cut, joined:

- `block_step`: a block task, from `block`'s first loop (`c98`) to the task's end (`c34`): the
  inputs sliced (`SliceSpec`), segment `0`, the rounds and their segments, the frees;
- `task_step`: a task, from the loop's head: past the inputs the padding (`PadSpec`), else the
  allocations and the block task;
- `claim_step`: the claim's tasks, from the head to the return;
- `run_claim`: from the trampoline's entry, the return with `RunPost`, or a stop entry.

`SliceSpec`, `RoundSpec` and `PadSpec` are the pieces' theorems (`slice_spec`, `roundSpec`,
`pad_spec`); the callees' contracts (`calloc`, `free`, `memcpy`, `positions::linear` and the
`lanes` closure) are the hypotheses.
-/

namespace ProverAsm.Witness.X64.Tramp.Run

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Witness.X64.Lanes (LanesSpec)
open ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0

@[expose] public section

section
variable [Host] {k : Nat} {x : Ctx}

/-- What a task reaches: the task's end, the task kept, or a stop entry. -/
def TaskEnd (k : Nat) (x : Ctx) (g : Nat → BitVec 64) (st' : MachineState) : Prop :=
  (∃ g', At2 k x.m0 48 x.Out (H34 x) c34 (P34 x) g' st' (rtRel x.σ0.own) ∧ g' 25 = g 25) ∨ AtStop st'

/-- **A block task**, from `block`'s first loop to the task's end. -/
theorem block_step (hp : Placed code k) (hx : Ok x) (hfs : FreeSpec x.rt x.S')
    (hls : LanesSpec x.S') (hlin : ProverAsm.Statement.Keccak.LinearSpec) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 48 x.Out (Hh x) c98 (P98 x) g st (rtRel x.σ0.own)) :
    Eventually (step1 Host.exe) (TaskEnd k x g) st := by
  have hfrees : ∀ {g' : Nat → BitVec 64} {st' : MachineState},
      At2 k x.m0 48 x.Out (Hh x) c26 (P26 x) g' st' (rtRel x.σ0.own) → g' 25 = g 25 →
      Eventually (step1 Host.exe) (TaskEnd k x g) st' := fun hA' h25 ↦
    (c26_step hp hx hfs hA').bind fun _ ⟨g2, hA2, e2⟩ ↦ (c32_step hp hx hfs hA2).mono
      fun _ ⟨g3, hA3, e3⟩ ↦ .inl ⟨g3, hA3, by rw [e3, e2, h25]⟩
  refine (c98_step hx (Slice.slice_spec hp) hA).bind fun st1 h1 ↦ ?_
  rcases h1 with hA1 | hstop
  · refine (c507_step hp hx hls hA1).bind fun st2 ⟨g2, hA2, he2⟩ ↦ ?_
    refine (c557_step hp hx hA2).bind fun st3 h3 ↦ ?_
    rcases h3 with ⟨g3, hA3, he3, -⟩ | ⟨g3, hA3, e3⟩
    · refine (rounds_step hp hx hls (Round.roundSpec hp hlin) _ g3 st3 hA3 le_rfl).bind fun st4 h4 ↦ ?_
      rcases h4 with ⟨g4, hA4, e4⟩ | hstop
      · exact hfrees hA4 (by rw [e4, he3 25 (by decide), he2 25 (by decide)])
      · exact .done _ (.inr hstop)
    · exact hfrees hA3 (by rw [e3, he2 25 (by decide)])
  · exact .done _ (.inr hstop)

/-- **A task**, from the loop's head to its end. -/
theorem task_step (hp : Placed code k) (hx : Ok x) (hcs : CallocSpec x.rt x.S')
    (hfs : FreeSpec x.rt x.S') (hmc : MemcpySpec x.S') (hls : LanesSpec x.S')
    (hlin : ProverAsm.Statement.Keccak.LinearSpec) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out (Hh x) head (Ph x) g st (rtRel x.σ0.own)) :
    Eventually (step1 Host.exe) (TaskEnd k x g) st := by
  refine (head_step hp hx hcs hA).bind fun st1 h1 ↦ ?_
  rcases h1 with hstop | ⟨g1, hA1, e1⟩ | ⟨g1, hA1, e1⟩
  · exact .done _ (.inr hstop)
  · exact (pad_step hx (pad_spec hp hmc) hA1).mono fun _ h ↦
      h.imp (fun h ↦ ⟨g1, h, e1⟩) id
  · refine (c88_step hp hx hcs hA1).bind fun st2 h2 ↦ ?_
    rcases h2 with hstop | ⟨g2, hA2, e2⟩
    · exact .done _ (.inr hstop)
    refine (c94_step hp hx hA2).bind fun st3 h3 ↦ ?_
    rcases h3 with hstop | ⟨g3, hA3, e3⟩
    · exact .done _ (.inr hstop)
    exact (block_step hp hx hfs hls hlin hA3).mono fun _ h ↦
      h.imp (fun ⟨g4, h4, e4⟩ ↦ ⟨g4, h4, by rw [e4, e3, e2, e1]⟩) id

/-- What the claim reaches: the return with `RunPost`, or a stop entry. -/
def ClaimEnd (x : Ctx) (st' : MachineState) : Prop :=
  (st'.pc = retOf x.m0 ∧ rspOf st'.data = rspOf x.m0 + 8#64 ∧ RunPost x st'.data) ∨ AtStop st'

/-- **The claim's tasks**, from the loop's head to the return. -/
theorem claim_step (hp : Placed code k) (hx : Ok x) (hcs : CallocSpec x.rt x.S')
    (hfs : FreeSpec x.rt x.S') (hmc : MemcpySpec x.S') (hls : LanesSpec x.S')
    (hlin : ProverAsm.Statement.Keccak.LinearSpec) :
    ∀ n (g : Nat → BitVec 64) (st : MachineState),
      At2 k x.m0 48 x.Out (Hh x) head (Ph x) g st (rtRel x.σ0.own) → x.stop - (g 25).toNat ≤ n →
      Eventually (step1 Host.exe) (ClaimEnd x) st
  | n, g, st, hA, hn => by
    have ht := hA.p.2.1
    refine (task_step hp hx hcs hfs hmc hls hlin hA).bind fun st1 h1 ↦ ?_
    rcases h1 with ⟨g1, hA1, e1⟩ | hstop
    · refine (c34_step hp hx hA1).bind fun st2 h2 ↦ ?_
      rcases h2 with ⟨g2, hA2, e2⟩ | ⟨g2, hA2⟩
      · cases n with
        | zero => have := ht.2.1; omega
        | succ n =>
          exact claim_step hp hx hcs hfs hmc hls hlin n g2 st2 hA2 (by rw [e2, e1]; omega)
      · exact (c846_exit hp hx hA2).mono fun _ h ↦ .inl h
    · exact .done _ (.inr hstop)

/-- **`run`'s trampoline on a claim**: from its entry, the return with `RunPost`, or a stop
entry. -/
theorem run_claim (hp : Placed code k) (hx : Ok x) (hcs : CallocSpec x.rt x.S')
    (hfs : FreeSpec x.rt x.S') (hmc : MemcpySpec x.S') (hls : LanesSpec x.S')
    (hlin : ProverAsm.Statement.Keccak.LinearSpec) :
    Eventually (step1 Host.exe) (ClaimEnd x) ⟨x.m0, Host.addrOf k⟩ :=
  (to_c10 hp hx).bind fun _ ⟨_, hA1⟩ ↦ (c10_step hp hx hA1).bind fun _ ⟨g2, hA2⟩ ↦
    claim_step hp hx hcs hfs hmc hls hlin _ g2 _ hA2 le_rfl

end

end

end ProverAsm.Witness.X64.Tramp.Run
