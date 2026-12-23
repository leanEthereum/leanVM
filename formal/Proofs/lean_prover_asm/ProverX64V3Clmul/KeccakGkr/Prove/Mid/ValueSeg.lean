module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueDisp
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueXor
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueInlDone

/-!
# `AtInstance::value`: the segment `1239 → 1590` (x86-64)

From the `AtInstance` stored (`c1239`, `P1239`) to the accumulators' XOR (`c1590`, `P1590`):

- the task count (`to1272`), `TOPOLOGY`'s region (`c1272T_step`), the buffer (`c1272T_walk`,
  `posix_memalign` under `PosixMemalignSpec`), the tags zeroed (`zero_steps`);
- the dispatch: the pool's path (`value_pool`, under `ValueDispH`) to its end (`c1529`), or the
  inline path's head (`InlFrom`), from which the inline path (`1558`–`1581`, `1822`–`1911`,
  `ValueInl*`) goes on to `c1529` (`valueInlStep`);
- the accumulators XORed (`xor_steps`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

@[expose] public section

variable [Host]

/-- **The inline path's step**: from its head, reached from `c1394` at `st`, to a stop entry or
the dispatch's end (`c1529`). -/
def ValueInlStep (k : Nat) (c : Call) : Prop :=
  ∀ (g : Nat → BitVec 64) (st st' : MachineState),
    At2 k c.m0 2008 (Out c) NoH c1394 (P1394 c) g st → InlFrom k c g st st' →
    Eventually (step1 Host.exe) (fun st'' ↦ AtStop st'' ∨
      ∃ g', At2 k c.m0 2008 (Out c) NoH c1529 (P1529 c) g' st'') st'

end

public section

variable [Host] {k : Nat} {c : Call}

/-- **The inline path** (`ValueInl*`): from its head to a stop entry or the dispatch's end. -/
theorem valueInlStep (hp : Placed WitnessProve.code k) (he : Entry c) (hcid : WorkerIdCell c.X)
    (hcnw : NoWrap c.X.cell 8) (hwt : WorkerTls c.Rd c.m0.dmem c.X) : ValueInlStep k c := by
  intro g st st' hA ⟨d0, lines, σc, hV, haway, hinl⟩
  let x : VI := ⟨c, g, st, d0, lines, σc, st'⟩
  have hx : x.Ok k := ⟨he, hA, hV, haway, hinl, hcid, hcnw, hwt⟩
  refine (to1830 hp hx).bind fun s1 h1 ↦ h1.elim (fun h ↦ .done _ (.inl h)) fun ⟨_, h1⟩ ↦ ?_
  refine (loops hp hx h1).bind fun s2 h2 ↦ h2.elim (fun h ↦ .done _ (.inl h)) fun ⟨_, h2⟩ ↦ ?_
  exact (edge1526 hp hx h2).mono fun _ h ↦ .inr h

/-- **`AtInstance::value`'s segment** (`1239 → 1590`): from the seam `c1239` to the seam `c1590`,
or a stop. -/
theorem value_1239_1590 (hp : Placed WitnessProve.code k) (he : Entry c)
    (hpm : PosixMemalignSpec c.rt c.S) (hH : ValueDispH c)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c1239 (P1239 c) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ g', At2 k c.m0 2008 (Out c) NoH c1590 (P1590 c) g' st') st := by
  -- from the dispatch's end on
  have fromDone : ∀ {g : Nat → BitVec 64} {s : MachineState},
      At2 k c.m0 2008 (Out c) NoH c1529 (P1529 c) g s →
      Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
        ∃ g', At2 k c.m0 2008 (Out c) NoH c1590 (P1590 c) g' st') s :=
    fun h ↦ (xor_steps hp he h).mono fun _ h ↦ .inr h
  -- from the tags zeroed on
  have from1394 : ∀ {g : Nat → BitVec 64} {s : MachineState},
      At2 k c.m0 2008 (Out c) NoH c1394 (P1394 c) g s →
      Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
        ∃ g', At2 k c.m0 2008 (Out c) NoH c1590 (P1590 c) g' st') s := fun {g s} h ↦
    (value_pool hp he hH h).bind fun s1 h1 ↦ by
      rcases h1 with h1 | ⟨g1, h1⟩ | h1
      · exact .done _ (.inl h1)
      · exact fromDone h1
      · exact (valueInlStep hp he hH.2.2.2.1 hH.2.2.2.2.1 hH.2.1 g s s1 h h1).bind fun s2 h2 ↦
          h2.elim (fun h ↦ .done _ (.inl h)) fun ⟨_, h⟩ ↦ fromDone h
  refine (to1272 hp he hA).bind fun s1 h1 ↦ ?_
  rcases h1 with h1 | ⟨g1, h1⟩
  · exact .done _ (.inl h1)
  refine (c1272T_walk hp he hpm (c1272T_step he h1)).bind fun s2 h2 ↦ ?_
  rcases h2 with h2 | ⟨g2, h2⟩
  · exact .done _ (.inl h2)
  refine (zero_steps hp he h2).bind fun s3 h3 ↦ ?_
  rcases h3 with h3 | ⟨g3, h3⟩
  · exact .done _ (.inl h3)
  · exact from1394 h3

end

#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.valueInlStep
#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.value_1239_1590

end ProverX64V3Clmul.KeccakGkr.Prove
