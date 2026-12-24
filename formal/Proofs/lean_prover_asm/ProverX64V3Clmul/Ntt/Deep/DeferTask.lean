module

public import ProverX64V3Clmul.Ntt.Deep.DeferGrow
public import ProverX64V3Clmul.Ntt.Deep.DeferLen
public import ProverX64V3Clmul.Ntt.Deep.Loop

/-!
# `DeepPass::in_place`'s closure: a deferred task

`task_def`: a deferred task (`defer = true`) from the loop's head to the loop's step or a stop: its view
(`head_c69`), the scratch's first use (`register`, `c223_c229`, `c229_c99`) or the borrow (`c99_next`), the lines grown
if short (`c233_c240` through `do_reserve_and_handle`, `c240_c122`, then `c122_next` with `memset`, `c139_c146`,
`c146_c152`, `c152_c157`), the deferred `run_layers` (`c157_c180`), the sink's call if any (`c180_next`, `c185_c186`,
`c186_c192`, `c192_c22`), the borrow's release (`c22_c25`).
-/

namespace ProverX64V3Clmul.Ntt.Deep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.DeepDeepPassClosure0
open ProverAsm.Statement.RawVec (ReserveSpecFor)
open ProverX64V3Clmul.Ntt.Transpose (pcsReserveSym)

set_option Elab.async false

public section

namespace DCtx

variable {x : DCtx} [Host] {k : Nat}

/-- **From the lines' growth to the deferred `run_layers`' call** (`c122` to `c157`). -/
theorem c122_c157 (hp : Placed code k) (hx : x.Ok) (hset : MemsetSpec x.Sc) {t : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 208 x.Out NoH c122 (x.P122 t) g st) :
    Eventually (step1 Host.exe)
      (fun st' ↦ (∃ g', At2 k x.m0 208 x.Out NoH c157 (x.P157 t) g' st') ∨ AtStop st') st := by
  refine (c122_next hp hx hset hA).bind fun st1 h1 ↦ ?_
  have h146 : Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 208 x.Out NoH c146 (x.P146 t) g' st') st1 := by
    rcases h1 with h1 | ⟨_, h1⟩
    · exact .done _ h1
    · exact c139_c146 hp hx h1
  exact h146.bind fun st2 ⟨_, h2⟩ ↦ (c146_c152 hp hx h2).bind fun st3 ⟨_, h3⟩ ↦
    (c152_c157 hp hx h3).mono fun _ h ↦ .inl h

/-- **A deferred task** (`defer = true`): from the loop's head to the loop's step or a stop. -/
theorem task_def (hp : Placed code k) (hx : x.Ok) {Srg : Nat}
    (hreg : ProverX64V3Clmul.Runtime.Register.RegisterSpec x.rt Srg) (hrg : Srg + 56 ≤ x.Sc) (hset : MemsetSpec x.Sc)
    (hres : ReserveSpecFor pcsReserveSym lineBytes lineBytes true x.rt x.Sc) (hrl : RunLayersSpecD x.Sr)
    (htal : ∀ t ∈ runLayersTables, (Kraken.label! t.1).toBitVec.toNat % tableAlign t.1 = 0)
    (hlogD : 1 ≤ x.p.logD) (hw0 : x.w ≠ 0) (hdata : ∀ s ∈ x.sink, s.1.data ≠ 0) (hdef : x.defer = true) :
    x.TaskRun k := by
  intro t g st hA
  refine (head_c69 hp hx hA).bind fun st1 ⟨_, h1⟩ ↦ (c69_def hp hx hdef h1).bind fun st2 h2 ↦ ?_
  have h99 : Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 208 x.Out NoH c99 (x.P99 t) g' st') st2 := by
    rcases h2 with ⟨_, h2⟩ | h2
    · exact (c223_c229 hp hx hreg hrg h2).bind fun st3 ⟨_, h3⟩ ↦ c229_c99 hp hx h3
    · exact .done _ h2
  refine h99.bind fun st3 ⟨_, h3⟩ ↦ (c99_next hp hx h3).bind fun st4 h4 ↦ ?_
  have h157 : Eventually (step1 Host.exe)
      (fun st' ↦ (∃ g', At2 k x.m0 208 x.Out NoH c157 (x.P157 t) g' st') ∨ AtStop st') st4 := by
    rcases h4 with h4 | ⟨_, h4⟩ | ⟨_, h4⟩
    · exact .done _ (.inl h4)
    · refine (c233_c240 hp hx hres h4).bind fun st5 h5 ↦ ?_
      rcases h5 with ⟨_, h5⟩ | hs
      · exact (c240_c122 hp hx h5).bind fun st6 ⟨_, h6⟩ ↦ c122_c157 hp hx hset h6
      · exact .done _ (.inr hs)
    · exact c122_c157 hp hx hset h4
  refine h157.bind fun st5 h5 ↦ ?_
  rcases h5 with ⟨_, h5⟩ | hs
  · refine (c157_c180 hp hx hrl htal hlogD hw0 h5).bind fun st6 h6 ↦ ?_
    rcases h6 with ⟨_, h6⟩ | hs
    · have h22 : Eventually (step1 Host.exe)
          (fun st' ↦ (∃ g', At2 k x.m0 208 x.Out NoH c22 (x.P22 t) g' st') ∨ AtStop st') st6 := by
        refine (c180_next hp hx hdef hdata h6).bind fun st7 h7 ↦ ?_
        rcases h7 with h7 | ⟨_, h7⟩
        · exact .done _ (.inl h7)
        · refine (c185_c186 hp hx h7).bind fun st8 ⟨_, h8⟩ ↦ (c186_c192 hp hx hdef h8).bind fun st9 h9 ↦ ?_
          rcases h9 with ⟨_, h9⟩ | hs
          · exact (c192_c22 hp hx h9).mono fun _ h ↦ .inl h
          · exact .done _ (.inr hs)
      exact h22.bind fun st7 h7 ↦ h7.elim (fun ⟨_, h7⟩ ↦ (c22_c25 hp hx h7).mono fun _ h ↦ .inl h)
        fun hs ↦ .done _ (.inr hs)
    · exact .done _ (.inr hs)
  · exact .done _ (.inr hs)

end DCtx

end

end ProverX64V3Clmul.Ntt.Deep
