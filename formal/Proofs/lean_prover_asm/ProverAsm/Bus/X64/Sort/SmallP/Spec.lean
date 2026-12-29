module

public import ProverAsm.Bus.X64.Sort.SmallP.Right
public import ProverAsm.Bus.X64.Sort.SmallP.End
public import ProverAsm.Bus.X64.Sort.Stop
public import ProverAsm.Heavy

/-!
# `small_sort_general<(usize, Placement)>`'s contract

`small_sort_nostop`: the ingested code placed on the host meets `UnstableSpec` from `0` to `32` elements and never
stops, given `1192` bytes of stack (the frame's `40` and the scratch's `1152`); `small_sort_spec` is the contract with
the stop. From the entry (`entry_step`) the cuts as a table (`node`, `fact`), each step strictly decreasing `μ`
(`cut_step`).
-/

namespace ProverAsm.Bus.X64.Sort.SmallP

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverX64V3Clmul.Witness.SplitStackClosure1Closure03

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {xs : List T} {m0 : MachineData}

/-- **Each cut's step.** -/
theorem cut_step (hp : Placed code k) (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) (n : Nat) (g : Nat → BitVec 64)
    (st : MachineState) (hA : AtP k S xs m0 (node n) (fact rt σ xs m0 n) g st) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 n g st.data) st := by
  match n, hA with
  | 0, hA =>
    exact Eventually.mono (s8_step hp hpre hSt hA) fun st' ⟨g', h⟩ =>
      Next.to 1 h (μ_rank (n' := 1) (n := 0) (by decide) _ _ _ _)
  | 1, hA =>
    exact Eventually.mono (q1_step hp hpre hSt hA) fun st' ⟨g', h⟩ =>
      Next.to 2 h (μ_rank (n' := 2) (n := 1) (by decide) _ _ _ _)
  | 2, hA => exact q2_step hp hpre hSt hA
  | 3, hA => exact s2_step hp hpre hSt hA
  | 4, hA => exact la_step hp hpre hSt hA
  | 5, hA => exact lb_step hp hpre hSt hA
  | 6, hA => exact lz_step hp hpre hSt hA
  | 7, hA => exact ra_step hp hpre hSt hA
  | 8, hA => exact rb_step hp hpre hSt hA
  | 9, hA => exact rz_step hp hpre hSt hA
  | 10, hA => exact mg_step hp hpre hSt hA
  | n + 11, hA => exact od_step hp hpre hSt hA

/-- **`small_sort_general<(usize, Placement)>` meets its contract without a stop**, from `0` to `32` elements, given
`1192` bytes of stack: the merge's ends meet, so `panic_on_ord_violation` is never called. -/
theorem small_sort_nostop (hp : Placed code k) (hSt : 1192 ≤ S) :
    UnstableS NoStop smallSortLabel rt S TripleAt 24 0 32 Le := by
  intro σ xs m0 hpre
  have hl : Kraken.label! smallSortLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  refine Eventually.bind (entry_step hp hpre hSt) fun st h => ?_
  rcases h with h | ⟨g, hA⟩ | ⟨g, hA⟩
  · exact .done _ h
  · exact Cfg.spec2 node (fun _ => Hs m0 24 xs.length) (fact rt σ xs m0) μ
      (fun n g st hA => cut_step hp hpre hSt n g st hA) (j := 3) hA
  · exact Cfg.spec2 node (fun _ => Hs m0 24 xs.length) (fact rt σ xs m0) μ
      (fun n g st hA => cut_step hp hpre hSt n g st hA) (j := 0) hA

/-- **`small_sort_general<(usize, Placement)>` meets its contract**, from `0` to `32` elements, given `1192` bytes of
stack. -/
theorem small_sort_spec (hp : Placed code k) (hSt : 1192 ≤ S) :
    UnstableSpec smallSortLabel rt S TripleAt 24 0 32 Le :=
  fun σ xs => (small_sort_nostop hp hSt σ xs).any

end

end

#guard_axioms small_sort_spec

end ProverAsm.Bus.X64.Sort.SmallP
