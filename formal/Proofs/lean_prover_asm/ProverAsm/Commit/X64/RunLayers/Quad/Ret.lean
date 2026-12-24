module

public import ProverAsm.Commit.X64.RunLayers.Quad.Inv
public meta import Elf.X64.Sym.Cfg.EdgeFast
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.RunLayers.Quad.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure3

/-!
# The radix-4 closure: the return (`c1431`)

Every group done (`P1431`): the epilogue's walk, which writes nothing, returns with `QuadPost`.
-/

namespace ProverAsm.Commit.X64.RunLayers.Quad

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers
open ProverX64V3Clmul.Ntt.RunLayersClosure3

set_option Elab.async false

sym_walk w1431 := run code (jumpTable code) cuts c1431.i c1431.S

@[expose] public section

theorem x1431 : exitOk 48 c1431.toCut w1431.S0 (.var 16) [] = true := by decide +kernel

section
variable [Host] {k S : Nat} {a : QuadArgs} {m0 : MachineData}

/-- **The return**, every group done: `QuadPost`. -/
theorem c1431_step (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) c1431 (P1431 S a m0) g st) :
    Eventually (step1 Host.exe) (Fin S a m0) st := by
  obtain ⟨⟨hb0, -⟩, hrows⟩ := hA.p
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w1431 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => .done _ (.inl ?_), trivial⟩
  obtain ⟨h1, h2, h3, -⟩ := hA.exit hm hpc x1431
  have hw : writesWithin w1431.S0 [] = true := by
    have := x1431
    simp only [exitOk, Bool.and_eq_true] at this
    exact this.2
  have hsame : ∀ x, st'.data.dmem.get? x = st.data.dmem.get? x := fun x =>
    hm.sameOutside_within hA.wf hw x fun h => (not_inLim_nil h).elim
  refine ⟨h1, h2, ?_, fun x hx => (hsame x).trans (hb0.2 x hx), h3, (hm.df.trans rfl).trans hb0.1⟩
  exact Shape.Rows.post (hrows.frame fun i _ => hsame _)

end

end

end ProverAsm.Commit.X64.RunLayers.Quad
