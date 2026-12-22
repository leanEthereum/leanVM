module

public import Elf.X64.Frame
public meta import Elf.X64.Frame
public import ProverAsm.Keccak.X64.ScalarHead
public import ProverAsm.Keccak.X64.ScalarMid

/-!
# The scalar `keccak_f` of the `x86v3clmul` tier meets its contract

`keccakF_correct`: `keccak256_x86v3clmul::keccak_f`, placed anywhere in the program, meets
`KeccakFSpec`: from its entry, with the stack, the round constants and the 200 bytes at RDI as
`KeccakFPre` asks, it returns with those bytes Keccak-f[1600] of their lanes, having written only
them and its stack, the callee-saved registers and the direction flag kept.

The run, by its cuts (`Scalar.node`): the prologue's walk to the loop's head (`entry_edge`), then
from each cut the walk to the next, a round further (`round_edge`), until the last turn's second
round returns (`exit_post`); `Cfg.spec` chains them by the rounds left. `keccak_f` writes no vector
register and not the direction flag (`code_noZmmsDf`), so the run in the program stripped of such
instructions lifts to the program and keeps the flag (`Eventually.lift_stripZmmsDf`).
-/

namespace ProverAsm.Keccak.X64.Scalar

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Keccak.Keccak256KeccakF

public section

theorem node_even (q : Nat) : node (2 * q) = head q := by
  simp [node]

theorem node_odd (q : Nat) : node (2 * q + 1) = mid q := by
  simp only [node, Nat.mul_add_mod_self_left, Nat.reduceMod, one_ne_zero, ↓reduceIte]
  congr 1
  omega

/-- `keccak_f` writes no vector register and not the direction flag. -/
theorem code_noZmmsDf : ProverX64V3Clmul.Keccak.Keccak256KeccakF.code.all noZmmsDf = true := by heavy_decide

theorem entry_label : ProverX64V3Clmul.Keccak.Keccak256KeccakF.code[0]? = some (.label Statement.Keccak.keccakFSym) := rfl

section
variable [Host] {k : Nat} {m0 : MachineData}

/-- The return `keccak_f`'s contract asks for, but the direction flag. -/
abbrev Done (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ Post m0 st.data

/-- **From a cut**: the machine returns, or reaches the next cut, a round further. -/
theorem node_step (hp : Placed ProverX64V3Clmul.Keccak.Keccak256KeccakF.code k) (hpre : Statement.Keccak.KeccakFPre m0) {j : Nat}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At k m0 280 (node j) Xf (Fact m0 j) g st) :
    Eventually (step1 Host.exe) (fun st' => Done m0 st' ∨ ∃ j' g',
      At k m0 280 (node j') Xf (Fact m0 j') g' st' ∧ 24 - j' < 24 - j) st := by
  have hj := hA.p.1
  obtain ⟨q, rfl | rfl⟩ : ∃ q, j = 2 * q ∨ j = 2 * q + 1 := ⟨j / 2, by omega⟩
  · rw [node_even] at hA
    refine At.walk hp hA (runH q (by omega)) (by simp [AllOf, Stop.RetOk])
      ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
    have h := round_edge (A := head q) (B := mid q) (S := outH q) (σ := σH q) rfl rfl rfl rfl hpre hA
      hm hpc (chkH q (by omega)) (by omega)
    rw [← node_odd] at h
    exact .done _ (.inr ⟨_, _, h, by omega⟩)
  · rw [node_odd] at hA
    by_cases hq : q < 11
    · refine At.walk hp hA (runM q hq) (by simp [AllOf, Stop.RetOk])
        ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
      have h := round_edge (A := mid q) (B := head (q + 1)) (S := outM q) (σ := σM q) rfl rfl rfl rfl
        hpre hA hm hpc (chkM q hq) (by omega)
      rw [← node_even, show 2 * q + 1 + 1 = 2 * (q + 1) by omega] at h
      exact .done _ (.inr ⟨_, _, h, by omega⟩)
    · obtain rfl : q = 11 := by omega
      exact At.walk hp hA runM11 (by simp [AllOf, Stop.RetOk])
        ⟨fun st' ⟨hm, _, hpc⟩ => .done _ (.inl (exit_post hpre hA hm hpc chkX)), trivial⟩

/-- **`keccak_f`'s run**: from its entry, in a state `KeccakFPre` describes, the machine returns
as `KeccakFPost` says, but for the direction flag. -/
theorem keccakF_run (hp : Placed ProverX64V3Clmul.Keccak.Keccak256KeccakF.code k) (hpre : Statement.Keccak.KeccakFPre m0) :
    Eventually (step1 Host.exe) (Done m0) ⟨m0, Kraken.label! Statement.Keccak.keccakFSym⟩ := by
  rw [hp.label entry_label, Nat.add_zero]
  have hA : At k m0 280 entry Xf (fun _ _ => True) (fixedG m0 280) ⟨m0, Host.addrOf k⟩ :=
    At.entry (wf_entry hpre).toWFRo trivial
  refine At.walk hp hA runE (by simp [AllOf, Stop.RetOk]) ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have h0 : At k m0 280 (node 0) Xf (Fact m0 0) _ st' := entry_edge hpre hA hm hpc chkE
  exact Cfg.spec (node := node) (X := fun _ => Xf) (fact := Fact m0) (μ := fun j _ _ => 24 - j)
    (fun _ _ _ h => node_step hp hpre h) h0

end

/-- **The scalar `keccak_f` meets its contract**, placed anywhere in the program. -/
theorem keccakF_correct [h : Host] {k : Nat} (hp : Placed ProverX64V3Clmul.Keccak.Keccak256KeccakF.code k) : Statement.Keccak.KeccakFSpec := by
  intro m0 hpre
  have hL : @instLabelsOfHost (stripZmmsDfHost h) = @instLabelsOfHost h := stripZmmsDfHost_labels h
  have hrun := @keccakF_run (stripZmmsDfHost h) k m0 (hp.toStripZmmsDf code_noZmmsDf)
  rw [hL] at hrun
  exact Eventually.mono (Eventually.lift_stripZmmsDf (hrun hpre))
    fun st ⟨⟨h1, h2, h3, h4⟩, _, hdf⟩ =>
      ⟨h1, h2, show _ ∧ _ from ⟨h3, show _ ∧ _ from ⟨h4, hdf.trans hpre.1⟩⟩⟩

end

end ProverAsm.Keccak.X64.Scalar
