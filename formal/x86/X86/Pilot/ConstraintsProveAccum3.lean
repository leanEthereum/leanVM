module

public import X86.Pilot.ConstraintsProveAccum2
import all X86.Pilot.ConstraintsProveWalksB
import all X86.Pilot.ConstraintsProveWalksE
import all X86.Pilot.ConstraintsProveWalksU
public meta import X86.Code.F.Constraints_prove_cc680035
public meta import X86.Sym

/-!
# `constraints::prove`: a table's message accumulated, 463 to 159 (`AccumOk`)

Walk `w463`: `u` stored, the endpoint chosen (`p0` when `zeta_m ≠ 0`, else `p1`), `field::mul` by the weight;
`w477`: added to `p`'s endpoint, `field::mul` of the quadratic coefficient; `w486`, `w156`: added, the next table.
-/

namespace X86.Pilot.ConstraintsProveAccum3

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProveSteps X86.Pilot.ConstraintsProveKit
open X86.Pilot.ConstraintsProveAccumDefs X86.Pilot.ConstraintsProveAccum1 X86.Pilot.ConstraintsProveAccum2
open X86.Pilot.ConstraintsProveWalksU X86.Code.F.Constraints_prove_cc680035
open X86.Pilot.ConstraintsProveWalksE (S477 w477 S486 w486)
open X86.Pilot.ConstraintsProveWalksB (S156 w156)
open X86.Pilot.ConstraintsProveRoundHead (pow_dvd8)
open X86.Pilot.StackOpenDefs (at')

@[expose] public section

theorem ite_eval [Labels] (E : Env) (c : SBool) (a b : Sym) :
    (Sym.ite c a b).eval E = if c.eval E then a.eval E else b.eval E := rfl

theorem bin_eval [Labels] (E : Env) (o : BinOp) (w : Width) (a b : Sym) :
    (Sym.bin o w a b).eval E = BinOp.apply o w (a.eval E) (b.eval E) := rfl

theorem reg_eval [Labels] (d : MachineData) (R : List (BitVec 64 × Nat)) (v : Nat → BitVec 64) (ret : BitVec 64)
    (r : Reg64) : (Sym.reg r).eval (Env.ofMachine d R v ret) = reg d r := rfl

theorem xof_sub {m : MachineData} {l l' : List (Nat × Nat × Nat)} (h : ∀ p ∈ l, p ∈ l') {q : BitVec 64} :
    Xof m l q → Xof m l' q := fun ⟨p, hp, a, b⟩ => ⟨p, h p hp, a, b⟩

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

def lim3 : List (Nat × Nat × Nat) :=
  [(0, 24, 32), (0, 48, 56), (0, 64, 80), (0, 328, 336), (0, 336, 344), (0, 768, 776)]

/-- An `R0`-based environment over a state with what every cut keeps, and its frame loads. -/
theorem env0 (hpre : Pre K Kc D m) {st : MachineState} (hB : Body K m st) (ret : BitVec 64) :
    (Env.ofMachine st.data [(R0 m, 832)] (fun _ => 0) ret).WF ∧
    Match (Env.ofMachine st.data [(R0 m, 832)] (fun _ => 0) ret) ((init [832] [(.rsp, .ptr 0 32)]).withAlign 0 5)
      st.data ∧
    ∀ o, o + 8 ≤ 800 → (Sym.load 0 (o + 32) 8).eval (Env.ofMachine st.data [(R0 m, 832)] (fun _ => 0) ret) =
      word st.data.dmem (fa m o) := by
  obtain ⟨g1, g2, g3, gw, gs, gg, gr, ga⟩ := geo hpre
  obtain ⟨m0, n0⟩ := r0_map hpre hB.ko
  have hwf : (Env.ofMachine st.data [(R0 m, 832)] (fun _ => 0) ret).WF :=
    Env.wf_of ⟨⟨m0, n0⟩, trivial⟩ (List.pairwise_singleton _ _)
  refine ⟨hwf, ?_, fun o ho => ?_⟩
  · have h0 : Match (Env.ofMachine st.data [(R0 m, 832)] (fun _ => 0) ret) (init [832] [(.rsp, .ptr 0 32)])
        st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨(hB.rsp.trans (r0_32 m).symm).trans (eval_ptr rfl 32).symm, trivial⟩
        trivial trivial trivial
    refine h0.withAlign (r := 0) (k := 5) ?_
    rw [Env.base_eq (b := R0 m) (n := 832) rfl]; omega
  · rw [show (Sym.load 0 (o + 32) 8).eval (Env.ofMachine st.data [(R0 m, 832)] (fun _ => 0) ret) =
      (Env.ofMachine st.data [(R0 m, 832)] (fun _ => 0) ret).load 0 (o + 32) 8 from rfl,
      load_eq (r := 0) rfl m0 (by omega), r0_add]

end

end

end X86.Pilot.ConstraintsProveAccum3
