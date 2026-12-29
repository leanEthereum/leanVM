module

public import ProverAsm.Bus.X64.LayoutOf.Tail.Callees
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Bus.LeafCoordVec22
public meta import ProverAsm.Bus.X64.LayoutOf.Fn.Entry
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafCoordVec22
import ProverAsm.Heavy

/-!
# `drop_glue::<[[Vec<Vec<Coord>>; 2]]>` on no element

`dropPairsTo`: the drop of an empty slice returns and writes nothing but its stack. It needs 112 bytes of stack.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.CoordsDrop

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverAsm.Bus.X64.LayoutOf.Body (null_test)
open ProverX64V3Clmul.Bus.LeafCoordVec22

set_option Elab.async false

@[expose] public section

/-- The entry: the frame. The walk from it stops at directive 19, the head of the loop, which is not reached. -/
def e0 : Cut2 := startC 112 [] [] 0 []

sym_walk wE := run code (jumpTable code) [19] e0.i e0.S

theorem ckR : retCk 112 1 [] e0 wE.S0 [(0, 0, 112)] = true := by decide +kernel

end

public section

/-- **The drop of no element meets its contract**, from the placement of its code. -/
theorem dropPairsTo [Host] {Stp : MachineState → Prop} {rt : Runtime} {S k : Nat} (hp : Placed code k) (hS : 112 ≤ S) :
    DropPairsTo Stp rt S := by
  intro σ m ⟨h, h0⟩
  rw [show Kraken.label! dropPairsLabel = Host.addrOf k from hp.label (j := 0) rfl]
  obtain ⟨r0, C⟩ := CallOk.pm (objs := []) (F := 112) (wl := []) h hS fun _ h ↦ nomatch h
  have hob : ObjOk (Pm.mk rt S 112 σ m [] [] r0) [] [] := CallOk.obj (objs := []) h fun _ h ↦ nomatch h
  have hA := AtO.start (k := k) (syms := []) (ret := 0) (ro := []) (cs := []) (bd := []) (P := fun _ _ ↦ True) C hob
    (fun _ h ↦ nomatch h) (by simp [CstOk]) (by simp) (by show 8 ≤ 112; decide) fun _ _ ↦ trivial
  have h4 : startG (Pm.mk rt S 112 σ m [] [] r0) [] [] 4 = 0 := (hA.fixed.regs .rsi).trans h0
  refine At2.walk hp hA (cuts := [19]) (jt := jumpTable code) wE ⟨trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ ↦ .done _ (.inl ?_), fun st1 ⟨_, hc, _⟩ ↦ ?_, trivial⟩
  · obtain ⟨a1, a2, σ2, E, -⟩ := AtO.ret C hA hm hpc ckR
    exact ⟨a1, a2, σ2, [], E, rfl⟩
  · exact Bool.noConfusion ((null_test (.var 4) hc.1).mp h4)

end

#guard_axioms dropPairsTo

end ProverAsm.Bus.X64.LayoutOf.Tail.CoordsDrop
