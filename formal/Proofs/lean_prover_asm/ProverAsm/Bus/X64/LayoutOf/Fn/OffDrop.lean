module

public import ProverAsm.Bus.X64.LayoutOf.Fn.Contract
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Bus.LeafCoordMap
public meta import ProverAsm.Bus.X64.LayoutOf.Fn.Entry
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafCoordMap
import ProverAsm.Heavy

/-!
# The drop of `offset_coords`' iterator, spent

`offset_coords` hands out its iterator's buffer before it drops the iterator, which then holds the words `8, 8, 0, 8`:
no element is left and the capacity is `0`. The drop returns and writes nothing.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Fn.OffDrop

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit (off UsizeAt)
open ProverX64V3Clmul.Bus.LeafCoordMap

set_option Elab.async false

@[expose] public section

/-- The symbol. -/
def dropLabel : Label :=
  "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueINtNtNtNtB4_4iter8adapters3map3MapINtNtNtCsgFX3jaOk65H_5alloc3vec9into\
    _iter8IntoIterNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul4leaf5CoordENCNvNtNtB21_3cpu6layout13offset_coords0EEB21_"

/-- The spent iterator's words. -/
def Spent (m : MachineData) : Prop := UsizeAt m.dmem (reg m .rdi) 8 ∧ UsizeAt m.dmem (off (reg m .rdi) 8) 8 ∧
  UsizeAt m.dmem (off (reg m .rdi) 16) 0 ∧ UsizeAt m.dmem (off (reg m .rdi) 24) 8

/-- **The contract**: no writes but the stack. -/
def DropTo [Host] (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) : Prop :=
  CTo Stp rt S dropLabel (fun m ↦ objAt m [(.rdi, 32)]) (fun _ ↦ []) [] (fun _ m ↦ Spent m) fun _ came _ ↦ came = []

/-- The iterator's words, known. -/
def ws : List Write := [⟨1, 0, 8, .lit 8⟩, ⟨1, 8, 8, .lit 8⟩, ⟨1, 16, 8, .lit 0⟩, ⟨1, 24, 8, .lit 8⟩]

def e0 : Cut2 := startC 64 [(.rdi, 32)] [] 0 [1]

def e1 : Cut2 := { e0 with words := e0.words ++ ws }

sym_walk wE := run code (jumpTable code) [] e1.i e1.S

theorem ckR : retCk 64 2 [] e1 wE.S0 [(0, 0, 64)] = true := by decide +kernel

end

public section

theorem dropTo [Host] {Stp : MachineState → Prop} {rt : Runtime} {S k : Nat} (hp : Placed code k) (hS : 64 ≤ S) :
    DropTo Stp rt S := by
  intro σ m ⟨h, h1, h2, h3, h4⟩
  rw [show Kraken.label! dropLabel = Host.addrOf k from hp.label (j := 0) rfl]
  obtain ⟨r0, C⟩ := h.pm (F := 64) (wl := []) hS fun _ h ↦ nomatch h
  have hob : ObjOk (Pm.mk rt S 64 σ m [] [] r0) [(.rdi, 32)] [] := h.obj fun _ h ↦ nomatch h
  have hA := AtO.start (k := k) (syms := []) (ret := 0) (ro := [1]) (cs := []) (bd := []) (P := fun _ _ ↦ True) C hob
    (fun _ h ↦ nomatch h) (by simp [CstOk]) (by simp) (by show 8 ≤ 64; decide)
    fun _ _ ↦ trivial
  have hb : ((startC 64 [(.rdi, 32)] [] 0 [1]).envAt k (startG (Pm.mk rt S 64 σ m [] [] r0) []) m).base 1 =
      reg m .rdi :=
    Env.base_eq (n := 32) rfl
  have hA : AtO (Pm.mk rt S 64 σ m [] [] r0) k 2 [] e1 (fun _ ↦ []) (fun _ _ ↦ True) _ _ := hA.learn ws (by
    intro w hw
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    all_goals refine ⟨rfl, ?_⟩
    · exact (congrArg (fun a ↦ UsizeAt m.dmem (off a 0) 8) hb).mpr (by
        rw [show off (reg m .rdi) 0 = reg m .rdi from BitVec.add_zero _]
        exact h1)
    · exact (congrArg (fun a ↦ UsizeAt m.dmem (off a 8) 8) hb).mpr h2
    · exact (congrArg (fun a ↦ UsizeAt m.dmem (off a 16) 0) hb).mpr h3
    · exact (congrArg (fun a ↦ UsizeAt m.dmem (off a 24) 8) hb).mpr h4)
  refine At2.walk hp hA (cuts := []) (jt := jumpTable code) wE ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ ↦ .done _ (.inl ?_), trivial⟩
  obtain ⟨a1, a2, σ2, E, -⟩ := AtO.ret C hA hm hpc ckR
  exact ⟨a1, a2, σ2, [], E, rfl⟩

end

#guard_axioms dropTo

end ProverAsm.Bus.X64.LayoutOf.Fn.OffDrop
