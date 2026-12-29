module

public import ProverAsm.Bus.X64.LayoutOf.Tail.TableDrop.Rules
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Bus.LeafCoordVec3
import ProverAsm.Heavy
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutOf.Tail.TableDrop.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafCoordVec3

/-!
# `drop_glue::<Vec<Coord>>` on a `Vec` with no element

`emptyTo`: the drop frees the buffer, if there is one. `from_iter` takes the one coordinate out of the `Vec`, puts its
length to 0 and drops it.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.EmptyDrop

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutOf.Body (Blk Eff blks)
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverX64V3Clmul.Bus.LeafCoordVec3

@[expose] public section

/-- The function. -/
def vecLabel : Label := "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueINtNtCsgFX3jaOk65H_5alloc3vec3VecNtNtCsfRVUItdVKpH_\
  23lean_vm_core_x86v3clmul4leaf5CoordEEB1c_"

/-- The entry, the argument's words known. -/
def e1 : Cut2 := lrn (startC 64 [(.rdi, 24)] ["free"] 0 [1]) 1 [0, 8, 16]

/-- Before the `free`. -/
def en : Cut2 := cut (startC 64 [(.rdi, 24)] ["free"] 0 [1]) 64 30 0 false [(.r14, .ptr 1 0), (.rbx, .var 41)]
  (argWs 0 40 3)

def cuts : List Nat := [23, 30]

/-- The words of the argument. -/
def σw : List (Nat × Sym) := [(40, .load 1 0 8), (41, .load 1 8 8), (42, .load 1 16 8)]

sym_walk wE := run code (jumpTable code) cuts e1.i e1.S

theorem ckE : toOk 64 3 [] e1 en σw wE.S0 = true := by decide +kernel
theorem ckZ : endCk code cuts 64 3 [] en (.var 40) (.var 41) = true := by decide +kernel

end

public section

/-- **The drop of a `Vec<Coord>` with no element.** -/
theorem emptyTo [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Sr k : Nat} (hp : Placed code k)
    (hfree : FreeSpec rt Sr) (hS : Sr + 64 ≤ S) (c : Nat) (q : BitVec 64) :
    CTo Stp rt S vecLabel (fun m ↦ [(reg m .rdi, 24)]) (fun _ ↦ []) (bufB q 32 c)
      (fun _ m ↦ HdrAt m.dmem (reg m .rdi) c q 0) fun _ came _ ↦ came = [] := by
  intro σ m ⟨hc, u1, u2, u3⟩
  rw [show Kraken.label! vecLabel = Host.addrOf k from hp.label (j := 0) rfl]
  obtain ⟨r0, C⟩ := CallOk.pm (objs := [(.rdi, 24)]) (F := 64) (wl := []) hc (by omega) fun _ h ↦ nomatch h
  have hob := CallOk.obj (F := 64) (r0 := r0) (wr := []) (wl := []) (objs := [(.rdi, 24)]) hc fun _ h ↦ nomatch h
  have hA := AtO.start (k := k) (syms := ["free"]) (ret := 0) (ro := [1]) (cs := []) (bd := [])
    (P := fun _ _ ↦ True ∧ True) C hob (by simp [runtimeSyms]) (by simp [CstOk]) (by simp) (by show 8 ≤ 64; decide)
    fun d' hd ↦ ⟨trivial, trivial⟩
  have hA := AtO.lrn hA 1 [0, 8, 16] (b := reg m .rdi) (n := 24)
    (congrArg (fun x ↦ some (x, 24)) (hA.fixed.regs .rdi)) (by decide)
  have hb1 : (e1.envAt k (startG (Pm.mk rt S 64 σ m [] (bufB q 32 c) r0) ["free"] []) m).base 1 = reg m .rdi :=
    hA.fixed.regs .rdi
  have l0 := load_of (o := 0) hb1 (by rw [show off (reg m .rdi) 0 = reg m .rdi from BitVec.add_zero _]; exact u1)
  have l8 := BitVec.eq_of_toNat_eq (load_of (o := 8) hb1 u2)
  have l16 := load_of (o := 16) hb1 u3
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wE ⟨trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hcd, hpc⟩ ↦ ?_, fun st1 ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · have hB := go_edge (B := en) (Q := fun _ ↦ True) (G' := fun g ↦ (g 40).toNat = c ∧ g 41 = q) (bl' := bufB q 32 c)
      C hA hm hpc ckE (fun _ ↦ rfl) .rfl loc_true ⟨l0, l8⟩
    have hg := (AtO.fact hB).1
    exact (end_free (Q := fun _ ↦ True) hp C hfree (by show Sr ≤ S; omega) ckZ hB hg.1 hg.2).mono
      fun st2 ⟨a1, a2, σ2, E⟩ ↦ .inl ⟨a1, a2, σ2, [], E, rfl⟩
  · exact absurd ((null_nat hcd.1 l16).mp rfl) Bool.false_ne_true

end

#guard_axioms emptyTo

end ProverAsm.Bus.X64.LayoutOf.Tail.EmptyDrop
