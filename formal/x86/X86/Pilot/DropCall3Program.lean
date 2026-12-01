module

public import X86.Pilot.DropCall2Program
public import X86.Pilot.Drop2Spec
public import X86.Cfg.CopySwap
public import X86.Code.F.Mem_drop_ea9e220f
public meta import X86.Code.F.Mem_drop_ea9e220f
public import X86.Code.F.Ptr_drop_glue_675365f2
public meta import X86.Code.F.Ptr_drop_glue_675365f2
public meta import X86.Code.F.Drop_f81826c4
public meta import X86.Sym

/-!
# Drop glues over `Vec<(String, Vec<Vec<E>>)>` and `Vec<Result<(F128, Hints), AggregateError>>` in the program

`<Vec<(String, Vec<Vec<E>>)> as Drop>::drop` (`Drop5`, two loop levels), `<Vec<Result<(F128, Hints),
AggregateError>> as Drop>::drop` (`Drop2`, a niche, `Drop5` its callee) and the drop glue of
`Vec<Result<(F128, Hints), AggregateError>>` (`DropCallSeq`, `Drop2` its callee; `core::mem::drop` and a relabeled
copy) at their addresses in the program, libc's `free` assumed.
-/

namespace X86.Pilot

open X86.Pilot.DropCall

@[expose] public section

/-- `<Vec<(String, Vec<Vec<E>>)> as Drop>::drop`: each element's string, inner vectors and outer buffer, freed: its
contract at its address in the program, libc's `free` assumed. -/
theorem drop_d5 [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Drop_01ade6b1.offset) Drop5.Pre Drop5.Post :=
  Drop5.spec (X86.Code.F.Drop_01ade6b1.placed h) hlibc.free

/-- `<Vec<Result<(F128, Hints), AggregateError>> as Drop>::drop`: each `Ok` element's string, inner slice (`Drop5`)
and inner buffer, freed: its contract at its address in the program, libc's `free` assumed. -/
theorem drop_d2 [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Drop_f81826c4.offset) Drop2.Pre Drop2.Post :=
  Drop2.spec (X86.Code.F.Drop_f81826c4.placed h) hlibc.free
    (Spec.at_entry (X86.Code.F.Drop_01ade6b1.placed h) X86.Code.F.Drop_01ade6b1.entry_at (drop_d5 h hlibc))

/-- The vector: the elements' drop (`Drop2`), then the buffer. -/
def memDrop : DropCallSeq.Shape :=
  ⟨24, 24, [(.r14, 24), (.rbx, 16)], 128,
    [.call X86.Code.F.Drop_f81826c4.sym [(.rdi, .load 0 8 8), (.rsi, .load 0 16 8)], .vec 0 8]⟩

def memDropB : List DropCallSeq.Bnd :=
  [(4, 0, [(.rdi, .ptr 0 0)]), (9, 1, [(.r14, .ptr 0 0), (.rbx, .load 0 8 8)])]

theorem memDrop_ok :
    DropCallSeq.allOk memDrop X86.Code.F.Mem_drop_ea9e220f.code X86.Code.F.Mem_drop_ea9e220f.jumps memDropB = true := by
  decide +kernel

/-- The callees: `Drop2`. -/
def memDropC [AllocModel] : Nat → Callee := fun _ => Drop2.d2C

/-- The vector's drop glue placed anywhere, `free`'s and `Drop2`'s contracts assumed. -/
theorem memDrop_spec [XHostV] [AllocModel] {k : Nat} (hp : Placed X86.Code.F.Mem_drop_ea9e220f.code k)
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost)
    (hd2 : Spec (Labels.label X86.Code.F.Drop_f81826c4.sym) Drop2.Pre Drop2.Post) :
    Spec (Host.addrOf k) (DropCallSeq.Pre memDrop memDropC) (DropCallSeq.Post memDrop memDropC) := by
  refine DropCallSeq.spec hp memDrop_ok hfree fun v hv l as hs => ?_
  have hv' : v < 2 := hv
  obtain rfl | rfl : v = 0 ∨ v = 1 := by omega
  · have h0 : DropCallSeq.stepAt memDrop 0 =
        .call X86.Code.F.Drop_f81826c4.sym [(.rdi, .load 0 8 8), (.rsi, .load 0 16 8)] := rfl
    rw [h0] at hs
    cases hs
    refine ⟨hd2, ?_, fun r hr => hr⟩
    show AllocModel.stack + 96 ≤ AllocModel.stack + 128
    omega
  · exact absurd hs (by simp [DropCallSeq.stepAt, memDrop])

/-- `core::mem::drop::<Vec<Result<(F128, Hints), AggregateError>>>`: the elements' blocks, then the buffer, freed: its
contract at its address in the program, libc's `free` assumed. -/
theorem drop_mem [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Mem_drop_ea9e220f.offset) (DropCallSeq.Pre memDrop memDropC)
      (DropCallSeq.Post memDrop memDropC) :=
  memDrop_spec (X86.Code.F.Mem_drop_ea9e220f.placed h) hlibc.free
    (Spec.at_entry (X86.Code.F.Drop_f81826c4.placed h) X86.Code.F.Drop_f81826c4.entry_at (drop_d2 h hlibc))

/-- `Ptr_drop_glue_6`'s labels onto `Mem_drop`'s. -/
abbrev π7 : LabelPerm := .swaps [
  (X86.Code.F.Ptr_drop_glue_675365f2.sym, X86.Code.F.Mem_drop_ea9e220f.sym), (".LPtr_drop_glue_675365f2_1", ".LMem_drop_ea9e220f_1")]

/-- The drop glue of `Vec<Result<(F128, Hints), AggregateError>>`: `core::mem::drop`'s code relabeled, its
contract. -/
theorem drop_glue7 [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Ptr_drop_glue_675365f2.offset) (DropCallSeq.Pre memDrop memDropC)
      (DropCallSeq.Post memDrop memDropC) := by
  have hp := Placed.relabel π7 (F := X86.Code.F.Mem_drop_ea9e220f.code) (X86.Code.F.Ptr_drop_glue_675365f2.placed h)
    (by decide +kernel)
  have hf := Spec.to_label π7 (by decide +kernel) hlibc.free
  have hd := Spec.to_label π7 (by decide +kernel)
    (Spec.at_entry (X86.Code.F.Drop_f81826c4.placed h) X86.Code.F.Drop_f81826c4.entry_at (drop_d2 h hlibc))
  exact Spec.of_relabel π7 (letI := XHostV.relabel π7 (by decide +kernel); memDrop_spec hp hf hd)

end

end X86.Pilot
