module

public import X86.Pilot.DropCallLoopCopies
public import X86.Pilot.DropCallSeq
public import X86.Code.F.Drop_8033f1f1
public meta import X86.Code.F.Drop_8033f1f1
public import X86.Code.F.Ptr_drop_glue_ef5d1057
public meta import X86.Code.F.Ptr_drop_glue_ef5d1057
public import X86.Code.F.Ptr_drop_glue_177f19e7
public meta import X86.Code.F.Ptr_drop_glue_177f19e7
public import X86.Code.F.Drop_055c7d58
public meta import X86.Code.F.Drop_055c7d58
public import X86.Code.F.Ptr_drop_glue_be10d26f
public meta import X86.Code.F.Ptr_drop_glue_be10d26f
public import X86.Code.F.Ptr_drop_glue_f200d807
public meta import X86.Code.F.Ptr_drop_glue_f200d807
public meta import X86.Sym

/-!
# Drop glues calling drop glue, checked (second batch)

`<Vec<Block> as Drop>::drop` (`DropCallLoop`): each element's `coords` by the drop glue of `Vec<Coord>`, then its
`padding` buffer. The drop glue of `cpu::layout::Layout` (`DropCallSeq`): three `Vec<Block>`s, each its elements' drop
and its buffer, then the placements' buffer by a tail jump. `<Vec<(AggregateClaims, AggregateProof)> as Drop>::drop`
(`DropCallLoop`): each element's claims and proof by their drop glues. The checks do not read the callees' stack `D`,
so the first two are decided once and hold at every `D` (`allOk_D`).
-/

namespace X86.Pilot

open X86.Sym

@[expose] public section

namespace DropCallLoop

/-- The check does not read `D`. -/
theorem allOk_D (P : Nat) (sv : List (Reg64 × Nat)) (D esz : Nat) (st : List DropCallSeq.Step) (c : List Directive)
    (jt : List (Nat × Nat)) (bs : List Bnd) : allOk ⟨P, sv, D, esz, st⟩ c jt bs = allOk ⟨P, sv, 0, esz, st⟩ c jt bs :=
  rfl

/-- `Vec<Block>`'s elements: 80 bytes, the coordinates' drop at 16, then the padding's buffer at 40. -/
def blocks6 (D : Nat) : Shape :=
  ⟨24, [(.r14, 24), (.rbx, 16)], D, 80,
    [.call X86.Code.F.Ptr_drop_glue_177f19e7.sym [(.rdi, .ptr 2 16)], .vec 40 48]⟩

def blocks6B : List Bnd :=
  let R : List (Reg64 × KV) := [(.r14, .aff (elemA 80 48)), (.rbx, .aff downA)]
  [⟨9, .loop, 0, R⟩, ⟨12, .loop, 1, R⟩, ⟨16, .loop, 2, R⟩]

theorem blocks6_ok0 : allOk (blocks6 0) X86.Code.F.Drop_8033f1f1.code X86.Code.F.Drop_8033f1f1.jumps blocks6B = true := by
  decide +kernel

theorem blocks6_ok (D : Nat) : allOk (blocks6 D) X86.Code.F.Drop_8033f1f1.code X86.Code.F.Drop_8033f1f1.jumps blocks6B = true :=
  (allOk_D _ _ _ _ _ _ _ _).trans blocks6_ok0

/-- `Vec<(AggregateClaims, AggregateProof)>`'s elements: 160 bytes, the claims' drop glue at 0, the proof's at 88. -/
def pairs3 : Shape :=
  ⟨24, [(.r14, 24), (.rbx, 16)], 96, 160,
    [.call X86.Code.F.Ptr_drop_glue_be10d26f.sym [(.rdi, .ptr 2 0)], .call X86.Code.F.Ptr_drop_glue_f200d807.sym [(.rdi, .ptr 2 88)]]⟩

def pairs3B : List Bnd :=
  let R : List (Reg64 × KV) := [(.r14, .aff (elemA 160 0)), (.rbx, .aff downA)]
  [⟨8, .loop, 0, R⟩, ⟨11, .loop, 1, R⟩, ⟨13, .loop, 2, R⟩]

theorem pairs3_ok : allOk pairs3 X86.Code.F.Drop_055c7d58.code X86.Code.F.Drop_055c7d58.jumps pairs3B = true := by
  decide +kernel

end DropCallLoop

namespace DropCallSeq

/-- The check does not read `D`. -/
theorem allOk_D (sz P : Nat) (sv : List (Reg64 × Nat)) (D : Nat) (st : List Step) (c : List Directive)
    (jt : List (Nat × Nat)) (bs : List Bnd) : allOk ⟨sz, P, sv, D, st⟩ c jt bs = allOk ⟨sz, P, sv, 0, st⟩ c jt bs :=
  rfl

/-- `Layout`: `push`, `pull`, `count` (`Vec<Block>`s: the elements' drop, then the buffer), then `placements`. -/
def layout (D : Nat) : Shape :=
  ⟨88, 24, [(.r14, 24), (.rbx, 16)], D,
    [.call X86.Code.F.Drop_8033f1f1.sym [(.rdi, .load 0 8 8), (.rsi, .load 0 16 8)], .vec 0 8,
     .call X86.Code.F.Drop_8033f1f1.sym [(.rdi, .load 0 32 8), (.rsi, .load 0 40 8)], .vec 24 32,
     .call X86.Code.F.Drop_8033f1f1.sym [(.rdi, .load 0 56 8), (.rsi, .load 0 64 8)], .vec 48 56, .vec 72 80]⟩

def layoutB : List Bnd :=
  let r (o : Nat) : List (Reg64 × Sym) := [(.rbx, .ptr 0 0), (.r14, .load 0 o 8)]
  [(4, 0, [(.rdi, .ptr 0 0)]), (9, 1, r 8), (13, 2, r 8), (18, 3, r 32), (22, 4, r 32), (27, 5, r 56), (31, 6, r 56)]

theorem layout_ok0 :
    allOk (layout 0) X86.Code.F.Ptr_drop_glue_ef5d1057.code X86.Code.F.Ptr_drop_glue_ef5d1057.jumps layoutB = true := by
  decide +kernel

theorem layout_ok (D : Nat) :
    allOk (layout D) X86.Code.F.Ptr_drop_glue_ef5d1057.code X86.Code.F.Ptr_drop_glue_ef5d1057.jumps layoutB = true :=
  (allOk_D _ _ _ _ _ _ _ _).trans layout_ok0

end DropCallSeq

end

end X86.Pilot
