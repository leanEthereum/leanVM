module

public import X86.Pilot.DropCallLoop
public import X86.Code.F.Drop_aac5f578
public import X86.Code.F.Drop_a05cf5a5
public meta import X86.Code.F.Drop_aac5f578
public meta import X86.Code.F.Drop_a05cf5a5
public meta import X86.Sym

/-!
# Slice drops whose elements call drop glue, checked

`DropCallLoop`'s shapes and boundaries: `<Vec<Vec<MerklePath>> as Drop>::drop`, each element's paths dropped by
`<Vec<MerklePath> as Drop>::drop`, then its buffer freed.
-/

namespace X86.Pilot.DropCallLoop

open X86.Sym
open X86.Pilot.DropLoop (Aff)

@[expose] public section

/-- An element's address plus `o`. -/
def elemA (esz o : Nat) : Aff := ⟨0, 1, 0, BitVec.ofNat 64 esz, BitVec.ofNat 64 o⟩
/-- `len - index`, a counter decremented. -/
def downA : Aff := ⟨0, 0, 1, -1, 0⟩

/-- `Vec<Vec<MerklePath>>`'s elements: 24 bytes, the paths' drop, then the buffer. -/
def merkles : Shape :=
  ⟨24, [(.r15, 24), (.r14, 16), (.rbx, 8)], 32, 24,
    [.call X86.Code.F.Drop_a05cf5a5.sym [(.rdi, .load 2 8 8), (.rsi, .load 2 16 8)], .vec 0 8]⟩

def merklesB : List Bnd :=
  let R : List (Reg64 × KV) := [(.r14, .aff (elemA 24 16)), (.rbx, .aff downA)]
  [⟨9, .loop, 0, R⟩, ⟨14, .loop, 1, R ++ [(.r15, .ew 8)]⟩, ⟨18, .loop, 2, R⟩]

theorem merkles_ok : allOk merkles X86.Code.F.Drop_aac5f578.code X86.Code.F.Drop_aac5f578.jumps merklesB = true := by
  decide +kernel

end

end X86.Pilot.DropCallLoop
