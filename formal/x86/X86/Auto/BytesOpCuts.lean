module

public import X86.Auto.Leaf
public import X86.Code.F.Bytes_op_53f63224
public meta import X86.Code.F.Bytes_op_53f63224
public meta import X86.Sym
public meta import X86.Auto.Leaf

/-!
# `isa::bytes::op` (`Bytes_op_53f63224`): the entry cuts

`op(w)` reads the record's twelve `u32`s at RSI and writes `Option<Op>` (40 bytes) at RDI. It dispatches on `w[0]`
through a jump table and maps a `Deref`'s mode or a `Keccak`'s output cells through a byte table `[0, 1, 2]`. The
executor follows an indirect jump only to a known label, and a table load only at a known offset, so the entry is cut
per case: `cE t v` knows the tag `t` (`t < 6`), for tags 3 and 5 the enum's index `v` (`v < 3`), and both tables'
contents. The cases the executor cannot run (`t ≥ 6`, an index `≥ 3`) stop before the indirect read (`stops`).
-/

namespace X86.Auto.BytesOp

open X86 X86.Sym X86.Cfg X86.Code.F.Bytes_op_53f63224

@[expose] public section

def jtL : Label := ".LJTI.Bytes_op_53f63224.0"
def anonL : Label := ".Lanon.581b1ad0dff7"

/-- Where the jump table sends tag `t`. -/
def tgtL (t : Nat) : Label :=
  match t with
  | 0 => ".LBytes_op_53f63224_2"
  | 1 => ".LBytes_op_53f63224_7"
  | 2 => ".LBytes_op_53f63224_4"
  | 3 => ".LBytes_op_53f63224_5"
  | 4 => ".LBytes_op_53f63224_3"
  | _ => ".LBytes_op_53f63224_11"

/-- The directive tag `t`'s jump-table entry labels (the indirect jump is directive 8). -/
def tgtI (t : Nat) : Nat :=
  match t with
  | 0 => 9
  | 1 => 41
  | 2 => 22
  | 3 => 30
  | 4 => 16
  | _ => 67

/-- The jumps of case `t`: the indirect jump as a jump to its table entry. -/
def jt (t : Nat) : List (Nat × Nat) := if t < 6 then (8, tgtI t) :: jumps else jumps

/-- The enum index's offset in the record: the mode (tag 3), the output cells (tag 5). -/
def vOff (t : Nat) : Nat := if t = 3 then 16 else 44

/-- The words the entry knows: the tables, the tag, the enum's index. -/
def lw (t : Nat) (v : Option Nat) : List Write :=
  (List.range 6).map (fun j => ⟨3, 8 * j, 8, .label (tgtL j)⟩) ++ (List.range 3).map (fun j => ⟨4, j, 1, .lit j⟩) ++
    (if t < 6 then [⟨1, 0, 4, .lit t⟩] else []) ++ (match v with
      | some v => [⟨1, vOff t, 4, .lit v⟩]
      | none => [])

/-- The entry in case `(t, v)`: the frame (32 bytes), the record (48), the output (40), the two tables. -/
def cE (t : Nat) (v : Option Nat) : Cut2H :=
  { toCut2 := Cut2.entry 32 [(4, 48), (5, 40)] [(jtL, 48), (anonL, 3)] (lw t v) }

end

end X86.Auto.BytesOp
