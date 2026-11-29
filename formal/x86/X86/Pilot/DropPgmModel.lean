module

public import X86.Pilot.Drop4Spec
public import X86.Pilot.DropSeqKit2

/-!
# The drop glue of `Program`: the model and the contract

`Program` at RDI (232 bytes): a `String` at 0, a `Vec<(u32, Vec<RHint>)>` at 24 (its elements dropped by `Drop4`,
called with the binary's stack 64 bytes deeper), a vector at 48 of 32-byte elements each owning a `String` at 0,
vectors at 72 and 104 owning nothing more, and a `u32` tag at 224: tag 0 owns a vector at 160 of 24-byte vectors,
each of 32-byte elements owning a buffer at 8; tags 2 and 3 own nothing more (the binary traps on any other tag, so
the precondition excludes them). `blks`: the blocks it frees, in order.
-/

namespace X86.Pilot.DropPgm

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DropKit X86.Pilot.DropCall
open X86.Pilot.DropCoord (capOf ptrOf lenOf szOf bufB SameB same_off mem_buf)
open X86.Pilot.DropSeq (F)
open X86.Pilot.DropSeq2 (K pM W Core)

@[expose] public section

/-- Field `o` of the struct at `s`. -/
def fa (s : BitVec 64) (o : Nat) : BitVec 64 := s + BitVec.ofNat 64 o

/-- The blocks `f i` for `i < n`, in order. -/
def cat (n : Nat) (f : Nat → List (BitVec 64 × Nat)) : List (BitVec 64 × Nat) := ((List.range n).map f).flatten

theorem cat_succ (n : Nat) (f : Nat → List (BitVec 64 × Nat)) : cat (n + 1) f = cat n f ++ f n := by
  simp only [cat, List.range_succ, List.map_append, List.map_cons, List.map_nil, List.flatten_append,
    List.flatten_cons, List.flatten_nil, List.append_nil]

theorem cat_le (f : Nat → List (BitVec 64 × Nat)) {n n' : Nat} (h : n ≤ n') : ∃ r, cat n' f = cat n f ++ r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => exact ⟨[], by rw [Nat.add_zero, List.append_nil]⟩
  | succ k ih =>
    obtain ⟨r, hr⟩ := ih (by omega)
    exact ⟨r ++ f (n + k), by rw [← Nat.add_assoc, cat_succ, hr, List.append_assoc]⟩

/-- Element `i < n` splits the blocks: those before it, its own, the rest. -/
theorem cat_split (f : Nat → List (BitVec 64 × Nat)) {i n : Nat} (h : i < n) :
    ∃ r, cat n f = cat i f ++ (f i ++ r) := by
  obtain ⟨r, hr⟩ := cat_le f (show i + 1 ≤ n by omega)
  exact ⟨r, by rw [hr, cat_succ, List.append_assoc]⟩

/-- Element `i` of the vector at `s`, `w` bytes each. -/
def elt (d : DataMem) (s : BitVec 64) (w i : Nat) : BitVec 64 := ptrOf d s + BitVec.ofNat 64 (w * i)

/-- The tag. -/
def tagOf (d : DataMem) (s : BitVec 64) : Nat := (wordN d (fa s 224) 4).toNat

/-- `Drop4`'s machine at the call: RSP at `F`, the vector's pointer and length. -/
def d4m (m : MachineData) : MachineData :=
  setRegs m [(.rsp, F m), (.rdi, ptrOf m.dmem (fa (pM m) 24)), (.rsi, word m.dmem (fa (pM m) 24 + BitVec.ofNat 64 16))]

theorem d4m_dmem (m : MachineData) : (d4m m).dmem = m.dmem := setRegs_dmem _ _
theorem d4m_df (m : MachineData) : (d4m m).df = m.df := setRegs_df _ _
theorem d4m_rsp (m : MachineData) : rspOf (d4m m) = F m := by
  show reg (d4m m) .rsp = _; unfold d4m; rw [reg_setRegs]; rfl
theorem d4m_rdi (m : MachineData) : reg (d4m m) .rdi = ptrOf m.dmem (fa (pM m) 24) := by
  unfold d4m; rw [reg_setRegs]; rfl
theorem d4m_rsi (m : MachineData) : reg (d4m m) .rsi = word m.dmem (fa (pM m) 24 + BitVec.ofNat 64 16) := by
  unfold d4m; rw [reg_setRegs]; rfl

section
variable [AllocModel]

/-- The first `I` strings of the vector at 48. -/
def strs (d : DataMem) (s : BitVec 64) (I : Nat) : List (BitVec 64 × Nat) :=
  cat I fun i => bufB d (elt d (fa s 48) 32 i)

/-- The first `J` buffers of the vector at `o`, each at 8 in a 32-byte element. -/
def inner (d : DataMem) (o : BitVec 64) (J : Nat) : List (BitVec 64 × Nat) :=
  cat J fun j => bufB d (elt d o 32 j + BitVec.ofNat 64 8)

/-- A vector of the vector at 160: its elements' buffers, its own. -/
def oblk (d : DataMem) (o : BitVec 64) : List (BitVec 64 × Nat) := inner d o (lenOf d o) ++ bufB d o

/-- The first `I` vectors of the vector at 160. -/
def outer (d : DataMem) (s : BitVec 64) (I : Nat) : List (BitVec 64 × Nat) :=
  cat I fun i => oblk d (elt d (fa s 160) 24 i)

/-- The `Vec<(u32, Vec<RHint>)>`'s elements' blocks (`Drop4`'s). -/
def d4B (d : DataMem) (s : BitVec 64) : List (BitVec 64 × Nat) :=
  Drop4.blks d (ptrOf d (fa s 24)) (lenOf d (fa s 24))

/-- The blocks freed before the tag. -/
def headB (d : DataMem) (s : BitVec 64) : List (BitVec 64 × Nat) :=
  bufB d s ++ d4B d s ++ bufB d (fa s 24) ++ strs d s (lenOf d (fa s 48)) ++ bufB d (fa s 48) ++ bufB d (fa s 72) ++
    bufB d (fa s 104)

/-- The tag's blocks. -/
def tailB (d : DataMem) (s : BitVec 64) : List (BitVec 64 × Nat) :=
  if tagOf d s = 0 then outer d s (lenOf d (fa s 160)) ++ bufB d (fa s 160) else []

/-- **The blocks the drop frees**, in order. -/
def blks (d : DataMem) (s : BitVec 64) : List (BitVec 64 × Nat) := headB d s ++ tailB d s

/-- A vector of `w`-byte elements within its buffer. -/
def GoodV (w : Nat) (d : DataMem) (s : BitVec 64) : Prop :=
  (capOf d s = 0 → lenOf d s = 0) ∧ (capOf d s ≠ 0 → w * lenOf d s ≤ szOf d (ptrOf d s))

/-! ## The contract -/

def N (_ : MachineData) : Nat := 232
def blkM (m : MachineData) : List (BitVec 64 × Nat) := blks m.dmem (pM m)

theorem d4m_blk (m : MachineData) : Drop4.blkM (d4m m) = d4B m.dmem (pM m) := by
  unfold Drop4.blkM DropSeq.pM DropSeq.nM d4B lenOf
  rw [d4m_dmem, d4m_rdi, d4m_rsi]

section
variable [Labels]

/-- **The precondition**: `Core` over the blocks; the tag 0, 2 or 3; `Drop4`'s precondition at the call, its
elements and `.LJTI92_0` apart from the stack and the string's buffer; the vectors read within their buffers. -/
structure Pre (m : MachineData) : Prop where
  core : Core N blkM m
  tag : tagOf m.dmem (pM m) = 0 ∨ tagOf m.dmem (pM m) = 2 ∨ tagOf m.dmem (pM m) = 3
  d4 : Drop4.Pre (d4m m)
  eW : Apart (ptrOf m.dmem (fa (pM m) 24)) (32 * lenOf m.dmem (fa (pM m) 24)) (W m) (K + 8)
  eS : ∀ b ∈ bufB m.dmem (pM m), Apart (ptrOf m.dmem (fa (pM m) 24)) (32 * lenOf m.dmem (fa (pM m) 24)) b.1 b.2
  jW : Apart Drop4.jtT 128 (W m) (K + 8)
  jS : ∀ b ∈ bufB m.dmem (pM m), Apart Drop4.jtT 128 b.1 b.2
  g48 : GoodV 32 m.dmem (fa (pM m) 48)
  g160 : tagOf m.dmem (pM m) = 0 → GoodV 24 m.dmem (fa (pM m) 160) ∧
    ∀ i < lenOf m.dmem (fa (pM m) 160), GoodV 32 m.dmem (elt m.dmem (fa (pM m) 160) 24 i)

end

/-- The postcondition: every block freed, the stack the only other change, the callee-saved registers kept. -/
def Post : MachineData → MachineData → Prop := CPost K blkM

end

end

end X86.Pilot.DropPgm
