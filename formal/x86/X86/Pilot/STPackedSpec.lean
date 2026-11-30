module

public import X86.Pilot.STKAt
public import X86.Pilot.STPackedWalks
public import X86.Sym.Copy
public import X86.Pilot.AllocZeroed
public meta import X86.Code.F.Push_packed_e3db89c8
public meta import X86.Sym

/-!
# Pilot: `Hints::push_packed`

`push_packed(&mut self, name: &str, bytes: &[u8])` (`crates/aggregation/src/hints.rs`): `self.push(name,
vec![pack_16_bytes(bytes)])`. The binary: `malloc(16)` (a trap on null), the 16 bytes at RCX copied into the block
(the slice's length is not read: LTO saw every caller pass at least 16 bytes, so the precondition asks for 16 bytes
at RCX), the entry's header `{1, p, 1}` written at `R 64 m + 8`, `Hints::push` called. Three walks: to `malloc`, to
`Hints::push`, the pops.

`Pre.pu`: `Hints::push`'s precondition at every machine it may be called in (`KP`); `Post`: its postcondition from
such a machine, data memory as it left it, the callee-saved registers restored.
-/

namespace X86.Pilot.STPacked

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.STKAt
  X86.Pilot.STPackedWalks X86.Code.F.Push_packed_e3db89c8

@[expose] public section

def srcOf (m : MachineData) : BitVec 64 := reg m .rcx

/-- The caller's words: the pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(32, reg m .rbx), (40, reg m .r12), (48, reg m .r14), (56, reg m .r15), (64, word m.dmem (rspOf m))]

def pushL : Label := X86.Code.F.Push_e369d0fd.sym

section
variable [AllocModel]

/-- The machines `Hints::push` is called in: the block holding the source's two words. -/
def KP (m m1 : MachineData) (p : BitVec 64) : Prop :=
  KAt 64 8 m m1 p (word m.dmem (srcOf m)) (word m.dmem (srcOf m + BitVec.ofNat 64 8))

/-- **`push_packed`'s precondition**: the stack (`Stk 392`: the frame, `Hints::push`'s 328 bytes), aligned as at a
call; the 16 source bytes data memory, not wrapping, apart from the stack and the registry; the hints far from the
stack; `Hints::push`'s precondition at every machine it may be called in. -/
structure Pre (m : MachineData) : Prop where
  stk : Stk (64 + 328) m
  al : (rspOf m).toNat % 16 = 8
  sM : Mapped m.dmem (srcOf m) 16
  sN : NoWrap (srcOf m) 16
  sW : Apart (srcOf m) 16 (W (64 + 328) m) (stack + (64 + 328) + 8)
  sG : Apart (srcOf m) 16 base size
  far : HFar (64 + 328) m
  pu : ∀ m1 p, KP m m1 p → STPush.Pre m1

/-- **`push_packed`'s postcondition**: `Hints::push`'s from a machine it may be called in, data memory as it left
it, the callee-saved registers and DF the entry's. -/
def Post (m m' : MachineData) : Prop :=
  ∃ m1 p mP, KP m m1 p ∧ STPush.PostF m1 mP ∧ SameOutside mP.dmem m'.dmem (fun _ => False) ∧
    (∀ q, calleeSaved q = true → reg m' q = reg m q) ∧ m'.df = m.df

omit [AllocModel] in
theorem bytes_word {d d' : DataMem} {a a' : BitVec 64} (h : ∀ i < 16, d'.get? (a' + BitVec.ofNat 64 i) =
    d.get? (a + BitVec.ofNat 64 i)) (hm : Mapped d a 16) (hm' : Mapped d' a' 16) {o : Nat} (ho : o + 8 ≤ 16) :
    word d' (a' + BitVec.ofNat 64 o) = word d (a + BitVec.ofNat 64 o) := by
  refine word_of_bytesOf ?_ hm hm' ho
  unfold bytesOf
  exact List.map_congr_left fun i hi => by rw [h i (List.mem_range.mp hi)]

end

end

end X86.Pilot.STPacked
