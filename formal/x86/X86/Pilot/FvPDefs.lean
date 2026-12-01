module

public import X86.Pilot.FvPModel
public import X86.Pilot.NodeAggDefs
public import X86.Code.Image
public import X86.Pilot.Amb

/-!
# `leanvm_fv_prove`: the contract

`leanvm_fv_prove(guest, guest_len, input, input_len, out, out_cap)` (`Leanvm_fv_prove`): RDI:RSI the guest's bytes,
RDX:RCX the input's, R8:R9 the output buffer. `K` is the stack below the return address (the function's frame of
19656 bytes, its pushes included, a callee's return address, and `Kn` for the deepest callees, the node and
`Program::from`).

**Pre**: the stack (`Stk`), RSP as at a call; the three buffers data memory, not wrapping, each length below
`2 ^ 63` (a Rust slice's), the output apart from the inputs; all three apart from the stack window and the registry;
the program's data loaded (`X86.Code.ImageLoaded`) at its addresses in the binary (`AtBinary`), apart from the
window, the registry and the output (each item's range, and no byte of it in a writable range); the node's
models pinned where the image fixes them (`NodeAggDefs.FnsOk`); the model's answer not `Error::Prove` (which the
end statement excludes: a proof of work may not end); and the single-thread ambient state over the stack window
(`Amb`: a thread count of at most 1, the thread's `IN_TASK` byte clear, `NUM_THREADS` data memory, both apart from
the window, the registry and every live block), without which `stable_parallel::dispatch`, reached from every input
the model accepts, traps.

**Post**: RAX is `retW` of the model's answer (the bytes written, or the error's code) and, on success, the output
buffer starts with the model's bytes; every byte outside the output buffer, the stack below the return address, the
registry and the bytes that were not data memory as it was; the callee-saved registers, the data memory and DF kept.
-/

namespace X86.Pilot.FvPDefs

open X86 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ADCallees X86.Pilot.FvPModel

@[expose] public section

/-! ## The arguments -/

def gP (m : MachineData) : BitVec 64 := reg m .rdi
def gN (m : MachineData) : Nat := (reg m .rsi).toNat
def iP (m : MachineData) : BitVec 64 := reg m .rdx
def iN (m : MachineData) : Nat := (reg m .rcx).toNat
def oP (m : MachineData) : BitVec 64 := reg m .r8
def oN (m : MachineData) : Nat := (reg m .r9).toNat

/-- The guest's bytes. -/
def guestOf (m : MachineData) : List UInt8 := bytesOf m.dmem (gP m) (gN m)
/-- The input's bytes. -/
def inputOf (m : MachineData) : List UInt8 := bytesOf m.dmem (iP m) (iN m)

/-- **The model's answer** at the entry. -/
def ans (M : Ms) (m : MachineData) : Except Err (List UInt8) := fvModel M (guestOf m) (inputOf m) (oN m)

/-- The function's frame below the return address: six pushes and 19608 bytes. -/
def frame : Nat := 19656

section
variable [XHostV] [AllocModel]

/-- The ranges the function may write: the output buffer, the stack below the return address, the registry. -/
def wrL (K : Nat) (m : MachineData) : List (BitVec 64 × Nat) := [(oP m, oN m), (W K m, stack + K), (base, size)]

/-- A data item of the image apart from `(a, n)`. -/
def ImgApart (a : BitVec 64) (n : Nat) : Prop :=
  X86.Code.image.All fun l ds _ => Apart (Labels.label l).toBitVec (usizes ds) a n

/-- **The precondition.** -/
structure Pre (K Kn : Nat) (M : Ms) (m : MachineData) : Prop where
  stk : Stk K m
  al : (rspOf m).toNat % 16 = 8
  kLo : frame + 8 + Kn ≤ K
  kN : 1800 ≤ Kn
  gMap : Mapped m.dmem (gP m) (gN m)
  gNw : NoWrap (gP m) (gN m)
  iMap : Mapped m.dmem (iP m) (iN m)
  iNw : NoWrap (iP m) (iN m)
  oMap : Mapped m.dmem (oP m) (oN m)
  oNw : NoWrap (oP m) (oN m)
  gLt : gN m < 2 ^ 63
  iLt : iN m < 2 ^ 63
  oLt : oN m < 2 ^ 63
  oG : Apart (oP m) (oN m) (gP m) (gN m)
  oI : Apart (oP m) (oN m) (iP m) (iN m)
  gW : Apart (gP m) (gN m) (W K m) (stack + K + 8)
  iW : Apart (iP m) (iN m) (W K m) (stack + K + 8)
  oW : Apart (oP m) (oN m) (W K m) (stack + K + 8)
  gR : Apart (gP m) (gN m) base size
  iR : Apart (iP m) (iN m) base size
  oR : Apart (oP m) (oN m) base size
  image : X86.Code.ImageLoaded m
  atBinary : X86.Code.image.AtBinary
  imgW : ImgApart (W K m) (stack + K + 8)
  imgR : ImgApart base size
  imgO : ImgApart (oP m) (oN m)
  imgSep : ADCallees.ImgApart (wrL K m)
  fok : NodeAggDefs.FnsOk m M.F
  ok : ans M m ≠ .error .prove
  /-- The stack window above the first 16 addresses (a vector's dangling pointer, 8, is outside it). -/
  wLo : 16 ≤ (W K m).toNat
  /-- The registry off address 8 (an empty vector's dangling pointer, as `Drop4.Pre` asks). -/
  e8 : Apart 8#64 0 base size
  /-- The single-thread ambient state over the stack window, for `dispatch`'s inline path. -/
  amb : Amb (stack + K) m

/-- **The result**: RAX the answer's word; on success the output buffer starts with the bytes. -/
def Result (M : Ms) (m m' : MachineData) : Prop :=
  reg m' .rax = retW (ans M m) ∧ ∀ out, ans M m = .ok out → BytesAt m'.dmem (oP m) out

/-- **The postcondition.** -/
def Post (K : Nat) (M : Ms) (m m' : MachineData) : Prop :=
  Result M m m' ∧ SameOutside m.dmem m'.dmem (fun q => InAny (wrL K m) q ∨ m.dmem.get? q = none) ∧ Saved m m'

end

end

end X86.Pilot.FvPDefs
