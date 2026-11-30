module

public import NativeRustcX64.Spec.WotsLeaf
public import NativeRustcX64.Spec.LayerRead

/-!
# The contract of `xmss_verify` (x86-64)

`xmss_verify(pk, msg, sig)` (RDI, RSI, RDX, `rustc/xmss.rs`): the crate's byte encodings of the
public key (32 bytes at `pk`), the message (32 bytes at `msg`) and the signature (2404 bytes at
`sig`). It returns `1` in RAX if `Xmss.xmssVerifyBytes pk msg sig` (`LeanXmss.verifyWithKeccak` of
the key, message and signature the bytes decode to, `Xmss.verify_decode_bytes`), else `0`, with the
callee-saved registers kept (and RSP 8 above, `Spec`), and changes no byte outside its stack
(`xmssVerifyStack` bytes below RSP: its pushes and frame of `48 + 3288`, the two stack arguments
and the return address of its call of `wots_leaf`, and `wots_leaf`'s stack, the deepest of its
callees'). The three inputs are only read: each is in memory, does not wrap, and is apart from the
stack and the return address; they may overlap one another, the round constants and the GOT
slots. It reads the round constants (`RcAt`) and the `memcpy` and `memset` GOT slots, whose
eight-byte label pointers must occupy nonwrapping, mutually disjoint slots apart from the stack
and return address (`GotAt`, with no further protected area).
-/

namespace NativeRustcX64

open NativeRustc

@[expose] public section

/-- `xmss_verify`'s pushes and frame. -/
def xmssVerifyFrame : Nat := 48 + 3288

/-- The stack `xmss_verify` uses: its frame, `wots_leaf`'s two stack arguments and return address,
and `wots_leaf`'s stack, the deepest callee's. -/
def xmssVerifyStack : Nat := xmssVerifyFrame + 24 + wotsLeafStack

/-- A read-only input of `xmss_verify`: the bytes `bs` at `a`, not wrapping around, apart from the
stack and the return address. -/
def XmssVerifyPre.Input (m : MachineData) (a : BitVec 64) (bs : List UInt8) : Prop :=
  BytesAt m.dmem a bs ∧ NoWrap a bs.length ∧
    Apart a bs.length (stackBelow m xmssVerifyStack) (xmssVerifyStack + 8)

section
variable [Labels]

/-- `xmss_verify`'s precondition on the key's, the message's and the signature's bytes. -/
def XmssVerifyPre (pk msg sig : List UInt8) (m : MachineData) : Prop :=
  pk.length = 32 ∧ msg.length = 32 ∧ sig.length = 2404 ∧
    StackOk m xmssVerifyStack ∧ RcAt m xmssVerifyStack ∧
    XmssVerifyPre.Input m (reg m .rdi) pk ∧ XmssVerifyPre.Input m (reg m .rsi) msg ∧
    XmssVerifyPre.Input m (reg m .rdx) sig ∧
    GotAt m xmssVerifyStack [] ["memcpy", "memset"]

/-- `xmss_verify`'s postcondition on the key's, the message's and the signature's bytes. -/
def XmssVerifyPost (pk msg sig : List UInt8) (m m' : MachineData) : Prop :=
  reg m' .rax = (if Xmss.xmssVerifyBytes pk msg sig then 1 else 0) ∧
    SameOutside m.dmem m'.dmem (InRange (stackBelow m xmssVerifyStack) xmssVerifyStack) ∧
    Saved m m'

end

end

end NativeRustcX64
