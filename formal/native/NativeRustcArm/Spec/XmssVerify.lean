module

public import NativeRustcArm.Spec.WotsLeaf
public import NativeRustcArm.Spec.LayerRead

/-!
# The contract of `xmss_verify`

`xmss_verify(pk, msg, sig)` (X0, X1, X2, `rustc/xmss.rs`): the key's 32 bytes at `pk`, the
message's 32 at `msg`, the signature's 2404 at `sig`, each data memory that does not wrap around
and is apart from the stack; the three may overlap one another. It returns `1` in X0 if
`Xmss.xmssVerifyBytes` of them (`LeanXmss.verifyWithKeccak` of the key, message and signature they
encode, `Xmss.verify_decode_bytes`), else `0`, with the callee-saved registers and SP kept, and
changes no byte outside its stack (`xmssVerifyStack` bytes below SP: its frame of `96 + 3328` and
`wots_leaf`'s, the deepest of its callees'). It reads the round constants (`RcAt`).
-/

namespace NativeRustcArm

open NativeRustc

@[expose] public section

/-- The inputs of a run of `xmss_verify`: the key's, the message's and the signature's bytes. -/
structure XmssInput where
  /-- The public key's bytes. -/
  pk : List UInt8
  /-- The message's bytes. -/
  msg : List UInt8
  /-- The signature's bytes. -/
  sig : List UInt8
  hpk : pk.length = 32
  hmsg : msg.length = 32
  hsig : sig.length = 2404

/-- `xmss_verify`'s frame. -/
def xmssVerifyFrame : Nat := 96 + 3328

/-- The stack `xmss_verify` uses: its frame and `wots_leaf`'s, the deepest callee's. -/
def xmssVerifyStack : Nat := xmssVerifyFrame + wotsLeafStack

/-- An input buffer of `xmss_verify`: its bytes in data memory, not wrapping around, apart from
the stack. -/
def XmssVerifyPre.Buf (m : MachineData) (a : BitVec 64) (bs : List UInt8) : Prop :=
  BytesAt m.dmem a bs ∧ NoWrap a bs.length ∧
    Apart a bs.length (stackBelow m xmssVerifyStack) xmssVerifyStack

section
variable [Labels]

/-- `xmss_verify`'s precondition on the inputs `w`. -/
def XmssVerifyPre (w : XmssInput) (m : MachineData) : Prop :=
  StackOk m xmssVerifyStack ∧ RcAt m xmssVerifyStack ∧
    XmssVerifyPre.Buf m m.regs.X0.toBitVec w.pk ∧ XmssVerifyPre.Buf m m.regs.X1.toBitVec w.msg ∧
    XmssVerifyPre.Buf m m.regs.X2.toBitVec w.sig

/-- `xmss_verify`'s postcondition on the inputs `w`. -/
def XmssVerifyPost (w : XmssInput) (m m' : MachineData) : Prop :=
  m'.regs.X0 = (if Xmss.xmssVerifyBytes w.pk w.msg w.sig then 1 else 0) ∧
    SameOutside m.dmem m'.dmem (InRange (stackBelow m xmssVerifyStack) xmssVerifyStack) ∧ Saved m m'

end

end

end NativeRustcArm
