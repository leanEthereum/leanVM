module

public import NativeRustc.Xmss.Model
public import NativeRustcArm.Spec.XmssVerify
import Native.Xmss.ModelSpec

/-!
# `xmss_verify`'s model, as its machine code computes it

`xmssVerifyBytes` of the inputs `w` unfolded to the layers' roots (`xmssVerify_eq`): the key's
bytes (`pkB`, its root and public parameter `root`, `pp`), the message's (`msgB`), the signature's
(`sigB`), its layers (`bottomL`, `topL`, parsed by `LayerSignature::read` from offsets `4` and
`1204`) and the keys' indices (`li`, `li1`).
-/

namespace NativeRustcArm.Xmss.XmssVerify

open NativeRustc NativeRustc.Xmss LeanVM.Protocol.KeccakHash

@[expose] public section

variable (w : XmssInput)

/-- The key's bytes. -/
def pkB : List UInt8 := w.pk
/-- The message's bytes. -/
def msgB : List UInt8 := w.msg
/-- The signature's bytes. -/
def sigB : List UInt8 := w.sig
/-- The key's root. -/
def root : List UInt8 := (pkB w).take 16
/-- The public parameter. -/
def pp : List UInt8 := (pkB w).drop 16
/-- The bottom layer's signature. -/
def bottomL : LayerSignature := (takeLayer (sigB w) 4).1
/-- The top layer's signature. -/
def topL : LayerSignature := (takeLayer (sigB w) 1204).1
/-- The bottom layer's key index: the leaf index. -/
def li : UInt32 := u32Of ((sigB w).take 4)
/-- The top layer's key index. -/
def li1 : UInt32 := layerIndex (li w) 1

/-- **`xmss_verify`'s model** layer by layer. -/
theorem xmssVerify_eq : xmssVerifyBytes w.pk w.msg w.sig =
    match layerRoot (pp w) 0 (li w) (msgB w) (bottomL w) with
    | none => false
    | some (_, r0) =>
      match layerRoot (pp w) 1 (li1 w) r0 (topL w) with
      | none => false
      | some (_, r) => r == root w := by
  have h0 : layerIndex (li w) 0 = li w := by
    unfold layerIndex
    simp
  unfold xmssVerifyBytes verify Signature.fromBytes PublicKey.fromBytes
  simp only [show u32Of (w.sig.take 4) = li w from rfl, h0]
  rfl

end

end NativeRustcArm.Xmss.XmssVerify
