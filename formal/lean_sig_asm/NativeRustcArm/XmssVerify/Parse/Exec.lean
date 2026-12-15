module

public import NativeRustcArm.XmssVerify.Blocks
public meta import NativeRustcArm.Code.Xmss.XmssVerify.Part0

/-!
# The parse's blocks run by the executor (`b0` to `b3`)

`b0` reads the key (X0) and writes the frame: region 0 the frame, region 1 the key. A turn of the
chain values' copy `b1` runs with region 0 the frame's 20 bytes at `4456 + 20 i` and region 1 the raw
signature's at `20 + 20 i`; `b2` with the frame and the raw signature (the randomizer at `0`, the
path at `1620`); `b3` with the frame.
-/

namespace NativeRustcArm.XmssVerifyProof.Parse

open NativeRustcArm.Sym NativeRustcArm.Xmss.XmssVerify

@[expose] public section

/-- At the entry: region 0 the frame (SP its end), region 1 the key (X0). -/
def aS : SState := init [(6608, true), (40, false)] (.ptr 0 6608) [(.X0, .ptr 1 0)]

/-- A turn of `b1`: region 0 the frame's 20 bytes the turn writes (X9 + X8 the address), region 1
the raw signature's 20 bytes it reads (X22 + X8 plus 20). -/
def turnS : SState := init [(20, false), (20, false)] .sp [] [] []
  [(.bin .add .W64 (.reg .X9) (.reg .X8), 0, 0), (.bin .add .W64 (.reg .X22) (.reg .X8), 1, -20)]

/-- At `b2`: region 0 the frame, region 1 the raw signature (X22); X8 `1600`, X14 the frame's `2776`,
X27 its `2856`. -/
def b2S : SState := init [(6608, true), (2260, false)] (.ptr 0 0)
  [(.X8, .lit 1600), (.X22, .ptr 1 0), (.X14, .ptr 0 2776), (.X27, .ptr 0 2856),
    (.X29, .ptr 0 6512)]

/-- At `b3`: the frame. -/
def b3S : SState := init [(6608, true)] (.ptr 0 0) [(.X29, .ptr 0 6512)]

end

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

sym_block run_b0 := exec b0 aS
sym_block run_b1 := exec b1 turnS
sym_block run_b2 := exec b2 b2S
sym_block run_b3 := exec b3 b3S

end NativeRustcArm.XmssVerifyProof.Parse
