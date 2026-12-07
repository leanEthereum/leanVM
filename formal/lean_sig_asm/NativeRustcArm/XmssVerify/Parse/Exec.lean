module

public import NativeRustcArm.XmssVerify.Parse.Glue
public meta import NativeRustcArm.Code.Xmss.XmssVerify.Part0

/-!
# The parse's blocks run by the executor (`b0` to `b3`)

`b0` reads the key (X0) and the raw signature (X2); the two buffers may overlap, so it runs in
three pieces, each with one of them as a region besides the frame: `b0a` (the prologue, the
probe, the key's first 16 bytes loaded), `b0b` (the leaf index loaded, X12 the signature's byte
20), `b0c` (the key stored at `16`, the registers). A turn of the chain values' copy `b1` runs
with region 0 the frame's 16 bytes at `2704 + 16 i` and region 1 the raw signature's at
`20 + 16 i`; `b2` with the frame and the raw signature; `b3` with the frame.
-/

namespace NativeRustcArm.XmssVerifyProof.Parse

open NativeRustcArm.Sym NativeRustcArm.Xmss.XmssVerify

@[expose] public section

/-- `b0`'s first 12 directives: the prologue, the probe, the key's first 16 bytes loaded. -/
def b0a : List Directive := b0.take 12

/-- `b0`'s next 2 directives: the leaf index loaded, X12 past it and the randomizer. -/
def b0b : List Directive := (b0.drop 12).take 2

/-- `b0`'s last 9 directives: the key stored at `16`, the registers. -/
def b0c : List Directive := b0.drop 14

/-- At the entry: region 0 the frame (SP its end), region 1 the key (X0). -/
def aS : SState := init [(4784, true), (32, false)] (.ptr 0 4784) [(.X0, .ptr 1 0)]

/-- At `b0b`: region 0 the raw signature (X2). -/
def bS : SState := init [(1556, false)] .sp [(.X2, .ptr 0 0)]

/-- At `b0c`: region 0 the frame (SP its base), region 1 the key (X0); X9, X10 its first 16
bytes. -/
def cS : SState := init [(4784, true), (32, false)] (.ptr 0 0)
  [(.X0, .ptr 1 0), (.X29, .ptr 0 4688), (.X9, .load 1 0 8), (.X10, .load 1 8 8)]

/-- A turn of `b1`: region 0 the frame's 16 bytes the turn writes (X11 + X10 their address plus
20), region 1 the raw signature's 16 bytes it reads (X12). -/
def turnS : SState := init [(16, false), (16, false)] .sp [(.X12, .ptr 1 0)] [] []
  [(.bin .add .W64 (.reg .X11) (.reg .X10), 0, 20)]

/-- At `b2`: region 0 the frame, region 1 the raw signature; X12 its path, X9 16 bytes before,
X21 its leaf index, X8 the frame's `60`. -/
def b2S : SState := init [(4784, true), (1556, false)] (.ptr 0 0)
  [(.X12, .ptr 1 1044), (.X9, .ptr 1 1028), (.X2, .ptr 1 0), (.X21, .load 1 0 4), (.X8, .ptr 0 60),
    (.X29, .ptr 0 4688)]

/-- At `b3`: the frame, X20 its `60`. -/
def b3S : SState := init [(4784, true)] (.ptr 0 0) [(.X20, .ptr 0 60), (.X29, .ptr 0 4688)]

end

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

sym_block run_b0a := exec b0a aS
sym_block run_b0b := exec b0b bS
sym_block run_b0c := exec b0c cS
sym_block run_b1 := exec b1 turnS
sym_block run_b2 := exec b2 b2S
sym_block run_b3 := exec b3 b3S

end NativeRustcArm.XmssVerifyProof.Parse
