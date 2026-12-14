module

public import NativeRustcArm.XmssVerify.Blocks
public meta import Bridge.NativeRustcArm.Code.Xmss.XmssVerify.Part0

/-!
# The parse's blocks run by the executor (`b0` to `b3`)

`b0` reads the key (X0) and the raw signature (X2); the two buffers may overlap, so it runs in
three pieces, each with one of them as a region besides the frame: `b0a` (the prologue, the
probe, the key's first 18 bytes loaded), `b0b` (the leaf index loaded, X11 the signature's byte
22), `b0c` (the key stored at `32`, the registers). A turn of the chain values' copy `b1` runs
with region 0 the frame's 18 bytes at `3336 + 18 i` and region 1 the raw signature's at
`22 + 18 i`; `b2` with the frame and the raw signature; `b3` with the frame.
-/

namespace NativeRustcArm.XmssVerifyProof.Parse

open NativeRustcArm.Sym NativeRustcArm.Xmss.XmssVerify

@[expose] public section

/-- `b0`'s first 16 directives: its label, the prologue, the probe, the key's first 18 bytes
loaded. -/
def b0a : List Directive := b0.take 16

/-- `b0`'s next directive: the leaf index loaded, X11 past it and the randomizer. -/
def b0b : List Directive := (b0.drop 16).take 1

/-- `b0`'s last 16 directives: the key stored at `32`, the registers. -/
def b0c : List Directive := b0.drop 17

/-- At the entry: region 0 the frame (SP its end), region 1 the key (X0). -/
def aS : SState := init [(5184, true), (36, false)] (.ptr 0 5184) [(.X0, .ptr 1 0)]

/-- At `b0b`: region 0 the raw signature (X11). -/
def bS : SState := init [(1894, false)] .sp [(.X11, .ptr 0 0)]

/-- At `b0c`: region 0 the frame (SP its base), region 1 the key (X0, X24); X8, X9, X10 its first
18 bytes, X23 the frame's `4096`. -/
def cS : SState := init [(5184, true), (36, false)] (.ptr 0 0)
  [(.X0, .ptr 1 0), (.X24, .ptr 1 0), (.X29, .ptr 0 5088), (.X23, .ptr 0 4096),
    (.X8, .load 1 0 8), (.X9, .load 1 8 8), (.X10, .load 1 16 2)]

/-- A turn of `b1`: region 0 the frame's 18 bytes the turn writes (X10 + X9 their address plus
22), region 1 the raw signature's 18 bytes it reads (X11). -/
def turnS : SState := init [(18, false), (18, false)] .sp [(.X11, .ptr 1 0)] [] []
  [(.bin .add .W64 (.reg .X10) (.reg .X9), 0, 22)]

/-- At `b2`: region 0 the frame, region 1 the raw signature; X11 its path, X8 18 bytes before,
X21 the signature, X25 its leaf index, X22 the frame's `1968`. -/
def b2S : SState := init [(5184, true), (1894, false)] (.ptr 0 0)
  [(.X11, .ptr 1 1318), (.X8, .ptr 1 1300), (.X21, .ptr 1 0), (.X25, .load 1 0 4),
    (.X22, .ptr 0 1968), (.X29, .ptr 0 5088)]

/-- At `b3`: the frame. -/
def b3S : SState := init [(5184, true)] (.ptr 0 0) [(.X29, .ptr 0 5088)]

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
