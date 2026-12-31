module

public import NativeRustcArm.XmssVerify.Blocks
public meta import Bridge.NativeRustcArm.Code.Xmss.XmssVerify.Part0

/-!
# The parse's blocks run by the executor (`b0` to `b3`)

`b0` runs in three pieces, so that the key (X0) and the signature (X2), which may overlap, are never
regions of one state: `b0a` (the prologue, the key's loads and stores, the registers) with region 0
the frame and region 1 the key; `b0b` (`ldr w10, [x9], #24`, the signature's first four bytes) with
region 0 the raw signature; `b0c` (the key's bytes `16 .. 20` and the signature's first four bytes
stored) with the frame and the key. A turn of the chain
values' copy `b1` runs with region 0 the frame's 20 bytes at `4456 + 20 i` and region 1 the raw
signature's at `24 + 20 i`; `b2` with the frame and the raw signature (the leaf index at `0`, the
randomizer at `4`, the path at `1624`); `b3` with the frame.
-/

namespace NativeRustcArm.XmssVerifyProof.Parse

open NativeRustcArm.Sym NativeRustcArm.Xmss.XmssVerify

@[expose] public section

/-- `b0`'s first 31 directives: the prologue, the probes, the key loaded and stored but its bytes
`16 .. 20`, the registers. -/
def b0a : List Directive := b0.take 31

/-- `b0`'s next directive: the signature's first four bytes loaded, X9 past them and the first
chain value's offset. -/
def b0b : List Directive := (b0.drop 31).take 1

/-- `b0`'s last directives: the key's bytes `16 .. 20` stored at `508`, the signature's first four
at `468`, the copy loop's registers. -/
def b0c : List Directive := b0.drop 32

/-- At the entry: region 0 the frame (SP its end), region 1 the key (X0). -/
def aS : SState := init [(6608, true), (40, false)] (.ptr 0 6608) [(.X0, .ptr 1 0)]

/-- At `b0b`: region 0 the raw signature (X9). -/
def bS : SState := init [(2264, false)] .sp [(.X9, .ptr 0 0)]

/-- At `b0c`: region 0 the frame (SP its base), region 1 the key; X8 its bytes `16 .. 20`. -/
def cS : SState := init [(6608, true), (40, false)] (.ptr 0 0)
  [(.X29, .ptr 0 6512), (.X8, .load 1 16 4)]

/-- A turn of `b1`: region 0 the frame's 20 bytes the turn writes (X11 + X10 their address plus 24),
region 1 the raw signature's 20 bytes it reads (X9). -/
def turnS : SState := init [(20, false), (20, false)] .sp [] [] []
  [(.bin .add .W64 (.reg .X11) (.reg .X10), 0, 24), (.reg .X9, 1, 0)]

/-- At `b2`: region 0 the frame, region 1 the raw signature (X21); X8 its last chain value (`1604`),
X9 its path (`1624`); X15 the frame's `2776`, X26 its `2856`. -/
def b2S : SState := init [(6608, true), (2264, false)] (.ptr 0 0)
  [(.X8, .ptr 1 1604), (.X9, .ptr 1 1624), (.X21, .ptr 1 0), (.X15, .ptr 0 2776),
    (.X26, .ptr 0 2856), (.X29, .ptr 0 6512)]

/-- At `b3`: the frame. -/
def b3S : SState := init [(6608, true)] (.ptr 0 0) [(.X29, .ptr 0 6512)]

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
