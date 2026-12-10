module

public import NativeRustcVmArm.Transcript.FrameRun
public import NativeRustcVmArm.Code.Vm.NextLevel
public meta import NativeRustcVmArm.Code.Vm.NextLevel
public meta import NativeRustcVmArm.Transcript.FrameRun

/-!
# `next_level`'s blocks, run by the symbolic executor

Region 0 the 8208-byte frame (X29, X30, X28 to X19 at `8112` to `8208`). Its words: `64` the
out-of-domain value's `c0` (`c1` in X26); `72`, `80` the challenge `λ` (`c1`, `c0`); `88` `μ`;
`96` to `192` the high part (`read_scalars`' output); `192` the out-of-domain point
(`Buf<EW, 30>`, filled by `sample_challenges` at `200`); `680` `read_scalar`'s output, then the
query weights (`Buf<EW, 230>`, items from `688`, `powers`' output); `4368` a zeroed scratch
(`b17`'s loop, `memcpy`'d over the weights), then `query_openings`' `Option<Rows>`, then
`each_row`'s closure (48 bytes); `8048` the rows (48 bytes, copied by `b22`'s `memcpy`); `8096`
`batched`; `0` to `48` `glue_level`'s stack arguments.

`entryS` at `b0` (region 1 the level); `fS` the frame alone; `levelS` with the level at X27; `bufS`
with `WhirW` at X19 (X27 its query buffer); `zeroS` the zeroing loop's 64 bytes at `X10 + X9`;
`rowsS` with `WhirW` at X19 (X25 at `57344`).
-/

namespace NativeRustcVmArm.Whir.NextLevel

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.NextLevel NativeRustcVmArm.Transcript

@[expose] public section

/-- The frame's slots. -/
def slots : Slots := [(8112, .X29), (8120, .X30), (8128, .X28), (8136, .X27), (8144, .X26),
  (8152, .X25), (8160, .X24), (8168, .X23), (8176, .X22), (8184, .X21), (8192, .X20),
  (8200, .X19)]

/-- At the entry: the frame (region 0), the level (region 1, X2). -/
def entryS : SState := init [(8208, true), (24, false)] (.ptr 0 8208) [(.X2, .ptr 1 0)]
/-- A block in the frame alone. -/
def fS : SState := init [(8208, true)] (.ptr 0 0)
/-- The frame and the level (X27). -/
def levelS : SState := init [(8208, true), (24, false)] (.ptr 0 0) [(.X27, .ptr 1 0)]
/-- The frame and `WhirW` (X19), X27 its queries' buffer. -/
def bufS : SState := init [(8208, true), (83440, false)] (.ptr 0 0) [(.X19, .ptr 1 0)]
  (aliases := [(.reg .X27, (1, 61352))])
/-- The zeroing loop's body: the 64 bytes at `X10 + X9`. -/
def zeroS : SState :=
  init [(64, false)] .sp (aliases := [(.bin .add .W64 (.reg .X10) (.reg .X9), (0, 0))])
/-- The frame and `WhirW` (X19, X25 at `57344`). -/
def rowsS : SState := init [(8208, true), (83440, false)] (.ptr 0 0) [(.X19, .ptr 1 0)]
  (aliases := [(.reg .X25, (1, 57344))])

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 fS
sym_block run_b2 := exec b2 levelS
sym_block run_b3 := exec b3 fS
sym_block run_b4 := exec b4 fS
sym_block run_b5 := exec b5 fS
sym_block run_b6 := exec b6 fS
sym_block run_b7 := exec b7 fS
sym_block run_b8 := exec b8 fS
sym_block run_b9 := exec b9 fS
sym_block run_b10 := exec b10 fS
sym_block run_b11 := exec b11 fS
sym_block run_b12 := exec b12 fS
sym_block run_b13 := exec b13 levelS
sym_block run_b14 := exec b14 fS
sym_block run_b15 := exec b15 fS
sym_block run_b16 := exec b16 bufS
sym_block run_b17 := exec b17 zeroS
sym_block run_b18 := exec b18 fS
sym_block run_b19 := exec b19 fS
sym_block run_b20 := exec b20 fS
sym_block run_b21 := exec b21 fS
sym_block run_b22 := exec b22 fS
sym_block run_b23 := exec b23 rowsS
sym_block run_b24 := exec b24 fS
sym_block run_b25 := exec b25 fS
sym_block run_b26 := exec b26 fS
sym_block run_b27 := exec b27 fS
sym_block run_b28 := exec b28 fS


end NativeRustcVmArm.Whir.NextLevel
