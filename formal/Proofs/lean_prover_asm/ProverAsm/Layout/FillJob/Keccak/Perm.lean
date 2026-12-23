module

public import ProverAsm.Layout.FillJob.Keccak.PermA
public import ProverAsm.Layout.FillJob.Keccak.PermB

/-!
# `KECCAK`'s block closure's 4-way Keccak-f, on the machine

The loop as a `Keccak.X64.Loop24` (`loop`): `PermA` and `PermB` for `k < 12`. `loop_ok`: what their modules
compute, from which `loop_ok.permute_spec` runs the loop: the lanes after it are `keccakF1600` of each of the four
states.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Keccak.X64

@[expose] public section

/-- The loop. -/
def loop : Loop24 where
  code := code
  off := permOff
  blk := permBlk
  lenA := 192
  label := permLabel
  lim := permLim
  keepRegs := keepRegs
  startA := startA
  startB := startB
  outA := outA
  outB := outB
  inLoc := inLoc
  outLoc := outLoc
  parReg := parReg

end

/-- **What the loop's modules compute.** -/
public theorem loop_ok : loop.Ok where
  blk_in := by dsimp only [loop]; exact permBlk_in_code
  blk_len := by dsimp only [loop]; exact permBlk_length
  lenA_pos := by decide
  lenA_lt := by decide
  label_at := by dsimp only [loop]; exact permLabel_in_code
  startA_mem _ := rfl
  startB_mem _ := rfl
  startA_reg k r hr := by
    simp only [loop, keepRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  runA := by dsimp only [loop, Loop24.blkA]; exact runA
  runB := by dsimp only [loop, Loop24.blkB, Loop24.exitB]; exact runB
  chainA := chainA
  chainB := chainB
  nfA := nfA_beq
  nfB := nfB_beq

end ProverAsm.Layout.FillJob.Keccak
