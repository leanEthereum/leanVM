module

public import ProverAsm.Keccak.X64.Full.RoundA
public import ProverAsm.Keccak.X64.Full.RoundB

/-!
# The whole-block 4-way Keccak-f of `hash_many_from_state_uninit`, on the machine

The loop as a `Keccak.X64.Loop24` (`loop`): `RoundA` and `RoundB` for `k < 12`. `loop_ok`: what their modules
compute, from which `loop_ok.permute_spec` runs the loop: the lanes after it are `keccakF1600` of each of the four
states.
-/

namespace ProverAsm.Keccak.X64.Full

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit

@[expose] public section

/-- The loop. -/
def loop : Loop24 where
  code := code
  off := fullOff
  blk := fullBlk
  lenA := 194
  label := fullLabel
  lim := fullLim
  keepRegs := keepRegs
  startA := startA
  startB := startB
  outA := outA
  outB := outB
  inLoc := inLoc
  outLoc := outLoc
  parReg := parReg

end

/-- The loop's label is its first directive. -/
theorem fullLabel_in_code : code[fullOff]? = some (.label fullLabel) := by
  have h := (List.isInfixAt_iff_getElem?.mp fullBlk_in_code) 0 (by rw [fullBlk_length]; decide)
  have h0 : fullBlk[0]'(by rw [fullBlk_length]; decide) = .label fullLabel := rfl
  rwa [h0, Nat.add_zero] at h

/-- **What the loop's modules compute.** -/
public theorem loop_ok : loop.Ok where
  blk_in := fullBlk_in_code
  blk_len := fullBlk_length
  lenA_pos := by decide
  lenA_lt := by decide
  label_at := fullLabel_in_code
  startA_mem _ := rfl
  startB_mem _ := rfl
  startA_reg k r hr := by
    simp only [loop, keepRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  runA := runA
  runB := runB
  chainA := chainA
  chainB := chainB
  nfA := nfA_beq
  nfB := nfB_beq

end ProverAsm.Keccak.X64.Full
