module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Disp1Head

/-!
# `map_collect`'s `BitFold`s dispatch: the calls' precondition (x86-64)

`pre1_of`: at `drain`'s or the trampoline's entry `m` (RSP `8` into the frame's region), memory
changed from the head's `d0` (at `c746`) only as the publication changes it (`PubKeep`), the job's
memory and runtime hold (`Pre1`): the job's environment words in the frame, the groups and their
slots, the weight slices, the buffer; the runtime's state, the workers' scratches; the job's bytes,
the callee's stack and the buffer apart as `FoldsMemPre` asks.

Three kinds of byte make up the job's (`FoldsJ`): the frame's (on the call's stack), the run's
blocks' (the groups, the slots, `committed_weights`, the buffer) and the read bytes
(`block_weights`). Each keeps its value from `d0` to `m` and is off the runtime's state
(`frame_off`, `block_off'`, `rd_off`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Statement (SliceAt F192At)
open ProverAsm.Statement.Commit (UsizeAt)
open ProverX64V3Clmul.Mle.FillTab (Disp)

/-! ## The site's slots -/

public section

variable [Host] {c : Call}

/-- `K1`'s slots are region `0`'s `48`–`56`, `64`–`72`, `72`–`76`: a frame byte below `48` or from
`76` is in none. -/
theorem offSlots_K1 (he : Entry c) {o : Nat} (ho : o < 2016) (h : o < 48 ∨ 76 ≤ o) :
    OffSlots K1 c o := by
  unfold OffSlots
  intro s hs
  simp only [K1, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact offSlot_of he ho (by decide) (by dsimp only; omega)
  · exact offSlot_of he ho (by decide) (by dsimp only; omega)
  · exact offSlot_of he ho (by decide) (by dsimp only; omega)

end

end ProverX64V3Clmul.KeccakGkr.Prove
